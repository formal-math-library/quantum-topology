import Canon.Lemmas.RingTheory.EtaleApproximation
import Canon.Lemmas.StatementNotions.GenusOne.TorusOrbits
import Mathlib.RingTheory.Adjoin.Tower

/-!
# The germs on a torus over the invariant functions

Let `W` be a finite group of automorphisms of the characters `Λ` of a torus, and `s` a point with
the stabiliser `W_s`.  The expansion at `s` maps the functions that `W` fixes to the germs that
`W_s` fixes.  In characteristic zero this is an étale homomorphism.

## Main results

* `StatementNotions.GenusOne.map_comap_expandInvariants`: invariant functions generate the maximal
  ideal of the invariant germs.
* `StatementNotions.GenusOne.etale_stableGerms`: the invariant germs are flat, étale and essentially
  of finite type over the invariant functions.
-/

noncomputable section

open AddMonoidAlgebra IsLocalRing Multiplicative

namespace StatementNotions.GenusOne

variable {k Λ : Type*} [Field k] [AddCommGroup Λ] (W : Subgroup (Λ ≃ₗ[ℤ] Λ))

/-- The functions on a torus that a finite group fixes are an algebra of finite type. -/
theorem finiteType_torusInvariants [Module.Finite ℤ Λ] [Finite W] :
    Algebra.FiniteType k (torusInvariants k W) := by
  have := finite_torusInvariants (k := k) W
  exact ⟨fg_of_fg_of_fg k (torusInvariants k W) (AddMonoidAlgebra k Λ) Algebra.FiniteType.out
    Module.Finite.fg_top Subtype.val_injective⟩

/-- The germs that a finite group fixes are fractions of functions that it fixes. -/
instance [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [Finite W] :
    Algebra.EssFiniteType k (FixedPoints.subalgebra k (torusGerm k Λ) W) := by
  classical
  have := Fintype.ofFinite W
  let φ : torusInvariants k W →ₐ[k] FixedPoints.subalgebra k (torusGerm k Λ) W :=
    ((IsScalarTower.toAlgHom k (AddMonoidAlgebra k Λ) (torusGerm k Λ)).comp
      (torusInvariants k W).val).codRestrict _ fun f w => by
        change w.1 • algebraMap _ (torusGerm k Λ) (f : AddMonoidAlgebra k Λ) = algebraMap _ _ _
        rw [torusGerm.smul_algebraMap, f.2 _ w.2]
        rfl
  obtain ⟨σ, hσ⟩ := (finiteType_torusInvariants (k := k) W).out
  have hφ (f) : φ f ∈ Algebra.adjoin k (σ.image φ : Set _) := by
    rw [Finset.coe_image, ← AlgHom.map_adjoin, hσ]
    exact ⟨f, trivial, rfl⟩
  refine (Algebra.essFiniteType_iff _ _).2 ⟨σ.image φ, fun y => ?_⟩
  obtain ⟨⟨f, q⟩, h⟩ := IsLocalization.surj (unitIdeal k Λ).primeCompl (y : torusGerm k Λ)
  let N : AddMonoidAlgebra k Λ := ∏ w : W, domCongr k k w.1.toAddEquiv q
  have hN (w) (hw : w ∈ W) : domCongr k k w.toAddEquiv N = N := by
    rw [map_prod, Finset.prod_congr rfl fun (v : W) _ => (domCongr_mul w v.1 q.1).symm]
    exact Equiv.prod_comp (Equiv.mulLeft (⟨w, hw⟩ : W)) fun v : W =>
      domCongr k k v.1.toAddEquiv (q : AddMonoidAlgebra k Λ)
  obtain ⟨r, hr⟩ : (q : AddMonoidAlgebra k Λ) ∣ N := by
    refine Dvd.dvd.trans (dvd_of_eq ?_) (Finset.dvd_prod_of_mem _ (Finset.mem_univ 1))
    exact ((torusAction k W).one_smul q).symm
  have h1 : (y : torusGerm k Λ) * algebraMap _ _ N = algebraMap _ _ (f * r) := by
    rw [hr, map_mul, ← mul_assoc, h, map_mul]
  have hinj : Function.Injective (algebraMap (AddMonoidAlgebra k Λ) (torusGerm k Λ)) := by
    have : TwoUniqueSums Λ := TwoUniqueSums.of_injective_addHom
      (Module.Free.chooseBasis ℤ Λ).repr.toAddEquiv.toAddHom
      (Module.Free.chooseBasis ℤ Λ).repr.injective inferInstance
    exact IsLocalization.injective _ (unitIdeal k Λ).primeCompl_le_nonZeroDivisors
  have h2 (w) (hw : w ∈ W) : domCongr k k w.toAddEquiv (f * r) = f * r := by
    refine hinj ?_
    rw [← torusGerm.smul_algebraMap, ← h1, smul_mul', torusGerm.smul_algebraMap, hN w hw]
    exact congrArg (· * _) (y.2 ⟨w, hw⟩)
  refine ⟨φ ⟨N, hN⟩, hφ _, ?_, ?_⟩
  · have h3 : N ∈ (unitIdeal k Λ).primeCompl := by
      refine Submonoid.prod_mem _ fun w _ => ?_
      rw [Ideal.mem_primeCompl_iff, RingHom.mem_ker, torusGerm.counit_domCongr]
      exact q.2
    exact (isUnit_map_iff (algebraMap _ (torusGerm k Λ)) _).1 (IsLocalization.map_units _ ⟨N, h3⟩)
  · rw [show y * φ ⟨N, hN⟩ = φ ⟨f * r, h2⟩ from Subtype.ext h1]
    exact hφ _

/-- The functions on the torus over the invariants. -/
theorem isGaloisGroup_torusInvariants :
    let _ := torusAction k W
    IsGaloisGroup W (torusInvariants k W) (AddMonoidAlgebra k Λ) := by
  let _ := torusAction k W
  refine ⟨⟨fun {w v} h => Subtype.ext (LinearEquiv.ext fun x => ?_)⟩, ⟨fun w a f => ?_⟩,
    ⟨fun f hf => ⟨⟨f, fun w hw => hf ⟨w, hw⟩⟩, rfl⟩⟩⟩
  · have h1 : domCongr k k w.1.toAddEquiv (single x (1 : k)) =
      domCongr k k v.1.toAddEquiv (single x (1 : k)) := h (single x 1)
    rw [domCongr_single, domCongr_single] at h1
    exact AddMonoidAlgebra.of_injective h1
  · rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
    exact congrArg (· * _) (a.2 w w.2)

variable (s : Multiplicative Λ →* kˣ) {m : ℕ}

/-- An expansion is not a unit if the function vanishes at the point. -/
theorem expandInvariants_mem_maximalIdeal {f : torusInvariants k W} :
    expandInvariants W s m f ∈ maximalIdeal (stableGerms W s) ↔
      torusValue s (f : AddMonoidAlgebra k Λ) = 0 := by
  rw [← RingHom.mem_ker, ← torusGerm.expand_mem_maximalIdeal (m := m), mem_maximalIdeal,
    mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff]
  exact not_congr (isUnit_map_iff (algebraMap (stableGerms W s) (torusGerm k Λ)) _).symm

variable [Finite W] [Module.Finite ℤ Λ] [CharZero k] (hm : m ≠ 0)

include hm

/-- **Invariant functions with small expansions are small** in the ring of the invariants. -/
theorem exists_forall_expandInvariants_mem (n : ℕ) :
    ∃ N, ∀ f, expandInvariants W s m f ∈ maximalIdeal _ ^ N →
      f ∈ (maximalIdeal _).comap (expandInvariants W s m) ^ n := by
  let _ := torusAction k W
  have := isGaloisGroup_torusInvariants (k := k) W
  set p := (maximalIdeal _).comap (expandInvariants W s m)
  let D := Set.range fun w : W => movePoint w.1 s
  let J : Ideal (AddMonoidAlgebra k Λ) := ⨅ d : D, RingHom.ker (torusValue (k := k) d.1)
  have hJ : J ≤ (p.map (algebraMap _ (AddMonoidAlgebra k Λ))).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun Q hQ f hf => ?_
    have := hQ.2
    have := Algebra.IsInvariant.isIntegral (torusInvariants k W) (AddMonoidAlgebra k Λ) W
    have h1 : ((RingHom.ker (torusValue s)).under (torusInvariants k W)).IsMaximal := inferInstance
    have h2 := h1.eq_of_le (Ideal.IsPrime.under _ Q).ne_top fun a ha =>
      hQ.1 (Ideal.mem_map_of_mem _ ((expandInvariants_mem_maximalIdeal W s).2 ha))
    obtain ⟨w, rfl⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (torusInvariants k W)
      (AddMonoidAlgebra k Λ) W _ _ h2
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, RingHom.mem_ker, ← torusValue_movePoint w.1]
    refine Eq.trans (congrArg _ (smul_inv_smul w f)) ?_
    exact (Submodule.mem_iInf _).1 hf ⟨movePoint w.1 s, w, rfl⟩
  have := Algebra.FiniteType.isNoetherianRing k (AddMonoidAlgebra k Λ)
  obtain ⟨r, hr⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hJ (IsNoetherian.noetherian _)
  refine ⟨r * n, fun f hf => mem_of_algebraMap_mem_map (W := W) (K := AddMonoidAlgebra k Λ) ?_ ?_⟩
  · have := (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.card_pos (α := W)).ne' :
      (Nat.card W : k) ≠ 0)).map (algebraMap k (torusInvariants k W))
    rwa [map_natCast] at this
  · let C := stableGerms W s
    have h0 : maximalIdeal C ≤ (maximalIdeal (torusGerm k Λ)).comap (algebraMap C _) :=
      fun x hx => by
        rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
        exact hx
    have h1 : torusGerm.expand s m f ∈ maximalIdeal (torusGerm k Λ) ^ (r * n) :=
      Ideal.le_comap_pow (algebraMap C (torusGerm k Λ)) _ (Ideal.pow_right_mono h0 _ hf)
    have h2 : (f : AddMonoidAlgebra k Λ) ∈ J ^ (r * n) := by
      refine torusGerm.mem_iInf_ker_pow Subtype.val_injective ?_
      rintro ⟨_, w, rfl⟩
      refine torusGerm.mem_ker_pow_of_expand_mem hm _ ?_
      have := torusGerm.smul_mem_maximalIdeal_pow w.1 h1
      rwa [torusGerm.smul_expand, f.2 _ w.2] at this
    rw [Ideal.map_pow]
    rw [pow_mul] at h2
    exact Ideal.pow_right_mono hr n h2

variable [Module.Free ℤ Λ]

/-- **Invariant functions generate the maximal ideal** of the invariant germs. -/
theorem map_comap_expandInvariants :
    ((maximalIdeal _).comap (expandInvariants W s m)).map (expandInvariants W s m) =
      maximalIdeal (stableGerms W s) := by
  let _ : Algebra (torusInvariants k W) (stableGerms W s) :=
    (expandInvariants W s m).toRingHom.toAlgebra
  exact map_comap_maximalIdeal_eq (exists_sub_expandInvariants_mem W hm 2)

variable [Algebra (torusInvariants k W) (stableGerms W s)]
  (h : ∀ f : torusInvariants k W, algebraMap _ (stableGerms W s) f = expandInvariants W s m f)

include h

/-- **The invariant germs are étale over the invariant functions.** -/
theorem etale_stableGerms : Module.Flat (torusInvariants k W) (stableGerms W s) ∧
    Algebra.FormallyEtale (torusInvariants k W) (stableGerms W s) ∧
      Algebra.EssFiniteType (torusInvariants k W) (stableGerms W s) := by
  let C := stableGerms W s
  have := finiteType_torusInvariants (k := k) W
  have := Algebra.FiniteType.isNoetherianRing k (torusInvariants k W)
  have : IsScalarTower k (torusInvariants k W) C :=
    .of_algebraMap_eq fun r => by rw [h, AlgHom.commutes]
  have : Algebra.EssFiniteType (torusInvariants k W) C := .of_comp k _ C
  have h1 (n) (y : C) : ∃ f : torusInvariants k W, y - algebraMap _ C f ∈ maximalIdeal C ^ n := by
    obtain ⟨f, hf⟩ := exists_sub_expandInvariants_mem W hm n y
    exact ⟨f, (h f).symm ▸ hf⟩
  have : Module.Flat (torusInvariants k W) C := .of_forall_exists_sub_mem_pow h1 fun n => by
    rw [show algebraMap (torusInvariants k W) C = expandInvariants W s m from RingHom.ext h]
    exact exists_forall_expandInvariants_mem W s hm n
  have : Algebra.FormallyUnramified (torusInvariants k W) C :=
    .of_forall_exists_sub_mem_pow (h1 2)
  exact ⟨inferInstance, .of_isLocalRing, inferInstance⟩

end StatementNotions.GenusOne
