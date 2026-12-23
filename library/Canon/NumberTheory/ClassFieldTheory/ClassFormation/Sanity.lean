import Canon.NumberTheory.ClassFieldTheory.ClassFormation
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.NumberTheory.LocalField.Basic

open CategoryTheory

section Helpers

/-- `1/n ≠ 0` in `ℚ/ℤ` for `n > 1`. -/
theorem QuotientAddGroup.mk_natCast_inv_ne_zero {n : ℕ} (hn : 1 < n) :
    ((((n : ℚ)⁻¹ : ℚ)) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) ≠ 0 := by
  rw [Ne, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  rintro ⟨m, hm⟩
  simp only [zsmul_eq_mul, mul_one] at hm
  have hn' : (1 : ℚ) < n := by exact_mod_cast hn
  have h0 : (0 : ℚ) < m := hm ▸ inv_pos.2 (by linarith)
  have h1 : (m : ℚ) < 1 := hm ▸ inv_lt_one_of_one_lt₀ hn'
  have h0' : (0 : ℤ) < m := by exact_mod_cast h0
  have h1' : m < 1 := by exact_mod_cast h1
  omega

variable {k Γ : Type} [CommRing k] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [Subsingleton Γ]

/-- `H¹` of a trivial group vanishes. -/
theorem DiscreteRep.subsingleton_cohomology_one (A : DiscreteRep k Γ) :
    Subsingleton (A.cohomology 1) := by
  let _ : TopologicalSpace A.obj := ⊥
  have _ : DiscreteTopology A.obj := ⟨rfl⟩
  have _ : ContinuousConstSMul k A.obj := ⟨fun _ => continuous_of_discreteTopology⟩
  show Subsingleton ((ContinuousCohomology.inhomogeneousCochains A.obj A.property).homology 1)
  refine ModuleCat.isZero_iff_subsingleton.1 (HomologicalComplex.ExactAt.isZero_homology ?_)
  refine (HomologicalComplex.exactAt_iff' _ 0 1 2 (CochainComplex.prev_nat_succ 0)
    (CochainComplex.next ℕ 1)).2
    ((ShortComplex.moduleCat_exact_iff _).2 fun (x : C(Fin 1 → Γ, A.obj)) hx => ⟨0, ?_⟩)
  rw [map_zero]
  refine ContinuousMap.ext fun g => ?_
  obtain rfl : g = fun _ => 1 := Subsingleton.elim _ _
  have h := congrArg (fun f : C(Fin 2 → Γ, A.obj) => f (fun _ => 1)) hx
  change A.obj.ρ ((fun _ : Fin 2 => (1 : Γ)) 0) (x fun i => (fun _ : Fin 2 => (1 : Γ)) i.succ) +
    ∑ j : Fin 2, ((-1 : k) ^ ((j : ℕ) + 1)) •
      x (Fin.contractNth j (· * ·) (fun _ : Fin 2 => (1 : Γ))) = 0 at h
  simp only [show ∀ j : Fin 2, Fin.contractNth j (· * ·) (fun _ : Fin 2 => (1 : Γ)) =
    fun _ => 1 from fun _ => Subsingleton.elim _ _] at h
  simp [Fin.sum_univ_two] at h
  exact h.symm

/-- `H²` of a trivial group vanishes. -/
theorem DiscreteRep.subsingleton_cohomology_two (A : DiscreteRep k Γ) :
    Subsingleton (A.cohomology 2) := by
  let _ : TopologicalSpace A.obj := ⊥
  have _ : DiscreteTopology A.obj := ⟨rfl⟩
  have _ : ContinuousConstSMul k A.obj := ⟨fun _ => continuous_of_discreteTopology⟩
  show Subsingleton ((ContinuousCohomology.inhomogeneousCochains A.obj A.property).homology 2)
  refine ModuleCat.isZero_iff_subsingleton.1 (HomologicalComplex.ExactAt.isZero_homology ?_)
  refine (HomologicalComplex.exactAt_iff' _ 1 2 3 (CochainComplex.prev_nat_succ 1)
    (CochainComplex.next ℕ 2)).2
    ((ShortComplex.moduleCat_exact_iff _).2 fun (x : C(Fin 2 → Γ, A.obj)) _ =>
      ⟨ContinuousMap.const _ (x fun _ => 1), ?_⟩)
  refine ContinuousMap.ext fun g => ?_
  obtain rfl : g = fun _ => 1 := Subsingleton.elim _ _
  change A.obj.ρ ((fun _ : Fin 2 => (1 : Γ)) 0) (x fun _ => 1) +
    ∑ j : Fin 2, ((-1 : k) ^ ((j : ℕ) + 1)) • (x fun _ => 1) = x fun _ => 1
  simp [Fin.sum_univ_two]

omit [Subsingleton Γ] in
/-- `cohomologyMap` of the identity is the identity. -/
theorem DiscreteRep.cohomologyMap_id (A : DiscreteRep k Γ) (n : ℕ) :
    DiscreteRep.cohomologyMap (A := A) (B := A) (ContinuousMonoidHom.id Γ) (𝟙 A.obj) n = 𝟙 _ := by
  unfold DiscreteRep.cohomologyMap
  refine (congrArg (fun φ => HomologicalComplex.homologyMap φ n) ?_).trans
    (HomologicalComplex.homologyMap_id _ n)
  exact HomologicalComplex.hom_ext _ _ fun _ => rfl

omit [Subsingleton Γ] in
/-- `cohomologyMap` is functorial in the module. -/
theorem DiscreteRep.cohomologyMap_comp {A B D : DiscreteRep k Γ} (φ : B.obj ⟶ A.obj)
    (ψ : D.obj ⟶ B.obj) (n : ℕ) :
    DiscreteRep.cohomologyMap (A := A) (B := D) (ContinuousMonoidHom.id Γ) (ψ ≫ φ) n =
      DiscreteRep.cohomologyMap (A := B) (B := D) (ContinuousMonoidHom.id Γ) ψ n ≫
        DiscreteRep.cohomologyMap (A := A) (B := B) (ContinuousMonoidHom.id Γ) φ n := by
  unfold DiscreteRep.cohomologyMap
  refine (congrArg (fun φ => HomologicalComplex.homologyMap φ n) ?_).trans
    (HomologicalComplex.homologyMap_comp ..)
  exact HomologicalComplex.hom_ext _ _ fun _ => rfl

end Helpers

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {C : DiscreteRep ℤ G}

namespace ClassFormation

variable (G C) in
/-- The trivial profinite group carries no class formation: `H²(1, C) = 0 ≇ ℚ/ℤ`. -/
theorem isEmpty_of_subsingleton [Subsingleton G] : IsEmpty (ClassFormation G C) := by
  refine ⟨fun F => ?_⟩
  have := DiscreteRep.subsingleton_cohomology_two (C.res ((⊤ : OpenSubgroup G) : Subgroup G))
  exact QuotientAddGroup.mk_natCast_inv_ne_zero (n := 2) one_lt_two
    ((F.inv ⊤).symm.injective (Subsingleton.elim _ _))

/-- In a class formation, restriction `H²(U, C) → H²(V, C)` is not injective when `(U : V) > 1`:
it kills the class with invariant `1/(U : V)`. -/
theorem not_injective_res (F : ClassFormation G C) (U V : OpenSubgroup G)
    (h : (V : Subgroup G) ≤ U) (hn : 1 < (V : Subgroup G).relIndex U) :
    ¬ Function.Injective (DiscreteRep.cohomologyMap (A := C.res V) (B := C.res U)
      ⟨Subgroup.inclusion h, continuous_subtype_val.subtype_mk _⟩ (𝟙 _) 2).hom := by
  intro hinj
  obtain ⟨x, hx⟩ : ∃ x, F.inv U x =
      ((((V : Subgroup G).relIndex U : ℚ)⁻¹ : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :=
    ⟨_, AddEquiv.apply_symm_apply _ _⟩
  have key := F.inv_res U V h x
  have hn0 : ((V : Subgroup G).relIndex U : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [hx, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_inv_cancel₀ hn0,
    (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples 1)] at key
  have h0 := hinj (((F.inv V).injective (key.trans (map_zero _).symm)).trans (map_zero _).symm)
  rw [h0, map_zero] at hx
  exact QuotientAddGroup.mk_natCast_inv_ne_zero hn hx.symm

/-- The fundamental class has invariant `1/(G : U)` (given that such a class exists, which is
the catalogued lemma). -/
theorem invTop_inflation_fundamentalClass (F : ClassFormation G C) (U : OpenSubgroup G)
    [(U : Subgroup G).Normal]
    (h : ∃ u, F.invTop ((C.inflation U 2).hom u) = (((U : Subgroup G).index : ℚ)⁻¹ : ℚ)) :
    F.invTop ((C.inflation U 2).hom (F.fundamentalClass U)) =
      (((U : Subgroup G).index : ℚ)⁻¹ : ℚ) := by
  rw [ClassFormation.fundamentalClass, dif_pos h]
  exact h.choose_spec

/-- The fundamental class of a proper open normal subgroup is nonzero. -/
theorem fundamentalClass_ne_zero (F : ClassFormation G C) (U : OpenSubgroup G)
    [(U : Subgroup G).Normal]
    (h : ∃ u, F.invTop ((C.inflation U 2).hom u) = (((U : Subgroup G).index : ℚ)⁻¹ : ℚ))
    (hn : 1 < (U : Subgroup G).index) : F.fundamentalClass U ≠ 0 := by
  intro h0
  have key := F.invTop_inflation_fundamentalClass U h
  rw [h0, map_zero, map_zero] at key
  exact QuotientAddGroup.mk_natCast_inv_ne_zero hn key.symm

/-- Degenerate case, index `1`: for `U = G`, `u_{G/G} = 0` satisfies the defining equation
`inv_G (Inf u) = 1/(G : G) = 0` (and `H²(G/G, C^G) = 0`). -/
theorem fundamentalClass_of_eq_top (F : ClassFormation G C) (U : OpenSubgroup G)
    [(U : Subgroup G).Normal] (hU : (U : Subgroup G) = ⊤) :
    F.fundamentalClass U = 0 ∧
      F.invTop ((C.inflation U 2).hom (F.fundamentalClass U)) =
        (((U : Subgroup G).index : ℚ)⁻¹ : ℚ) := by
  have : Subsingleton (G ⧸ (U : Subgroup G)) := ⟨fun a b => by
    induction a using QuotientGroup.induction_on
    induction b using QuotientGroup.induction_on
    rw [QuotientGroup.eq, hU]
    exact Subgroup.mem_top _⟩
  have := DiscreteRep.subsingleton_cohomology_two (C.quotientToInvariants (U : Subgroup G))
  have h0 : F.fundamentalClass U = 0 := Subsingleton.elim _ _
  refine ⟨h0, ?_⟩
  rw [h0, map_zero, map_zero, hU, Subgroup.index_top, Nat.cast_one, inv_one]
  exact ((QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples _)).symm

/-- `α⁰(G, C)(id_C) = inv_G`. -/
theorem dualityMapZero_id (F : ClassFormation G C) (x : C.cohomology 2) :
    F.dualityMapZero C (𝟙 C) x = F.invTop x := by
  show F.invTop ((DiscreteRep.cohomologyMap (A := C) (B := C) (ContinuousMonoidHom.id G)
    (𝟙 C.obj) 2).hom x) = _
  rw [DiscreteRep.cohomologyMap_id]
  rfl

/-- `α⁰` is natural in `M`: `α⁰(G, M)(f ∘ g) = α⁰(G, N)(f) ∘ g_*`. -/
theorem dualityMapZero_comp (F : ClassFormation G C) {M N : DiscreteRep ℤ G} (g : M ⟶ N)
    (f : N ⟶ C) (x : M.cohomology 2) :
    F.dualityMapZero M (g ≫ f) x = F.dualityMapZero N f
      ((DiscreteRep.cohomologyMap (A := N) (B := M) (ContinuousMonoidHom.id G) g.hom 2).hom x) := by
  show F.invTop ((DiscreteRep.cohomologyMap (A := C) (B := M) (ContinuousMonoidHom.id G)
    (g.hom ≫ f.hom) 2).hom x) = _
  rw [DiscreteRep.cohomologyMap_comp]
  rfl

end ClassFormation

namespace PClassFormation

/-- For `P` the set of all primes, every `inv_U` of a `P`-class formation is surjective. -/
theorem surjective_inv_of_univ (F : PClassFormation G C Set.univ) (U : OpenSubgroup G) :
    Function.Surjective (F.inv U) := by
  have key : ∀ n : ℕ, ∀ y : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ), n ≠ 0 → n • y = 0 →
      y ∈ (F.inv U).range := by
    intro n
    induction n using Nat.recOnPosPrimePosCoprime with
    | prime_pow p k hp _ =>
      intro y _ hy
      obtain ⟨x, hx⟩ := F.primary_mem_range U ⟨p, hp⟩ (Set.mem_univ _) y
        (AddCommGroup.mem_primaryComponent.2 ⟨k, hy⟩)
      exact AddMonoidHom.mem_range.2 ⟨x, hx⟩
    | zero => intro y h; exact absurd rfl h
    | one => intro y _ hy; rw [one_smul] at hy; rw [hy]; exact zero_mem _
    | coprime a b ha hb hab iha ihb =>
      intro y _ hy
      have h1 : (a : ℤ) * Nat.gcdA a b + b * Nat.gcdB a b = 1 := by
        rw [← Nat.gcd_eq_gcd_ab, hab.gcd_eq_one, Nat.cast_one]
      have hy' : y = Nat.gcdA a b • (a • y) + Nat.gcdB a b • (b • y) := by
        rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul,
          mul_comm (Nat.gcdA a b), mul_comm (Nat.gcdB a b), h1, one_smul]
      rw [hy']
      refine add_mem (zsmul_mem (ihb _ (by omega) ?_) _) (zsmul_mem (iha _ (by omega) ?_) _)
      · rw [smul_smul, mul_comm, hy]
      · rw [smul_smul, hy]
  intro y
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective y
  refine AddMonoidHom.mem_range.1 (key q.den _ q.den_nz ?_)
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  exact ⟨q.num, by rw [zsmul_eq_mul, mul_one, nsmul_eq_mul, Rat.den_mul_eq_num]⟩

/-- A `P`-class formation for `P` the set of all primes is a class formation. -/
theorem nonempty_classFormation (F : PClassFormation G C Set.univ) :
    Nonempty (ClassFormation G C) :=
  ⟨{ inv := fun U => AddEquiv.ofBijective (F.inv U) ⟨F.injective_inv U, F.surjective_inv_of_univ U⟩
     subsingleton_h1 := F.subsingleton_h1
     inv_res := F.inv_res }⟩

variable (G C) in
/-- The trivial profinite group is a `∅`-class formation (an Artin–Tate class formation). -/
theorem nonempty_of_subsingleton [Subsingleton G] : Nonempty (PClassFormation G C ∅) :=
  ⟨{ inv := fun _ => 0
     injective_inv := fun U x y _ => by
       have := DiscreteRep.subsingleton_cohomology_two (C.res (U : Subgroup G))
       exact Subsingleton.elim x y
     subsingleton_h1 := fun U => DiscreteRep.subsingleton_cohomology_one _
     inv_res := fun U V h x => by simp
     inv_inflation := fun U V _ _ => by
       have : Subsingleton (↥(U : Subgroup G) ⧸ (V : Subgroup G).subgroupOf U) :=
         ⟨fun a b => by
           obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
           obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
           rw [Subsingleton.elim a b]⟩
       have := DiscreteRep.subsingleton_cohomology_two
         ((C.res (U : Subgroup G)).quotientToInvariants ((V : Subgroup G).subgroupOf U))
       refine ⟨fun x y _ => Subsingleton.elim x y, ?_⟩
       have h1 : (V : Subgroup G).relIndex U = 1 := Subgroup.index_eq_one.2
         (eq_top_iff.2 fun x _ => by rw [Subsingleton.elim x 1]; exact one_mem _)
       ext y
       constructor
       · rintro ⟨_, rfl⟩
         exact smul_zero _
       · intro hy
         have hy' : (V : Subgroup G).relIndex U • y = 0 := hy
         rw [h1, one_smul] at hy'
         exact ⟨0, hy'.symm⟩
     primary_mem_range := fun _ ℓ hℓ => absurd hℓ (Set.notMem_empty ℓ) }⟩

variable (G C) in
/-- The trivial profinite group is not a `P`-class formation for nonempty `P`:
`(ℚ/ℤ)(ℓ) ≠ 0` is not hit by `H²(1, C) = 0`. -/
theorem isEmpty_of_subsingleton [Subsingleton G] {P : Set Nat.Primes} (hP : P.Nonempty) :
    IsEmpty (PClassFormation G C P) := by
  refine ⟨fun F => ?_⟩
  obtain ⟨ℓ, hℓ⟩ := hP
  have := DiscreteRep.subsingleton_cohomology_two (C.res ((⊤ : OpenSubgroup G) : Subgroup G))
  obtain ⟨x, hx⟩ := F.primary_mem_range ⊤ ℓ hℓ
    ((((ℓ : ℕ) : ℚ)⁻¹ : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))
    (AddCommGroup.mem_primaryComponent.2 ⟨1, by
      rw [pow_one, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.2 ℓ.prop.ne_zero),
        QuotientAddGroup.eq_zero_iff]
      exact AddSubgroup.mem_zmultiples 1⟩)
  rw [Subsingleton.elim x 0, map_zero] at hx
  exact QuotientAddGroup.mk_natCast_inv_ne_zero ℓ.prop.one_lt hx.symm

end PClassFormation

namespace Rep

/-- Every evaluation `φ ↦ φ(m)` is continuous on `M⁰`. -/
theorem continuous_eval_dualModuleTopology {k Γ : Type} [CommRing k] [Group Γ] (M C : Rep k Γ)
    [TopologicalSpace C] (m : M) :
    @Continuous ((Rep.ihom M).obj C) C (Rep.dualModuleTopology M C) _
      fun φ : M.V →ₗ[k] C.V => φ m := by
  let _ : TopologicalSpace ((Rep.ihom M).obj C) := Rep.dualModuleTopology M C
  exact (continuous_apply m).comp continuous_induced_dom

/-- For `M = k` (trivial action) `c ↦ (a ↦ a c)` is continuous `C → k⁰`; with evaluation at `1`
it identifies `k⁰` with `C` as a topological space. -/
theorem continuous_toSpanSingleton_dualModuleTopology {k Γ : Type} [CommRing k] [Group Γ]
    (C : Rep k Γ) [TopologicalSpace C] [ContinuousConstSMul k C] :
    @Continuous C ((Rep.ihom (Rep.trivial k Γ k)).obj C) _
      (Rep.dualModuleTopology (Rep.trivial k Γ k) C)
      fun c => (LinearMap.toSpanSingleton k C.V c : (Rep.trivial k Γ k).V →ₗ[k] C.V) :=
  continuous_induced_rng.2 (continuous_pi fun a => (continuous_const_smul a).congr fun _ => rfl)

end Rep

namespace ClassFormationModel

open Limits

section Generic

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {k : Type} [CommRing k] (A : Rep k Γ) [TopologicalSpace A] [DiscreteTopology A]
  [IsTopologicalAddGroup A]
  (hA : Continuous fun p : Γ × A => A.ρ p.1 p.2)

omit [IsTopologicalGroup Γ] [TopologicalSpace Γ] in
/-- Every scalar action on a discrete module is continuous. -/
theorem continuousConstSMul_rep {k' : Type} [CommRing k'] (B : Rep k' Γ) [TopologicalSpace B]
    [DiscreteTopology B] : ContinuousConstSMul k' B :=
  ⟨fun _ => continuous_of_discreteTopology⟩

attribute [local instance] continuousConstSMul_rep

/-- A continuous cochain of degree `n`, as a continuous map `Γⁿ → A`. -/
def toC {n : ℕ} (x : (ContinuousCohomology.inhomogeneousCochains A hA).X n) :
    C(Fin n → Γ, A) := x

theorem d12_apply (b : (ContinuousCohomology.inhomogeneousCochains A hA).X 1) (g : Fin 2 → Γ) :
    toC A hA (((ContinuousCohomology.inhomogeneousCochains A hA).d 1 2).hom b) g =
      A.ρ (g 0) (toC A hA b ![g 1]) - toC A hA b ![g 0 * g 1] + toC A hA b ![g 0] := by
  show (inhomogeneousCochains.d A 1).hom ⇑(toC A hA b) g = _
  rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_two]
  have h1 : (fun i : Fin 1 => g i.succ) = ![g 1] := funext fun i => by fin_cases i; rfl
  have h2 : Fin.contractNth 0 (· * ·) g = ![g 0 * g 1] := funext fun i => by
    fin_cases i; simp [Fin.contractNth]
  have h3 : Fin.contractNth 1 (· * ·) g = ![g 0] := funext fun i => by
    fin_cases i; simp [Fin.contractNth]
  rw [h1, h2, h3]
  simp only [pow_succ, pow_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, zero_add,
    one_mul, neg_mul, mul_neg, neg_neg, neg_smul, one_smul]
  abel

theorem d23_apply (z : (ContinuousCohomology.inhomogeneousCochains A hA).X 2) (g : Fin 3 → Γ) :
    toC A hA (((ContinuousCohomology.inhomogeneousCochains A hA).d 2 3).hom z) g =
      A.ρ (g 0) (toC A hA z ![g 1, g 2]) - toC A hA z ![g 0 * g 1, g 2] +
        toC A hA z ![g 0, g 1 * g 2] - toC A hA z ![g 0, g 1] := by
  show (inhomogeneousCochains.d A 2).hom ⇑(toC A hA z) g = _
  rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_three]
  have h1 : (fun i : Fin 2 => g i.succ) = ![g 1, g 2] := funext fun i => by fin_cases i <;> rfl
  have h2 : Fin.contractNth 0 (· * ·) g = ![g 0 * g 1, g 2] := funext fun i => by
    fin_cases i <;> simp [Fin.contractNth]
  have h3 : Fin.contractNth 1 (· * ·) g = ![g 0, g 1 * g 2] := funext fun i => by
    fin_cases i <;> simp [Fin.contractNth]
  have h4 : Fin.contractNth 2 (· * ·) g = ![g 0, g 1] := funext fun i => by
    fin_cases i <;> simp [Fin.contractNth]
  rw [h1, h2, h3, h4]
  simp only [pow_succ, pow_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, zero_add,
    one_mul, neg_mul, mul_neg, neg_neg, neg_smul, one_smul]
  abel

end Generic

attribute [local instance] continuousConstSMul_rep

section Two

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]

/-- The invariant `(e z(1, σ) + e z(σ, σ)) / 2 mod ℤ` of a `2`-cochain `z`. -/
noncomputable def cochainInv {M : Type} [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] (σ : Γ)
    (e : M ≃+ ℤ) : C(Fin 2 → Γ, M) →+ ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) where
  toFun z := (((e (z ![1, σ]) + e (z ![σ, σ]) : ℤ) : ℚ) / 2 : ℚ)
  map_zero' := by simp
  map_add' z w := by
    rw [← QuotientAddGroup.mk_add]
    congr 1
    simp only [ContinuousMap.add_apply, map_add]
    push_cast
    ring

omit [IsTopologicalGroup Γ] in
theorem cochainInv_apply {M : Type} [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] (σ : Γ)
    (e : M ≃+ ℤ) (z : C(Fin 2 → Γ, M)) :
    cochainInv σ e z = (((e (z ![1, σ]) + e (z ![σ, σ]) : ℤ) : ℚ) / 2 : ℚ) := rfl

/-- `n / 2 + ... `: the image of an integer in `ℚ/ℤ` is `0`. -/
theorem mk_intCast_eq_zero (m : ℤ) :
    (((m : ℚ)) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨m, by simp⟩)

variable (A : Rep ℤ Γ) [TopologicalSpace A] [DiscreteTopology A] [IsTopologicalAddGroup A]
  (hA : Continuous fun p : Γ × A => A.ρ p.1 p.2) (σ : Γ) (e : A ≃+ ℤ)

/-- The invariant as a morphism out of the continuous cochains of degree `2`. -/
noncomputable def cochainInvHom : (ContinuousCohomology.inhomogeneousCochains A hA).X 2 ⟶
    ModuleCat.of ℤ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :=
  ModuleCat.ofHom (X := ((ContinuousCohomology.inhomogeneousCochains A hA).X 2))
    { toFun := fun z => cochainInv σ e z
      map_add' := map_add _
      map_smul' := fun r z => by
        convert map_intCast_smul (cochainInv σ e) ℤ ℤ r z using 2
        any_goals rfl }

theorem cochainInvHom_apply (z : C(Fin 2 → Γ, A)) :
    (cochainInvHom A hA σ e).hom z = cochainInv σ e z := rfl

theorem d_cochainInvHom (hσ : σ * σ = 1) (htriv : ∀ g (a : A), A.ρ g a = a) :
    (ContinuousCohomology.inhomogeneousCochains A hA).d 1 2 ≫ cochainInvHom A hA σ e = 0 := by
  ext b : 2
  change cochainInv σ e (((ContinuousCohomology.inhomogeneousCochains A hA).d 1 2).hom b) = 0
  erw [cochainInv_apply, d12_apply, d12_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, htriv, one_mul, hσ,
    sub_self, zero_add, map_add, map_sub]
  rw [show ∀ u v : ℤ, ((u + (v - u + v) : ℤ) : ℚ) / 2 = ((v : ℤ) : ℚ) from
    fun u v => by push_cast; ring]
  exact mk_intCast_eq_zero _

/-- The invariant map `H²(Γ, A) → ℚ/ℤ` of a group `Γ = {1, σ}` of order `2` acting trivially on
`A ≅ ℤ`: the class of `z` goes to `(z(1, σ) + z(σ, σ)) / 2`. -/
noncomputable def invTwoK (hσ : σ * σ = 1) (htriv : ∀ g (a : A), A.ρ g a = a) :
    (ContinuousCohomology.inhomogeneousCochains A hA).homology 2 ⟶
      ModuleCat.of ℤ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :=
  (CokernelCofork.IsColimit.desc' (HomologicalComplex.homologyIsCokernel _ 1 2
    (CochainComplex.prev_nat_succ 1))
    ((ContinuousCohomology.inhomogeneousCochains A hA).iCycles 2 ≫ cochainInvHom A hA σ e) (by
      rw [HomologicalComplex.toCycles_i_assoc]
      exact d_cochainInvHom A hA σ e hσ htriv)).1

theorem invTwoK_π (hσ : σ * σ = 1) (htriv : ∀ g (a : A), A.ρ g a = a)
    (c : (ContinuousCohomology.inhomogeneousCochains A hA).cycles 2) :
    (invTwoK A hA σ e hσ htriv).hom
      (((ContinuousCohomology.inhomogeneousCochains A hA).homologyπ 2).hom c) =
      cochainInv σ e
        (toC A hA (((ContinuousCohomology.inhomogeneousCochains A hA).iCycles 2).hom c)) := by
  have h := (CokernelCofork.IsColimit.desc' (HomologicalComplex.homologyIsCokernel _ 1 2
    (CochainComplex.prev_nat_succ 1))
    ((ContinuousCohomology.inhomogeneousCochains A hA).iCycles 2 ≫ cochainInvHom A hA σ e) (by
      rw [HomologicalComplex.toCycles_i_assoc]
      exact d_cochainInvHom A hA σ e hσ htriv)).2
  exact congr($(h).hom c)

local notation "𝒦" => ContinuousCohomology.inhomogeneousCochains A hA

theorem surjective_homologyπ :
    Function.Surjective ((𝒦).homologyπ 2).hom :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

theorem d23_eq_zero (c : (𝒦).cycles 2) (g : Fin 3 → Γ) :
    toC A hA (((𝒦).d 2 3).hom (((𝒦).iCycles 2).hom c)) g = 0 := by
  have h : ((𝒦).d 2 3).hom (((𝒦).iCycles 2).hom c) = 0 := congr($((𝒦).iCycles_d 2 3).hom c)
  rw [h]
  rfl

theorem two_nsmul_invTwoK (hσ : σ * σ = 1) (htriv : ∀ g (a : A), A.ρ g a = a)
    (x : (𝒦).homology 2) : 2 • (invTwoK A hA σ e hσ htriv).hom x = 0 := by
  obtain ⟨c, rfl⟩ := surjective_homologyπ A hA x
  rw [invTwoK_π, cochainInv_apply, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
  push_cast
  rw [mul_div_cancel₀ _ two_ne_zero]
  exact_mod_cast mk_intCast_eq_zero _

theorem invTwoK_injective [DiscreteTopology Γ] (hσ : σ * σ = 1)
    (htriv : ∀ g (a : A), A.ρ g a = a) (hΓ : ∀ g : Γ, g = 1 ∨ g = σ) (hσ1 : σ ≠ 1) :
    Function.Injective (invTwoK A hA σ e hσ htriv).hom := by
  classical
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨c, rfl⟩ := surjective_homologyπ A hA x
  rw [invTwoK_π, cochainInv_apply, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_zmultiples_iff] at hx
  obtain ⟨m, hm⟩ := hx
  set z : C(Fin 2 → Γ, A) := toC A hA (((𝒦).iCycles 2).hom c) with hz
  have hdz := d23_eq_zero A hA c
  have hz1 : ∀ k, z ![1, k] = z ![1, 1] := fun k => by
    have h := hdz ![1, 1, k]
    rw [d23_apply] at h
    simpa [htriv, sub_eq_zero] using h
  have hz2 : ∀ g, z ![g, 1] = z ![1, 1] := fun g => by
    have h := hdz ![g, 1, 1]
    rw [d23_apply] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, htriv, mul_one,
      Matrix.tail_cons, Matrix.head_cons] at h
    rw [sub_add_cancel, sub_eq_zero] at h
    exact h.symm
  have hm' : e (z ![1, σ]) + e (z ![σ, σ]) = 2 * m := by
    rw [zsmul_eq_mul, mul_one, eq_div_iff two_ne_zero] at hm
    have : (((e (z ![1, σ]) + e (z ![σ, σ]) : ℤ) : ℚ)) = ((2 * m : ℤ) : ℚ) := by
      rw [← hm]
      push_cast
      ring
    exact_mod_cast this
  rw [hz1 σ] at hm'
  let b : (𝒦).X 1 := (⟨fun g => if g 0 = 1 then z ![1, 1] else e.symm m,
    continuous_of_discreteTopology⟩ : C(Fin 1 → Γ, A))
  have hb : toC A hA (((𝒦).d 1 2).hom b) = z := by
    refine ContinuousMap.ext fun g => ?_
    have hg : g = ![g 0, g 1] := by ext i; fin_cases i <;> rfl
    change toC A hA (((𝒦).d 1 2).hom b) g = z g
    rw [hg, d12_apply]
    apply e.injective
    rcases hΓ (g 0) with h0 | h0 <;> rcases hΓ (g 1) with h1 | h1 <;>
      (simp [h0, h1, htriv, hσ, hσ1, b, hz1, hz2, toC]; try omega)
  have hc : c = ((𝒦).toCycles 1 2).hom b := by
    apply (ModuleCat.mono_iff_injective ((𝒦).iCycles 2)).1 inferInstance
    exact (hz.symm.trans hb.symm).trans (congr($((𝒦).toCycles_i 1 2).hom b)).symm
  rw [hc]
  exact congr($((𝒦).toCycles_comp_homologyπ 1 2).hom b)

include e in
theorem subsingleton_homology_one (htriv : ∀ g (a : A), A.ρ g a = a)
    (hΓ : ∀ g : Γ, g = 1 ∨ g = σ) (hσ : σ * σ = 1) : Subsingleton ((𝒦).homology 1) := by
  refine ⟨fun x y => ?_⟩
  suffices h : ∀ x : (𝒦).homology 1, x = 0 by rw [h x, h y]
  intro x
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective ((𝒦).homologyπ 1)).1 inferInstance x
  set z : C(Fin 1 → Γ, A) := toC A hA (((𝒦).iCycles 1).hom c) with hz
  have hdz : ∀ g, toC A hA (((𝒦).d 1 2).hom (((𝒦).iCycles 1).hom c)) g = 0 := fun g => by
    have h : ((𝒦).d 1 2).hom (((𝒦).iCycles 1).hom c) = 0 := congr($((𝒦).iCycles_d 1 2).hom c)
    rw [h]
    rfl
  have h1 : z ![1] = 0 := by
    have h := hdz ![1, 1]
    rw [d12_apply] at h
    simpa [htriv] using h
  have h2 : z ![σ] = 0 := by
    have h := hdz ![σ, σ]
    rw [d12_apply] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, htriv, hσ] at h
    change z ![σ] - z ![1] + z ![σ] = 0 at h
    rw [h1, sub_zero] at h
    apply e.injective
    have := congrArg e h
    rw [map_add, map_zero] at this
    rw [map_zero]
    omega
  have h0 : ((𝒦).iCycles 1).hom c = 0 := by
    change z = 0
    refine ContinuousMap.ext fun g => ?_
    have hg : g = ![g 0] := by ext i; fin_cases i; rfl
    rw [hg]
    rcases hΓ (g 0) with h | h <;> simp [h, h1, h2]
  have hc : c = 0 :=
    (ModuleCat.mono_iff_injective ((𝒦).iCycles 1)).1 inferInstance (h0.trans (map_zero _).symm)
  rw [hc, map_zero]

theorem exists_invTwoK_eq_half [DiscreteTopology Γ] (hσ : σ * σ = 1)
    (htriv : ∀ g (a : A), A.ρ g a = a) (hΓ : ∀ g : Γ, g = 1 ∨ g = σ) (hσ1 : σ ≠ 1) :
    ∃ x, (invTwoK A hA σ e hσ htriv).hom x =
      (((1 / 2 : ℚ)) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) := by
  classical
  let z : (𝒦).X 2 := (⟨fun g => if g 0 = σ ∧ g 1 = σ then e.symm 1 else 0,
    continuous_of_discreteTopology⟩ : C(Fin 2 → Γ, A))
  have hz' : toC A hA (((𝒦).d 2 3).hom z) = 0 := by
    refine ContinuousMap.ext fun g => ?_
    have hg : g = ![g 0, g 1, g 2] := by ext i; fin_cases i <;> rfl
    rw [hg, d23_apply]
    rcases hΓ (g 0) with h0 | h0 <;> rcases hΓ (g 1) with h1 | h1 <;>
      rcases hΓ (g 2) with h2 | h2 <;>
      simp [h0, h1, h2, htriv, hσ, hσ1.symm, z, toC]
  have hz : ((𝒦).d 2 3).hom z = 0 := hz'
  let c : (𝒦).cycles 2 := (𝒦).cyclesMk (show (forget₂ (ModuleCat ℤ) Ab).obj ((𝒦).X 2) from z) 3
    (by simp) hz
  have hc : ((𝒦).iCycles 2).hom c = z := (𝒦).i_cyclesMk _ 3 (by simp) hz
  refine ⟨((𝒦).homologyπ 2).hom c, ?_⟩
  rw [invTwoK_π, hc, cochainInv_apply]
  simp [z, toC, hσ1.symm]

end Two

section Naturality

variable {Γ Γ' : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [Group Γ'] [TopologicalSpace Γ'] [IsTopologicalGroup Γ']
  (A : Rep ℤ Γ) [TopologicalSpace A] [DiscreteTopology A] [IsTopologicalAddGroup A]
  (hA : Continuous fun p : Γ × A => A.ρ p.1 p.2) (σ : Γ) (e : A ≃+ ℤ)
  (A' : Rep ℤ Γ') [TopologicalSpace A'] [DiscreteTopology A'] [IsTopologicalAddGroup A']
  (hA' : Continuous fun p : Γ' × A' => A'.ρ p.1 p.2) (σ' : Γ') (e' : A' ≃+ ℤ)

theorem invTwoK_naturality (hσ : σ * σ = 1) (htriv : ∀ g (a : A), A.ρ g a = a)
    (hσ' : σ' * σ' = 1) (htriv' : ∀ g (a : A'), A'.ρ g a = a) (f : Γ' →ₜ* Γ)
    (φ : Rep.res f.toMonoidHom A ⟶ A') (hφ : Continuous (φ.hom : A → A')) (hfσ : f σ' = σ)
    (hφe : ∀ a, e' (φ.hom a) = e a)
    (x : (ContinuousCohomology.inhomogeneousCochains A hA).homology 2) :
    (invTwoK A' hA' σ' e' hσ' htriv').hom ((HomologicalComplex.homologyMap
      (ContinuousCohomology.inhomogeneousCochainsMap A' hA' hA f φ hφ) 2).hom x) =
      (invTwoK A hA σ e hσ htriv).hom x := by
  obtain ⟨c, rfl⟩ := surjective_homologyπ A hA x
  have h1 := congr($(HomologicalComplex.homologyπ_naturality
    (ContinuousCohomology.inhomogeneousCochainsMap A' hA' hA f φ hφ) 2).hom c)
  have h2 := congr($(HomologicalComplex.cyclesMap_i
    (ContinuousCohomology.inhomogeneousCochainsMap A' hA' hA f φ hφ) 2).hom c)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2
  rw [h1, invTwoK_π, invTwoK_π, h2, cochainInv_apply, cochainInv_apply]
  have hf1 : ⇑f ∘ ![1, σ'] = ![1, σ] := funext fun i => by fin_cases i <;> simp [hfσ]
  have hf2 : ⇑f ∘ ![σ', σ'] = ![σ, σ] := funext fun i => by fin_cases i <;> simp [hfσ]
  have hχ : ∀ (w : (ContinuousCohomology.inhomogeneousCochains A hA).X 2) (g : Fin 2 → Γ'),
      toC A' hA' (((ContinuousCohomology.inhomogeneousCochainsMap A' hA' hA f φ hφ).f 2).hom w) g =
        φ.hom (toC A hA w (⇑f ∘ g)) := fun _ _ => rfl
  rw [hχ, hχ]
  rw [hf1, hf2, hφe, hφe]

end Naturality

section Discrete

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  (A : DiscreteRep ℤ Γ) (σ : Γ) (e : A.obj ≃+ ℤ) (hσ : σ * σ = 1)
  (htriv : ∀ g (a : A.obj), A.obj.ρ g a = a)

/-- The invariant map `H²(Γ, A) → ℚ/ℤ` of a group `Γ = {1, σ}` of order `2` acting trivially on a
discrete module `A ≅ ℤ`: the class of a cocycle `z` goes to `(z(1, σ) + z(σ, σ)) / 2`. -/
noncomputable def invTwo : A.cohomology 2 →+ ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) :=
  letI : TopologicalSpace A.obj := ⊥
  haveI : DiscreteTopology A.obj := ⟨rfl⟩
  (invTwoK A.obj A.property σ e hσ htriv).hom.toAddMonoidHom

theorem two_nsmul_invTwo (x : A.cohomology 2) : 2 • invTwo A σ e hσ htriv x = 0 :=
  letI : TopologicalSpace A.obj := ⊥
  haveI : DiscreteTopology A.obj := ⟨rfl⟩
  two_nsmul_invTwoK A.obj A.property σ e hσ htriv x

theorem invTwo_injective [DiscreteTopology Γ] (hΓ : ∀ g : Γ, g = 1 ∨ g = σ) (hσ1 : σ ≠ 1) :
    Function.Injective (invTwo A σ e hσ htriv) :=
  letI : TopologicalSpace A.obj := ⊥
  haveI : DiscreteTopology A.obj := ⟨rfl⟩
  invTwoK_injective A.obj A.property σ e hσ htriv hΓ hσ1

theorem exists_invTwo_eq_half [DiscreteTopology Γ] (hΓ : ∀ g : Γ, g = 1 ∨ g = σ) (hσ1 : σ ≠ 1) :
    ∃ x, invTwo A σ e hσ htriv x = (((1 / 2 : ℚ)) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :=
  letI : TopologicalSpace A.obj := ⊥
  haveI : DiscreteTopology A.obj := ⟨rfl⟩
  exists_invTwoK_eq_half A.obj A.property σ e hσ htriv hΓ hσ1

include e hσ htriv in
theorem subsingleton_cohomology_one_two (hΓ : ∀ g : Γ, g = 1 ∨ g = σ) :
    Subsingleton (A.cohomology 1) :=
  letI : TopologicalSpace A.obj := ⊥
  haveI : DiscreteTopology A.obj := ⟨rfl⟩
  subsingleton_homology_one A.obj A.property σ e htriv hΓ hσ

theorem invTwo_cohomologyMap {Γ' : Type} [Group Γ'] [TopologicalSpace Γ'] [IsTopologicalGroup Γ']
    (A' : DiscreteRep ℤ Γ') (σ' : Γ') (e' : A'.obj ≃+ ℤ) (hσ' : σ' * σ' = 1)
    (htriv' : ∀ g (a : A'.obj), A'.obj.ρ g a = a) (f : Γ' →ₜ* Γ)
    (φ : Rep.res f.toMonoidHom A.obj ⟶ A'.obj) (hfσ : f σ' = σ)
    (hφe : ∀ a, e' (φ.hom a) = e a) (x : A.cohomology 2) :
    invTwo A' σ' e' hσ' htriv' ((DiscreteRep.cohomologyMap f φ 2).hom x) =
      invTwo A σ e hσ htriv x :=
  letI : TopologicalSpace A.obj := ⊥
  haveI : DiscreteTopology A.obj := ⟨rfl⟩
  letI : TopologicalSpace A'.obj := ⊥
  haveI : DiscreteTopology A'.obj := ⟨rfl⟩
  invTwoK_naturality A.obj A.property σ e A'.obj A'.property σ' e' hσ htriv hσ' htriv' f φ
    continuous_of_discreteTopology hfσ hφe x

end Discrete

/-- An element `y` of `ℚ/ℤ` with `2 y = 0` is `0` or `1/2`. -/
theorem eq_zero_or_eq_half {y : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)} (hy : 2 • y = 0) :
    y = 0 ∨ y = (((1 / 2 : ℚ)) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_zmultiples_iff] at hy
  obtain ⟨m, hm⟩ := hy
  rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hm
  rcases Int.even_or_odd' m with ⟨k, rfl | rfl⟩
  · left
    refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨k, ?_⟩)
    rw [zsmul_eq_mul, mul_one]
    push_cast at hm
    linarith
  · right
    refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-k, ?_⟩)
    rw [zsmul_eq_mul, mul_one]
    push_cast at hm ⊢
    linarith

section Model

/-- The cyclic group `ℤ/2` of order `2`, with the discrete topology (a
finite, hence profinite, group). -/
def CycTwo : Type := Multiplicative (ZMod 2)

instance : Group CycTwo := inferInstanceAs (Group (Multiplicative (ZMod 2)))

instance : DecidableEq CycTwo := inferInstanceAs (DecidableEq (Multiplicative (ZMod 2)))

instance : Fintype CycTwo := inferInstanceAs (Fintype (Multiplicative (ZMod 2)))

instance : TopologicalSpace CycTwo := ⊥

instance : DiscreteTopology CycTwo := ⟨rfl⟩

instance : IsTopologicalGroup CycTwo where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

instance : CompactSpace CycTwo := Finite.compactSpace

instance : TotallyDisconnectedSpace CycTwo := inferInstance

/-- The generator of `ℤ/2`. -/
def gen : CycTwo := Multiplicative.ofAdd (1 : ZMod 2)

theorem eq_one_or_eq_gen (g : CycTwo) : g = 1 ∨ g = gen := by
  revert g
  decide

theorem gen_ne_one : gen ≠ 1 := by decide

theorem gen_mul_gen : gen * gen = 1 := by decide

theorem card_cycTwo : Nat.card CycTwo = 2 := by
  rw [Nat.card_eq_fintype_card]
  rfl

theorem eq_top_of_gen_mem {U : Subgroup CycTwo} (h : gen ∈ U) : U = ⊤ :=
  eq_top_iff.2 fun g _ => by
    rcases eq_one_or_eq_gen g with rfl | rfl
    · exact one_mem _
    · exact h

theorem eq_bot_of_gen_notMem {U : Subgroup CycTwo} (h : gen ∉ U) : U = ⊥ :=
  (Subgroup.eq_bot_iff_forall _).2 fun g hg => by
    rcases eq_one_or_eq_gen g with rfl | rfl
    · rfl
    · exact absurd hg h

/-- `ℤ` with the trivial action of `ℤ/2`, a discrete `ℤ/2`-module. -/
def trivZ : DiscreteRep ℤ CycTwo :=
  ⟨Rep.trivial ℤ CycTwo ℤ, by
    let _ : TopologicalSpace (Rep.trivial ℤ CycTwo ℤ) := ⊥
    have _ : DiscreteTopology (Rep.trivial ℤ CycTwo ℤ) := ⟨rfl⟩
    exact continuous_of_discreteTopology⟩

variable (U : Subgroup CycTwo)

open scoped Classical in
/-- The nontrivial element of `U` if there is one, else `1`. -/
noncomputable def sig : U := if h : gen ∈ U then ⟨gen, h⟩ else 1

theorem sig_mul_sig : sig U * sig U = 1 := by
  unfold sig
  split_ifs
  · exact Subtype.ext gen_mul_gen
  · exact mul_one _

theorem eq_one_or_eq_sig (g : U) : g = 1 ∨ g = sig U := by
  rcases eq_one_or_eq_gen g.1 with h | h
  · exact Or.inl (Subtype.ext h)
  · right
    unfold sig
    rw [dif_pos (h ▸ g.2)]
    exact Subtype.ext h

theorem sig_ne_one (h : gen ∈ U) : sig U ≠ 1 := by
  unfold sig
  rw [dif_pos h]
  intro h'
  exact gen_ne_one (congrArg Subtype.val h')

theorem sig_val (h : gen ∈ U) : (sig U : CycTwo) = gen := by
  unfold sig
  rw [dif_pos h]

theorem subsingleton_of_gen_notMem (h : gen ∉ U) : Subsingleton U := by
  refine ⟨fun a b => ?_⟩
  have hs : sig U = 1 := by unfold sig; rw [dif_neg h]
  rcases eq_one_or_eq_sig U a with rfl | rfl <;> rcases eq_one_or_eq_sig U b with rfl | rfl <;>
    simp [hs]

/-- The identification of the restricted module with `ℤ`. -/
def eRes : (trivZ.res U).obj ≃+ ℤ := AddEquiv.refl ℤ

theorem triv_res (g : U) (a : (trivZ.res U).obj) : (trivZ.res U).obj.ρ g a = a := rfl

/-- The invariant map `inv_U : H²(U, ℤ) → ℚ/ℤ`: `H²(ℤ/2, ℤ) = ℤ/2 ≅ (1/2)ℤ/ℤ` for `U = ℤ/2`, zero
for `U = 1`. -/
noncomputable def invU (U : OpenSubgroup CycTwo) :
    ((trivZ.res (U : Subgroup CycTwo)).cohomology 2) →+ ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) :=
  invTwo (trivZ.res (U : Subgroup CycTwo)) (sig U) (eRes U) (sig_mul_sig U) (triv_res U)

theorem subsingleton_h2 (h : gen ∉ U) : Subsingleton ((trivZ.res U).cohomology 2) :=
  haveI := subsingleton_of_gen_notMem U h
  DiscreteRep.subsingleton_cohomology_two _

theorem relIndex_eq_two {U V : Subgroup CycTwo} (hU : gen ∈ U) (hV : gen ∉ V) :
    V.relIndex U = 2 := by
  rw [eq_bot_of_gen_notMem hV, Subgroup.relIndex_bot_left, eq_top_of_gen_mem hU,
    Subgroup.card_top, card_cycTwo]

/-- The quotient `U/V` is a group of order `2` when `gen ∈ U`, `gen ∉ V`. -/
theorem eq_one_or_eq_mk_sig {U V : Subgroup CycTwo} [(V.subgroupOf U).Normal]
    (q : U ⧸ V.subgroupOf U) :
    q = 1 ∨ q = QuotientGroup.mk (sig U) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rcases eq_one_or_eq_sig U g with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem mk_sig_ne_one {U V : Subgroup CycTwo} [(V.subgroupOf U).Normal] (hU : gen ∈ U)
    (hV : gen ∉ V) :
    (QuotientGroup.mk (sig U) : U ⧸ V.subgroupOf U) ≠ 1 := by
  rw [Ne, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, sig_val U hU]
  exact hV

/-- The module `ℤ^V = ℤ` of the quotient, identified with `ℤ`. -/
def eQuot (U V : Subgroup CycTwo) [(V.subgroupOf U).Normal] :
    ((trivZ.res U).quotientToInvariants (V.subgroupOf U)).obj ≃+ ℤ where
  toFun a := a.1
  invFun n := ⟨n, fun _ => rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem triv_quot (U V : Subgroup CycTwo) [(V.subgroupOf U).Normal] (q : U ⧸ V.subgroupOf U)
    (a : ((trivZ.res U).quotientToInvariants (V.subgroupOf U)).obj) :
    ((trivZ.res U).quotientToInvariants (V.subgroupOf U)).obj.ρ q a = a := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rfl

theorem mk_sig_mul_mk_sig (U V : Subgroup CycTwo) [(V.subgroupOf U).Normal] :
    (QuotientGroup.mk (sig U) : U ⧸ V.subgroupOf U) * QuotientGroup.mk (sig U) = 1 := by
  rw [← QuotientGroup.mk_mul, sig_mul_sig]
  rfl

/-- **A genuine `∅`-class formation** (a class formation in the sense of Artin–Tate, Milne,
*Arithmetic duality theorems*, §1, 'A generalization', p. 25): the cyclic group `G = ℤ/2` of
order `2` (finite, hence profinite) acting trivially on `C = ℤ`, with `inv_G : H²(ℤ/2, ℤ) = ℤ/2 ≅
(1/2)ℤ/ℤ ⊆ ℚ/ℤ` the class of a cocycle `z` going to `(z(1, σ) + z(σ, σ))/2` and `inv_1 = 0`:
`H¹(U, ℤ) = Hom(U, ℤ) = 0`, restriction `H²(ℤ/2, ℤ) → H²(1, ℤ) = 0` is multiplication by
`(ℤ/2 : 1) = 2` on invariants, and inflation `H²(G/V, ℤ^V) → H²(G, ℤ)` is an isomorphism onto
`(G : V)⁻¹ℤ/ℤ`. `P = ∅` is forced: a finite `G` has `H²(U, C)` finite, so no `(ℚ/ℤ)(ℓ)` is hit.
Milne's standard examples of class formations (e.g. `(Gal(K^s/K), (K^s)^×)`, K local) are
infinite profinite; this is the smallest nondegenerate layer. -/
noncomputable def pClassFormationCycTwo : PClassFormation CycTwo trivZ ∅ where
  inv := invU
  injective_inv U := by
    by_cases h : gen ∈ (U : Subgroup CycTwo)
    · exact invTwo_injective _ _ _ _ _ (eq_one_or_eq_sig U) (sig_ne_one U h)
    · have := subsingleton_h2 U h
      exact fun x y _ => Subsingleton.elim x y
  subsingleton_h1 U :=
    subsingleton_cohomology_one_two _ (sig U) (eRes U) (sig_mul_sig U) (triv_res U)
      (eq_one_or_eq_sig U)
  inv_res U V h x := by
    by_cases hV : gen ∈ (V : Subgroup CycTwo)
    · have hU : gen ∈ (U : Subgroup CycTwo) := h hV
      have h1 : (V : Subgroup CycTwo).relIndex U = 1 := by
        rw [eq_top_of_gen_mem hV]
        simp
      rw [h1, one_smul]
      have key := invTwo_cohomologyMap (trivZ.res U) (sig U) (eRes U) (sig_mul_sig U)
        (triv_res U) (trivZ.res V) (sig V) (eRes V) (sig_mul_sig V) (triv_res V)
        ⟨Subgroup.inclusion h, continuous_subtype_val.subtype_mk _⟩ (𝟙 (trivZ.res V).obj)
        (Subtype.ext ((sig_val _ hV).trans (sig_val _ hU).symm)) (fun _ => rfl) x
      exact key
    · have h0 : ∀ y, invU V y = 0 := fun y => by
        have := subsingleton_h2 V hV
        rw [Subsingleton.elim y 0, map_zero]
      rw [h0]
      by_cases hU : gen ∈ (U : Subgroup CycTwo)
      · rw [relIndex_eq_two hU hV]
        exact (two_nsmul_invTwo _ _ _ _ _ x).symm
      · have := subsingleton_h2 U hU
        rw [Subsingleton.elim x 0, map_zero, smul_zero]
  inv_inflation U V hVU _ := by
    by_cases hUV : (U : Subgroup CycTwo) ≤ V
    · have hQ : Subsingleton (↥(U : Subgroup CycTwo) ⧸ (V : Subgroup CycTwo).subgroupOf U) := by
        rw [Subgroup.subgroupOf_eq_top.2 hUV]
        exact QuotientGroup.subsingleton_quotient_top
      have := DiscreteRep.subsingleton_cohomology_two
        ((trivZ.res (U : Subgroup CycTwo)).quotientToInvariants
          ((V : Subgroup CycTwo).subgroupOf U))
      refine ⟨fun x y _ => Subsingleton.elim x y, ?_⟩
      rw [Subgroup.relIndex_eq_one.2 hUV]
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        rw [Subsingleton.elim x 0]
        simp
      · intro hy
        have hy' : 1 • y = 0 := hy
        rw [one_smul] at hy'
        exact ⟨0, by rw [hy']; simp⟩
    · have hU : gen ∈ (U : Subgroup CycTwo) := by
        by_contra hU
        exact hUV (by rw [eq_bot_of_gen_notMem hU]; exact bot_le)
      have hV : gen ∉ (V : Subgroup CycTwo) := fun hV => hUV (by
        rw [eq_top_of_gen_mem hV]; exact le_top)
      have : DiscreteTopology (↥(U : Subgroup CycTwo) ⧸ (V : Subgroup CycTwo).subgroupOf U) :=
        QuotientGroup.discreteTopology (isOpen_discrete _)
      have key : ∀ x, invU U (((trivZ.res U).inflation ((V : Subgroup CycTwo).subgroupOf U)
          2).hom x) = invTwo _ _ (eQuot U V) (mk_sig_mul_mk_sig U V) (triv_quot U V) x :=
        fun x => invTwo_cohomologyMap _ _ _ _ _ _ _ _ _ _ _ _ rfl (fun _ => rfl) x
      simp only [key]
      rw [relIndex_eq_two hU hV]
      refine ⟨invTwo_injective _ _ _ _ _ eq_one_or_eq_mk_sig (mk_sig_ne_one hU hV), ?_⟩
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact two_nsmul_invTwo _ _ _ _ _ x
      · intro hy
        rcases eq_zero_or_eq_half hy with rfl | rfl
        · exact ⟨0, map_zero _⟩
        · exact exists_invTwo_eq_half _ _ _ _ _ eq_one_or_eq_mk_sig (mk_sig_ne_one hU hV)
  primary_mem_range _ ℓ hℓ := absurd hℓ (Set.notMem_empty ℓ)

end Model

section Procyclic

/-- `(Γ, t)` *has levels*: every continuous function on `Γ²` with discrete values factors through
`ψ × ψ` for a locally constant homomorphism `ψ : Γ → ℤ/n` with `ψ t = 1`, `n` a multiple of any
given `m > 0`. For `Γ = Ẑ` (or an open subgroup, with `t` its generator) these are the
projections `Ẑ → ℤ/n`. -/
def HasLevels (Γ : Type) [Group Γ] [TopologicalSpace Γ] (t : Γ) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [DiscreteTopology X] (h : C(Fin 2 → Γ, X)) (m : ℕ), 0 < m →
    ∃ n : ℕ, 0 < n ∧ m ∣ n ∧ ∃ ψ : Γ →* Multiplicative (ZMod n), IsLocallyConstant ψ ∧
      ψ t = Multiplicative.ofAdd 1 ∧ ∀ g g' : Fin 2 → Γ, (∀ i, ψ (g i) = ψ (g' i)) → h g = h g'

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]

theorem map_pow_of_eq_ofAdd {n : ℕ} (ψ : Γ →* Multiplicative (ZMod n)) {t : Γ}
    (ht : ψ t = Multiplicative.ofAdd 1) (k : ℕ) :
    ψ (t ^ k) = Multiplicative.ofAdd (k : ZMod n) := by
  rw [map_pow, ht, ← ofAdd_nsmul, nsmul_one]

theorem map_pow_val {n : ℕ} [NeZero n] (ψ : Γ →* Multiplicative (ZMod n)) {t : Γ}
    (ht : ψ t = Multiplicative.ofAdd 1) (x : Γ) :
    ψ (t ^ (Multiplicative.toAdd (ψ x)).val) = ψ x := by
  rw [map_pow_of_eq_ofAdd ψ ht, ZMod.natCast_zmod_val]
  rfl

theorem map_pow_add_self {n : ℕ} (ψ : Γ →* Multiplicative (ZMod n)) {t : Γ}
    (ht : ψ t = Multiplicative.ofAdd 1) (x : Γ) : ψ (x * t ^ n) = ψ x := by
  rw [map_mul, map_pow_of_eq_ofAdd ψ ht, ZMod.natCast_self, ofAdd_zero, mul_one]

/-- A continuous function of one variable, as one of two variables. -/
def fst {X : Type} [TopologicalSpace X] (b : C(Fin 1 → Γ, X)) : C(Fin 2 → Γ, X) :=
  b.comp ⟨fun g => ![g 0], (continuous_apply 0).matrixVecCons continuous_const⟩

/-- A periodic sequence sums over `k` periods to `k` times its sum over one period. -/
theorem sum_range_mul_of_periodic (f : ℕ → ℚ) (P : ℕ) (hf : ∀ i, f (i + P) = f i) (k : ℕ) :
    ∑ i ∈ Finset.range (k * P), f i = k * ∑ i ∈ Finset.range P, f i := by
  have hk : ∀ k i, f (k * P + i) = f i := fun k => by
    induction k with
    | zero => simp
    | succ k ih => intro i; rw [add_mul, one_mul, add_assoc, add_comm P, ← add_assoc, hf, ih]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [add_mul, one_mul, Finset.sum_range_add, ih]
    simp only [hk]
    push_cast
    ring

/-- Summing over `P` blocks of length `r`. -/
theorem sum_range_mul_blocks (F : ℕ → ℤ) (r P : ℕ) :
    ∑ i ∈ Finset.range P, ∑ j ∈ Finset.range r, F (r * i + j) =
      ∑ l ∈ Finset.range (r * P), F l := by
  induction P with
  | zero => simp
  | succ P ih => rw [Finset.sum_range_succ, ih, mul_add, mul_one, Finset.sum_range_add]

variable {A : Type} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] (e : A ≃+ ℤ)
  (t : Γ)

/-- The average `(1/P) ∑_{i < P} z(tⁱ, t)` of a `2`-cochain. -/
noncomputable def avgQ (z : C(Fin 2 → Γ, A)) (P : ℕ) : ℚ :=
  (∑ i ∈ Finset.range P, (e (z ![t ^ i, t]) : ℚ)) / P

/-- `P > 0` is a period of `i ↦ z(tⁱ, t)`. -/
def IsPer (z : C(Fin 2 → Γ, A)) (P : ℕ) : Prop :=
  0 < P ∧ ∀ i, z ![t ^ (i + P), t] = z ![t ^ i, t]

variable {e t}

theorem IsPer.mul {z : C(Fin 2 → Γ, A)} {P : ℕ} (h : IsPer t z P) {k : ℕ} (hk : 0 < k) :
    IsPer t z (k * P) := by
  refine ⟨Nat.mul_pos hk h.1, fun i => ?_⟩
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · simpa using h.2 i
    · rw [add_mul, one_mul, ← add_assoc, h.2, ih hk']

theorem IsPer.add {z w : C(Fin 2 → Γ, A)} {P : ℕ} (hz : IsPer t z P) (hw : IsPer t w P) :
    IsPer t (z + w) P :=
  ⟨hz.1, fun i => by simp only [ContinuousMap.add_apply, hz.2, hw.2]⟩

theorem avgQ_mul {z : C(Fin 2 → Γ, A)} {P : ℕ} (h : IsPer t z P) {k : ℕ} (hk : 0 < k) :
    avgQ e t z (k * P) = avgQ e t z P := by
  unfold avgQ
  rw [sum_range_mul_of_periodic _ P (fun i => by rw [h.2]) k]
  have : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have : (P : ℚ) ≠ 0 := by exact_mod_cast h.1.ne'
  push_cast
  field_simp

theorem avgQ_eq {z : C(Fin 2 → Γ, A)} {P Q : ℕ} (hP : IsPer t z P) (hQ : IsPer t z Q) :
    avgQ e t z P = avgQ e t z Q := by
  rw [← avgQ_mul hP hQ.1, ← avgQ_mul hQ hP.1, mul_comm]

theorem avgQ_add (z w : C(Fin 2 → Γ, A)) (P : ℕ) :
    avgQ e t (z + w) P = avgQ e t z P + avgQ e t w P := by
  unfold avgQ
  rw [← add_div, ← Finset.sum_add_distrib]
  simp [map_add]

theorem exists_strongPer [DiscreteTopology A] (hL : HasLevels Γ t) (z : C(Fin 2 → Γ, A)) :
    ∃ P, 0 < P ∧ ∀ x y, z ![x * t ^ P, y] = z ![x, y] := by
  obtain ⟨n, hn, -, ψ, -, ht, hf⟩ := hL A z 1 one_pos
  exact ⟨n, hn, fun x y => hf _ _ fun i => by
    fin_cases i
    · exact map_pow_add_self ψ ht x
    · rfl⟩

theorem isPer_of_strong {z : C(Fin 2 → Γ, A)} {P : ℕ} (hP : 0 < P)
    (h : ∀ x y, z ![x * t ^ P, y] = z ![x, y]) : IsPer t z P :=
  ⟨hP, fun i => by rw [pow_add, h]⟩

theorem exists_isPer [DiscreteTopology A] (hL : HasLevels Γ t) (z : C(Fin 2 → Γ, A)) :
    ∃ P, IsPer t z P := by
  obtain ⟨P, hP, h⟩ := exists_strongPer hL z
  exact ⟨P, isPer_of_strong hP h⟩

variable [DiscreteTopology A] (e t)

/-- The invariant `avg z mod ℤ` of a `2`-cochain, at any period. -/
noncomputable def cochainInvZ (hL : HasLevels Γ t) :
    C(Fin 2 → Γ, A) →+ ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) where
  toFun z := ((avgQ e t z (exists_isPer hL z).choose : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))
  map_zero' := by simp [avgQ]
  map_add' z w := by
    have hz := (exists_isPer hL z).choose_spec
    have hw := (exists_isPer hL w).choose_spec
    have hzw := (exists_isPer hL (z + w)).choose_spec
    set P := (exists_isPer hL z).choose
    set Q := (exists_isPer hL w).choose
    have h1 : IsPer t z (Q * P) := hz.mul hw.1
    have h2 : IsPer t w (Q * P) := by rw [mul_comm]; exact hw.mul hz.1
    rw [avgQ_eq hzw (h1.add h2), avgQ_add, avgQ_eq h1 hz, avgQ_eq h2 hw]
    rfl

variable {e t}

theorem cochainInvZ_eq (hL : HasLevels Γ t) {z : C(Fin 2 → Γ, A)} {P : ℕ} (hP : IsPer t z P) :
    cochainInvZ e t hL z = ((avgQ e t z P : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) := by
  change ((avgQ e t z (exists_isPer hL z).choose : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) = _
  rw [avgQ_eq (exists_isPer hL z).choose_spec hP]

omit [IsTopologicalGroup Γ] [IsTopologicalAddGroup A] [DiscreteTopology A] in
theorem fst_apply {X : Type} [TopologicalSpace X] (b : C(Fin 1 → Γ, X)) (x y : Γ) :
    fst b ![x, y] = b ![x] := rfl

end Procyclic

section ProcyclicK

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  (A : Rep ℤ Γ) [TopologicalSpace A] [DiscreteTopology A] [IsTopologicalAddGroup A]
  (hA : Continuous fun p : Γ × A => A.ρ p.1 p.2) (e : A ≃+ ℤ)
  (htriv : ∀ g (a : A), A.ρ g a = a) (t : Γ) (hL : HasLevels Γ t)

local notation "𝒦" => ContinuousCohomology.inhomogeneousCochains A hA

/-- The invariant as a morphism out of the continuous cochains of degree `2`. -/
noncomputable def cochainInvHomZ : (𝒦).X 2 ⟶
    ModuleCat.of ℤ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :=
  ModuleCat.ofHom (X := ((𝒦).X 2))
    { toFun := fun z => cochainInvZ e t hL z
      map_add' := map_add _
      map_smul' := fun r z => by
        convert map_intCast_smul (cochainInvZ e t hL) ℤ ℤ r z using 2
        any_goals rfl }

include htriv in
theorem d12_triv (b : (𝒦).X 1) (x y : Γ) :
    toC A hA (((𝒦).d 1 2).hom b) ![x, y] = toC A hA b ![y] - toC A hA b ![x * y] +
      toC A hA b ![x] := by
  rw [d12_apply]
  simp [htriv]

include htriv in
theorem d_cochainInvHomZ : (𝒦).d 1 2 ≫ cochainInvHomZ A hA e t hL = 0 := by
  ext b : 2
  change cochainInvZ e t hL (toC A hA (((𝒦).d 1 2).hom b)) = 0
  obtain ⟨n, hn, hper⟩ := exists_strongPer hL (fst (toC A hA b))
  simp only [fst_apply] at hper
  have hp : ∀ j, toC A hA b ![t ^ (j + n)] = toC A hA b ![t ^ j] := fun j => by
    rw [pow_add, hper _ 1]
  have hz : ∀ i, toC A hA (((𝒦).d 1 2).hom b) ![t ^ i, t] =
      toC A hA b ![t] - toC A hA b ![t ^ (i + 1)] + toC A hA b ![t ^ i] := fun i => by
    rw [d12_triv A hA htriv, pow_succ]
  have hP : IsPer t (toC A hA (((𝒦).d 1 2).hom b)) n :=
    ⟨hn, fun i => by rw [hz, hz, add_right_comm, hp, hp]⟩
  rw [cochainInvZ_eq hL hP, avgQ]
  simp only [hz, map_add, map_sub, Int.cast_add, Int.cast_sub]
  have hsum : ∑ i ∈ Finset.range n, ((e (toC A hA b ![t]) : ℚ) -
      (e (toC A hA b ![t ^ (i + 1)]) : ℚ) + (e (toC A hA b ![t ^ i]) : ℚ)) =
      n * (e (toC A hA b ![t]) : ℚ) := by
    have := Finset.sum_range_sub (fun i => (e (toC A hA b ![t ^ i]) : ℚ)) n
    have h0 := hp 0
    rw [zero_add] at h0
    simp only [h0] at this
    rw [sub_self] at this
    simp only [sub_add_eq_add_sub, add_sub_assoc, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [show ∑ i ∈ Finset.range n, ((e (toC A hA b ![t ^ i]) : ℚ) -
      (e (toC A hA b ![t ^ (i + 1)]) : ℚ)) = 0 by
        rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← this]
        simp]
    ring
  rw [hsum, mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne')]
  exact mk_intCast_eq_zero _

/-- The invariant map `H²(Γ, A) → ℚ/ℤ` of a procyclic `(Γ, t)` acting trivially on `A ≅ ℤ`. -/
noncomputable def invK :
    (𝒦).homology 2 ⟶ ModuleCat.of ℤ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :=
  (CokernelCofork.IsColimit.desc' (HomologicalComplex.homologyIsCokernel _ 1 2
    (CochainComplex.prev_nat_succ 1))
    ((𝒦).iCycles 2 ≫ cochainInvHomZ A hA e t hL) (by
      rw [HomologicalComplex.toCycles_i_assoc]
      exact d_cochainInvHomZ A hA e htriv t hL)).1

theorem invK_π (c : (𝒦).cycles 2) :
    (invK A hA e htriv t hL).hom (((𝒦).homologyπ 2).hom c) =
      cochainInvZ e t hL (toC A hA (((𝒦).iCycles 2).hom c)) := by
  have h := (CokernelCofork.IsColimit.desc' (HomologicalComplex.homologyIsCokernel _ 1 2
    (CochainComplex.prev_nat_succ 1))
    ((𝒦).iCycles 2 ≫ cochainInvHomZ A hA e t hL) (by
      rw [HomologicalComplex.toCycles_i_assoc]
      exact d_cochainInvHomZ A hA e htriv t hL)).2
  exact congr($(h).hom c)

include htriv in
theorem cocycle_C3 (c : (𝒦).cycles 2) (x y w : Γ) :
    e (toC A hA (((𝒦).iCycles 2).hom c) ![x, y * w]) =
      e (toC A hA (((𝒦).iCycles 2).hom c) ![x, y]) +
        e (toC A hA (((𝒦).iCycles 2).hom c) ![x * y, w]) -
          e (toC A hA (((𝒦).iCycles 2).hom c) ![y, w]) := by
  have h := d23_eq_zero A hA c ![x, y, w]
  rw [d23_apply] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, htriv] at h
  have h' := congrArg e h
  simp only [map_add, map_sub, map_zero] at h'
  linarith

include htriv in
theorem cocycle_C1 (c : (𝒦).cycles 2) (k : Γ) :
    e (toC A hA (((𝒦).iCycles 2).hom c) ![1, k]) =
      e (toC A hA (((𝒦).iCycles 2).hom c) ![1, 1]) := by
  have h := cocycle_C3 A hA e htriv c 1 1 k
  simp only [one_mul, mul_one] at h
  linarith

include htriv in
theorem cocycle_C2 (c : (𝒦).cycles 2) (x : Γ) :
    e (toC A hA (((𝒦).iCycles 2).hom c) ![x, 1]) =
      e (toC A hA (((𝒦).iCycles 2).hom c) ![1, 1]) := by
  have h := cocycle_C3 A hA e htriv c x 1 1
  simp only [one_mul, mul_one] at h
  linarith

theorem invK_injective : Function.Injective (invK A hA e htriv t hL).hom := by
  classical
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨c, rfl⟩ := surjective_homologyπ A hA x
  rw [invK_π] at hx
  have hC3 := cocycle_C3 A hA e htriv c
  have hC1 := cocycle_C1 A hA e htriv c
  have hC2 := cocycle_C2 A hA e htriv c
  set z : C(Fin 2 → Γ, A) := toC A hA (((𝒦).iCycles 2).hom c) with hz
  obtain ⟨n, hn, -, ψ, hψ, ht, hf⟩ := hL A z 1 one_pos
  haveI : NeZero n := ⟨hn.ne'⟩
  have hP : IsPer t z n := isPer_of_strong hn fun x y => hf _ _ (Fin.forall_fin_two.2
    ⟨map_pow_add_self ψ ht x, rfl⟩)
  rw [cochainInvZ_eq hL hP, avgQ, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_zmultiples_iff] at hx
  obtain ⟨m, hm⟩ := hx
  set S : ℕ → ℤ := fun k => ∑ j ∈ Finset.range k, e (z ![t ^ j, t]) with hS
  have hSn : S n = n * m := by
    rw [zsmul_eq_mul, mul_one, eq_div_iff (by exact_mod_cast hn.ne')] at hm
    have : ((S n : ℤ) : ℚ) = ((n * m : ℤ) : ℚ) := by
      simp only [hS]
      push_cast
      rw [← hm]
      ring
    exact_mod_cast this
  set B : ℕ → ℤ := fun k => e (z ![1, 1]) + k * m - S k with hB
  have hBn : B n = B 0 := by
    show e (z ![1, 1]) + (n : ℤ) * m - S n = e (z ![1, 1]) + ((0 : ℕ) : ℤ) * m - S 0
    rw [hSn]
    simp [hS]
  have hBmod : ∀ k ≤ n, B (k % n) = B k := fun k hk => by
    rcases hk.lt_or_eq with hk | rfl
    · rw [Nat.mod_eq_of_lt hk]
    · rw [Nat.mod_self, hBn]
  have hBsucc : ∀ k, B (k + 1) = B k + m - e (z ![t ^ k, t]) := fun k => by
    simp only [hB, hS, Finset.sum_range_succ]
    push_cast
    ring
  have hB1 : B 1 = m := by
    rw [hBsucc, pow_zero, hC1]
    simp [hB, hS]
  set β : Multiplicative (ZMod n) → ℤ := fun a => B (Multiplicative.toAdd a).val with hβ
  have hbc : IsLocallyConstant fun g : Fin 1 → Γ => e.symm (β (ψ (g 0))) :=
    (hψ.comp_continuous (continuous_apply 0)).comp fun a => e.symm (β a)
  let b : (𝒦).X 1 := (⟨fun g => e.symm (β (ψ (g 0))), hbc.continuous⟩ : C(Fin 1 → Γ, A))
  set D : Γ → Γ → ℤ := fun x y => β (ψ y) - β (ψ x * ψ y) + β (ψ x) with hD
  have hdb : ∀ x y, e (toC A hA (((𝒦).d 1 2).hom b) ![x, y]) = D x y := fun x y => by
    have hbv : ∀ y, e (toC A hA b ![y]) = β (ψ y) := fun y => e.apply_symm_apply _
    rw [d12_triv A hA htriv]
    simp only [map_add, map_sub, hbv, map_mul, hD]
  have hval : ∀ j : ℕ, β (Multiplicative.ofAdd (j : ZMod n)) = B (j % n) := fun j => by
    simp [hβ, ZMod.val_natCast]
  have ha : ∀ j < n, e (z ![t ^ j, t]) = D (t ^ j) t := by
    intro j hj
    simp only [hD, map_pow_of_eq_ofAdd ψ ht, ht]
    rw [← ofAdd_add, show ((j : ZMod n) + 1) = ((j + 1 : ℕ) : ZMod n) by push_cast; rfl,
      show (1 : ZMod n) = ((1 : ℕ) : ZMod n) by simp, hval, hval, hval, Nat.mod_eq_of_lt hj,
      hBmod _ hj, hBmod 1 hn, hB1, hBsucc]
    ring
  have hxt : ∀ x, e (z ![x, t]) = D x t := by
    intro x
    have hx' := map_pow_val ψ ht x
    have h1 : z ![x, t] = z ![t ^ (Multiplicative.toAdd (ψ x)).val, t] :=
      hf _ _ (Fin.forall_fin_two.2 ⟨hx'.symm, rfl⟩)
    rw [h1, ha _ (ZMod.val_lt _)]
    simp only [hD, hx']
  have hpow : ∀ k x, e (z ![x, t ^ k]) = D x (t ^ k) := by
    intro k
    induction k with
    | zero =>
      intro x
      rw [pow_zero, hC2]
      simp [hD, hβ, hB, hS]
    | succ k ih =>
      intro x
      rw [pow_succ, hC3, ih, hxt, hxt]
      simp only [hD, map_mul, mul_assoc]
      ring
  have hall : ∀ x y, e (z ![x, y]) = D x y := by
    intro x y
    have hy := map_pow_val ψ ht y
    have h1 : z ![x, y] = z ![x, t ^ (Multiplicative.toAdd (ψ y)).val] :=
      hf _ _ (Fin.forall_fin_two.2 ⟨rfl, hy.symm⟩)
    rw [h1, hpow]
    simp only [hD, hy]
  have hb : toC A hA (((𝒦).d 1 2).hom b) = z := by
    refine ContinuousMap.ext fun g => ?_
    have hg : g = ![g 0, g 1] := by ext i; fin_cases i <;> rfl
    rw [hg]
    apply e.injective
    rw [hdb, hall]
  have hc : c = ((𝒦).toCycles 1 2).hom b := by
    apply (ModuleCat.mono_iff_injective ((𝒦).iCycles 2)).1 inferInstance
    exact (hz.symm.trans hb.symm).trans (congr($((𝒦).toCycles_i 1 2).hom b)).symm
  rw [hc]
  exact congr($((𝒦).toCycles_comp_homologyπ 1 2).hom b)

include e htriv hL in
theorem subsingleton_homology_one_L : Subsingleton ((𝒦).homology 1) := by
  refine ⟨fun x y => ?_⟩
  suffices h : ∀ x : (𝒦).homology 1, x = 0 by rw [h x, h y]
  intro x
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective ((𝒦).homologyπ 1)).1 inferInstance x
  set z : C(Fin 1 → Γ, A) := toC A hA (((𝒦).iCycles 1).hom c) with hz
  have hdz : ∀ x y, e (z ![y]) - e (z ![x * y]) + e (z ![x]) = 0 := fun x y => by
    have h : ((𝒦).d 1 2).hom (((𝒦).iCycles 1).hom c) = 0 := congr($((𝒦).iCycles_d 1 2).hom c)
    have h2 := d12_triv A hA htriv (((𝒦).iCycles 1).hom c) x y
    rw [h] at h2
    have h3 := congrArg e h2
    simp only [map_add, map_sub] at h3
    rw [← h3]
    exact map_zero e
  have h1 : e (z ![1]) = 0 := by simpa using hdz 1 1
  have hmul : ∀ k : ℕ, e (z ![t ^ k]) = k * e (z ![t]) := fun k => by
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      have := hdz (t ^ k) t
      rw [← pow_succ] at this
      push_cast
      linarith
  obtain ⟨n, hn, -, ψ, -, ht, hf⟩ := hL A (fst z) 1 one_pos
  haveI : NeZero n := ⟨hn.ne'⟩
  have hzn : z ![t ^ n] = z ![1] := hf ![t ^ n, 1] ![1, 1] (Fin.forall_fin_two.2
    ⟨by simpa using map_pow_add_self ψ ht 1, rfl⟩)
  have ht0 : e (z ![t]) = 0 := by
    have := hmul n
    rw [hzn, h1] at this
    rcases mul_eq_zero.1 this.symm with h | h
    · exact absurd h (by exact_mod_cast hn.ne')
    · exact h
  have h0 : ((𝒦).iCycles 1).hom c = 0 := by
    change z = 0
    refine ContinuousMap.ext fun g => ?_
    have hg : g = ![g 0] := by ext i; fin_cases i; rfl
    rw [hg]
    have hx := map_pow_val ψ ht (g 0)
    have : z ![g 0] = z ![t ^ (Multiplicative.toAdd (ψ (g 0))).val] :=
      hf ![g 0, 1] ![t ^ (Multiplicative.toAdd (ψ (g 0))).val, 1]
        (Fin.forall_fin_two.2 ⟨hx.symm, rfl⟩)
    rw [this]
    apply e.injective
    rw [hmul, ht0, mul_zero]
    exact (map_zero e).symm
  have hc : c = 0 :=
    (ModuleCat.mono_iff_injective ((𝒦).iCycles 1)).1 inferInstance (h0.trans (map_zero _).symm)
  rw [hc, map_zero]

theorem invK_surjective : Function.Surjective (invK A hA e htriv t hL).hom := by
  classical
  intro y
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨n, hn, hdvd, ψ, hψ, ht, -⟩ :=
    hL A (ContinuousMap.const _ 0) (2 * q.den) (by positivity)
  haveI : NeZero n := ⟨hn.ne'⟩
  have hn2 : 2 ≤ n := le_trans (by have := q.den_pos; omega) (Nat.le_of_dvd hn hdvd)
  haveI : Fact (1 < n) := ⟨by omega⟩
  have hden : q.den ∣ n := (Dvd.intro_left 2 rfl).trans hdvd
  set carry : ZMod n → ZMod n → ℤ := fun u v => if n ≤ u.val + v.val then 1 else 0 with hcarry_def
  have hcarry : ∀ u v, (n : ℤ) * carry u v = u.val + v.val - (u + v).val := by
    intro u v
    rw [ZMod.val_add]
    have := ZMod.val_lt u
    have := ZMod.val_lt v
    simp only [hcarry_def]
    split_ifs with h
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega), Nat.cast_sub h]
      push_cast
      ring
    · rw [Nat.mod_eq_of_lt (by omega)]
      push_cast
      ring
  have hcoc : ∀ a b c : ZMod n, carry b c - carry (a + b) c + carry a (b + c) - carry a b = 0 := by
    intro a b c
    have h1 := hcarry b c
    have h2 := hcarry (a + b) c
    have h3 := hcarry a (b + c)
    have h4 := hcarry a b
    rw [add_assoc] at h2
    have : (n : ℤ) * (carry b c - carry (a + b) c + carry a (b + c) - carry a b) = 0 := by
      linear_combination h1 - h2 + h3 - h4
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by exact_mod_cast hn.ne')
    · exact h
  set k : ℤ := q.num * ((n / q.den : ℕ) : ℤ) with hk
  have hzc : IsLocallyConstant fun g : Fin 2 → Γ =>
      e.symm (k * carry (Multiplicative.toAdd (ψ (g 0))) (Multiplicative.toAdd (ψ (g 1)))) :=
    (hψ.comp_continuous (continuous_apply 0)).comp₂ (hψ.comp_continuous (continuous_apply 1))
      fun a b => e.symm (k * carry (Multiplicative.toAdd a) (Multiplicative.toAdd b))
  let z : (𝒦).X 2 := (⟨fun g => e.symm (k * carry (Multiplicative.toAdd (ψ (g 0)))
    (Multiplicative.toAdd (ψ (g 1)))), hzc.continuous⟩ : C(Fin 2 → Γ, A))
  have hzv : ∀ x y, toC A hA z ![x, y] = e.symm (k * carry (Multiplicative.toAdd (ψ x))
      (Multiplicative.toAdd (ψ y))) := fun _ _ => rfl
  have hz' : toC A hA (((𝒦).d 2 3).hom z) = 0 := by
    refine ContinuousMap.ext fun g => ?_
    have hg : g = ![g 0, g 1, g 2] := by ext i; fin_cases i <;> rfl
    rw [hg, d23_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, htriv, hzv, map_mul, toAdd_mul]
    apply e.injective
    simp only [map_add, map_sub, AddEquiv.apply_symm_apply]
    rw [show (0 : C(Fin 3 → Γ, A)) ![g 0, g 1, g 2] = 0 from rfl, map_zero]
    linear_combination k * hcoc (Multiplicative.toAdd (ψ (g 0))) (Multiplicative.toAdd (ψ (g 1)))
      (Multiplicative.toAdd (ψ (g 2)))
  have hz : ((𝒦).d 2 3).hom z = 0 := hz'
  let c : (𝒦).cycles 2 := (𝒦).cyclesMk (show (forget₂ (ModuleCat ℤ) Ab).obj ((𝒦).X 2) from z) 3
    (by simp) hz
  have hc : ((𝒦).iCycles 2).hom c = z := (𝒦).i_cyclesMk _ 3 (by simp) hz
  refine ⟨((𝒦).homologyπ 2).hom c, ?_⟩
  rw [invK_π, hc]
  have hP : IsPer t (toC A hA z) n := isPer_of_strong hn fun x y => by
    rw [hzv, hzv, map_pow_add_self ψ ht]
  rw [cochainInvZ_eq hL hP, avgQ]
  congr 1
  have hterm : ∀ i : ℕ, ((e (toC A hA z ![t ^ i, t]) : ℤ) : ℚ) =
      k * carry (i : ZMod n) 1 := fun i => by
    rw [hzv, AddEquiv.apply_symm_apply, map_pow_of_eq_ofAdd ψ ht, ht]
    push_cast
    rfl
  simp only [hterm]
  rw [← Finset.mul_sum]
  have hsumZ : ∑ i ∈ Finset.range n, carry (i : ZMod n) 1 = 1 := by
    have hmul : (n : ℤ) * ∑ i ∈ Finset.range n, carry (i : ZMod n) 1 = n := by
      rw [Finset.mul_sum]
      have : ∀ i ∈ Finset.range n, (n : ℤ) * carry (i : ZMod n) 1 =
          1 - ((((i + 1 : ℕ) : ZMod n).val : ℤ) - (((i : ℕ) : ZMod n).val : ℤ)) := by
        intro i _
        rw [hcarry, ZMod.val_one, show ((i : ZMod n) + 1) = ((i + 1 : ℕ) : ZMod n) by
          push_cast; rfl]
        push_cast
        ring
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib,
        Finset.sum_range_sub (fun i => (((i : ZMod n).val : ℤ)))]
      simp [ZMod.natCast_self]
    have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    exact mul_left_cancel₀ hn0 (by rw [hmul, mul_one])
  have hsumQ : ∑ i ∈ Finset.range n, (carry (i : ZMod n) 1 : ℚ) = 1 := by
    exact_mod_cast hsumZ
  rw [hsumQ, mul_one, hk, Int.cast_mul, Int.cast_natCast,
    Nat.cast_div hden (Nat.cast_ne_zero.2 q.den_ne_zero)]
  have : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  conv_rhs => rw [← Rat.num_div_den q]
  field_simp

end ProcyclicK

section NaturalityL

variable {Γ Γ' : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [Group Γ'] [TopologicalSpace Γ'] [IsTopologicalGroup Γ']
  (A : Rep ℤ Γ) [TopologicalSpace A] [DiscreteTopology A] [IsTopologicalAddGroup A]
  (hA : Continuous fun p : Γ × A => A.ρ p.1 p.2) (e : A ≃+ ℤ)
  (htriv : ∀ g (a : A), A.ρ g a = a) (t : Γ) (hL : HasLevels Γ t)
  (A' : Rep ℤ Γ') [TopologicalSpace A'] [DiscreteTopology A'] [IsTopologicalAddGroup A']
  (hA' : Continuous fun p : Γ' × A' => A'.ρ p.1 p.2) (e' : A' ≃+ ℤ)
  (htriv' : ∀ g (a : A'), A'.ρ g a = a) (t' : Γ') (hL' : HasLevels Γ' t')

theorem invK_naturality (f : Γ' →ₜ* Γ) (φ : Rep.res f.toMonoidHom A ⟶ A')
    (hφ : Continuous (φ.hom : A → A')) (r : ℕ) (hr : 0 < r) (hft : f t' = t ^ r)
    (hφe : ∀ a, e' (φ.hom a) = e a)
    (x : (ContinuousCohomology.inhomogeneousCochains A hA).homology 2) :
    (invK A' hA' e' htriv' t' hL').hom ((HomologicalComplex.homologyMap
      (ContinuousCohomology.inhomogeneousCochainsMap A' hA' hA f φ hφ) 2).hom x) =
      r • (invK A hA e htriv t hL).hom x := by
  obtain ⟨c, rfl⟩ := surjective_homologyπ A hA x
  have h1 := congr($(HomologicalComplex.homologyπ_naturality
    (ContinuousCohomology.inhomogeneousCochainsMap A' hA' hA f φ hφ) 2).hom c)
  have h2 := congr($(HomologicalComplex.cyclesMap_i
    (ContinuousCohomology.inhomogeneousCochainsMap A' hA' hA f φ hφ) 2).hom c)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2
  rw [h1, invK_π, invK_π, h2]
  have hC3 := cocycle_C3 A hA e htriv c
  have hC2 := cocycle_C2 A hA e htriv c
  set z : C(Fin 2 → Γ, A) := toC A hA (((ContinuousCohomology.inhomogeneousCochains A hA).iCycles
    2).hom c) with hz
  set z' := toC A' hA' (((ContinuousCohomology.inhomogeneousCochainsMap A' hA' hA f φ hφ).f 2).hom
    (((ContinuousCohomology.inhomogeneousCochains A hA).iCycles 2).hom c)) with hz'
  have hχ : ∀ g : Fin 2 → Γ', e' (z' g) = e (z (⇑f ∘ g)) := fun g => hφe _
  have hfg : ∀ a b : Γ', ⇑f ∘ ![a, b] = ![f a, f b] := fun a b => funext fun i => by
    fin_cases i <;> rfl
  obtain ⟨P, hP, hsp⟩ := exists_strongPer hL z
  have hspi : ∀ j x y, z ![x * (t ^ P) ^ j, y] = z ![x, y] := fun j => by
    induction j with
    | zero => intro x y; rw [pow_zero, mul_one]
    | succ j ih => intro x y; rw [pow_succ, ← mul_assoc, hsp, ih]
  have hval' : ∀ i : ℕ, e' (z' ![t' ^ i, t']) = e (z ![t ^ (r * i), t ^ r]) := fun i => by
    rw [hχ, hfg, map_pow, hft, ← pow_mul, mul_comm]
  have hP' : IsPer t' z' P := ⟨hP, fun i => by
    apply e'.injective
    rw [hval', hval', mul_add, pow_add, mul_comm r P, pow_mul t P, hspi]⟩
  have hPr : IsPer t z (r * P) := isPer_of_strong (Nat.mul_pos hr hP) fun x y => by
    rw [mul_comm, pow_mul, hspi]
  rw [cochainInvZ_eq hL' hP', cochainInvZ_eq hL hPr, ← QuotientAddGroup.mk_nsmul]
  have hL1 : ∀ k x, e (z ![x, t ^ k]) = e (z ![1, 1]) +
      ∑ j ∈ Finset.range k, (e (z ![x * t ^ j, t]) - e (z ![t ^ j, t])) := fun k => by
    induction k with
    | zero => intro x; simp [hC2]
    | succ k ih => intro x; rw [pow_succ, hC3, ih, Finset.sum_range_succ]; ring
  set F : ℕ → ℤ := fun l => e (z ![t ^ l, t]) with hF
  have hsum : ∑ i ∈ Finset.range P, e' (z' ![t' ^ i, t']) =
      P * e (z ![1, 1]) + ∑ l ∈ Finset.range (r * P), F l -
        P * ∑ j ∈ Finset.range r, F j := by
    simp only [hval', hL1, ← pow_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← sum_range_mul_blocks F r P]
    simp only [hF]
    ring
  have hsumQ : avgQ e' t' z' P = r * avgQ e t z (r * P) +
      ((e (z ![1, 1]) - ∑ j ∈ Finset.range r, F j : ℤ) : ℚ) := by
    unfold avgQ
    have h := congrArg (fun w : ℤ => (w : ℚ)) hsum
    push_cast at h
    rw [h]
    simp only [hF]
    have : (P : ℚ) ≠ 0 := by exact_mod_cast hP.ne'
    have : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
    push_cast
    field_simp
    ring
  rw [hsumQ, QuotientAddGroup.mk_add, mk_intCast_eq_zero, add_zero, nsmul_eq_mul]

end NaturalityL

section DiscreteL

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  (A : DiscreteRep ℤ Γ) (e : A.obj ≃+ ℤ) (htriv : ∀ g (a : A.obj), A.obj.ρ g a = a) (t : Γ)
  (hL : HasLevels Γ t)

/-- The invariant map `H²(Γ, A) → ℚ/ℤ` of a procyclic `(Γ, t)` on a discrete `A ≅ ℤ`. -/
noncomputable def invL : A.cohomology 2 →+ ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) :=
  letI : TopologicalSpace A.obj := ⊥
  haveI : DiscreteTopology A.obj := ⟨rfl⟩
  (invK A.obj A.property e htriv t hL).hom.toAddMonoidHom

theorem invL_injective : Function.Injective (invL A e htriv t hL) :=
  letI : TopologicalSpace A.obj := ⊥
  haveI : DiscreteTopology A.obj := ⟨rfl⟩
  invK_injective A.obj A.property e htriv t hL

theorem invL_surjective : Function.Surjective (invL A e htriv t hL) :=
  letI : TopologicalSpace A.obj := ⊥
  haveI : DiscreteTopology A.obj := ⟨rfl⟩
  invK_surjective A.obj A.property e htriv t hL

include e htriv hL in
theorem subsingleton_cohomology_one_L : Subsingleton (A.cohomology 1) :=
  letI : TopologicalSpace A.obj := ⊥
  haveI : DiscreteTopology A.obj := ⟨rfl⟩
  subsingleton_homology_one_L A.obj A.property e htriv t hL

theorem invL_cohomologyMap {Γ' : Type} [Group Γ'] [TopologicalSpace Γ'] [IsTopologicalGroup Γ']
    (A' : DiscreteRep ℤ Γ') (e' : A'.obj ≃+ ℤ) (htriv' : ∀ g (a : A'.obj), A'.obj.ρ g a = a)
    (t' : Γ') (hL' : HasLevels Γ' t') (f : Γ' →ₜ* Γ)
    (φ : Rep.res f.toMonoidHom A.obj ⟶ A'.obj) (r : ℕ) (hr : 0 < r) (hft : f t' = t ^ r)
    (hφe : ∀ a, e' (φ.hom a) = e a) (x : A.cohomology 2) :
    invL A' e' htriv' t' hL' ((DiscreteRep.cohomologyMap f φ 2).hom x) =
      r • invL A e htriv t hL x :=
  letI : TopologicalSpace A.obj := ⊥
  haveI : DiscreteTopology A.obj := ⟨rfl⟩
  letI : TopologicalSpace A'.obj := ⊥
  haveI : DiscreteTopology A'.obj := ⟨rfl⟩
  invK_naturality A.obj A.property e htriv t hL A'.obj A'.property e' htriv' t' hL' f φ
    continuous_of_discreteTopology r hr hft hφe x

end DiscreteL

section Zhat

open Topology

/-- `ℤ/n`, written multiplicatively, with the discrete topology. -/
abbrev Cyc (n : ℕ+) : Type := Multiplicative (ZMod n)

scoped instance (n : ℕ+) : TopologicalSpace (Cyc n) := ⊥

scoped instance (n : ℕ+) : DiscreteTopology (Cyc n) := ⟨rfl⟩

scoped instance (n : ℕ+) : IsTopologicalGroup (Cyc n) where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

scoped instance (n : ℕ+) : CompactSpace (Cyc n) := Finite.compactSpace

/-- The profinite integers `Ẑ = lim ℤ/n`: the compatible families in `∏_{n ≥ 1} ℤ/n`. -/
def zhatS : Subgroup (∀ n : ℕ+, Cyc n) where
  carrier := {x | ∀ m n : ℕ+, ∀ h : (m : ℕ) ∣ n,
    x m = Multiplicative.ofAdd (ZMod.castHom h (ZMod m) (Multiplicative.toAdd (x n)))}
  one_mem' := fun m n h => by simp
  mul_mem' := fun {x y} hx hy m n h => by
    rw [Pi.mul_apply, Pi.mul_apply, hx m n h, hy m n h, toAdd_mul, map_add, ofAdd_add]
  inv_mem' := fun {x} hx m n h => by
    rw [Pi.inv_apply, Pi.inv_apply, hx m n h, toAdd_inv, map_neg, ofAdd_neg]

theorem isClosed_zhatS : IsClosed (zhatS : Set (∀ n : ℕ+, Cyc n)) := by
  have : (zhatS : Set (∀ n : ℕ+, Cyc n)) = ⋂ m : ℕ+, ⋂ n : ℕ+, ⋂ h : (m : ℕ) ∣ n,
      {x | x m = Multiplicative.ofAdd (ZMod.castHom h (ZMod m) (Multiplicative.toAdd (x n)))} := by
    ext x
    simp only [Set.mem_iInter]
    rfl
  rw [this]
  exact isClosed_iInter fun m => isClosed_iInter fun n => isClosed_iInter fun h =>
    isClosed_eq (continuous_apply m) ((continuous_of_discreteTopology (f := fun a : Cyc n =>
      (Multiplicative.ofAdd (ZMod.castHom h (ZMod m) (Multiplicative.toAdd a)) : Cyc m))).comp
        (continuous_apply n))

instance : CompactSpace zhatS := isCompact_iff_compactSpace.1 isClosed_zhatS.isCompact

instance : TotallyDisconnectedSpace zhatS := inferInstance

theorem zhat_compat (x : zhatS) {m n : ℕ+} (h : (m : ℕ) ∣ n) :
    x.1 m = Multiplicative.ofAdd (ZMod.castHom h (ZMod m) (Multiplicative.toAdd (x.1 n))) :=
  x.2 m n h

theorem zhat_eq_of_dvd {x y : zhatS} {m n : ℕ+} (h : (m : ℕ) ∣ n) (hxy : x.1 n = y.1 n) :
    x.1 m = y.1 m := by
  rw [zhat_compat x h, zhat_compat y h, hxy]

/-- The topological generator `1 ∈ Ẑ`. -/
def tau : zhatS := ⟨fun _ => Multiplicative.ofAdd 1, fun m n h => by rw [toAdd_ofAdd, map_one]⟩

theorem tau_pow_apply (k : ℕ) (n : ℕ+) :
    (tau ^ k).1 n = Multiplicative.ofAdd (k : ZMod n) := by
  change (tau.1 ^ k) n = _
  rw [Pi.pow_apply]
  change (Multiplicative.ofAdd (1 : ZMod n)) ^ k = _
  rw [← ofAdd_nsmul, nsmul_one]

/-- Neighbourhoods of a point of `Ẑ` contain a congruence class. -/
theorem exists_level_nhds (x : zhatS) {S : Set zhatS} (hS : S ∈ 𝓝 x) :
    ∃ N : ℕ+, ∀ y : zhatS, y.1 N = x.1 N → y ∈ S := by
  classical
  rw [mem_nhds_subtype] at hS
  obtain ⟨u, hu, hsub⟩ := hS
  rw [nhds_pi, Filter.mem_pi] at hu
  obtain ⟨I, hI, tt, htt, hsubI⟩ := hu
  refine ⟨⟨∏ i ∈ hI.toFinset, (i : ℕ), Finset.prod_pos fun i _ => i.pos⟩,
    fun y hy => hsub (hsubI fun i hi => ?_)⟩
  have hdvd : (i : ℕ) ∣ ∏ i ∈ hI.toFinset, (i : ℕ) :=
    Finset.dvd_prod_of_mem _ (hI.mem_toFinset.2 hi)
  rw [show y.1 i = x.1 i from zhat_eq_of_dvd (n := ⟨_, Finset.prod_pos fun i _ => i.pos⟩)
    hdvd hy]
  exact mem_of_mem_nhds (htt i)

/-- The projection `Ẑ → ℤ/N`. -/
def psiZ (N : ℕ+) : zhatS →* Multiplicative (ZMod N) :=
  (Pi.evalMonoidHom (fun n : ℕ+ => Cyc n) N).comp zhatS.subtype

theorem psiZ_apply (N : ℕ+) (x : zhatS) : psiZ N x = x.1 N := rfl

/-- `Ẑ` is divisible by `d` on the kernel of `Ẑ → ℤ/d`. -/
theorem exists_pow_eq (d : ℕ+) (y : zhatS) (hy : y.1 d = 1) : ∃ g : zhatS, g ^ (d : ℕ) = y := by
  set a : ℕ+ → ℕ := fun n => (Multiplicative.toAdd (y.1 (d * n))).val with ha
  have hda : ∀ n, (d : ℕ) ∣ a n := fun n => by
    have h := zhat_compat y (m := d) (n := d * n) ⟨n, PNat.mul_coe d n⟩
    rw [hy, eq_comm, ofAdd_eq_one, ZMod.castHom_apply, ZMod.cast_eq_val] at h
    exact (ZMod.natCast_eq_zero_iff _ _).1 h
  have hmod : ∀ m n : ℕ+, (m : ℕ) ∣ n → a m = a n % (d * m) := fun m n h => by
    have h' := zhat_compat y (m := d * m) (n := d * n)
      (show ((d * m : ℕ+) : ℕ) ∣ ((d * n : ℕ+) : ℕ) by
        rw [PNat.mul_coe, PNat.mul_coe]; exact Nat.mul_dvd_mul_left _ h)
    simp only [ha]
    rw [h', toAdd_ofAdd, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
    exact congrArg (fun k => _ % k) (PNat.mul_coe d m)
  refine ⟨⟨fun n => Multiplicative.ofAdd ((a n / d : ℕ) : ZMod n), fun m n h => ?_⟩, ?_⟩
  · simp only [toAdd_ofAdd, ZMod.castHom_apply, ZMod.cast_natCast h]
    congr 1
    obtain ⟨b, hb⟩ := hda n
    rw [hmod m n h, hb, Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ d.pos,
      Nat.mul_div_cancel_left _ d.pos, ZMod.natCast_mod]
  · refine Subtype.ext (funext fun n => ?_)
    change (fun n : ℕ+ => Multiplicative.ofAdd ((a n / d : ℕ) : ZMod n)) n ^ (d : ℕ) = y.1 n
    rw [← ofAdd_nsmul, nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' (hda n),
      zhat_compat y (m := n) (n := d * n) ⟨d, by rw [PNat.mul_coe, mul_comm]⟩]
    simp only [ha, ZMod.castHom_apply, ZMod.cast_eq_val]

variable (U : OpenSubgroup zhatS)

theorem index_ne_zero_open : (U : Subgroup zhatS).index ≠ 0 := by
  obtain ⟨N, hN⟩ := exists_level_nhds 1 (U.isOpen.mem_nhds U.one_mem)
  have hle : (psiZ N).ker ≤ U := fun y hy => hN y hy
  have hk : (psiZ N).ker.index ≠ 0 := by
    rw [Subgroup.index_ker]
    exact Nat.card_pos.ne'
  exact fun h0 => hk (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_dvd_of_le hle))

/-- The index `d = (Ẑ : U)` of an open subgroup. -/
noncomputable def dU : ℕ+ := ⟨(U : Subgroup zhatS).index, Nat.pos_of_ne_zero (index_ne_zero_open U)⟩

theorem mem_open_iff (x : zhatS) : x ∈ U ↔ x.1 (dU U) = 1 := by
  have hback : ∀ y : zhatS, y.1 (dU U) = 1 → y ∈ U := fun y hy => by
    obtain ⟨g, rfl⟩ := exists_pow_eq (dU U) y hy
    exact Subgroup.pow_index_mem (U : Subgroup zhatS) g
  refine ⟨fun hx => ?_, hback x⟩
  have hle : (psiZ (dU U)).ker ≤ U := fun y hy => hback y hy
  have hsurj : Function.Surjective (psiZ (dU U)) := fun a => ⟨tau ^ (Multiplicative.toAdd a).val,
    by rw [psiZ_apply, tau_pow_apply, ZMod.natCast_zmod_val]; rfl⟩
  have hidx : (psiZ (dU U)).ker.index = (dU U : ℕ) := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hsurj, Subgroup.card_top]
    exact Nat.card_zmod _
  have h := Subgroup.relIndex_mul_index hle
  rw [hidx] at h
  have h1 : (psiZ (dU U)).ker.relIndex U = 1 := by
    have hpos : 0 < (dU U : ℕ) := (dU U).pos
    have : (U : Subgroup zhatS).index = dU U := rfl
    rw [this] at h
    exact (Nat.mul_eq_right hpos.ne').1 h
  exact Subgroup.relIndex_eq_one.1 h1 hx

/-- The generator `t_U = d · 1` of `U`. -/
noncomputable def tU : U := ⟨tau ^ (dU U : ℕ), Subgroup.pow_index_mem (U : Subgroup zhatS) tau⟩

theorem dvd_val (x : U) {k : ℕ+} (hk : (dU U : ℕ) ∣ k) :
    (dU U : ℕ) ∣ (Multiplicative.toAdd (x.1.1 k)).val := by
  have h := (mem_open_iff U x.1).1 x.2
  rw [zhat_compat x.1 hk, ofAdd_eq_one, ZMod.castHom_apply, ZMod.cast_eq_val] at h
  exact (ZMod.natCast_eq_zero_iff _ _).1 h

/-- `n` as a positive natural. -/
def pn (n : ℕ) [NeZero n] : ℕ+ := ⟨n, NeZero.pos n⟩

theorem mul_pn_coe (d : ℕ+) (n : ℕ) [NeZero n] : ((d * pn n : ℕ+) : ℕ) = d * n := by
  rw [PNat.mul_coe]
  rfl

/-- A level for `U`: `x ↦ (x mod d n) / d ∈ ℤ/n`. -/
noncomputable def psiU (n : ℕ) [NeZero n] : U →* Multiplicative (ZMod n) where
  toFun x := Multiplicative.ofAdd (((Multiplicative.toAdd
    (x.1.1 (dU U * pn n))).val / dU U : ℕ) : ZMod n)
  map_one' := by
    change Multiplicative.ofAdd (((0 : ZMod ((dU U * pn n : ℕ+) : ℕ)).val / dU U : ℕ) :
      ZMod n) = 1
    rw [ZMod.val_zero, Nat.zero_div, Nat.cast_zero, ofAdd_zero]
  map_mul' x y := by
    have hx := dvd_val U x (k := dU U * pn n) ⟨_, mul_pn_coe _ _⟩
    have hy := dvd_val U y (k := dU U * pn n) ⟨_, mul_pn_coe _ _⟩
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    rw [← ofAdd_add]
    congr 1
    change (((Multiplicative.toAdd (x.1.1 _) + Multiplicative.toAdd (y.1.1 _)).val / dU U : ℕ) :
      ZMod n) = _
    rw [ZMod.val_add, ha, hb, mul_pn_coe, ← mul_add, Nat.mul_mod_mul_left,
      Nat.mul_div_cancel_left _ (dU U).pos, Nat.mul_div_cancel_left _ (dU U).pos,
      Nat.mul_div_cancel_left _ (dU U).pos, ZMod.natCast_mod, Nat.cast_add]

theorem psiU_t (n : ℕ) [NeZero n] : psiU U n (tU U) = Multiplicative.ofAdd 1 := by
  change Multiplicative.ofAdd (((Multiplicative.toAdd
    ((tau ^ (dU U : ℕ)).1 (dU U * pn n))).val / dU U : ℕ) : ZMod n) = _
  rw [tau_pow_apply, toAdd_ofAdd, ZMod.val_natCast, mul_pn_coe]
  congr 1
  rcases Nat.lt_or_ge 1 n with hn | hn
  · rw [Nat.mod_eq_of_lt (by simp; nlinarith [(dU U).pos]), Nat.div_self (dU U).pos,
      Nat.cast_one]
  · obtain rfl : n = 1 := le_antisymm hn (NeZero.pos n)
    try exact Subsingleton.elim _ _

theorem isLocallyConstant_psiU (n : ℕ) [NeZero n] : IsLocallyConstant (psiU U n) :=
  ((IsLocallyConstant.iff_continuous _).2 ((continuous_apply (dU U * pn n)).comp
    (continuous_subtype_val.comp continuous_subtype_val))).comp
      fun a : Cyc (dU U * pn n) =>
        Multiplicative.ofAdd (((Multiplicative.toAdd a).val / dU U : ℕ) : ZMod n)

instance : CompactSpace U := isCompact_iff_compactSpace.1 U.isClosed.isCompact

/-- A continuous function on `U²` with discrete values depends only on a congruence class. -/
theorem exists_level_fun {X : Type} [TopologicalSpace X] [DiscreteTopology X]
    (h : C(Fin 2 → U, X)) :
    ∃ N : ℕ+, ∀ g g' : Fin 2 → U, (∀ i, (g i).1.1 N = (g' i).1.1 N) → h g = h g' := by
  classical
  have hloc : ∀ k : Fin 2 → U, ∃ Nk : ℕ+, ∀ g : Fin 2 → U,
      (∀ i, (g i).1.1 Nk = (k i).1.1 Nk) → h g = h k := by
    intro k
    have hS : h ⁻¹' {h k} ∈ 𝓝 k :=
      h.continuous.continuousAt.preimage_mem_nhds ((isOpen_discrete _).mem_nhds rfl)
    rw [nhds_pi, Filter.mem_pi] at hS
    obtain ⟨I, -, tt, htt, hsub⟩ := hS
    have : ∀ i, ∃ Ni : ℕ+, ∀ y : U, y.1.1 Ni = (k i).1.1 Ni → y ∈ tt i := by
      intro i
      have := htt i
      rw [mem_nhds_subtype] at this
      obtain ⟨u, hu, hsu⟩ := this
      obtain ⟨Ni, hNi⟩ := exists_level_nhds (k i).1 hu
      exact ⟨Ni, fun y hy => hsu (hNi y.1 hy)⟩
    choose Ni hNi using this
    refine ⟨Ni 0 * Ni 1, fun g hg => hsub fun i _ => hNi i (g i) (zhat_eq_of_dvd ?_ (hg i))⟩
    rw [PNat.mul_coe]
    fin_cases i
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
  choose Nk hNk using hloc
  let O : (Fin 2 → U) → Set (Fin 2 → U) := fun k => {g | ∀ i, (g i).1.1 (Nk k) = (k i).1.1 (Nk k)}
  have hO : ∀ k, O k ∈ 𝓝 k := fun k => by
    have hc : Continuous fun g : Fin 2 → U => fun i => (g i).1.1 (Nk k) :=
      continuous_pi fun i => (continuous_apply _).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_apply i)))
    have hOk : O k = (fun g : Fin 2 → U => fun i => (g i).1.1 (Nk k)) ⁻¹'
        {fun i => (k i).1.1 (Nk k)} := by
      ext g
      simp [O, funext_iff]
    rw [hOk]
    exact ((isOpen_discrete _).preimage hc).mem_nhds rfl
  obtain ⟨T, hT⟩ := CompactSpace.elim_nhds_subcover O hO
  refine ⟨⟨∏ k ∈ T, (Nk k : ℕ), Finset.prod_pos fun k _ => (Nk k).pos⟩, fun g g' hg => ?_⟩
  have hmem : g ∈ ⋃ k ∈ T, O k := by rw [hT]; trivial
  obtain ⟨k, hk, hgk⟩ := Set.mem_iUnion₂.1 hmem
  have hdvd : (Nk k : ℕ) ∣ ∏ k ∈ T, (Nk k : ℕ) := Finset.dvd_prod_of_mem _ hk
  have hg'k : ∀ i, (g' i).1.1 (Nk k) = (k i).1.1 (Nk k) := fun i =>
    (zhat_eq_of_dvd (n := ⟨_, Finset.prod_pos fun k _ => (Nk k).pos⟩) hdvd (hg i)).symm.trans
      (hgk i)
  rw [hNk k g hgk, hNk k g' hg'k]

theorem hasLevels_open : HasLevels U (tU U) := by
  intro X _ _ h m hm
  obtain ⟨N, hN⟩ := exists_level_fun U h
  haveI : NeZero ((N : ℕ) * m) := ⟨(Nat.mul_pos N.pos hm).ne'⟩
  refine ⟨N * m, Nat.mul_pos N.pos hm, dvd_mul_left _ _, psiU U (N * m),
    isLocallyConstant_psiU U _, psiU_t U _, fun g g' hg => hN g g' fun i => ?_⟩
  set K : ℕ+ := dU U * pn ((N : ℕ) * m) with hK
  have hq : ∀ x : U, (Multiplicative.toAdd (x.1.1 K)).val / dU U < (N : ℕ) * m := fun x => by
    rw [Nat.div_lt_iff_lt_mul (dU U).pos, mul_comm]
    exact (ZMod.val_lt (Multiplicative.toAdd (x.1.1 K))).trans_eq (mul_pn_coe _ _)
  have h0 : (((Multiplicative.toAdd ((g i).1.1 K)).val / dU U : ℕ) : ZMod ((N : ℕ) * m)) =
      (((Multiplicative.toAdd ((g' i).1.1 K)).val / dU U : ℕ) : ZMod ((N : ℕ) * m)) :=
    congrArg Multiplicative.toAdd (hg i)
  have h1 := congrArg ZMod.val h0
  rw [ZMod.val_cast_of_lt (hq _), ZMod.val_cast_of_lt (hq _)] at h1
  have hd : ∀ x : U, (dU U : ℕ) ∣ (Multiplicative.toAdd (x.1.1 K)).val := fun x =>
    dvd_val U x ⟨_, mul_pn_coe _ _⟩
  have h2 : (Multiplicative.toAdd ((g i).1.1 K)).val =
      (Multiplicative.toAdd ((g' i).1.1 K)).val := by
    rw [← Nat.div_mul_cancel (hd (g i)), ← Nat.div_mul_cancel (hd (g' i)), h1]
  have h3 : (g i).1.1 K = (g' i).1.1 K := ZMod.val_injective _ h2
  exact zhat_eq_of_dvd ⟨dU U * m, by rw [hK, mul_pn_coe]; ring⟩ h3

/-- `ℤ` with the trivial action of `Ẑ`, a discrete `Ẑ`-module. -/
def trivZh : DiscreteRep ℤ zhatS :=
  ⟨Rep.trivial ℤ zhatS ℤ, by
    let _ : TopologicalSpace (Rep.trivial ℤ zhatS ℤ) := ⊥
    exact continuous_snd⟩

/-- The identification of the restricted module with `ℤ`. -/
def eResZh (U : Subgroup zhatS) : (trivZh.res U).obj ≃+ ℤ := AddEquiv.refl ℤ

theorem triv_resZh (U : Subgroup zhatS) (g : U) (a : (trivZh.res U).obj) :
    (trivZh.res U).obj.ρ g a = a := rfl

end Zhat

/-- For an open `U = dẐ`
(`d = (Ẑ : U)`, generator `t_U = d`), `H¹(U, ℤ) = 0` and `inv_U : H²(U, ℤ) ≅ ℚ/ℤ` sends the class
of a cocycle `z` to `(1/P) ∑_{i < P} z(t_Uⁱ, t_U)`, `P` any period. -/
noncomputable def classFormationZhat : ClassFormation zhatS trivZh where
  inv U := AddEquiv.ofBijective
    (invL (trivZh.res (U : Subgroup zhatS)) (eResZh U) (triv_resZh U) (tU U) (hasLevels_open U))
    ⟨invL_injective _ _ _ _ _, invL_surjective _ _ _ _ _⟩
  subsingleton_h1 U :=
    subsingleton_cohomology_one_L _ (eResZh U) (triv_resZh U) (tU U) (hasLevels_open U)
  inv_res U V h x := by
    have hmul := Subgroup.relIndex_mul_index h
    have hr : 0 < (V : Subgroup zhatS).relIndex U := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, zero_mul] at hmul
      exact index_ne_zero_open V hmul.symm
    refine invL_cohomologyMap _ _ _ _ _ _ _ _ _ _ _ _ _ hr ?_ (fun _ => rfl) x
    refine Subtype.ext ?_
    change tau ^ ((V : Subgroup zhatS).index) = (tau ^ (U : Subgroup zhatS).index) ^ _
    rw [← pow_mul, ← hmul, mul_comm]

section FundamentalClass

/-- For a cochain map `Φ` which in degree `2` is `z ↦ φ₀ ∘ z ∘ f₀²`, from a group `{1, σ}` of order
`2` to a procyclic `(Γ'', t'')` with `f₀ t'' = σ`, the invariants agree: `inv ∘ Φ_* = inv₂`. -/
theorem invK_homologyMap_eq_invTwoK {Γ Γ'' : Type} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [Group Γ''] [TopologicalSpace Γ''] [IsTopologicalGroup Γ'']
    (A : Rep ℤ Γ) [TopologicalSpace A] [DiscreteTopology A] [IsTopologicalAddGroup A]
    (hA : Continuous fun p : Γ × A => A.ρ p.1 p.2) (σ : Γ) (e : A ≃+ ℤ) (hσ : σ * σ = 1)
    (htriv : ∀ g (a : A), A.ρ g a = a)
    (A'' : Rep ℤ Γ'') [TopologicalSpace A''] [DiscreteTopology A''] [IsTopologicalAddGroup A'']
    (hA'' : Continuous fun p : Γ'' × A'' => A''.ρ p.1 p.2) (e'' : A'' ≃+ ℤ)
    (htriv'' : ∀ g (a : A''), A''.ρ g a = a) (t'' : Γ'') (hL'' : HasLevels Γ'' t'')
    (Φ : ContinuousCohomology.inhomogeneousCochains A hA ⟶
      ContinuousCohomology.inhomogeneousCochains A'' hA'')
    (f₀ : Γ'' →* Γ) (φ₀ : A → A'')
    (hΦ : ∀ w g, toC A'' hA'' ((Φ.f 2).hom w) g = φ₀ (toC A hA w (⇑f₀ ∘ g)))
    (hft : f₀ t'' = σ) (hφe : ∀ a, e'' (φ₀ a) = e a)
    (x : (ContinuousCohomology.inhomogeneousCochains A hA).homology 2) :
    (invK A'' hA'' e'' htriv'' t'' hL'').hom ((HomologicalComplex.homologyMap Φ 2).hom x) =
      (invTwoK A hA σ e hσ htriv).hom x := by
  obtain ⟨c, rfl⟩ := surjective_homologyπ A hA x
  have h1 := congr($(HomologicalComplex.homologyπ_naturality Φ 2).hom c)
  have h2 := congr($(HomologicalComplex.cyclesMap_i Φ 2).hom c)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2
  rw [h1, invK_π, invTwoK_π, h2, cochainInv_apply]
  set z := toC A hA (((ContinuousCohomology.inhomogeneousCochains A hA).iCycles 2).hom c)
  set z' := toC A'' hA'' ((Φ.f 2).hom
    (((ContinuousCohomology.inhomogeneousCochains A hA).iCycles 2).hom c)) with hz'
  have hval : ∀ a b : Γ'', e'' (z' ![a, b]) = e (z ![f₀ a, f₀ b]) := fun a b => by
    rw [hz', hΦ, hφe]
    congr 2
    funext i
    fin_cases i <;> rfl
  have hσσ : ∀ i, f₀ (t'' ^ (i + 2)) = f₀ (t'' ^ i) := fun i => by
    rw [pow_add, map_mul, map_pow f₀ t'' 2, hft, pow_two, hσ, mul_one]
  have hP : IsPer t'' z' 2 := ⟨two_pos, fun i => e''.injective (by rw [hval, hval, hσσ])⟩
  rw [cochainInvZ_eq hL'' hP, avgQ]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hval, pow_zero, pow_one, map_one,
    hft]
  congr 1
  push_cast
  ring

/-- The same on discrete modules, for a composite `Γ'' → Γ' → Γ` of two maps on cohomology. -/
theorem invL_cohomologyMap_comp_eq_invTwo {Γ Γ' Γ'' : Type} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [Group Γ'] [TopologicalSpace Γ'] [IsTopologicalGroup Γ']
    [Group Γ''] [TopologicalSpace Γ''] [IsTopologicalGroup Γ'']
    (A : DiscreteRep ℤ Γ) (σ : Γ) (e : A.obj ≃+ ℤ) (hσ : σ * σ = 1)
    (htriv : ∀ g (a : A.obj), A.obj.ρ g a = a) (A' : DiscreteRep ℤ Γ')
    (A'' : DiscreteRep ℤ Γ'') (e'' : A''.obj ≃+ ℤ)
    (htriv'' : ∀ g (a : A''.obj), A''.obj.ρ g a = a) (t'' : Γ'') (hL'' : HasLevels Γ'' t'')
    (f : Γ' →ₜ* Γ) (φ : Rep.res f.toMonoidHom A.obj ⟶ A'.obj) (g : Γ'' →ₜ* Γ')
    (ψ : Rep.res g.toMonoidHom A'.obj ⟶ A''.obj) (hft : f (g t'') = σ)
    (hφe : ∀ a, e'' (ψ.hom (φ.hom a)) = e a) (x : A.cohomology 2) :
    invL A'' e'' htriv'' t'' hL'' ((DiscreteRep.cohomologyMap g ψ 2).hom
      ((DiscreteRep.cohomologyMap f φ 2).hom x)) = invTwo A σ e hσ htriv x := by
  letI : TopologicalSpace A.obj := ⊥
  haveI : DiscreteTopology A.obj := ⟨rfl⟩
  letI : TopologicalSpace A'.obj := ⊥
  haveI : DiscreteTopology A'.obj := ⟨rfl⟩
  letI : TopologicalSpace A''.obj := ⊥
  haveI : DiscreteTopology A''.obj := ⟨rfl⟩
  have h := invK_homologyMap_eq_invTwoK A.obj A.property σ e hσ htriv A''.obj A''.property e''
    htriv'' t'' hL''
    (ContinuousCohomology.inhomogeneousCochainsMap A'.obj A'.property A.property f φ
      continuous_of_discreteTopology ≫
    ContinuousCohomology.inhomogeneousCochainsMap A''.obj A''.property A'.property g ψ
      continuous_of_discreteTopology)
    (f.toMonoidHom.comp g.toMonoidHom) (fun a => ψ.hom (φ.hom a)) (fun _ _ => rfl) hft hφe x
  rw [HomologicalComplex.homologyMap_comp] at h
  exact h

/-- The open subgroup `2Ẑ = ker(Ẑ → ℤ/2)` of `Ẑ`. -/
def twoZhat : OpenSubgroup zhatS where
  toSubgroup := (psiZ 2).ker
  isOpen' := by
    change IsOpen ((fun x : zhatS => x.1 2) ⁻¹' {1})
    exact (isOpen_discrete _).preimage ((continuous_apply 2).comp continuous_subtype_val)

instance : ((twoZhat : OpenSubgroup zhatS) : Subgroup zhatS).Normal :=
  inferInstanceAs (psiZ 2).ker.Normal

theorem mem_twoZhat (x : zhatS) : x ∈ (twoZhat : Subgroup zhatS) ↔ x.1 2 = 1 := Iff.rfl

theorem index_twoZhat : (twoZhat : Subgroup zhatS).index = 2 := by
  have hsurj : Function.Surjective (psiZ 2) := fun a => ⟨tau ^ (Multiplicative.toAdd a).val,
    by rw [psiZ_apply, tau_pow_apply, ZMod.natCast_zmod_val]; rfl⟩
  change (psiZ 2).ker.index = 2
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hsurj, Subgroup.card_top]
  exact Nat.card_zmod _

/-- The generator `σ = τ mod 2Ẑ` of `Ẑ/2Ẑ`. -/
def sigTwo : zhatS ⧸ (twoZhat : Subgroup zhatS) := (tau : zhatS)

theorem tau_notMem_twoZhat : tau ∉ (twoZhat : Subgroup zhatS) := by
  rw [mem_twoZhat]
  decide

theorem sigTwo_mul_sigTwo : sigTwo * sigTwo = 1 := by
  rw [sigTwo, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff, ← pow_two, mem_twoZhat,
    tau_pow_apply]
  decide

theorem sigTwo_ne_one : sigTwo ≠ 1 := by
  rw [sigTwo, Ne, QuotientGroup.eq_one_iff]
  exact tau_notMem_twoZhat

theorem eq_one_or_eq_sigTwo (q : zhatS ⧸ (twoZhat : Subgroup zhatS)) : q = 1 ∨ q = sigTwo := by
  induction q using QuotientGroup.induction_on with
  | H x =>
  rcases (show ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1 by decide)
    (x.1 2) with h | h
  · left
    rw [QuotientGroup.eq_one_iff, mem_twoZhat]
    exact h
  · right
    rw [sigTwo, QuotientGroup.eq, mem_twoZhat]
    change (x.1 2)⁻¹ * tau.1 2 = 1
    rw [h]
    decide

/-- `C^U = ℤ` for `U = 2Ẑ` (the action on `ℤ` is trivial). -/
def eInvTwo : (trivZh.quotientToInvariants (twoZhat : Subgroup zhatS)).obj ≃+ ℤ where
  toFun a := a.1
  invFun n := ⟨n, fun _ => rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem triv_invTwo (q : zhatS ⧸ (twoZhat : Subgroup zhatS))
    (a : (trivZh.quotientToInvariants (twoZhat : Subgroup zhatS)).obj) :
    (trivZh.quotientToInvariants (twoZhat : Subgroup zhatS)).obj.ρ q a = a := by
  induction q using QuotientGroup.induction_on with
  | H x => rfl

/-- `(Ẑ : ⊤) = 1`. -/
theorem dU_top : (dU (⊤ : OpenSubgroup zhatS) : ℕ) = 1 := by
  change (⊤ : Subgroup zhatS).index = 1
  exact Subgroup.index_top

/-- **The choice branch is taken** for `(Ẑ, ℤ)` and `U = 2Ẑ` (index `2`): some
`u ∈ H²(Ẑ/2Ẑ, ℤ)` has `inv_Ẑ (Inf u) = 1/2`. -/
theorem exists_invTop_inflation_twoZhat :
    ∃ u, classFormationZhat.invTop ((trivZh.inflation (twoZhat : Subgroup zhatS) 2).hom u) =
      (((1 / 2 : ℚ)) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) := by
  obtain ⟨u, hu⟩ := exists_invTwo_eq_half (trivZh.quotientToInvariants (twoZhat : Subgroup zhatS))
    sigTwo eInvTwo sigTwo_mul_sigTwo triv_invTwo eq_one_or_eq_sigTwo sigTwo_ne_one
  refine ⟨u, ?_⟩
  rw [← hu]
  refine invL_cohomologyMap_comp_eq_invTwo _ sigTwo eInvTwo sigTwo_mul_sigTwo triv_invTwo trivZh
    _ (eResZh _) (triv_resZh _) (tU ⊤) (hasLevels_open ⊤) _ _ _ _ ?_ (fun _ => rfl) u
  change ((tau ^ (dU (⊤ : OpenSubgroup zhatS) : ℕ) : zhatS) :
    zhatS ⧸ (twoZhat : Subgroup zhatS)) = sigTwo
  rw [dU_top, pow_one]
  rfl

/-- **The fundamental class of `Ẑ/2Ẑ`, unconditionally**: `inv_Ẑ (Inf u_{Ẑ/2Ẑ}) = 1/(Ẑ : 2Ẑ)`. -/
theorem invTop_inflation_fundamentalClass_twoZhat :
    classFormationZhat.invTop ((trivZh.inflation (twoZhat : Subgroup zhatS) 2).hom
      (classFormationZhat.fundamentalClass twoZhat)) =
      ((((twoZhat : Subgroup zhatS).index : ℚ)⁻¹ : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) := by
  refine ClassFormation.invTop_inflation_fundamentalClass classFormationZhat twoZhat ?_
  obtain ⟨u, hu⟩ := exists_invTop_inflation_twoZhat
  exact ⟨u, by rw [hu, index_twoZhat]; norm_num⟩

/-- **The fundamental class of `Ẑ/2Ẑ` is nonzero**, with no hypothesis. -/
theorem fundamentalClass_twoZhat_ne_zero : classFormationZhat.fundamentalClass twoZhat ≠ 0 := by
  refine ClassFormation.fundamentalClass_ne_zero classFormationZhat twoZhat ?_
    (by rw [index_twoZhat]; norm_num)
  obtain ⟨u, hu⟩ := exists_invTop_inflation_twoZhat
  exact ⟨u, by rw [hu, index_twoZhat]; norm_num⟩

end FundamentalClass

/-- **Milne ADT Example 1.6(a)**: `(Ẑ, ℤ)`, `ℤ` with the trivial action, is a class
formation. -/
theorem nonempty_classFormation_zhat : Nonempty (ClassFormation zhatS trivZh) :=
  ⟨classFormationZhat⟩

end ClassFormationModel

namespace ClassFormationSanity

/-- Test of the class formation (stated, not proved), Milne ADT Example 1.6(b): for `K` a
nonarchimedean local field and `K^s` a separable closure, `(Gal(K^s/K), (K^s)^×)` is a class
formation. -/
def NonemptyOfLocalField : Prop :=
  ∀ (K Ks : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field Ks] [Algebra K Ks] [IsSepClosure K Ks] (h : (Rep.ofAlgebraAutOnUnits K Ks).IsDiscrete),
    Nonempty (ClassFormation (Ks ≃ₐ[K] Ks) ⟨Rep.ofAlgebraAutOnUnits K Ks, h⟩)

end ClassFormationSanity

