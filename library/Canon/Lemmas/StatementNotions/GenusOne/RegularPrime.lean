/-
Regular points of the torus near a point of the `l`-centre at which the root vectors vanish.
-/
import Canon.Lemmas.QuantumGroup.DCK.LCenterBasis
import Canon.Lemmas.QuantumGroup.DCK.LatticeRank
import Canon.Lemmas.StatementNotions.GenusOne.RegularFibre
import Canon.Lemmas.StatementNotions.GenusOne.TorusReflections
import Mathlib.RingTheory.Ideal.GoingDown

/-!
# Modules of the smallest dimension near a point of the torus

Let `R` be a flat local ring over the `l`-centre of the specialised form, whose closed point lies
over a point at which the `l`-th powers of the root vectors vanish: a point of the torus.  The
generic point of the torus is regular, and a point of `R` lies over it.  So modules of dimension
`l ^ N` over an extension of `R` are absolutely simple, where `N` is the number of positive roots.

## Main results

* `StatementNotions.GenusOne.exists_isPrime_of_flat`: the point over the generic point of the torus.
* `StatementNotions.GenusOne.span_range_eq_top_of_flat`: the modules.
* `StatementNotions.GenusOne.pow_length_le_finrank_of_flat`: there are no smaller ones.
-/

noncomputable section

open AddMonoidAlgebra IsLocalRing LeadingExponent Module QuantumGroup QuantumGroup.Uq
open QuantumGroup.Uq.latticeSpecialization
open scoped TensorProduct

universe u

namespace StatementNotions.GenusOne

/-- The restriction of functions on an affine space times a torus to the torus. -/
private theorem exists_restriction (k Λ : Type*) [Field k] [AddCommGroup Λ] (m : ℕ) :
    ∃ π : AddMonoidAlgebra k ((Fin m → ℕ) × Λ × (Fin m → ℕ)) →ₐ[k] AddMonoidAlgebra k Λ,
      (∀ a x b t, π (single (a, x, b) t) = if a = 0 ∧ b = 0 then single x t else 0) ∧
      RingHom.ker π ≤ Ideal.span {f | ∃ r, f = single (Pi.single r 1, 0, 0) 1 ∨
        f = single (0, 0, Pi.single r 1) 1} := by
  let π : AddMonoidAlgebra k ((Fin m → ℕ) × Λ × (Fin m → ℕ)) →ₐ[k] AddMonoidAlgebra k Λ :=
    AddMonoidAlgebra.lift k _ _
      { toFun := fun p => if p.toAdd.1 = 0 ∧ p.toAdd.2.2 = 0 then single p.toAdd.2.1 1 else 0
        map_one' := by simp [one_def]
        map_mul' := fun p q => by
          simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, add_eq_zero]
          by_cases h : p.toAdd.1 = 0 ∧ p.toAdd.2.2 = 0
          · by_cases h' : q.toAdd.1 = 0 ∧ q.toAdd.2.2 = 0
            · simp [h, h', single_mul_single]
            · rw [if_neg fun h0 => h' ⟨h0.1.2, h0.2.2⟩, if_neg h', mul_zero]
          · rw [if_neg fun h0 => h ⟨h0.1.1, h0.2.1⟩, if_neg h, zero_mul] }
  have hπ (a x b t) : π (single (a, x, b) t) = if a = 0 ∧ b = 0 then single x t else 0 := by
    refine (AddMonoidAlgebra.lift_single _ _ _).trans ?_
    change t • (if a = 0 ∧ b = 0 then single x 1 else 0) = _
    split_ifs <;> simp
  have hsub {a : Fin m → ℕ} {r} (hr : a r ≠ 0) : Pi.single r 1 + (a - Pi.single r 1) = a :=
    funext fun s => by
      obtain rfl | hs := eq_or_ne s r
      · rw [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · rw [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hs]
        omega
  let ι : AddMonoidAlgebra k Λ →+ AddMonoidAlgebra k ((Fin m → ℕ) × Λ × (Fin m → ℕ)) :=
    (AddMonoidAlgebra.mapDomainAlgHom k k ((AddMonoidHom.inr (Fin m → ℕ) (Λ × (Fin m → ℕ))).comp
      (AddMonoidHom.inl Λ (Fin m → ℕ))) : _ →+ _)
  refine ⟨π, hπ, fun f hf => ?_⟩
  suffices h : ∀ f, f - ι (π f) ∈ Ideal.span {f | ∃ r, f = single (Pi.single r 1, 0, 0) 1 ∨
      f = single (0, 0, Pi.single r 1) 1} by
    have h1 := h f
    rwa [RingHom.mem_ker.1 hf, map_zero, sub_zero] at h1
  intro f
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem hf hg
  | single p t =>
    obtain ⟨a, x, b⟩ := p
    rw [hπ]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      have : ι (single x t) = single (0, x, 0) t := by simp [ι]
      rw [this, sub_self]
      exact zero_mem _
    · rw [map_zero, sub_zero, ← one_mul t]
      by_cases ha : a = 0
      · obtain ⟨r, hr⟩ := Function.ne_iff.1 fun hb => h ⟨ha, hb⟩
        rw [← hsub hr, show (a, x, Pi.single r 1 + (b - Pi.single r 1)) =
          (0, 0, Pi.single r 1) + (a, x, b - Pi.single r 1) by simp, ← single_mul_single]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨r, .inr rfl⟩)
      · obtain ⟨r, hr⟩ := Function.ne_iff.1 ha
        rw [← hsub hr, show (Pi.single r 1 + (a - Pi.single r 1), x, b) =
          (Pi.single r 1, 0, 0) + (a - Pi.single r 1, x, b) by simp, ← single_mul_single]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨r, .inl rfl⟩)

variable {I M k : Type*} [Fintype I] [DecidableEq I] [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] [Field k] {C : CartanDatum I} {D : LatticeDatum C M} {ζ : kˣ} {l : ℕ}
  {w : List I} (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
  (hζ : IsPrimitiveRoot (ζ : k) l) (hg : IsGoodValue C ζ) (hw : C.IsLongestWord w)
  (hD : Function.Injective (rootSum D)) {Z : Type*} [CommRing Z] [Algebra k Z]
  [Algebra Z (latticeSpecialization k D ζ)] [IsScalarTower k Z (latticeSpecialization k D ζ)]
  (hZ : Function.Injective (algebraMap Z (latticeSpecialization k D ζ)))
  (hZ' : ∀ x, x ∈ (algebraMap Z (latticeSpecialization k D ζ)).range ↔
    x ∈ Submodule.span k (Set.range fun p => monomial D hC hg hw (l • p)))

include hl hodd hd hζ hD hZ hZ'

/-- **A point over the generic point of the torus.** The closed point of a flat local ring `R` over
the `l`-centre lies over a point at which the root vectors vanish.  Then they vanish at a point `ξ`
of `R` at which no root is `± 1`. -/
theorem exists_isPrime_of_flat {R : Type*} [CommRing R] [IsLocalRing R] [Algebra Z R]
    [Module.Flat Z R]
    (hE : ∀ z r, algebraMap Z (latticeSpecialization k D ζ) z =
      ofRootLattice D (deConciniKacSpecialization.posRootVector k C ζ w r) ^ l →
        algebraMap Z R z ∈ maximalIdeal R)
    (hF : ∀ z r, algebraMap Z (latticeSpecialization k D ζ) z =
      ofRootLattice D (deConciniKacSpecialization.negRootVector k C ζ w r) ^ l →
        algebraMap Z R z ∈ maximalIdeal R) :
    ∃ ξ : Ideal R, ξ.IsPrime ∧
      (∀ r, ∃ z, algebraMap Z R z ∈ ξ ∧ algebraMap Z (latticeSpecialization k D ζ) z =
        ofRootLattice D (deConciniKacSpecialization.posRootVector k C ζ w r) ^ l) ∧
      (∀ r, ∃ z, algebraMap Z R z ∈ ξ ∧ algebraMap Z (latticeSpecialization k D ζ) z =
        ofRootLattice D (deConciniKacSpecialization.negRootVector k C ζ w r) ^ l) ∧
      ∀ μ, ∃ z, algebraMap Z (latticeSpecialization k D ζ) z =
        ofRootLattice D (deConciniKacSpecialization.K k C ζ μ) ^ l ∧
        (μ ≠ 0 → algebraMap Z R z ^ 2 - 1 ∉ ξ) := by
  have : NeZero l := ⟨by omega⟩
  let U := latticeSpecialization k D ζ
  let β := Module.Free.chooseBasis ℤ M
  obtain ⟨b, hb⟩ := exists_basis_monomial (R := D) hC hg hw hD
  have hlat := isCentralLattice_monomial hC hl hodd hd hζ hg hw β hD b hb
  obtain ⟨π, hπ, hker⟩ := exists_restriction k M w.length
  -- the coordinates of the `l`-centre
  have hφ (z : Z) : ∃ f, hlat.latticeHom f = algebraMap Z U z := by
    have h := (hZ' _).1 ⟨z, rfl⟩
    rwa [← hb, ← hlat.range_latticeHom, Subalgebra.mem_toSubmodule] at h
  have hφ' (f) : ∃ z : Z, algebraMap Z U z = hlat.latticeHom f := by
    refine (hZ' _).2 ?_
    rw [← hb, ← hlat.range_latticeHom, Subalgebra.mem_toSubmodule]
    exact ⟨f, rfl⟩
  choose φ hφ using hφ
  let e : Z →ₐ[k] AddMonoidAlgebra k ((Fin w.length → ℕ) × M × (Fin w.length → ℕ)) :=
    { toFun := φ
      map_one' := hlat.latticeHom_injective (by rw [hφ, map_one, map_one])
      map_mul' := fun x y => hlat.latticeHom_injective (by rw [hφ, map_mul, map_mul, hφ, hφ])
      map_zero' := hlat.latticeHom_injective (by rw [hφ, map_zero, map_zero])
      map_add' := fun x y => hlat.latticeHom_injective (by rw [hφ, map_add, map_add, hφ, hφ])
      commutes' := fun a => hlat.latticeHom_injective (by
        rw [hφ, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]) }
  let E := AlgEquiv.ofBijective e ⟨fun x y hxy => hZ (by
    rw [← hφ, ← hφ]
    exact congrArg hlat.latticeHom hxy), fun f => (hφ' f).imp fun z hz =>
      hlat.latticeHom_injective ((hφ z).trans hz)⟩
  have hE' (p) : algebraMap Z U (E.symm (single p 1)) = monomial D hC hg hw (l • p) := by
    refine (hφ _).symm.trans ((congrArg hlat.latticeHom (E.apply_symm_apply _)).trans ?_)
    rw [hlat.latticeHom_single, one_smul, hb]
  have hpos (r) : algebraMap Z U (E.symm (single (0, 0, Pi.single r 1) 1)) =
      ofRootLattice D (deConciniKacSpecialization.posRootVector k C ζ w r) ^ l := by
    rw [hE', ← map_pow, ← specMonomial_single_pos hC hg hw, ofRootLattice_specMonomial, map_zero]
    simp [← Pi.single_smul]
  choose c hc hc' using exists_negRootVector_eq_smul (k := k) hC hg w
  have hneg (r) : algebraMap Z U (c r ^ l • E.symm (single (Pi.single r 1, 0, 0) 1)) =
      ofRootLattice D (deConciniKacSpecialization.negRootVector k C ζ w r) ^ l := by
    have h : algebraMap Z U (E.symm (single (Pi.single r 1, 0, 0) 1)) = ofRootLattice D
        (chevalleySpec k C ζ (deConciniKacSpecialization.posRootVector k C ζ w r)) ^ l := by
      rw [hE', ← map_pow, ← specMonomial_single_neg hC hg hw, ofRootLattice_specMonomial, map_zero]
      simp [← Pi.single_smul]
    rw [hc', map_smul (latticeSpecialization.ofRootLattice D), smul_pow, ← h, Algebra.smul_def,
      map_mul, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
  have htor (μ) : algebraMap Z U (E.symm (single (0, rootSum D μ, 0) 1)) =
      ofRootLattice D (deConciniKacSpecialization.K k C ζ μ) ^ l := by
    have h (n : ℕ) : K k D ζ (rootSum D μ) ^ n = K k D ζ (rootSum D (n • μ)) := by
      induction n with
      | zero => rw [pow_zero, zero_smul, map_zero, latticeSpecialization.K_zero]
      | succ n ih => rw [pow_succ, ih, latticeSpecialization.K_mul_K, ← map_add, succ_nsmul]
    rw [hE', latticeSpecialization.ofRootLattice_K, h, ← latticeSpecialization.ofRootLattice_K,
      ← specMonomial_torus hC hg hw, ofRootLattice_specMonomial]
    simp
  -- the functions that vanish on the torus
  have : IsDomain (AddMonoidAlgebra k M) := torusGerm.isDomain_addMonoidAlgebra
  let q : Ideal Z := RingHom.ker (π.comp e)
  have hq : q.IsPrime := RingHom.ker_isPrime _
  have hqE (f) : E.symm f ∈ q ↔ π f = 0 := by
    rw [RingHom.mem_ker]
    exact iff_of_eq (congrArg (π · = 0) (E.apply_symm_apply f))
  have hqm : q ≤ (maximalIdeal R).under Z := fun z hz => by
    obtain ⟨f, rfl⟩ := E.symm.surjective z
    refine (Ideal.span_le (I := ((maximalIdeal R).under Z).comap E.symm)).2 ?_
      (hker ((hqE f).1 hz))
    rintro _ ⟨r, rfl | rfl⟩
    · have h := hF _ r (hneg r)
      rw [Algebra.smul_def, map_mul, Ideal.unit_mul_mem_iff_mem] at h
      · exact h
      · exact ((IsUnit.mk0 _ (pow_ne_zero l (hc r))).map (algebraMap k Z)).map _
    · exact hE _ r (hpos r)
  obtain ⟨ξ, -, hξ, hξ'⟩ := Ideal.exists_ideal_le_liesOver_of_le (maximalIdeal R) hqm
  have hξq (z : Z) : algebraMap Z R z ∈ ξ ↔ z ∈ q := by
    rw [hξ'.over]
    rfl
  refine ⟨ξ, hξ, fun r => ⟨_, (hξq _).2 ((hqE _).2 ?_), hpos r⟩, fun r => ⟨_, (hξq _).2
    (Submodule.smul_of_tower_mem q (c r ^ l) ((hqE _).2 ?_)), hneg r⟩, fun μ =>
      ⟨_, htor μ, fun hμ h => hμ ?_⟩⟩
  · rw [hπ, if_neg]
    simp
  · rw [hπ, if_neg]
    simp
  · rw [← map_pow, ← map_one (algebraMap Z R), ← map_sub, hξq, ← map_pow, ← map_one E.symm,
      ← map_sub, hqE, map_sub, map_pow, hπ, map_one, sub_eq_zero, if_pos ⟨rfl, rfl⟩, single_pow,
      one_pow, one_def, single_left_inj one_ne_zero, ← natCast_zsmul, smul_eq_zero] at h
    exact hD ((h.resolve_left (by norm_num)).trans (map_zero _).symm)

/-- The data of `span_range_eq_top_of_regular` at this point. -/
private theorem exists_regular_of_flat {R F : Type*} [CommRing R] [IsLocalRing R] [Algebra k R]
    [Algebra Z R] [IsScalarTower k Z R] [Module.Flat Z R]
    (hE : ∀ z r, algebraMap Z (latticeSpecialization k D ζ) z =
      ofRootLattice D (deConciniKacSpecialization.posRootVector k C ζ w r) ^ l →
        algebraMap Z R z ∈ maximalIdeal R)
    (hF : ∀ z r, algebraMap Z (latticeSpecialization k D ζ) z =
      ofRootLattice D (deConciniKacSpecialization.negRootVector k C ζ w r) ^ l →
        algebraMap Z R z ∈ maximalIdeal R)
    [Ring F] [Algebra R F] [Algebra k F] [IsScalarTower k R F]
    (p : R ⊗[Z] latticeSpecialization k D ζ →ₐ[R] F) :
    ∃ (u : deConciniKacSpecialization k C ζ →ₐ[k] F) (ξ : Ideal R) (z : (I →₀ ℤ) → R), ξ.IsPrime ∧
      (∀ r, ∃ a ∈ ξ, algebraMap R F a =
        u (deConciniKacSpecialization.posRootVector k C ζ w r ^ l)) ∧
      (∀ r, ∃ a ∈ ξ, algebraMap R F a =
        u (deConciniKacSpecialization.negRootVector k C ζ w r ^ l)) ∧
      (∀ μ, algebraMap R F (z μ) = u (deConciniKacSpecialization.K k C ζ μ ^ l)) ∧
      ∀ r, z (C.wordRoot w r) ^ 2 - 1 ∉ ξ := by
  obtain ⟨ξ, hξ, h1, h2, h3⟩ :=
    exists_isPrime_of_flat hC hl hodd hd hζ hg hw hD hZ hZ' hE hF
  have h (z : Z) (x) (hz : algebraMap Z (latticeSpecialization k D ζ) z = x) :
      algebraMap R F (algebraMap Z R z) = p (1 ⊗ₜ x) := by
    rw [← p.commutes, ← hz]
    exact congrArg p (Algebra.TensorProduct.tmul_one_eq_one_tmul z)
  choose z hz hz' using h3
  refine ⟨(p.restrictScalars k).comp ((Algebra.TensorProduct.includeRight.restrictScalars k).comp
    (ofRootLattice D)), ξ, fun μ => algebraMap Z R (z μ), hξ, fun r => ?_, fun r => ?_, fun μ => ?_,
    fun r => hz' _ (C.wordRoot_ne_zero w r)⟩
  · obtain ⟨z, hz, hz'⟩ := h1 r
    exact ⟨_, hz, h z _ (hz'.trans (map_pow _ _ _).symm)⟩
  · obtain ⟨z, hz, hz'⟩ := h2 r
    exact ⟨_, hz, h z _ (hz'.trans (map_pow _ _ _).symm)⟩
  · exact h _ _ ((hz μ).trans (map_pow _ _ _).symm)

variable {R L F V : Type u} [CommRing R] [IsLocalRing R] [Algebra k R] [Algebra Z R]
  [IsScalarTower k Z R] [Module.Flat Z R]
  (hE : ∀ z r, algebraMap Z (latticeSpecialization k D ζ) z =
    ofRootLattice D (deConciniKacSpecialization.posRootVector k C ζ w r) ^ l →
      algebraMap Z R z ∈ maximalIdeal R)
  (hF : ∀ z r, algebraMap Z (latticeSpecialization k D ζ) z =
    ofRootLattice D (deConciniKacSpecialization.negRootVector k C ζ w r) ^ l →
      algebraMap Z R z ∈ maximalIdeal R)
  [Field L] [Algebra R L] [FaithfulSMul R L] [Ring F] [Algebra R F] [Module.Finite R F]
  (p : R ⊗[Z] latticeSpecialization k D ζ →ₐ[R] F) [AddCommGroup V] [Module L V]
  [FiniteDimensional L V] (ρ : F →+* End L V)
  (hR : ∀ r, ρ (algebraMap R F r) = algebraMap R L r • 1)

include hg hE hF p hR

/-- **Modules of the smallest dimension near a point of the torus.** The algebra `F` over `R`
contains an image of the specialised form, extended to `R`.  It spans the endomorphisms of each
vector space of dimension at most `l ^ N` over an extension of `R`. -/
theorem span_range_eq_top_of_flat (hV : finrank L V ≤ l ^ w.length) :
    Submodule.span L (Set.range ρ) = ⊤ := by
  let _ : Algebra k F := Algebra.compHom F (algebraMap k R)
  have : IsScalarTower k R F := .of_algebraMap_eq' rfl
  obtain ⟨u, ξ, z, hξ, h1, h2, hz, hz'⟩ :=
    exists_regular_of_flat hC hl hodd hd hζ hg hw hD hZ hZ' hE hF p
  exact span_range_eq_top_of_regular hC hl hodd hd hζ hw hV ρ hR u ξ h1 h2 hz hz'

/-- **No smaller modules near a point of the torus.** Each vector space over an extension of `R` on
which `F` acts is `0` or has dimension at least `l ^ N`. -/
theorem pow_length_le_finrank_of_flat [Nontrivial V] : l ^ w.length ≤ finrank L V := by
  let _ : Algebra k F := Algebra.compHom F (algebraMap k R)
  have : IsScalarTower k R F := .of_algebraMap_eq' rfl
  obtain ⟨u, ξ, z, hξ, h1, h2, hz, hz'⟩ :=
    exists_regular_of_flat hC hl hodd hd hζ hg hw hD hZ hZ' hE hF p
  exact pow_length_le_finrank_of_regular hC hl hodd hd hζ hw ρ hR u ξ h1 h2 hz hz'

end StatementNotions.GenusOne
