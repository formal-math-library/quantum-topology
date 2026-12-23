/-
The twisted intersection form on the twisted homology of an open 4-manifold.
-/
import Canon.Lemmas.Algebra.FreeSubmodule
import Canon.Lemmas.TopologicalTheories.CG.Anchor.Cap
import Canon.Lemmas.TopologicalTheories.CG.Anchor.Unimodular
import Canon.Lemmas.LinearAlgebra.Subquotient

/-!
# The form on twisted homology

Each twisted cocycle with compact support gives a functional on twisted homology of degree two
and, by the cap, a class.  If at the end of the manifold `q` kills twisted homology of degrees
one and two, every functional times `q` comes from such a cocycle: it is represented by a cocycle
of the free complex, which times `q` is a coboundary at the end.  So where the caps span the
homology, a Gram matrix of full rank has the signature it has at `t = 1` all over the circle.

## Main definitions

* `FarTopology.CG.Anchor.TwistedHomology a`: twisted homology of degree two.
* `FarTopology.CG.Anchor.IsKilledAtEnd a q`: `q` kills the homology at the end.

## Main results

* `FarTopology.CG.Anchor.exists_functional_eq_smul`: functionals from compact cocycles.
* `FarTopology.CG.Anchor.hermitianSignature_gram_eq`: the constancy of the signature.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set
open scoped LaurentPolynomial
open Knot.IsTwistedIntersectionMatrix
open Knot.IsCassonGordonSignature (hermitianSignature)
open Knot.CassonGordon (twistedBoundary twistedDifferential linearCombination_twistedDifferential
  twistedDifferential_monomial multiplier)

noncomputable section

namespace FarTopology.CG.Anchor

variable {X : Type} [TopologicalSpace X] {m : ℕ} (a : singularCochain X (ZMod m × ℤ) 1)

/-- The twisted chains carried by a subset. -/
abbrev twistedChainsIn (S : Set X) (n : ℕ) :
    Submodule ℂ[T;T⁻¹] ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ ℂ[T;T⁻¹]) :=
  Finsupp.supported ℂ[T;T⁻¹] ℂ[T;T⁻¹] (Set.ofPred fun σ => ∀ t, toMap σ t ∈ S)

/-- The twisted homology of degree two. -/
abbrev TwistedHomology : Type :=
  Submodule.Subquotient (LinearMap.ker (twistedBoundary (multiplier a) 2))
    (LinearMap.range (twistedBoundary (multiplier a) 3))

/-- Off a compact set `K₁` the classes of degree two, and off a larger one `K₂` those of degree
one, are killed by `q`: the latter by chains off `K₁`. -/
def IsKilledAtEnd (q : ℂ[T;T⁻¹]) : Prop :=
  ∃ K₁ K₂ : Set X, IsCompact K₁ ∧ IsCompact K₂ ∧ K₁ ⊆ K₂ ∧
    (∀ c ∈ twistedChainsIn K₁ᶜ 2, twistedBoundary (multiplier a) 2 c = 0 →
      q • c ∈ LinearMap.range (twistedBoundary (multiplier a) 3)) ∧
    ∀ c ∈ twistedChainsIn K₂ᶜ 1, twistedBoundary (multiplier a) 1 c = 0 →
      ∃ w ∈ twistedChainsIn K₁ᶜ 2, twistedBoundary (multiplier a) 2 w = q • c

variable {a}

/-- A cocycle vanishes on boundaries. -/
theorem linearCombination_eq_zero_of_mem_range {φ : singularCochain X ℂ[T;T⁻¹] 2}
    (hφ : twistedCoboundary a φ = 0) {c : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌ →₀ ℂ[T;T⁻¹]}
    (hc : c ∈ LinearMap.range (twistedBoundary (multiplier a) 3)) :
    Finsupp.linearCombination ℂ[T;T⁻¹] φ c = 0 := by
  obtain ⟨w, rfl⟩ := hc
  rw [← linearCombination_twistedDifferential, twistedDifferential_monomial, hφ,
    Finsupp.linearCombination_apply, Finsupp.sum]
  simp

/-- The functional of a cocycle on twisted homology. -/
def functional {φ : singularCochain X ℂ[T;T⁻¹] 2} (hφ : twistedCoboundary a φ = 0) :
    Module.Dual ℂ[T;T⁻¹] (TwistedHomology a) :=
  Submodule.liftQ _ ((Finsupp.linearCombination ℂ[T;T⁻¹] φ).comp (Submodule.subtype _))
    fun _ hc => linearCombination_eq_zero_of_mem_range hφ hc

/-- The functional on a class. -/
theorem functional_mk {φ : singularCochain X ℂ[T;T⁻¹] 2} (hφ : twistedCoboundary a φ = 0)
    (c : LinearMap.ker (twistedBoundary (multiplier a) 2)) :
    functional hφ (Submodule.Quotient.mk c) = Finsupp.linearCombination ℂ[T;T⁻¹] φ c.1 :=
  rfl

/-- The twisted coboundary of a `0`-cochain on an edge. -/
theorem twistedCoboundary_zero (κ : singularCochain X ℂ[T;T⁻¹] 0) {n : ℕ}
    (ρ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (f : Fin 2 → Fin (n + 1)) :
    twistedCoboundary a κ (reindex f ρ) =
      monomial (a (reindex ![f 0, f 1] ρ)) * κ (reindex ![f 1] ρ) - κ (reindex ![f 0] ρ) := by
  simp only [twistedCoboundary, δ_eq_reindex, map_eq_reindex, reindex_reindex]
  rw [Fin.sum_univ_one]
  have e0 : f ∘ (frontFace 1 1).toOrderHom = ![f 0, f 1] := by
    funext i; fin_cases i <;> rfl
  have e1 : f ∘ (0 : Fin 2).succAbove = ![f 1] := by funext i; fin_cases i; rfl
  have e2 : f ∘ (Fin.succ 0 : Fin 2).succAbove = ![f 0] := by funext i; fin_cases i; rfl
  rw [e0, e1, e2]
  simp [sub_eq_add_neg]

/-- The twisted coboundary of a cochain of degree zero is a cocycle. -/
theorem twistedCoboundary_twistedCoboundary_zero (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1)
    (κ : singularCochain X ℂ[T;T⁻¹] 0) : twistedCoboundary a (twistedCoboundary a κ) = 0 := by
  funext σ
  have h := monomial_edge ha σ 1 2
  rw [← reindex_id σ, twistedCoboundary_one]
  simp only [twistedCoboundary_zero, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.zero_apply]
  rw [h]
  linear_combination (monomial (a (reindex ![0, 2] σ)) * κ (reindex ![2] σ)) *
    monomial_neg_mul (a (reindex ![0, 1] σ))

/-- The twisted boundary squares to zero in degree two. -/
theorem twistedBoundary_one_two (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1)
    (c : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌ →₀ ℂ[T;T⁻¹]) :
    twistedBoundary (multiplier a) 1 (twistedBoundary (multiplier a) 2 c) = 0 := by
  classical
  refine Finsupp.ext fun τ => ?_
  have h := linearCombination_twistedDifferential (multiplier a) 0 (Pi.single τ (1 : ℂ[T;T⁻¹]))
    (twistedBoundary (multiplier a) 2 c)
  rw [← linearCombination_twistedDifferential, twistedDifferential_monomial,
    twistedDifferential_monomial, twistedCoboundary_twistedCoboundary_zero ha] at h
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.sum] at h
  simp only [Pi.zero_apply, smul_zero, Finset.sum_const_zero] at h
  rw [Finsupp.zero_apply, h, Finset.sum_eq_single τ]
  · simp
  · exact fun σ _ hσ => by simp [hσ]
  · intro hτ
    simp [Finsupp.notMem_support_iff.1 hτ]

/-- The twisted boundary squares to zero in degree three. -/
theorem twistedBoundary_two_three (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1)
    (w : (TopCat.toSSet.obj (TopCat.of X)) _⦋3⦌ →₀ ℂ[T;T⁻¹]) :
    twistedBoundary (multiplier a) 2 (twistedBoundary (multiplier a) 3 w) = 0 := by
  classical
  refine Finsupp.ext fun τ => ?_
  have h := linearCombination_twistedDifferential (multiplier a) 1
    (Pi.single τ (1 : ℂ[T;T⁻¹])) (twistedBoundary (multiplier a) 3 w)
  rw [← linearCombination_twistedDifferential, twistedDifferential_monomial,
    twistedDifferential_monomial, twistedCoboundary_twistedCoboundary ha] at h
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.sum] at h
  simp only [Pi.zero_apply, smul_zero, Finset.sum_const_zero] at h
  rw [Finsupp.zero_apply, h, Finset.sum_eq_single τ]
  · simp
  · exact fun σ _ hσ => by simp [hσ]
  · intro hτ
    simp [Finsupp.notMem_support_iff.1 hτ]

/-- Every functional on twisted homology is that of a cocycle. -/
theorem exists_cocycle_eq (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1)
    (f : Module.Dual ℂ[T;T⁻¹] (TwistedHomology a)) :
    ∃ ψ : singularCochain X ℂ[T;T⁻¹] 2, twistedCoboundary a ψ = 0 ∧
      ∀ c (hc : c ∈ LinearMap.ker (twistedBoundary (multiplier a) 2)),
        Finsupp.linearCombination ℂ[T;T⁻¹] ψ c = f (Submodule.Subquotient.mk hc) := by
  have := Skein.isPrincipalIdealRing_laurentPolynomial ℂ
  obtain ⟨e, he⟩ := LinearMap.exists_comp_subtype_eq_of_free (twistedBoundary (multiplier a) 2)
    (f.comp (Submodule.mkQ _))
  have heB : ∀ w, e (twistedBoundary (multiplier a) 3 w) = 0 := fun w => by
    have h := LinearMap.congr_fun he ⟨_, twistedBoundary_two_three ha w⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply] at h
    rw [h]
    refine (congrArg f ?_).trans f.map_zero
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨w, rfl⟩
  let ψ : singularCochain X ℂ[T;T⁻¹] 2 := fun σ => e (Finsupp.single σ 1)
  have hψ : Finsupp.linearCombination ℂ[T;T⁻¹] ψ = e :=
    Finsupp.lhom_ext' fun σ => LinearMap.ext_ring (by simp [ψ])
  refine ⟨ψ, funext fun σ => ?_, fun c hc => ?_⟩
  · have h := linearCombination_twistedDifferential (multiplier a) 2 ψ (Finsupp.single σ 1)
    rw [hψ, heB, Finsupp.linearCombination_single, one_smul, twistedDifferential_monomial] at h
    exact h
  · rw [hψ]
    exact LinearMap.congr_fun he ⟨c, hc⟩

/-- A cochain given on the simplices in a set has there the values of any linear map extending
it. -/
theorem linearCombination_eq_of_supported {n : ℕ} {S : Set X}
    (φ : singularCochain X ℂ[T;T⁻¹] n) (g : twistedChainsIn (X := X) S n →ₗ[ℂ[T;T⁻¹]] ℂ[T;T⁻¹])
    (h : ∀ τ (hτ : ∀ t, toMap τ t ∈ S),
      φ τ = g ⟨Finsupp.single τ 1, Finsupp.single_mem_supported _ 1 hτ⟩)
    {c} (hc : c ∈ twistedChainsIn (X := X) S n) :
    Finsupp.linearCombination ℂ[T;T⁻¹] φ c = g ⟨c, hc⟩ := by
  have hs : (⟨c, hc⟩ : twistedChainsIn (X := X) S n) = ∑ τ : c.support,
      c τ.1 • ⟨Finsupp.single τ.1 1, Finsupp.single_mem_supported _ 1
        ((Finsupp.mem_supported _ c).1 hc τ.2)⟩ := by
    refine Subtype.ext ?_
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    exact ((Finset.sum_coe_sort c.support fun τ => Finsupp.single τ (c τ)).trans
      c.sum_single).symm
  rw [hs, map_sum, Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [map_smul, h _ ((Finsupp.mem_supported _ c).1 hc τ.2), smul_eq_mul]

/-- A linear map on the part of a submodule killed by a map into a free module extends to the
submodule. -/
theorem exists_eq_on_inf_ker {R M F A : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup F] [Module R F] [Module.Free R F] [AddCommGroup A]
    [Module R A] (S : Submodule R M) (g : M →ₗ[R] F)
    (l : (S ⊓ LinearMap.ker g : Submodule R M) →ₗ[R] A) :
    ∃ e : S →ₗ[R] A, ∀ x (hx : x ∈ S ⊓ LinearMap.ker g), e ⟨x, hx.1⟩ = l ⟨x, hx⟩ := by
  obtain ⟨e, he⟩ := LinearMap.exists_comp_subtype_eq_of_free (g ∘ₗ S.subtype)
    (l ∘ₗ (S.subtype ∘ₗ (LinearMap.ker (g ∘ₗ S.subtype)).subtype).codRestrict
      (S ⊓ LinearMap.ker g) fun c => ⟨c.1.2, c.2⟩)
  exact ⟨e, fun x hx => LinearMap.congr_fun he ⟨⟨x, hx.1⟩, hx.2⟩⟩

/-- **Functionals from compact cocycles.**  Where `q` kills the homology at the end, every
functional on twisted homology, times `q`, is that of a cocycle with compact support. -/
theorem exists_functional_eq_smul (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1)
    {q : ℂ[T;T⁻¹]} (hend : IsKilledAtEnd a q) (f : Module.Dual ℂ[T;T⁻¹] (TwistedHomology a)) :
    ∃ (φ : singularCochain X ℂ[T;T⁻¹] 2) (K : Set X) (hφ : twistedCoboundary a φ = 0),
      IsCompact K ∧ φ ∈ relativeCochains ℤ X ℂ[T;T⁻¹] Kᶜ 2 ∧ functional hφ = q • f := by
  classical
  have := Skein.isPrincipalIdealRing_laurentPolynomial ℂ
  obtain ⟨K₁, K₂, hK₁, hK₂, h12, hend2, hend1⟩ := hend
  obtain ⟨ψ, hψc, hψ⟩ := exists_cocycle_eq ha f
  let e := Finsupp.linearCombination ℂ[T;T⁻¹] ψ
  have heB : ∀ w, e (twistedBoundary (multiplier a) 3 w) = 0 := fun w =>
    linearCombination_eq_zero_of_mem_range hψc ⟨w, rfl⟩
  by_cases hq : q = 0
  · refine ⟨0, ∅, funext fun σ => by simp [twistedCoboundary], isCompact_empty,
      Submodule.zero_mem _, ?_⟩
    rw [hq, zero_smul]
    refine Submodule.linearMap_qext _ (LinearMap.ext fun c => ?_)
    simp [functional]
  -- the cocycle vanishes on the cycles at the end
  have he0 : ∀ c ∈ twistedChainsIn K₁ᶜ 2, twistedBoundary (multiplier a) 2 c = 0 → e c = 0 :=
    fun c hc hdc => by
      obtain ⟨w, hw⟩ := hend2 c hc hdc
      have h := heB w
      rw [hw, map_smul, smul_eq_mul] at h
      exact (mul_eq_zero.1 h).resolve_left hq
  -- the primitive at the end, on cycles
  let Z : Submodule ℂ[T;T⁻¹] ((TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ →₀ ℂ[T;T⁻¹]) :=
    twistedChainsIn K₂ᶜ 1 ⊓ LinearMap.ker (twistedBoundary (multiplier a) 1)
  choose w hwS hw using fun c : Z => hend1 c.1 c.2.1 c.2.2
  have huniq : ∀ (c : Z) (v : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌ →₀ ℂ[T;T⁻¹]),
      v ∈ twistedChainsIn K₁ᶜ 2 → twistedBoundary (multiplier a) 2 v = q • c.1 → e (w c) = e v :=
    fun c v hv hdv => by
      rw [← sub_eq_zero, ← map_sub]
      exact he0 _ (sub_mem (hwS c) hv) (by rw [map_sub, hw, hdv, sub_self])
  let η₀ : Z →ₗ[ℂ[T;T⁻¹]] ℂ[T;T⁻¹] :=
    { toFun := fun c => e (w c)
      map_add' := fun c c' => by
        rw [huniq _ (w c + w c') (add_mem (hwS _) (hwS _)) ?_, map_add]
        rw [map_add, hw, hw, ← smul_add]
        rfl
      map_smul' := fun r c => by
        rw [huniq _ (r • w c) (Submodule.smul_mem _ r (hwS _)) ?_, map_smul]
        · rfl
        rw [map_smul, hw, smul_comm]
        rfl }
  obtain ⟨η₁, hη₁⟩ := exists_eq_on_inf_ker (twistedChainsIn (X := X) K₂ᶜ 1)
    (twistedBoundary (multiplier a) 1) η₀
  let η : singularCochain X ℂ[T;T⁻¹] 1 := fun τ =>
    if h : ∀ t, toMap τ t ∈ K₂ᶜ then
      η₁ ⟨Finsupp.single τ 1, Finsupp.single_mem_supported _ 1 h⟩ else 0
  have hη : ∀ c (hc : c ∈ twistedChainsIn (X := X) K₂ᶜ 1),
      Finsupp.linearCombination ℂ[T;T⁻¹] η c = η₁ ⟨c, hc⟩ :=
    fun c hc => linearCombination_eq_of_supported η η₁ (fun τ hτ => dif_pos hτ) hc
  let φ : singularCochain X ℂ[T;T⁻¹] 2 := q • ψ - twistedCoboundary a η
  have hφc : twistedCoboundary a φ = 0 := by
    show twistedCoboundary a (q • ψ - twistedCoboundary a η) = 0
    rw [← twistedDifferential_monomial, ← twistedDifferential_monomial, map_sub, map_smul,
      twistedDifferential_monomial, twistedDifferential_monomial, twistedDifferential_monomial,
      hψc, twistedCoboundary_twistedCoboundary ha, smul_zero, sub_zero]
  have hlc : ∀ c, Finsupp.linearCombination ℂ[T;T⁻¹] φ c = q * e c -
      Finsupp.linearCombination ℂ[T;T⁻¹] η (twistedBoundary (multiplier a) 2 c) := fun c => by
    rw [← linearCombination_twistedDifferential, twistedDifferential_monomial]
    simp only [e, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum, φ, Pi.sub_apply,
      Pi.smul_apply, Finset.sum_sub_distrib, smul_eq_mul, mul_sub, mul_left_comm q]
  refine ⟨φ, K₂, hφc, hK₂, mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, ?_⟩
  · have hmem : twistedBoundary (multiplier a) 2 (Finsupp.single σ 1) ∈
        twistedChainsIn (X := X) K₂ᶜ 1 := by
      rw [twistedBoundary, Finsupp.linearCombination_single, one_smul]
      refine add_mem (Finsupp.single_mem_supported _ _ ?_)
        (Submodule.sum_mem _ fun i _ => zsmul_mem (Finsupp.single_mem_supported _ _ ?_) _)
      · exact fun t => forall_toMap_reindex_mem hσ _ t
      · exact fun t => forall_toMap_reindex_mem hσ _ t
    have h := hlc (Finsupp.single σ 1)
    rw [hη _ hmem, Finsupp.linearCombination_single, one_smul] at h
    have hc : twistedBoundary (multiplier a) 1
        (twistedBoundary (multiplier a) 2 (Finsupp.single σ 1)) = 0 := twistedBoundary_one_two ha _
    have h1 : η₁ ⟨_, hmem⟩ = η₀ ⟨_, hmem, hc⟩ := hη₁ _ ⟨hmem, hc⟩
    rw [h, h1, sub_eq_zero]
    refine Eq.trans ?_ (huniq ⟨_, hmem, hc⟩ (q • Finsupp.single σ 1)
      (Submodule.smul_mem _ q (Finsupp.single_mem_supported _ _
        fun t ht => hσ t (h12 ht))) (map_smul _ _ _)).symm
    rw [map_smul, smul_eq_mul]
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun c => ?_)
    change Finsupp.linearCombination ℂ[T;T⁻¹] φ c.1 = q * f (Submodule.Quotient.mk c)
    rw [hlc, c.2, map_zero, sub_zero, ← Submodule.Subquotient.mk, hψ c.1 c.2]

variable [T2Space X] {O : singularChain X 4 → X → Prop}

/-- The class of the cap of a cocycle with compact support. -/
def CompactCocycle.capClass (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1)
    (x : CompactCocycle O a) : TwistedHomology a :=
  Submodule.Quotient.mk ⟨_, x.twistedBoundary_cap ha⟩

omit [T2Space X] in
/-- The value of a functional on a cap is the intersection number. -/
theorem CompactCocycle.functional_capClass (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1)
    (x y : CompactCocycle O a) :
    functional x.cocycle (y.capClass ha) =
      twistedPairing a y.chain x.toCochain y.toCochain := by
  rw [CompactCocycle.capClass, functional_mk, linearCombination_twistedCap]

/-- **Constancy of the signature of a Gram matrix of full rank.** -/
theorem hermitianSignature_gram_eq (hO : IsOrientation O)
    (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1) {q : ℂ[T;T⁻¹]}
    (hend : IsKilledAtEnd a q) (hq : ∀ x ∈ Ioo (0 : ℝ) (2 * Real.pi), WittCircle.ev x q ≠ 0)
    (hspan : Submodule.span ℂ[T;T⁻¹]
      (range fun x : CompactCocycle O a => x.capClass ha) = ⊤)
    {b : ℕ} (hrank : ∀ v : Fin (b + 1) → TwistedHomology a,
      ∃ c : Fin (b + 1) → ℂ[T;T⁻¹], c ≠ 0 ∧ ∑ i, c i • v i = 0)
    (y : Fin b → CompactCocycle O a)
    (h1 : ((Matrix.of fun i j =>
      twistedPairing a (y j).chain (y i).toCochain (y j).toCochain).map
        (WittCircle.ev 0)).det ≠ 0)
    (ζ : Circle) (hζ : LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits ζ)
      (Matrix.of fun i j =>
        twistedPairing a (y j).chain (y i).toCochain (y j).toCochain).det ≠ 0) :
    hermitianSignature ((Matrix.of fun i j =>
        twistedPairing a (y j).chain (y i).toCochain (y j).toCochain).map
      (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits ζ))) =
      hermitianSignature ((Matrix.of fun i j =>
        twistedPairing a (y j).chain (y i).toCochain (y j).toCochain).map (WittCircle.ev 0)) := by
  have hG : (Matrix.of fun i j => functional (y i).cocycle ((y j).capClass ha)) =
      Matrix.of fun i j => twistedPairing a (y j).chain (y i).toCochain (y j).toCochain :=
    Matrix.ext fun i j => (y i).functional_capClass ha (y j)
  obtain ⟨P, H, C, hH, hHC, hPH⟩ := exists_congruent_of_span
    (e := fun x : CompactCocycle O a => functional x.cocycle)
    (D := fun x => x.capClass ha) hspan
    (fun x x' => by
      rw [x.functional_capClass ha, x'.functional_capClass ha]
      exact (CompactCocycle.pairing_symm hO ha x x').symm)
    (fun f => by
      obtain ⟨φ, K, hφ, hK, hφK, hf⟩ := exists_functional_eq_smul ha hend f
      obtain ⟨x, rfl, -⟩ := CompactCocycle.exists_toCochain_eq hO hφ hK hφK
      exact ⟨x, hf⟩)
    hrank (y := y) fun h0 => h1 (by
      rw [hG] at h0
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero])
  rw [hG] at hPH
  exact exists_forall_signature_eq
    (fun i j => CompactCocycle.pairing_symm hO ha (y i) (y j)) hq hH hHC hPH h1 ζ hζ

end FarTopology.CG.Anchor
