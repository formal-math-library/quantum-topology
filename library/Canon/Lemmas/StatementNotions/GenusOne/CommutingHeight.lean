/-
The codimension of families of commuting pairs whose eigenvalues an automorphism fixes.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Density
import Canon.Lemmas.StatementNotions.GenusOne.CommutingDimension
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# The codimension of families of commuting pairs

Lemmas only.  A family of commuting pairs in a connected reductive group `G` has codimension at
least `dim G - r` in `G × G` if the eigenvalues of the first members are fixed by an automorphism of
the torus whose fixed characters have rank `r`.

## Main results

* `StatementNotions.GenusOne.exists_torus_point_algebraicClosure`: a point of the torus whose class
  functions lie in a domain has values that are algebraic over the domain.
* `StatementNotions.GenusOne.finrank_lieAlgebra_le_height_add`: the codimension.
-/

open AffineGroup ChainFactorization.ClassicalCharacterVariety Module
open HopfAlgebra hiding Points

namespace StatementNotions.GenusOne

/-- Additive maps to a field that vanish on a subgroup. -/
theorem finrank_add_finrank_le_of_apply_eq_zero {X E : Type*} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] [Field E] [CharZero E] {N : Submodule ℤ X} {S : Submodule E (X →ₗ[ℤ] E)}
    (h : ∀ f ∈ S, ∀ x ∈ N, f x = 0) : finrank E S + finrank ℤ N ≤ finrank ℤ X := by
  classical
  obtain ⟨n, s⟩ := N.smithNormalForm (finBasis ℤ X)
  let ev : S →ₗ[E] {i // i ∉ Set.range s.f} → E :=
    { toFun f i := f.1 (s.bM i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hev : Function.Injective ev := (injective_iff_map_eq_zero _).2 fun f hf => by
    refine Subtype.ext (s.bM.ext fun i => ?_)
    by_cases hi : i ∈ Set.range s.f
    · obtain ⟨i, rfl⟩ := hi
      have h1 := h f.1 f.2 (s.bN i) (s.bN i).2
      rw [s.snf, map_zsmul, smul_eq_zero] at h1
      refine h1.resolve_left fun h2 => s.bN.ne_zero i (Subtype.ext ?_)
      rw [s.snf, h2, zero_smul]
      rfl
    · exact congrFun hf ⟨i, hi⟩
  have h1 := LinearMap.finrank_le_finrank_of_injective hev
  rw [finrank_fintype_fun_eq_card, Fintype.card_subtype_compl, Fintype.card_fin] at h1
  have h2 : Fintype.card {i // i ∈ Set.range s.f} = n :=
    (Set.card_range_of_injective s.f.injective).trans (Fintype.card_fin n)
  have h3 := Fintype.card_le_of_embedding s.f
  rw [Fintype.card_fin, Fintype.card_fin] at h3
  rw [finrank_eq_card_basis s.bN, Fintype.card_fin]
  omega

section Torus

variable {k X E : Type*} [Field k] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [Field E]
  [CharZero E] [Algebra k E]

/-- The logarithmic derivatives of a point of a torus that an automorphism fixes. -/
theorem finrank_range_torusDerivative_le {s : AddMonoidAlgebra k X →ₐ[k] E} {w : X ≃ₗ[ℤ] X}
    (hw : ∀ γ, s (.single (w γ) 1) = s (.single γ 1)) :
    finrank E (LinearMap.range (torusDerivative s)) ≤
      finrank ℤ (LinearMap.ker ((w : X →ₗ[ℤ] X) - .id)) := by
  have h := finrank_add_finrank_le_of_apply_eq_zero
    (N := LinearMap.range ((w : X →ₗ[ℤ] X) - .id)) (S := LinearMap.range (torusDerivative s)) ?_
  · have h1 := (LinearMap.ker ((w : X →ₗ[ℤ] X) - .id)).finrank_quotient_add_finrank
    rw [((w : X →ₗ[ℤ] X) - .id).quotKerEquivRange.finrank_eq] at h1
    omega
  · rintro _ ⟨D, rfl⟩ _ ⟨γ, rfl⟩
    change torusDerivative s D (w γ - γ) = 0
    rw [map_sub, sub_eq_zero]
    change s (.single (-w γ) 1) * D (s (.single (w γ) 1)) =
      s (.single (-γ) 1) * D (s (.single γ 1))
    rw [← map_neg, hw, hw]

end Torus

section Closure

variable {k H B E X : Type*} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [IsReduced H] [CommRing B] [IsDomain B] [Algebra k B] [Field E]
  [Algebra k E] [Algebra B E] [IsScalarTower k B E] [FaithfulSMul B E] [AddCommGroup X]
  [IsDomain (AddMonoidAlgebra k X)] {φ : H →ₐc[k] AddMonoidAlgebra k X}

/-- **A point of the torus whose class functions lie in a domain** has values that are algebraic
over this domain. -/
theorem exists_torus_point_algebraicClosure (hφ : Function.Surjective φ) {x : H →ₐ[k] B}
    {t : AddMonoidAlgebra k X →ₐ[k] E}
    (ht : ∀ f ∈ SatakeCategory.classFunctions k H, t (φ f) = algebraMap B E (x f)) :
    ∃ s : AddMonoidAlgebra k X →ₐ[k] AlgebraicClosure (FractionRing B),
      (∀ f ∈ SatakeCategory.classFunctions k H, s (φ f) = algebraMap B _ (x f)) ∧
        ∀ a b, t a = t b → s a = s b := by
  have hint (a) : t a ∈ integralClosure B E := by
    obtain ⟨p, hp, hpa⟩ := isIntegral_classRestriction φ hφ a
    refine ⟨p.map (x.comp (SatakeCategory.classFunctions k H).val).toRingHom, hp.map _, ?_⟩
    have h := Polynomial.hom_eval₂ p (classRestriction φ).toRingHom t.toRingHom a
    rw [hpa, map_zero] at h
    rw [Polynomial.eval₂_map, h]
    exact congrArg (Polynomial.eval₂ · (t a) p) (RingHom.ext fun f => (ht f f.2).symm)
  let t' : AddMonoidAlgebra k X →ₐ[k] integralClosure B E :=
    t.codRestrict ((integralClosure B E).restrictScalars k) hint
  have : FaithfulSMul B (AlgebraicClosure (FractionRing B)) := .trans B (FractionRing B) _
  let l : integralClosure B E →ₐ[B] AlgebraicClosure (FractionRing B) := IsAlgClosed.lift
  refine ⟨(l.restrictScalars k).comp t', fun f hf => ?_, fun a b h => ?_⟩
  · have h : t' (φ f) = algebraMap B _ (x f) := Subtype.ext (ht f hf)
    exact (congrArg l h).trans (l.commutes _)
  · exact congrArg l (Subtype.ext h)

end Closure

section Framed

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H]

/-- The coordinates of the universal points generate. -/
theorem adjoin_range_universalPoint (g : ℕ) :
    Algebra.adjoin ℂ (⋃ i, Set.range (universalPoint H g i).hom) = ⊤ := by
  refine top_le_iff.1 fun a _ => ?_
  induction a using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    refine Subalgebra.smul_mem _ ?_ r
    rw [← Finset.univ_prod_mulSingle f, PiTensorProduct.tprod_prod]
    exact Subalgebra.prod_mem _ fun i _ =>
      Algebra.subset_adjoin (Set.mem_iUnion_of_mem i ⟨f i, rfl⟩)
  | add a b ha hb => exact add_mem (ha trivial) (hb trivial)

/-- **The codimension of a family of commuting pairs** whose eigenvalues are fixed by an
automorphism of the torus. -/
theorem finrank_lieAlgebra_le_height_add [Algebra.FiniteType ℂ H] [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive ℂ H) {X : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    {φ : H →ₐc[ℂ] AddMonoidAlgebra ℂ X} (hφ : Function.Surjective φ) {q : Ideal (FramedRing H 1)}
    [q.IsPrime] (hq : relationIdeal H 1 ≤ q) {E : Type} [Field E] [Algebra ℂ E]
    {j : FramedRing H 1 →ₐ[ℂ] E} (hj : RingHom.ker j = q) {t : AddMonoidAlgebra ℂ X →ₐ[ℂ] E}
    (ht : ∀ f ∈ SatakeCategory.classFunctions ℂ H,
      t (φ f) = j ((universalPoint H 1 (.inl 0)).hom f)) {w : X ≃ₗ[ℤ] X}
    (hw : ∀ γ, t (.single (w γ) 1) = t (.single γ 1)) :
    (finrank ℂ (lieAlgebra ℂ H) : ℕ∞) ≤
      q.height + finrank ℤ (LinearMap.ker ((w : X →ₗ[ℤ] X) - .id)) := by
  have := HopfAlgebra.isDomain_of_connectedSpace ℂ H
  have := SurfaceRelations.isDomain_framedRing (H := H) 1
  have := SurfaceRelations.smooth_framedRing (H := H) 1
  have : UniqueSums X := (finBasis ℤ X).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
  let B := FramedRing H 1 ⧸ q
  let j' : B →ₐ[ℂ] E := Ideal.Quotient.liftₐ q j fun a ha => hj.ge ha
  let _ : Algebra B E := j'.toAlgebra
  have : IsScalarTower ℂ B E := .of_algebraMap_eq fun r => (j'.commutes r).symm
  have : FaithfulSMul B E := (faithfulSMul_iff_algebraMap_injective _ _).2
    ((injective_iff_map_eq_zero _).2 fun b hb => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact Ideal.Quotient.eq_zero_iff_mem.2 (hj.le hb))
  have : CharZero (AlgebraicClosure (FractionRing B)) :=
    charZero_of_injective_algebraMap (algebraMap ℂ _).injective
  let x (i : Loops 1) : Points ℂ H B := Points.map (Ideal.Quotient.mkₐ ℂ q) (universalPoint H 1 i)
  obtain ⟨s, hs, hst⟩ := exists_torus_point_algebraicClosure hφ (x := (x (.inl 0)).hom) (t := t) ht
  have hxy : x (.inr 0) * x (.inl 0) =
      Points.map (Algebra.ofId ℂ B) 1 * x (.inl 0) * x (.inr 0) := by
    have h := SurfaceRelations.commutatorProduct_map_universalPoint (φ := Ideal.Quotient.mkₐ ℂ q)
      fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 (hq ha)
    simp only [commutatorProduct, List.ofFn_succ, List.ofFn_zero, List.prod_singleton] at h
    rw [map_one, one_mul]
    exact (commutatorElement_eq_one_iff_mul_comm.1 h).symm
  have hgen : Algebra.adjoin ℂ (Set.range (x (.inl 0)).hom ∪ Set.range (x (.inr 0)).hom) = ⊤ := by
    have h := congrArg (Subalgebra.map (Ideal.Quotient.mkₐ ℂ q))
      (adjoin_range_universalPoint (H := H) 1)
    rw [AlgHom.map_adjoin, Algebra.map_top,
      (AlgHom.range_eq_top _).2 (Ideal.Quotient.mkₐ_surjective ℂ q)] at h
    refine top_le_iff.1 (h.ge.trans (Algebra.adjoin_mono ?_))
    rintro _ ⟨_, ha, rfl⟩
    obtain ⟨i, f, rfl⟩ := Set.mem_iUnion.1 ha
    rcases i with i | i <;> obtain rfl := Subsingleton.elim i 0
    exacts [.inl ⟨f, rfl⟩, .inr ⟨f, rfl⟩]
  have h1 := ringKrullDim_le_add_finrank_torusDerivative hH hxy hgen hs
  have h2 := finrank_range_torusDerivative_le fun γ => hst _ _ (hw γ)
  rw [ringKrullDim_eq_finrank_derivation ℂ B, Nat.cast_le] at h1
  obtain h3 | h3 := le_total (finrank ℂ (lieAlgebra ℂ H))
    (finrank ℤ (LinearMap.ker ((w : X →ₗ[ℤ] X) - .id)))
  · exact (Nat.cast_le.2 h3).trans le_add_self
  · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' h3
    rw [hc, Nat.cast_add]
    exact add_le_add_left (SurfaceRelations.le_height_of_ringKrullDim_quotient_eq ℂ
      (SurfaceRelations.ringKrullDim_framedRing 1) (ringKrullDim_eq_finrank_derivation ℂ B)
        (by omega)) _

end Framed

end StatementNotions.GenusOne
