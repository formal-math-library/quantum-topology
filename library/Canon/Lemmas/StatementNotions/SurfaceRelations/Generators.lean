/-
Equations for the representations of the fundamental group of a closed surface.
-/
import Canon.Lemmas.StatementNotions.SurfaceRelations.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Nakayama

/-!
# Equations for the representations of a surface group

The representations of the fundamental group of a closed surface in an affine group `G` are the
tuples of points of `G` whose product of commutators is the identity.  The characters of `G` are
trivial on commutators, so they give no equation: near every point as many equations suffice as the
dimension of the common kernel of the characters.

## Main definitions

* `StatementNotions.SurfaceRelations.decomposables H`: the functions on `G` that give no equation to
  first order.

## Main results

* `StatementNotions.SurfaceRelations.finrank_quotient_decomposables`: the number of the others.
* `StatementNotions.SurfaceRelations.exists_le_span_sup_sq`: the equations up to products.
* `StatementNotions.SurfaceRelations.exists_generators`: the equations near a point.
-/

noncomputable section

open AffineGroup ChainFactorization.ClassicalCharacterVariety Module TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace StatementNotions.SurfaceRelations

variable {H : Type*} [CommRing H] [HopfAlgebra ℂ H]

/-- A character takes the value `1` at the product of the commutators. -/
theorem momentMap_eq_one {g : ℕ} {χ : H} (hχ : IsGroupLikeElem ℂ χ) : momentMap H g χ = 1 := by
  let φ : Points ℂ H (FramedRing H g) →* FramedRing H g :=
    { toFun := fun x => x.hom χ
      map_one' := by rw [Points.one_hom_apply, hχ.counit_eq_one, map_one]
      map_mul' := fun x y => by
        rw [Points.mul_hom, AlgHom.comp_apply, AlgHom.comp_apply]
        show Algebra.TensorProduct.lmul' ℂ (Algebra.TensorProduct.map x.hom y.hom
          (Coalgebra.comul χ)) = _
        rw [hχ.comul_eq_tmul_self, Algebra.TensorProduct.map_tmul,
          Algebra.TensorProduct.lmul'_apply_tmul] }
  have h1 := map_commutatorProduct φ.toHomUnits (universalPoint H g)
  have h2 : ∀ ρ : Loops g → (FramedRing H g)ˣ, commutatorProduct ρ = 1 := fun ρ => by
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨n, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _)
  rw [h2] at h1
  exact congrArg Units.val h1

/-- The functions on the group which come from characters and from products of two functions that
vanish at the identity. -/
def decomposables (H : Type*) [CommRing H] [HopfAlgebra ℂ H] : Submodule ℂ H :=
  Submodule.span ℂ ({χ | IsGroupLikeElem ℂ χ} ∪
    {x | ∃ a b : H, Coalgebra.counit (R := ℂ) a = 0 ∧ Coalgebra.counit (R := ℂ) b = 0 ∧ x = a * b})

/-- A function minus its value at the identity vanishes there. -/
theorem counit_sub (a : H) :
    Coalgebra.counit (R := ℂ) (a - Coalgebra.counit (R := ℂ) a • (1 : H)) = 0 := by
  rw [map_sub, map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one, sub_self]

/-- The Lie algebra of the common kernel of the characters is dual to the functions modulo the
decomposable ones. -/
theorem finrank_quotient_decomposables :
    finrank ℂ (H ⧸ decomposables H) = finrank ℂ (characterKernel ℂ H) := by
  let e : characterKernel ℂ H ≃ₗ[ℂ] (decomposables H).dualAnnihilator :=
    { toFun δ := ⟨δ.1.ofConv, (Submodule.mem_dualAnnihilator _).2 fun x hx => by
        induction hx using Submodule.span_induction with
        | mem x hx =>
          rcases hx with hx | ⟨a, b, ha, hb, rfl⟩
          · exact δ.2.2 x hx
          · exact (δ.2.1 a b).trans (by rw [ha, hb, zero_mul, mul_zero, add_zero])
        | zero => exact map_zero δ.1.ofConv
        | add x y _ _ hx hy => exact (map_add δ.1.ofConv x y).trans (by rw [hx, hy, add_zero])
        | smul c x _ hx => exact (map_smul δ.1.ofConv c x).trans (by rw [hx, smul_zero])⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun φ := ⟨.toConv φ.1, fun a b => by
        have h0 : φ.1 1 = 0 :=
          (Submodule.mem_dualAnnihilator _).1 φ.2 1 (Submodule.subset_span (.inl .one))
        have h1 := (Submodule.mem_dualAnnihilator _).1 φ.2 _
          (Submodule.subset_span (.inr ⟨_, _, counit_sub a, counit_sub b, rfl⟩))
        have e1 : (a - Coalgebra.counit (R := ℂ) a • 1) * (b - Coalgebra.counit (R := ℂ) b • 1) =
            a * b - Coalgebra.counit (R := ℂ) b • a - Coalgebra.counit (R := ℂ) a • b +
              (Coalgebra.counit (R := ℂ) b * Coalgebra.counit (R := ℂ) a) • 1 := by
          simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
            smul_sub]
          abel
        rw [e1, map_add, map_sub, map_sub, map_smul, map_smul, map_smul, h0] at h1
        show φ.1 (a * b) = Coalgebra.counit a * φ.1 b + φ.1 a * Coalgebra.counit b
        simp only [smul_eq_mul] at h1
        linear_combination h1, fun χ hχ =>
          (Submodule.mem_dualAnnihilator _).1 φ.2 χ (Submodule.subset_span (.inl hχ))⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [e.finrank_eq, ← (decomposables H).dualQuotEquivDualAnnihilator.finrank_eq,
    Subspace.dual_finrank_eq]

/-- The functions modulo the decomposable ones are finite-dimensional. -/
theorem finite_quotient_decomposables [Algebra.FiniteType ℂ H] :
    Module.Finite ℂ (H ⧸ decomposables H) := by
  have := Algebra.FiniteType.isNoetherianRing ℂ H
  obtain ⟨s, hs⟩ := (isNoetherianRing_iff_ideal_fg H).1 inferInstance
    (RingHom.ker (Bialgebra.counitAlgHom ℂ H))
  have hker : ∀ {x}, x ∈ Ideal.span (s : Set H) → Coalgebra.counit (R := ℂ) x = 0 := fun hx => by
    rw [hs] at hx
    exact hx
  have key : ∀ x ∈ Ideal.span (s : Set H),
      (decomposables H).mkQ x ∈ Submodule.span ℂ ((decomposables H).mkQ '' s) := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x hx' hx =>
      have e : a • x = Coalgebra.counit (R := ℂ) a • x +
          (a - Coalgebra.counit (R := ℂ) a • 1) * x := by
        rw [sub_mul, smul_mul_assoc, one_mul, smul_eq_mul, add_sub_cancel]
      have h0 : (decomposables H).mkQ ((a - Coalgebra.counit (R := ℂ) a • 1) * x) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2
          (Submodule.subset_span (.inr ⟨_, _, counit_sub a, hker hx', rfl⟩))
      rw [e, map_add, h0, add_zero, map_smul]
      exact Submodule.smul_mem _ _ hx
  classical
  refine ⟨s.image (decomposables H).mkQ, eq_top_iff.2 fun x _ => ?_⟩
  obtain ⟨x, rfl⟩ := (decomposables H).mkQ_surjective x
  have h1 : (decomposables H).mkQ 1 = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (.inl .one))
  have h2 := key (x - Coalgebra.counit (R := ℂ) x • 1) (hs ▸ counit_sub x)
  rwa [map_sub, map_smul, h1, smul_zero, sub_zero, ← Finset.coe_image] at h2

/-- **The relations modulo products.** Up to products of two relations, the relations are generated
by as many of them as the dimension of the common kernel of the characters of `G`. -/
theorem exists_le_span_sup_sq [Algebra.FiniteType ℂ H] (g : ℕ) :
    ∃ t : Fin (finrank ℂ (characterKernel ℂ H)) → FramedRing H g, (∀ i, t i ∈ relationIdeal H g) ∧
      relationIdeal H g ≤ Ideal.span (Set.range t) ⊔ relationIdeal H g ^ 2 := by
  have := finite_quotient_decomposables (H := H)
  let J := relationIdeal H g
  let D : H →ₗ[ℂ] FramedRing H g :=
    (momentMap H g).toLinearMap - Algebra.linearMap ℂ _ ∘ₗ Coalgebra.counit
  have hD : ∀ x, D x ∈ J := fun x => Ideal.subset_span ⟨x, rfl⟩
  have hD0 : ∀ {x}, Coalgebra.counit (R := ℂ) x = 0 → D x = momentMap H g x := fun {x} hx => by
    simp [D, hx]
  have hsq : ∀ x ∈ decomposables H, D x ∈ J * J := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rcases hx with hx | ⟨a, b, ha, hb, rfl⟩
      · have : D x = 0 := by simp [D, momentMap_eq_one hx, hx.counit_eq_one]
        rw [this]
        exact zero_mem _
      · rw [hD0 (by rw [Bialgebra.counit_mul, ha, zero_mul]), map_mul, ← hD0 ha, ← hD0 hb]
        exact Ideal.mul_mem_mul (hD a) (hD b)
    | zero => exact (map_zero D).symm ▸ zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smul, Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hx
  let b := finBasisOfFinrankEq ℂ (H ⧸ decomposables H) (finrank_quotient_decomposables (H := H))
  choose f hf using fun i => (decomposables H).mkQ_surjective (b i)
  refine ⟨fun i => D (f i), fun i => hD _, pow_two J ▸ Ideal.span_le.2 ?_⟩
  rintro _ ⟨x, rfl⟩
  have hx : x - ∑ i, b.repr ((decomposables H).mkQ x) i • f i ∈ decomposables H := by
    refine (Submodule.Quotient.mk_eq_zero _).1 (?_ : (decomposables H).mkQ _ = 0)
    rw [map_sub, map_sum]
    simp only [map_smul, hf, b.sum_repr, sub_self]
  have e : D x = ∑ i, b.repr ((decomposables H).mkQ x) i • D (f i) +
      D (x - ∑ i, b.repr ((decomposables H).mkQ x) i • f i) := by
    rw [map_sub, map_sum]
    simp only [map_smul, add_sub_cancel]
  show D x ∈ _
  rw [e]
  refine add_mem (Ideal.mem_sup_left (sum_mem fun i _ => ?_)) (Ideal.mem_sup_right (hsq _ hx))
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- The ideal of the relations is finitely generated. -/
theorem fg_relationIdeal [Algebra.FiniteType ℂ H] (g : ℕ) : (relationIdeal H g).FG := by
  have := Algebra.FiniteType.isNoetherianRing ℂ H
  have e : relationIdeal H g = (RingHom.ker (Bialgebra.counitAlgHom ℂ H)).map (momentMap H g) := by
    refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.map_le_iff_le_comap.2 fun x hx => ?_)
    · rintro _ ⟨x, rfl⟩
      have h1 := Ideal.mem_map_of_mem (momentMap H g)
        (I := RingHom.ker (Bialgebra.counitAlgHom ℂ H)) (counit_sub x)
      rwa [map_sub, map_smul, map_one, ← Algebra.algebraMap_eq_smul_one] at h1
    · have h1 : momentMap H g x - algebraMap ℂ _ (Coalgebra.counit (R := ℂ) x) ∈ relationIdeal H g :=
        Ideal.subset_span ⟨x, rfl⟩
      rwa [show Coalgebra.counit (R := ℂ) x = 0 from hx, map_zero, sub_zero] at h1
  exact e ▸ ((isNoetherianRing_iff_ideal_fg H).1 inferInstance _).map _

/-- Relations that generate all relations up to products generate them near every point of
`G ^ (2 g)` at which the product of the commutators is the identity. -/
theorem map_relationIdeal_eq_span [Algebra.FiniteType ℂ H] {g : ℕ} {ι : Type*}
    {t : ι → FramedRing H g} (ht : ∀ i, t i ∈ relationIdeal H g)
    (hle : relationIdeal H g ≤ Ideal.span (Set.range t) ⊔ relationIdeal H g ^ 2)
    (q : Ideal (FramedRing H g)) [q.IsPrime] (hq : relationIdeal H g ≤ q) :
    (relationIdeal H g).map (algebraMap _ (Localization.AtPrime q)) =
      Ideal.span (Set.range fun i => algebraMap _ (Localization.AtPrime q) (t i)) := by
  refine le_antisymm ?_ (Ideal.span_le.2 ?_)
  · refine Submodule.le_of_le_smul_of_le_jacobson_bot
      (I := (relationIdeal H g).map (algebraMap _ _)) ((fg_relationIdeal g).map _) ?_ ?_
    · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top,
        ← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.map_mono hq
    · have h1 := Ideal.map_mono (f := algebraMap _ (Localization.AtPrime q)) hle
      rw [pow_two, Ideal.map_sup, Ideal.map_mul, Ideal.map_span, ← Set.range_comp] at h1
      exact h1
  · rintro _ ⟨i, rfl⟩
    exact Ideal.mem_map_of_mem _ (ht i)

/-- **The relations near a point.** In the local ring of a point of `G ^ (2 g)` at which the product
of the commutators is the identity, the ideal of the relations is generated by as many relations as
the dimension of the common kernel of the characters of `G`. -/
theorem exists_generators [Algebra.FiniteType ℂ H] (g : ℕ) (q : Ideal (FramedRing H g)) [q.IsPrime]
    (hq : relationIdeal H g ≤ q) :
    ∃ t : Fin (finrank ℂ (characterKernel ℂ H)) → FramedRing H g, (∀ i, t i ∈ relationIdeal H g) ∧
      (relationIdeal H g).map (algebraMap _ (Localization.AtPrime q)) =
        Ideal.span (Set.range fun i => algebraMap _ (Localization.AtPrime q) (t i)) :=
  let ⟨t, ht, hle⟩ := exists_le_span_sup_sq (H := H) g
  ⟨t, ht, map_relationIdeal_eq_span ht hle q hq⟩

end StatementNotions.SurfaceRelations
