import Canon.Lemmas.VonNeumann.ConnesFusion.Coherence
import Canon.Lemmas.VonNeumann.NormalHom.Range
import Canon.Lemmas.VonNeumann.NormalHom.Kernel
import Canon.Lemmas.Subfactor.ZigzagExpectation
import Canon.Lemmas.Subfactor.CompleteInequalityBasis

/-!
# A dualizable bimodule has finite index

Let `X` be an `M`-`N`-bimodule and `Y` an `N`-`M`-bimodule with morphisms
`R : L²M ⟶ X ⊠ Y` and `T : L²N ⟶ Y ⊠ X` satisfying the zigzag identity
`(1 ⊠ T⋆) ∘ (R ⊠ 1) = 1` on `X`. Then the algebra `X.left M` inside the commutant of the right
action of `N` is the image of a conditional expectation with the complete inequality of Pimsner
and Popa, so for an infinite factor `M` on a separable space the index of Kosaki is finite.

## Main results

* `VonNeumannAlgebra.Bimodule.rightCommutant`, `leftImage`: the two algebras of the inclusion.
* `VonNeumannAlgebra.Bimodule.exists_isExpectation_of_zigzag`: the expectation.
* `VonNeumannAlgebra.Bimodule.exists_kosakiIndex_ne_top_of_zigzag`: finite index.
-/

universe u

open CategoryTheory
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

open StandardForm

variable {H K L H' : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  {M : VonNeumannAlgebra H} {M' : VonNeumannAlgebra H'}
  {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}

/-- The adjoint of a map that commutes with two right actions commutes with them too. -/
theorem adjoint_comp_right {X : Bimodule M N} {X' : Bimodule M' N}
    {A : X.space →L[ℂ] X'.space}
    (hA : ∀ y, A ∘L (X.right y).unop = (X'.right y).unop ∘L A) (y : N.toStarSubalgebra) :
    ContinuousLinearMap.adjoint A ∘L (X'.right y).unop =
      (X.right y).unop ∘L ContinuousLinearMap.adjoint A := by
  have h := congrArg ContinuousLinearMap.adjoint (hA (star y))
  simp only [ContinuousLinearMap.adjoint_comp, StandardForm.adjoint_right, star_star] at h
  exact h.symm

namespace RelativeTensorProduct

variable {S : StandardForm N} {X : Bimodule M N} {X' : Bimodule M' N} {Y : Bimodule N P}
  (F : RelativeTensorProduct S X Y) (F' : RelativeTensorProduct S X' Y)

/-- The adjoint of the map induced by `A` is the map induced by the adjoint of `A`. -/
theorem adjoint_mapFirst (A : X.space →L[ℂ] X'.space) (hA) :
    ContinuousLinearMap.adjoint (F.mapFirst F' A hA) =
      F'.mapFirst F (ContinuousLinearMap.adjoint A) (adjoint_comp_right hA) := by
  refine F'.ext_tmul fun ξ η => F.eq_of_inner_tmul fun ζ θ => ?_
  rw [mapFirst_tmul, ContinuousLinearMap.adjoint_inner_right, mapFirst_tmul, F'.inner_tmul,
    F.inner_tmul]
  congr 3
  refine S.rep_injective ?_
  rw [rep_innerN, rep_innerN, coe_boundedVectorsComp, coe_boundedVectorsComp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]

/-- The induced map depends on the operator only. -/
theorem mapFirst_congr {A B : X.space →L[ℂ] X'.space} (h : A = B) (hA) (hB) :
    F.mapFirst F' A hA = F.mapFirst F' B hB := by subst h; rfl

/-- The identity induces the identity. -/
theorem mapFirst_one (hA) : F.mapFirst F (1 : X.space →L[ℂ] X.space) hA = 1 :=
  F.ext_tmul fun ξ η => by
    rw [mapFirst_tmul, one_apply_eq_self]
    exact congrArg (F.tmul · η) (Subtype.ext (ContinuousLinearMap.ext fun w => rfl))

/-- Induced maps compose. -/
theorem mapFirst_mul (A B : X.space →L[ℂ] X.space) (hA) (hB) (hAB) :
    F.mapFirst F (A * B) hAB = F.mapFirst F A hA * F.mapFirst F B hB :=
  F.ext_tmul fun ξ η => by
    rw [mul_apply_eq_comp, mapFirst_tmul, mapFirst_tmul, mapFirst_tmul]
    exact congrArg (F.tmul · η) (Subtype.ext (ContinuousLinearMap.ext fun w => rfl))

/-- Induced maps add. -/
theorem mapFirst_add (A B : X.space →L[ℂ] X'.space) (hA) (hB) (hAB) :
    F.mapFirst F' (A + B) hAB = F.mapFirst F' A hA + F.mapFirst F' B hB :=
  F.ext_tmul fun ξ η => by
    rw [add_apply, mapFirst_tmul, mapFirst_tmul, mapFirst_tmul, ← F'.add_tmul]
    exact congrArg (F'.tmul · η) (Subtype.ext (ContinuousLinearMap.ext fun w => rfl))

/-- Induced maps respect scalars. -/
theorem mapFirst_smul (c : ℂ) (A : X.space →L[ℂ] X'.space) (hA) (hcA) :
    F.mapFirst F' (c • A) hcA = c • F.mapFirst F' A hA :=
  F.ext_tmul fun ξ η => by
    rw [smul_apply, mapFirst_tmul, mapFirst_tmul, ← F'.smul_tmul]
    exact congrArg (F'.tmul · η) (Subtype.ext (ContinuousLinearMap.ext fun w => rfl))

/-- The left action is induced by the left action of the first factor. -/
theorem mapFirst_left (x : M.toStarSubalgebra) (hA) :
    F.mapFirst F (X.left x) hA = F.toBimodule.left x :=
  F.ext_tmul fun ξ η => by rw [mapFirst_tmul, F.left_tmul_comp]

/-- The zero map induces zero. -/
theorem mapFirst_zero (hA) : F.mapFirst F' (0 : X.space →L[ℂ] X'.space) hA = 0 := by
  refine F.ext_tmul fun ξ η => ?_
  rw [mapFirst_tmul, zero_apply]
  refine Eq.trans ?_ (LinearMap.map_zero₂ F'.tmulₗ η)
  exact congrArg (fun ζ => F'.tmul ζ η) (Subtype.ext (ContinuousLinearMap.ext fun w => rfl))

/-- The map induced on the first factor commutes with the right action. -/
theorem mapFirst_comp_right (A : X.space →L[ℂ] X'.space) (hA) (z : P.toStarSubalgebra) :
    F.mapFirst F' A hA ∘L (F.toBimodule.right z).unop =
      (F'.toBimodule.right z).unop ∘L F.mapFirst F' A hA :=
  F.ext_tmul fun ξ η => by
    simp only [ContinuousLinearMap.comp_apply, F.tmul_right, mapFirst_tmul, F'.tmul_right]

end RelativeTensorProduct

namespace Bimodule

/-- The commutant of the right action, as a von Neumann algebra. -/
def rightCommutant (X : Bimodule M N) : VonNeumannAlgebra X.space :=
  ofCommutant (Set.range fun y => (X.right y).unop)

/-- Membership in the commutant of the right action. -/
theorem mem_rightCommutant {X : Bimodule M N} {a : X.space →L[ℂ] X.space} :
    a ∈ X.rightCommutant ↔ ∀ y, a ∘L (X.right y).unop = (X.right y).unop ∘L a := by
  rw [rightCommutant, mem_ofCommutant_of_star_mem]
  · exact ⟨fun h y => (h _ ⟨y, rfl⟩).symm, by rintro h _ ⟨y, rfl⟩; exact (h y).symm⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨star y, by simp only [map_star, MulOpposite.unop_star]⟩

/-- The image of the left action, as a von Neumann algebra. -/
def leftImage (X : Bimodule M N) : VonNeumannAlgebra X.space :=
  IsNormalMap.range X.left X.left_normal

/-- The left action lies in the commutant of the right one. -/
theorem leftImage_le_rightCommutant (X : Bimodule M N) : X.leftImage ≤ X.rightCommutant := by
  intro a ha
  obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.mp ha
  exact mem_rightCommutant.mpr fun y => X.left_right_comm x y

/-- On a nonzero space the left action of a factor is injective. -/
theorem left_injective (hM : M.IsFactorB) (X : Bimodule M N) [Nontrivial X.space] :
    Function.Injective X.left := by
  obtain ⟨z, hz, hzc, hz1, hker, -⟩ :=
    IsNormalMap.exists_central_projection_ker X.left X.left_normal
  obtain ⟨c, hc⟩ := hM (z : H →L[ℂ] H) z.2 (mem_commutant_iff.mpr fun g hg =>
    congrArg Subtype.val (hzc ⟨g, hg⟩).eq)
  have hz' : z = c • (1 : M.toStarSubalgebra) := Subtype.ext hc
  have hc1 : c • (1 : X.space →L[ℂ] X.space) = 1 := by
    rw [← map_one X.left, ← map_smul, ← hz', hz1, map_one]
  obtain ⟨v, hv⟩ := exists_ne (0 : X.space)
  have hc2 : c = 1 := by
    refine smul_left_injective ℂ hv ?_
    simpa using congrArg (fun T : X.space →L[ℂ] X.space => T v) hc1
  rw [hc2, one_smul] at hz'
  intro a b hab
  have h := (hker (a - b)).mp (by rw [map_sub, hab, sub_self])
  rw [hz', mul_one] at h
  exact sub_eq_zero.mp h

/-- On a nonzero space the image of a factor under the left action is a factor. -/
theorem isFactorB_leftImage (hM : M.IsFactorB) (X : Bimodule M N) [Nontrivial X.space] :
    X.leftImage.IsFactorB := by
  intro a ha ha'
  obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.mp ha
  obtain ⟨c, hc⟩ := hM (x : H →L[ℂ] H) x.2 (mem_commutant_iff.mpr fun g hg => by
    refine congrArg Subtype.val (left_injective hM X (a₁ := ⟨g, hg⟩ * x) (a₂ := x * ⟨g, hg⟩) ?_)
    rw [map_mul, map_mul]
    exact mem_commutant_iff.mp ha' _ (IsNormalMap.mem_range.mpr ⟨⟨g, hg⟩, rfl⟩))
  exact ⟨c, by rw [show x = c • (1 : M.toStarSubalgebra) from Subtype.ext hc, map_smul, map_one]⟩

section Zigzag

variable {SM : StandardForm M} {SN : StandardForm N} {X : Bimodule M N} {Y : Bimodule N M}
  (F : RelativeTensorProduct SN X Y) (G : RelativeTensorProduct SM Y X)
  (LX : RelativeTensorProduct SM SM.toBimodule X)
  (FX : RelativeTensorProduct SM F.toBimodule X)
  (XG : RelativeTensorProduct SN X G.toBimodule)
  (XR : RelativeTensorProduct SN X SN.toBimodule)

/-- The representation `a ↦ (a ⊠ 1) ⊠ 1` of the commutant of the right action. -/
def ampRep : X.rightCommutant.toStarSubalgebra →⋆ₐ[ℂ]
    (FX.toBimodule.space →L[ℂ] FX.toBimodule.space) where
  toFun a := FX.mapFirst FX (F.mapFirst F a (mem_rightCommutant.mp a.2))
    (F.mapFirst_comp_right F _ _)
  map_one' := (FX.mapFirst_congr FX (F.mapFirst_one (mem_rightCommutant.mp (one_mem _))) _
      (fun _ => rfl)).trans (FX.mapFirst_one _)
  map_mul' a b := (FX.mapFirst_congr FX (F.mapFirst_mul _ _ (mem_rightCommutant.mp a.2)
      (mem_rightCommutant.mp b.2) (mem_rightCommutant.mp (mul_mem a.2 b.2))) _
      (fun z => by
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc, F.mapFirst_comp_right,
          ← ContinuousLinearMap.comp_assoc, F.mapFirst_comp_right,
          ContinuousLinearMap.comp_assoc])).trans (FX.mapFirst_mul _ _ _ _ _)
  map_zero' := (FX.mapFirst_congr FX (F.mapFirst_zero F (mem_rightCommutant.mp (zero_mem _))) _
      (fun z => by rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero])).trans
      (FX.mapFirst_zero FX _)
  map_add' a b := (FX.mapFirst_congr FX (F.mapFirst_add F _ _ (mem_rightCommutant.mp a.2)
      (mem_rightCommutant.mp b.2) (mem_rightCommutant.mp (add_mem a.2 b.2))) _
      (fun z => by
        rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, F.mapFirst_comp_right,
          F.mapFirst_comp_right])).trans (FX.mapFirst_add FX _ _ _ _ _)
  commutes' c := by
    have hc : ∀ {Z : Bimodule M M} (z : M.toStarSubalgebra),
        (c • (1 : Z.space →L[ℂ] Z.space)) ∘L (Z.right z).unop =
          (Z.right z).unop ∘L (c • (1 : Z.space →L[ℂ] Z.space)) := fun z => by
      rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
      rfl
    have hcX : ∀ z, (c • (1 : X.space →L[ℂ] X.space)) ∘L (X.right z).unop =
        (X.right z).unop ∘L (c • (1 : X.space →L[ℂ] X.space)) := fun z => by
      rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
      rfl
    refine (FX.mapFirst_congr FX ?_ _ (hc (Z := F.toBimodule))).trans
      ((FX.mapFirst_smul FX c 1 (fun _ => ContinuousLinearMap.ext fun _ => rfl) _).trans ?_)
    · exact (F.mapFirst_congr F (Algebra.algebraMap_eq_smul_one c) _ hcX).trans
        ((F.mapFirst_smul F c 1 (fun _ => ContinuousLinearMap.ext fun _ => rfl) _).trans
          (congrArg (c • ·) (F.mapFirst_one _)))
    · exact (congrArg (c • ·) (FX.mapFirst_one _)).trans (Algebra.algebraMap_eq_smul_one c).symm
  map_star' a := by
    rw [ContinuousLinearMap.star_eq_adjoint, FX.adjoint_mapFirst]
    refine FX.mapFirst_congr FX ?_ _ _
    rw [F.adjoint_mapFirst]
    exact F.mapFirst_congr F rfl _ _

/-- The value of the representation. -/
theorem ampRep_tmul (a : X.rightCommutant.toStarSubalgebra) (θ ζ) :
    ampRep F FX a (FX.tmul θ ζ) = FX.tmul (SM.boundedVectorsComp
      (F.mapFirst F a (mem_rightCommutant.mp a.2)) (F.mapFirst_comp_right F _ _) θ) ζ :=
  FX.mapFirst_tmul FX _ _ θ ζ

/-- **Expectation of a zigzag.** A zigzag `(1 ⊠ T⋆) ∘ (R ⊠ 1) = 1` on `X` gives an expectation of
the commutant of the right action onto the image of the left one, with the complete inequality of
Pimsner and Popa. -/
theorem exists_isExpectation_of_zigzag [Nontrivial X.space] (hM : M.IsFactorB)
    (R : SM.toBimodule ⟶ F.toBimodule) (T : SN.toBimodule ⟶ G.toBimodule)
    (lam : LX.toBimodule ≅ X) (assoc : FX.toBimodule ≅ XG.toBimodule) (rho : XR.toBimodule ≅ X)
    (hlam : ∀ (ξ : SM.boundedVectors SM.toBimodule) (x : M.toStarSubalgebra) η,
      SM.rep x = ξ.1 → lam.hom.toCLM (LX.tmul ξ η) = X.left x η)
    (hassoc : ∀ (ξ : SN.boundedVectors X) (η : SM.boundedVectors Y)
      (ξη : SM.boundedVectors F.toBimodule) ζ, (∀ v, ξη.1 v = F.tmul ξ (η.1 v)) →
        assoc.hom.toCLM (FX.tmul ξη ζ) = XG.tmul ξ (G.tmul η ζ))
    (hrho : ∀ ξ v, rho.hom.toCLM (XR.tmul ξ v) = ξ.1 v)
    (hzig : rho.hom.toCLM ∘L
      XG.mapSecond XR (Bimodule.Hom.adjoint T).toCLM (Bimodule.Hom.adjoint T).comp_left ∘L
        assoc.hom.toCLM ∘L LX.mapFirst FX R.toCLM R.comp_right ∘L lam.inv.toCLM = 1) :
    ∃ (E : (X.space →L[ℂ] X.space) → X.space →L[ℂ] X.space) (C : ℝ),
      Subfactor.IsExpectation X.leftImage X.rightCommutant E ∧ 0 < C ∧
      ∀ (n : ℕ) (x : Fin n → X.space →L[ℂ] X.space), (∀ i, x i ∈ X.rightCommutant) →
        ∀ v : Fin n → X.space, ‖∑ i, x i (v i)‖ ^ 2 ≤
          C * (∑ i, ∑ j, ⟪v i, E (star (x i) * x j) (v j)⟫_ℂ).re := by
  set V' := LX.mapFirst FX R.toCLM R.comp_right with hV'
  set Ψ := rho.hom.toCLM ∘L
    XG.mapSecond XR (Bimodule.Hom.adjoint T).toCLM (Bimodule.Hom.adjoint T).comp_left with hΨ
  refine Subfactor.exists_isExpectation_of_zigzag (leftImage_le_rightCommutant X)
    (isFactorB_leftImage hM X) (ampRep F FX) (V' ∘L lam.inv.toCLM) (Ψ ∘L assoc.hom.toCLM)
    ?_ ?_ ?_
  -- `V` intertwines the left actions
  · intro a ha
    obtain ⟨m, rfl⟩ := IsNormalMap.mem_range.mp ha
    have hπ : ampRep F FX ⟨X.left m, leftImage_le_rightCommutant X ha⟩ = FX.toBimodule.left m := by
      rw [← FX.mapFirst_left m fun z => F.toBimodule.left_right_comm m z]
      exact FX.mapFirst_congr FX (F.mapFirst_left m _) _ _
    have hV'l : FX.toBimodule.left m ∘L V' = V' ∘L LX.toBimodule.left m := by
      refine LX.ext_tmul fun ξ η => ?_
      simp only [hV', ContinuousLinearMap.comp_apply, LX.left_tmul_comp,
        RelativeTensorProduct.mapFirst_tmul, FX.left_tmul_comp]
      refine congrArg (FX.tmul · η) (Subtype.ext (ContinuousLinearMap.ext fun v => ?_))
      exact (congrArg (fun A => A (ξ.1 v)) (R.comp_left m)).symm
    rw [hπ, ← ContinuousLinearMap.comp_assoc, hV'l, ContinuousLinearMap.comp_assoc,
      ← lam.inv.comp_left m, ← ContinuousLinearMap.comp_assoc]
  -- the compressions lie in the image of `M`
  · intro a
    set A := F.mapFirst F (a : X.space →L[ℂ] X.space) (mem_rightCommutant.mp a.2) with hA
    set B := ContinuousLinearMap.adjoint R.toCLM ∘L A ∘L R.toCLM with hB
    have hBc : ∀ z, B ∘L (SM.right z).unop = (SM.right z).unop ∘L B := fun z => by
      refine ContinuousLinearMap.ext fun v => ?_
      have e1 : R.toCLM ((SM.right z).unop v) = (F.toBimodule.right z).unop (R.toCLM v) :=
        DFunLike.congr_fun (R.comp_right z) v
      have e2 : A ((F.toBimodule.right z).unop (R.toCLM v)) =
          (F.toBimodule.right z).unop (A (R.toCLM v)) :=
        DFunLike.congr_fun (F.mapFirst_comp_right F _ _ z) _
      have e3 : ContinuousLinearMap.adjoint R.toCLM ((F.toBimodule.right z).unop (A (R.toCLM v))) =
          (SM.right z).unop (ContinuousLinearMap.adjoint R.toCLM (A (R.toCLM v))) :=
        DFunLike.congr_fun (adjoint_comp_right R.comp_right z) _
      exact ((congrArg (fun u => ContinuousLinearMap.adjoint R.toCLM (A u)) e1).trans
        (congrArg (ContinuousLinearMap.adjoint R.toCLM) e2)).trans e3
    obtain ⟨m, hm⟩ := SM.mem_range_rep B (Set.mem_centralizer_iff.2 fun z hz => by
      obtain ⟨y, rfl⟩ := (SM.mem_commutant z).1 hz
      exact (hBc y).symm)
    refine IsNormalMap.mem_range.mpr ⟨m, ?_⟩
    have hmem : ∀ ξ : SM.boundedVectors SM.toBimodule, ∃ x, SM.rep x = ξ.1 := fun ξ => by
      refine SM.mem_range_rep ξ.1 (Set.mem_centralizer_iff.2 fun z hz => ?_)
      obtain ⟨y, rfl⟩ := (SM.mem_commutant z).1 hz
      exact (mem_boundedVectors.1 ξ.2 y).symm
    have key : ContinuousLinearMap.adjoint V' ∘L ampRep F FX a ∘L V' =
        ContinuousLinearMap.adjoint lam.hom.toCLM ∘L X.left m ∘L lam.hom.toCLM := by
      refine LX.ext_tmul fun ξ' η' => LX.eq_of_inner_tmul fun ξ η => ?_
      obtain ⟨x, hx⟩ := hmem ξ
      obtain ⟨x', hx'⟩ := hmem ξ'
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, hV',
        RelativeTensorProduct.mapFirst_tmul, ampRep_tmul, hlam _ x _ hx, hlam _ x' _ hx',
        FX.inner_tmul]
      rw [← ContinuousLinearMap.adjoint_inner_right (X.left x),
        ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, ← mul_apply_eq_comp (X.left m), ← mul_apply_eq_comp (X.left (star x)),
        ← map_mul, ← map_mul]
      congr 3
      refine SM.rep_injective ?_
      rw [rep_innerN, map_mul, map_mul, map_star, ContinuousLinearMap.star_eq_adjoint, hx, hx', hm,
        coe_boundedVectorsComp, coe_boundedVectorsComp, coe_boundedVectorsComp,
        ContinuousLinearMap.adjoint_comp, hB]
      rfl
    have hcancel : lam.hom.toCLM ∘L lam.inv.toCLM = 1 :=
      congrArg Bimodule.Hom.toCLM lam.inv_hom_id
    calc X.left m = (ContinuousLinearMap.adjoint lam.inv.toCLM ∘L
          ContinuousLinearMap.adjoint lam.hom.toCLM) ∘L X.left m ∘L
            (lam.hom.toCLM ∘L lam.inv.toCLM) := by
          rw [← ContinuousLinearMap.adjoint_comp, hcancel, ← ContinuousLinearMap.star_eq_adjoint,
            star_one]
          rfl
      _ = ContinuousLinearMap.adjoint lam.inv.toCLM ∘L (ContinuousLinearMap.adjoint lam.hom.toCLM
            ∘L X.left m ∘L lam.hom.toCLM) ∘L lam.inv.toCLM := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = _ := by
          rw [← key, ContinuousLinearMap.adjoint_comp]
          simp only [ContinuousLinearMap.comp_assoc]
  -- naturality and the zigzag
  · intro a
    set A := F.mapFirst F (a : X.space →L[ℂ] X.space) (mem_rightCommutant.mp a.2) with hA
    set XGa := XG.mapFirst XG (a : X.space →L[ℂ] X.space) (mem_rightCommutant.mp a.2) with hXGa
    -- the inverse associator on elementary tensors
    have hinv : ∀ ξ η ζ, assoc.inv.toCLM (XG.tmul ξ (G.tmul η ζ)) =
        FX.tmul (SM.boundedVectorsComp (F.creation ξ) (F.creation_comp_right ξ) η) ζ :=
      fun ξ η ζ => by
        rw [← hassoc ξ η (SM.boundedVectorsComp (F.creation ξ) (F.creation_comp_right ξ) η) ζ
          fun v => rfl]
        exact congrArg (fun f : FX.toBimodule.space →L[ℂ] FX.toBimodule.space => f _)
          (congrArg Bimodule.Hom.toCLM assoc.hom_inv_id)
    have hnat : ampRep F FX a ∘L assoc.inv.toCLM = assoc.inv.toCLM ∘L XGa := by
      refine XG.ext_tmul fun ξ w => ?_
      have h : (ampRep F FX a ∘L assoc.inv.toCLM) ∘L XG.creation ξ =
          (assoc.inv.toCLM ∘L XGa) ∘L XG.creation ξ := G.ext_tmul fun η ζ => by
        simp only [ContinuousLinearMap.comp_apply, RelativeTensorProduct.creation_apply, hinv,
          hXGa, ampRep_tmul, RelativeTensorProduct.mapFirst_tmul]
        refine congrArg (FX.tmul · ζ) (Subtype.ext (ContinuousLinearMap.ext fun v => ?_))
        simp only [coe_boundedVectorsComp, ContinuousLinearMap.comp_apply,
          RelativeTensorProduct.creation_apply, RelativeTensorProduct.mapFirst_tmul]
      exact DFunLike.congr_fun h w
    have hΨa : Ψ ∘L XGa = (a : X.space →L[ℂ] X.space) ∘L Ψ := XG.ext_tmul fun ξ w => by
      simp only [hΨ, hXGa, ContinuousLinearMap.comp_apply, RelativeTensorProduct.mapFirst_tmul,
        RelativeTensorProduct.mapSecond_tmul, hrho, coe_boundedVectorsComp]
      rfl
    have hone : assoc.inv.toCLM ∘L assoc.hom.toCLM = 1 :=
      congrArg Bimodule.Hom.toCLM assoc.hom_inv_id
    have hone' : assoc.hom.toCLM ∘L assoc.inv.toCLM = 1 :=
      congrArg Bimodule.Hom.toCLM assoc.inv_hom_id
    refine ContinuousLinearMap.ext fun v => ?_
    have e1 := DFunLike.congr_fun hnat (assoc.hom.toCLM (V' (lam.inv.toCLM v)))
    have e2 : assoc.inv.toCLM (assoc.hom.toCLM (V' (lam.inv.toCLM v))) = V' (lam.inv.toCLM v) :=
      DFunLike.congr_fun hone _
    have e3 := DFunLike.congr_fun hΨa (assoc.hom.toCLM (V' (lam.inv.toCLM v)))
    have e4 := DFunLike.congr_fun hone' (XGa (assoc.hom.toCLM (V' (lam.inv.toCLM v))))
    have e5 := DFunLike.congr_fun hzig v
    simp only [hΨ, hV', ContinuousLinearMap.comp_apply, one_apply_eq_self] at e1 e2 e3 e4 e5 ⊢
    rw [e2] at e1
    rw [e1, e4, e3, e5]

/-- **Finite index of a dualizable bimodule.** For an infinite factor `M` and a separable `X` the
zigzag makes the index of Kosaki of some expectation of the commutant of the right action onto the
image of `M` finite. -/
theorem exists_kosakiIndex_ne_top_of_zigzag [Nontrivial X.space]
    [TopologicalSpace.SeparableSpace X.space] (hM : M.IsFactorB)
    (hX : X.rightCommutant.IsFactorB) {s : M.toStarSubalgebra} (hs : star s * s = 1)
    (hs' : s * star s ≠ 1)
    (R : SM.toBimodule ⟶ F.toBimodule) (T : SN.toBimodule ⟶ G.toBimodule)
    (lam : LX.toBimodule ≅ X) (assoc : FX.toBimodule ≅ XG.toBimodule) (rho : XR.toBimodule ≅ X)
    (hlam : ∀ (ξ : SM.boundedVectors SM.toBimodule) (x : M.toStarSubalgebra) η,
      SM.rep x = ξ.1 → lam.hom.toCLM (LX.tmul ξ η) = X.left x η)
    (hassoc : ∀ (ξ : SN.boundedVectors X) (η : SM.boundedVectors Y)
      (ξη : SM.boundedVectors F.toBimodule) ζ, (∀ v, ξη.1 v = F.tmul ξ (η.1 v)) →
        assoc.hom.toCLM (FX.tmul ξη ζ) = XG.tmul ξ (G.tmul η ζ))
    (hrho : ∀ ξ v, rho.hom.toCLM (XR.tmul ξ v) = ξ.1 v)
    (hzig : rho.hom.toCLM ∘L
      XG.mapSecond XR (Bimodule.Hom.adjoint T).toCLM (Bimodule.Hom.adjoint T).comp_left ∘L
        assoc.hom.toCLM ∘L LX.mapFirst FX R.toCLM R.comp_right ∘L lam.inv.toCLM = 1) :
    ∃ E, Subfactor.IsExpectation X.leftImage X.rightCommutant E ∧
      Subfactor.kosakiIndex X.leftImage X.rightCommutant E ≠ ⊤ := by
  obtain ⟨E, C, hE, hC0, hC⟩ := exists_isExpectation_of_zigzag F G LX FX XG XR hM R T lam assoc
    rho hlam hassoc hrho hzig
  refine ⟨E, hE, Subfactor.kosakiIndex_ne_top_of_infinite hE hC hC0.le
    (isFactorB_leftImage hM X) hX (IsNormalMap.mem_range.mpr ⟨s, rfl⟩) ?_ ?_⟩
  · rw [← map_star, ← map_mul, hs, map_one]
  · rw [← map_star, ← map_mul, ← map_one X.left]
    exact fun h => hs' (left_injective hM X h)

end Zigzag

end Bimodule

end VonNeumannAlgebra
