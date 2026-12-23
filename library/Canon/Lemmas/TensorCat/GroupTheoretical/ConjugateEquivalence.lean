/-
Module categories of conjugated twisted group algebras are equivalent, and conversely.
-/
import Canon.Lemmas.TensorCat.GroupTheoretical.ConjugateCochain
import Canon.Lemmas.TensorCat.GroupTheoretical.Translation
import Canon.Lemmas.TensorCat.GroupTheoretical.TwistedAlgebraModules
import Canon.Lemmas.CategoryTheory.TensorInverse

/-!
# The equivalence criterion for module categories of twisted group algebras

Two twisted group algebras `A(L, ψ)` and `A'(L', ψ')` in `Vec_G^ω`, with `ω` normalised, have
equivalent right module categories of left modules exactly when `L' = g⁻¹ L g` for some `g`
and `ψ'` is cohomologous to the corrected conjugate of `ψ` by `g`.

* `TensorCat.RightAction.IsTwistedGroupAlgebra.exists_conjugate_of_equivalence`: an equivalence
  gives such a `g` and the coboundary.
* `TensorCat.RightAction.IsTwistedGroupAlgebra.exists_equivalence_of_conjugate`: such a `g`
  gives an equivalence, left translation by `δ_{g⁻¹}`.
-/

universe u v

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalRightAction groupCohomology
open scoped MonObj

namespace TensorCat

namespace VecG

variable {k : Type u} [Field k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The tensor product of two lines of inverse degrees is the unit. -/
def singleTensorUnitIso (a b : G) (h : a * b = 1) : single k ω a ⊗ single k ω b ≅ 𝟙_ (VecG k ω) :=
  monoIso (X := single k ω a ⊗ single k ω b) (Y := 𝟙_ (VecG k ω)) (Equiv.prodPUnit PUnit)
    (fun _ => h.symm) (fun _ => 1)

/-- Tensoring on the left with a line is an equivalence. -/
theorem isEquivalence_tensorLeft_single (g : G) :
    (tensorLeft (single k ω g)).IsEquivalence :=
  isEquivalence_tensorLeft_of_tensorIso (singleTensorUnitIso g g⁻¹ (mul_inv_cancel g))
    (singleTensorUnitIso g⁻¹ g (inv_mul_cancel g))

end VecG

namespace RightAction

open VecG FreeLeftModule

variable {k : Type u} [Field k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

namespace IsTwistedGroupAlgebra

variable {A A' : VecG k ω} [MonObj A] [MonObj A'] {L L' : Subgroup G} {ψ : L → L → kˣ}
  {ψ' : L' → L' → kˣ} {e : L ≃ A.ι} {e' : L' ≃ A'.ι}

omit [MonObj A'] in
/-- The unit of a twisted group algebra is `ψ(1,1)⁻¹` times the basis vector of `1`. -/
theorem mat_one_mul (hω : IsNormalizedMulCocycle₃ ω.1) (hA : IsTwistedGroupAlgebra A L ψ e) :
    mat η[A] PUnit.unit (e 1) * (ψ 1 1 : k) = 1 := by
  have h := congrArg (fun f => mat f ((PUnit.unit, e 1) : PUnit × A.ι) (e 1)) (MonObj.one_mul A)
  change mat (η[A] ▷ A ≫ μ) ((PUnit.unit, e 1) : PUnit × A.ι) (e 1) =
    mat (λ_ A).hom ((PUnit.unit, e 1) : PUnit × A.ι) (e 1) at h
  rw [mat_comp_apply, mat_leftUnitor_hom, if_pos rfl] at h
  erw [Finset.sum_eq_single ((e 1, e 1) : A.ι × A.ι)] at h
  · rw [mat_whiskerRight, if_pos rfl, hA.mat_mul_apply, if_pos (by rw [one_mul]),
      show ω.1 1 1 (A.deg (e 1)) = 1 from hω.2 1 _, inv_one, Units.val_one] at h
    exact h
  · rintro ⟨p, q⟩ - hpq
    rw [mat_whiskerRight]
    split_ifs with h1
    · obtain ⟨a, rfl⟩ := e.surjective p
      rw [mat_eq_zero η[A] (fun hd => hpq ?_), zero_mul]
      change (1 : G) = A.deg (e a) at hd
      rw [hA.deg_eq] at hd
      obtain rfl : a = 1 := Subtype.ext hd.symm
      exact Prod.ext rfl h1.symm
    · rw [zero_mul]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

omit [MonObj A] [MonObj A'] in
/-- The basis of `A' ⊗ δ_{g⁻¹}` is that of `δ_{g⁻¹} ⊗ A`. -/
def moveEquiv (e : L ≃ A.ι) (e' : L' ≃ A'.ι) (g : G)
    (hL : L' = L.comap (MulAut.conj g : G →* G)) : A'.ι × PUnit.{1} ≃ PUnit.{1} × A.ι where
  toFun p := (PUnit.unit, e (conjElem L g ⟨e'.symm p.1, hL ▸ (e'.symm p.1).2⟩))
  invFun q := (e' ⟨g⁻¹ * e.symm q.2 * g, by
    rw [hL, Subgroup.mem_comap]
    change g * (g⁻¹ * (e.symm q.2 : G) * g) * g⁻¹ ∈ L
    simp [mul_assoc]⟩, PUnit.unit)
  left_inv p := Prod.ext ((Equiv.eq_symm_apply e').mp (Subtype.ext (by
    simp [conjElem, mul_assoc]))) rfl
  right_inv q := Prod.ext rfl ((Equiv.eq_symm_apply e).mp (Subtype.ext (by
    simp [conjElem, mul_assoc])))

/-- `A'` moves past `δ_{g⁻¹}` with the scalars `f`. -/
def moveIso (hA : IsTwistedGroupAlgebra A L ψ e) (hA' : IsTwistedGroupAlgebra A' L' ψ' e')
    (g : G) (hL : L' = L.comap (MulAut.conj g : G →* G)) (f : L' → kˣ) :
    A' ⊗ single k ω g⁻¹ ≅ single k ω g⁻¹ ⊗ A :=
  monoIso (X := A' ⊗ single k ω g⁻¹) (Y := single k ω g⁻¹ ⊗ A) (moveEquiv e e' g hL) (fun p => by
    change g⁻¹ * A.deg (e (conjElem L g ⟨e'.symm p.1, _⟩)) = A'.deg p.1 * g⁻¹
    conv_rhs => rw [← e'.apply_symm_apply p.1, hA'.deg_eq]
    rw [hA.deg_eq]
    simp [conjElem, mul_assoc]) fun p => f (e'.symm p.1)

/-- The matrix entries of the isomorphism that moves the algebra by `g`. -/
theorem mat_moveIso (hA : IsTwistedGroupAlgebra A L ψ e)
    (hA' : IsTwistedGroupAlgebra A' L' ψ' e') (g : G)
    (hL : L' = L.comap (MulAut.conj g : G →* G)) (f : L' → kˣ) (x : L') (b : L) :
    mat (hA.moveIso hA' g hL f).hom ((e' x, PUnit.unit) : A'.ι × PUnit)
        ((PUnit.unit, e b) : PUnit × A.ι) =
      if e (conjElem L g ⟨x, hL ▸ x.2⟩) = e b then (f x : k) else 0 := by
  change (if moveEquiv e e' g hL (e' x, PUnit.unit) = (PUnit.unit, e b)
    then ((f (e'.symm (e' x)) : kˣ) : k) else 0) = _
  have hx : e (conjElem L g ⟨e'.symm (e' x), hL ▸ (e'.symm (e' x)).2⟩) =
      e (conjElem L g ⟨x, hL ▸ x.2⟩) := congrArg e (Subtype.ext (by simp [conjElem]))
  have hq : moveEquiv e e' g hL (e' x, PUnit.unit) = (PUnit.unit, e b) ↔
      e (conjElem L g ⟨x, hL ▸ x.2⟩) = e b :=
    ⟨fun h => hx.symm.trans (congrArg Prod.snd h), fun h => Prod.ext rfl (hx.trans h)⟩
  rw [e'.symm_apply_apply]
  by_cases h : e (conjElem L g ⟨x, hL ▸ x.2⟩) = e b
  · rw [if_pos (hq.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hq.mp h')), if_neg h]

/-- Scalars turning `ψ'` into the moved `ψ` give an intertwiner. -/
theorem isIntertwiner_moveIso (hω : IsNormalizedMulCocycle₃ ω.1)
    (hA : IsTwistedGroupAlgebra A L ψ e) (hA' : IsTwistedGroupAlgebra A' L' ψ' e') (g : G)
    (hL : L' = L.comap (MulAut.conj g : G →* G)) (f : L' → kˣ)
    (hf : ∀ x y : L', ψ' x y * f (x * y) = f x * f y * (moveCorrection ω.1 g x y *
      ψ (conjElem L g ⟨x, hL ▸ x.2⟩) (conjElem L g ⟨y, hL ▸ y.2⟩))) :
    LeftTranslation.IsIntertwiner (hA.moveIso hA' g hL f) := by
  constructor
  · apply hom_ext
    rintro ⟨i, j⟩ ⟨i', q⟩
    cases i
    cases j
    cases i'
    obtain ⟨b, rfl⟩ := e.surjective q
    rw [mat_comp_apply]
    erw [Finset.sum_eq_single ((e' 1, PUnit.unit) : A'.ι × PUnit)]
    rotate_left
    · rintro ⟨p, l⟩ - hp
      cases l
      obtain ⟨x, rfl⟩ := e'.surjective p
      rw [mat_whiskerRight, if_pos rfl, mat_eq_zero η[A'] (fun hd => hp ?_), zero_mul]
      change (1 : G) = A'.deg (e' x) at hd
      rw [hA'.deg_eq] at hd
      obtain rfl : x = 1 := Subtype.ext hd.symm
      rfl
    · intro h
      exact absurd (Finset.mem_univ _) h
    rw [mat_whiskerRight, if_pos rfl, mat_moveIso, mat_leftUnitor_hom_comp,
      mat_rightUnitor_inv_comp, mat_whiskerLeft, if_pos rfl,
      show ω.1 1 1 (Obj.deg (single k ω g⁻¹) PUnit.unit) = 1 from hω.2 1 _,
      show ω.1 (Obj.deg (single k ω g⁻¹) PUnit.unit) 1 1 = 1 from hω.2 _ 1]
    simp only [inv_one, Units.val_one, one_mul]
    have h1 : conjElem L g ⟨(1 : L'), hL ▸ (1 : L').2⟩ = 1 := Subtype.ext (by simp [conjElem])
    rw [h1]
    by_cases hb : b = 1
    · subst hb
      rw [if_pos rfl]
      have e1 := congrArg Units.val (hf 1 1)
      rw [h1, moveCorrection] at e1
      simp only [Subgroup.coe_one, mul_one, mul_inv_cancel, hω.2, hω.map_one_fst,
        inv_one, one_mul, Units.val_mul] at e1
      have u := hA.mat_one_mul hω
      have u' := hA'.mat_one_mul hω
      have hf1 : (f 1 : k) ≠ 0 := Units.ne_zero _
      have e2 : (ψ' 1 1 : k) = f 1 * ψ 1 1 := by
        apply mul_right_cancel₀ hf1
        linear_combination e1
      apply mul_right_cancel₀ (Units.ne_zero (ψ 1 1))
      rw [u, ← u', e2]
      ring
    · rw [if_neg (fun h => hb (e.injective h).symm), mul_zero]
      refine (mat_eq_zero η[A] fun hd => hb (Subtype.ext ?_)).symm
      change (1 : G) = A.deg (e b) at hd
      rw [hA.deg_eq] at hd
      exact hd.symm
  · apply hom_ext
    rintro ⟨⟨p, q⟩, l⟩ ⟨i, w⟩
    cases l
    cases i
    obtain ⟨x, rfl⟩ := e'.surjective p
    obtain ⟨y, rfl⟩ := e'.surjective q
    obtain ⟨c, rfl⟩ := e.surjective w
    rw [mat_comp_apply]
    erw [Finset.sum_eq_single ((e' (x * y), PUnit.unit) : A'.ι × PUnit)]
    rotate_left
    · rintro ⟨p, l⟩ - hp
      cases l
      rw [mat_whiskerRight, if_pos rfl, hA'.mat_mul_apply,
        if_neg (fun h => hp (Prod.ext h rfl)), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
    rw [mat_associator_hom_comp, mat_comp_apply]
    erw [Finset.sum_eq_single ((e' x, (PUnit.unit, e (conjElem L g ⟨y, hL ▸ y.2⟩))) :
      A'.ι × PUnit × A.ι)]
    rotate_left
    · rintro ⟨p, i, q⟩ - hp
      cases i
      obtain ⟨b, rfl⟩ := e.surjective q
      rw [mat_whiskerLeft]
      split_ifs with h1
      · rw [mat_moveIso, if_neg (fun h => hp (Prod.ext h1.symm (Prod.ext rfl h.symm))),
          zero_mul]
      · rw [zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
    rw [mat_whiskerLeft, if_pos rfl, mat_associator_inv_comp, mat_comp_apply]
    erw [Finset.sum_eq_single (((PUnit.unit, e (conjElem L g ⟨x, hL ▸ x.2⟩)),
      e (conjElem L g ⟨y, hL ▸ y.2⟩)) : (PUnit × A.ι) × A.ι)]
    rotate_left
    · rintro ⟨⟨i, p⟩, q⟩ - hp
      cases i
      obtain ⟨a, rfl⟩ := e.surjective p
      rw [mat_whiskerRight]
      split_ifs with h1
      · rw [mat_moveIso, if_neg (fun h => hp (Prod.ext (Prod.ext rfl h.symm) h1.symm)), zero_mul]
      · rw [zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
    rw [mat_whiskerRight, if_pos rfl, mat_whiskerRight, if_pos rfl, hA'.mat_mul,
      mat_associator_hom_comp, mat_whiskerLeft, if_pos rfl, hA.mat_mul_apply, mat_moveIso,
      mat_moveIso, mat_moveIso, if_pos rfl, if_pos rfl, hA.deg_eq, hA.deg_eq, hA'.deg_eq,
      hA'.deg_eq]
    have hm : conjElem L g ⟨((x * y : L') : G), hL ▸ (x * y).2⟩ =
        conjElem L g ⟨x, hL ▸ x.2⟩ * conjElem L g ⟨y, hL ▸ y.2⟩ :=
      Subtype.ext (by simp [conjElem, mul_assoc])
    rw [hm]
    by_cases hc : c = conjElem L g ⟨x, hL ▸ x.2⟩ * conjElem L g ⟨y, hL ▸ y.2⟩
    · subst hc
      rw [if_pos rfl, if_pos rfl]
      have e1 := congrArg Units.val (hf x y)
      simp only [moveCorrection, Units.val_mul] at e1
      refine e1.trans ?_
      change (_ : k) = (ω.1 x y g⁻¹ : k) * ((f y : k) * ((((ω.1 x g⁻¹ (g * y * g⁻¹))⁻¹ : kˣ) : k) *
        ((f x : k) * ((ω.1 g⁻¹ (g * x * g⁻¹) (g * y * g⁻¹) : k) *
          (ψ (conjElem L g ⟨x, hL ▸ x.2⟩) (conjElem L g ⟨y, hL ▸ y.2⟩) : k)))))
      ring
    · rw [if_neg (fun h => hc (e.injective h).symm),
        if_neg (fun h => hc (e.injective h))]
      ring

/-- If `L' = g⁻¹ L g` and `ψ'` is cohomologous to the corrected conjugate of `ψ`, then left
translation by `δ_{g⁻¹}` is an equivalence of right module categories. -/
theorem exists_equivalence_of_conjugate (hω : IsNormalizedMulCocycle₃ ω.1)
    (hA : IsTwistedGroupAlgebra A L ψ e) (hA' : IsTwistedGroupAlgebra A' L' ψ' e') (g : G)
    (hL : L' = L.comap (MulAut.conj g : G →* G)) (c : L' → kˣ)
    (hc : ∀ x y : L', ψ' x y * c (x * y) =
      c x * c y * conjCochain ω ψ g ⟨x, hL ▸ x.2⟩ ⟨y, hL ▸ y.2⟩) :
    ∃ (F : Mod (VecG k ω) A ⥤ Mod (VecG k ω) A') (_ : F.RightLinear (VecG k ω))
      (_ : F.Additive) (_ : F.Linear k), F.IsEquivalence := by
  have hf : ∀ x y : L', ψ' x y * (c (x * y) * correctionShift ω.1 g (x * y : L')) =
      c x * correctionShift ω.1 g x * (c y * correctionShift ω.1 g y) *
        (moveCorrection ω.1 g x y *
          ψ (conjElem L g ⟨x, hL ▸ x.2⟩) (conjElem L g ⟨y, hL ▸ y.2⟩)) := by
    intro x y
    have h1 := fixCorrection_eq (g := g) hω (x : G) (y : G)
    have h2 : conjCochain ω ψ g ⟨x, hL ▸ x.2⟩ ⟨y, hL ▸ y.2⟩ = fixCorrection ω.1 g x y *
        ψ (conjElem L g ⟨x, hL ▸ x.2⟩) (conjElem L g ⟨y, hL ▸ y.2⟩) := by
      simp only [conjCochain, fixCorrection, conjElem]
      exact mul_right_comm _ _ _
    rw [← mul_assoc, hc, h2, Subgroup.coe_mul]
    calc _ = c x * c y * (fixCorrection ω.1 g x y * correctionShift ω.1 g (x * y)) *
          ψ (conjElem L g ⟨x, hL ▸ x.2⟩) (conjElem L g ⟨y, hL ▸ y.2⟩) := by ac_rfl
      _ = _ := by rw [h1]; ac_rfl
  have hi := hA.isIntertwiner_moveIso hω hA' g hL (fun x => c x * correctionShift ω.1 g x) hf
  have := isEquivalence_tensorLeft_single (ω := ω) (k := k) g⁻¹
  exact ⟨LeftTranslation.functor hi, LeftTranslation.rightLinear hi,
    LeftTranslation.additive_functor hi, LeftTranslation.linear_functor hi,
    LeftTranslation.isEquivalence_functor hi⟩

/-- The right action on modules is linear in the module maps. -/
theorem isLinearInLeft_mod : IsLinearInLeft k ω (Mod (VecG k ω) A) :=
  fun r f c => smul_actionHomLeft r f c

/-- An equivalence of the module categories makes `L'` a conjugate of `L` and `ψ'`
cohomologous to the corrected conjugate of `ψ`. -/
theorem exists_conjugate_of_equivalence (hω : IsNormalizedMulCocycle₃ ω.1)
    (hA : IsTwistedGroupAlgebra A L ψ e) (hA' : IsTwistedGroupAlgebra A' L' ψ' e')
    (F : Mod (VecG k ω) A ⥤ Mod (VecG k ω) A') [F.RightLinear (VecG k ω)] [F.Additive]
    [F.Linear k] [F.IsEquivalence] :
    ∃ (g : G) (hL : L' = L.comap (MulAut.conj g : G →* G)) (c : L' → kˣ),
      ∀ x y : L', ψ' x y * c (x * y) =
        c x * c y * conjCochain ω ψ g ⟨x, hL ▸ x.2⟩ ⟨y, hL ▸ y.2⟩ := by
  have := hA'.simple_free (1 : G)
  let N : Mod (VecG k ω) A := F.objPreimage (free A' (single k ω (1 : G)))
  have : Simple (F.obj N) := Simple.of_iso (F.objObjPreimageIso _)
  have : Simple N := (simple_obj_iff F N).1 inferInstance
  obtain ⟨g, ⟨E⟩⟩ := hA.exists_iso_free_of_simple (N := N)
  let E' : F.obj (free A (single k ω g)) ≅ free A' (single k ω (1 : G)) :=
    F.mapIso E ≪≫ F.objObjPreimageIso _
  have hmem : ∀ x : G, x ∈ L' ↔ g * x * g⁻¹ ∈ L := fun x => by
    have hx : (1 : G) * x * 1⁻¹ = x := by simp
    rw [← hA.nonempty_action_iso_iff g x, ← hx, ← hA'.nonempty_action_iso_iff 1 x, hx]
    constructor
    · rintro ⟨i⟩
      exact ⟨F.preimageIso ((Functor.RightLinear.μᵣIso F _ _).symm ≪≫
        actionLeftMapIso E' _ ≪≫ i ≪≫ E'.symm)⟩
    · rintro ⟨i⟩
      exact ⟨actionLeftMapIso E'.symm _ ≪≫ Functor.RightLinear.μᵣIso F _ _ ≪≫
        F.mapIso i ≪≫ E'⟩
  have hL : L' = L.comap (MulAut.conj g : G →* G) := Subgroup.ext hmem
  subst hL
  have h1 : L.comap (MulAut.conj g : G →* G) =
      (L.comap (MulAut.conj g : G →* G)).comap (MulAut.conj (1 : G) : G →* G) := by
    ext x
    simp
  have hξ : IsStableCochain (ω := ω) (free A' (single k ω (1 : G)))
      (L.comap (MulAut.conj g : G →* G)) ψ' :=
    (hA'.isStableCochain_free 1).comapEq h1 ψ' fun x y => by
      simp only [conjCochain, conjElem]
      simp [hω.map_one_fst, hω.2, hω.map_one_thd]
  obtain ⟨c, hc⟩ := IsStableCochain.cohomologous (isLinearInLeft_mod (A := A'))
    (hA'.id_free_ne_zero (single k ω (1 : G))) (hA'.exists_eq_smul_id (single k ω (1 : G)))
    (((hA.isStableCochain_free g).map F).ofIso E') hξ
  exact ⟨g, rfl, c, hc⟩

end IsTwistedGroupAlgebra

end RightAction

end TensorCat
