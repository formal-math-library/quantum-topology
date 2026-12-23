/-
The evaluation of a graph on a sphere that is cut along a circle.
-/
import Canon.Lemmas.StringNet.Planar.SphereSum

/-!
# Cutting a sphere along a circle

A graph on the sphere is cut along a circle, and the strands that the circle meets are closed on
both sides by a vertex each. The evaluation of the graph is the sum of the products of the
evaluations of the two parts, over dual bases of the colours of the two vertices.

## Main results

* `StringNet.sum_graphEvaluation_mul`: the evaluation of the graph as a sum.
-/

universe w v u

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat CombinatorialMapB

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D V E F : Type} [Finite D₁] [Finite D₂] [Finite D]
  {P : CombinatorialMapB D₁ V₁ E₁ F₁} {Q : CombinatorialMapB D₂ V₂ E₂ F₂}
  {R : CombinatorialMapB D V E F} {κ₁ : D₁ → D} {κ₂ : D₂ → D} {c₁ : D₁} {c₂ : D₂}
  (h : P.IsFaceSum Q R κ₁ κ₂ c₁ c₂) (hP : P.HasGenus 0) (hQ : Q.HasGenus 0) (hR : R.HasGenus 0)
  {o₁ : Orientation P} {o₂ : Orientation Q} {o : Orientation R}
  (ho₁ : ∀ x, o₁.1 x = o.1 (κ₁ x)) (ho₂ : ∀ x, o₂.1 x = o.1 (κ₂ x))
  {X₁ : E₁ → C} {X₂ : E₂ → C} {X : E → C}
  (hX₁ : ∀ x, X₁ (P.edge x) = X (R.edge (κ₁ x))) (hX₂ : ∀ x, X₂ (Q.edge x) = X (R.edge (κ₂ x)))
  {base₁ : {b : F₁ → D₁ // ∀ f, P.face (b f) = f}}
  {base₂ : {b : F₂ → D₂ // ∀ f, Q.face (b f) = f}} {base : {b : F → D // ∀ f, R.face (b f) = f}}
  (hb₁ : base₁.1 (P.face c₁) = c₁) (hb₂ : base₂.1 (Q.face c₂) = c₂)
  (hbase₁ : ∀ x, P.face x ≠ P.face c₁ → base.1 (R.face (κ₁ x)) = κ₁ (base₁.1 (P.face x)))
  (hbase₂ : ∀ x, Q.face x ≠ Q.face c₂ → base.1 (R.face (κ₂ x)) = κ₂ (base₂.1 (Q.face x)))
  (hinj : Set.InjOn Q.vert {x | Q.face x = Q.face c₂})
  (hrim : ∀ x, Q.face x = Q.face c₂ → Q.face (Q.flip x) ≠ Q.face c₂)
include h hP hQ hR ho₁ ho₂ hX₁ hX₂ hb₁ hb₂ hbase₁ hbase₂ hinj hrim

/-- **The evaluation of a graph on a sphere that is cut along a circle.** -/
theorem sum_graphEvaluation_mul
    (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord R.mirror (mirrorOrientation R o) (mirrorBase R base).1 X f)
    {n : ℕ} (χ₁ : Fin n → ∀ f, 𝟙_ C ⟶ boundaryWord P.mirror (mirrorOrientation P o₁)
      (mirrorBase P base₁).1 X₁ f)
    (χ₂ : Fin n → ∀ f, 𝟙_ C ⟶ boundaryWord Q.mirror (mirrorOrientation Q o₂)
      (mirrorBase Q base₂).1 X₂ f)
    (hχ₁ : ∀ a x, P.face x ≠ P.face c₁ → HEq (χ₁ a (P.face x)) (ψ (R.face (κ₁ x))))
    (hχ₂ : ∀ a x, Q.face x ≠ Q.face c₂ → HEq (χ₂ a (Q.face x)) (ψ (R.face (κ₂ x))))
    (hχ : ∀ (u : 𝟙_ C ⟶ boundaryWord P o₁ base₁.1 X₁ (P.face c₁))
      (v : 𝟙_ C ⟶ boundaryWord Q o₂ base₂.1 X₂ (Q.face c₂))
      (z : 𝟙_ C ⟶ boundaryWord P.mirror (mirrorOrientation P o₁) (mirrorBase P base₁).1 X₁
        (P.face c₁)), HEq z v → faceDuality P o₁ k X₁ base₁ (P.face c₁) z u =
          ∑ a, faceDuality P o₁ k X₁ base₁ (P.face c₁) (χ₁ a (P.face c₁)) u *
            faceDuality Q o₂ k X₂ base₂ (Q.face c₂) (χ₂ a (Q.face c₂)) v) :
    ∑ a, graphEvaluation k P.mirror hP.mirror (mirrorOrientation P o₁) (mirrorBase P base₁) X₁
          (χ₁ a) * graphEvaluation k Q.mirror hQ.mirror (mirrorOrientation Q o₂)
          (mirrorBase Q base₂) X₂ (χ₂ a) =
      graphEvaluation k R.mirror hR.mirror (mirrorOrientation R o) (mirrorBase R base) X ψ := by
  classical
  have cast_heq {A B K : C} (e : A = B) (f : K ⟶ A) : HEq (f ≫ eqToHom e) f := by
    subst e
    simp
  have hb₁' : (mirrorBase P base₁).1 (P.mirror.face (P.rot c₁)) = P.rot c₁ := by
    rw [face_mirror_rot]
    exact congrArg P.rot hb₁
  have hb₂' : (mirrorBase Q base₂).1 (Q.mirror.face (Q.rot c₂)) = Q.rot c₂ := by
    rw [face_mirror_rot]
    exact congrArg Q.rot hb₂
  have hbase₁' (x : D₁) (hx : P.mirror.face x ≠ P.mirror.face (P.rot c₁)) :
      (mirrorBase R base).1 (R.mirror.face (κ₁ x)) =
        κ₁ ((mirrorBase P base₁).1 (P.mirror.face x)) := by
    rw [face_mirror_rot] at hx
    change R.rot (base.1 (R.face (R.flip (κ₁ x)))) = κ₁ (P.rot (base₁.1 (P.face (P.flip x))))
    rw [← h.flip_left, hbase₁ _ hx, IsFaceSum.rot_of_step h.flip_left]
    exact fun y hy => h.step_left y (hy.trans_ne ((base₁.2 _).trans_ne hx))
  have hbase₂' (x : D₂) (hx : Q.mirror.face x ≠ Q.mirror.face (Q.rot c₂)) :
      (mirrorBase R base).1 (R.mirror.face (κ₂ x)) =
        κ₂ ((mirrorBase Q base₂).1 (Q.mirror.face x)) := by
    rw [face_mirror_rot] at hx
    change R.rot (base.1 (R.face (R.flip (κ₂ x)))) = κ₂ (Q.rot (base₂.1 (Q.face (Q.flip x))))
    rw [← h.flip_right, hbase₂ _ hx, IsFaceSum.rot_of_step h.flip_right]
    exact fun y hy => h.step_right y (hy.trans_ne ((base₂.2 _).trans_ne hx))
  have hinj' : Set.InjOn Q.mirror.vert {x | Q.mirror.face x = Q.mirror.face (Q.rot c₂)} := by
    have hr {x : D₂} (hx : Q.mirror.face x = Q.mirror.face (Q.rot c₂)) :
        Q.face (Q.rot⁻¹ x) = Q.face c₂ := by
      rw [face_mirror_rot] at hx
      exact (Q.face_flip_eq x).symm.trans hx
    have hv (x : D₂) : Q.vert (Q.rot⁻¹ x) = Q.vert x :=
      (Q.vert_eq_iff _ _).2 ⟨1, by simp⟩
    exact fun x hx y hy e => Q.rot⁻¹.injective
      (hinj (hr hx) (hr hy) ((hv x).trans (e.trans (hv y).symm)))
  have hrim' (x : D₂) (hx : Q.mirror.face x = Q.mirror.face (Q.rot c₂)) :
      Q.mirror.face (Q.mirror.flip x) ≠ Q.mirror.face (Q.rot c₂) := by
    rw [face_mirror_rot] at hx ⊢
    exact hrim _ hx
  obtain ⟨z, hz₁, hz₂⟩ := exists_graphEvaluation_sum k h.mirror hP.mirror hQ.mirror hR.mirror
    (o₁ := mirrorOrientation P o₁) (o₂ := mirrorOrientation Q o₂) (o := mirrorOrientation R o)
    ho₁ ho₂ hX₁ hX₂ hb₁' hb₂' hbase₁' hbase₂' ψ hinj' hrim'
  -- the letters of the two vertices
  have hlet : faceLetters P o₁ X₁ base₁.1 (P.face c₁) =
      (faceLetters Q o₂ X₂ base₂.1 (Q.face c₂)).reverse.map fun p => (!p.1, p.2) := by
    have h₁ : (walk P c₁).map (fun d => (o₁.1 d, X₁ (P.edge d))) =
        ((walk P c₁).map κ₁).map fun d => (o.1 d, X (R.edge d)) := by
      rw [List.map_map]
      exact List.map_congr_left fun d _ => Prod.ext (ho₁ d) (hX₁ d)
    rw [faceLetters, faceLetters, hb₁, hb₂, h₁, h.map_walk_rim, ← List.map_reverse, List.map_map,
      List.map_map, List.map_map]
    refine List.map_congr_left fun d _ => Prod.ext ?_ ?_
    · exact (ho₂ _).symm.trans (o₂.2 d)
    · exact (hX₂ _).symm.trans (congrArg X₂ (Q.edge_flip_eq d))
  have e₁ : boundaryWord P.mirror (mirrorOrientation P o₁) (mirrorBase P base₁).1 X₁ (P.face c₁) =
      boundaryWord Q o₂ base₂.1 X₂ (Q.face c₂) := by
    rw [boundaryWord_mirror_eq_letters, hlet, ← List.map_reverse, List.reverse_reverse, listObj_map,
      boundaryWord_eq_letters]
    simp only [Bool.not_not]
  have e₂ : boundaryWord Q.mirror.mirror (mirrorOrientation Q.mirror (mirrorOrientation Q o₂))
      (mirrorBase Q.mirror (mirrorBase Q base₂)).1 X₂ (Q.mirror.face (Q.rot c₂)) =
        boundaryWord Q o₂ base₂.1 X₂ (Q.face c₂) := by
    rw [boundaryWord_mirror_eq_letters, face_mirror_rot, faceLetters_mirror, ← List.map_reverse,
      List.reverse_reverse, listObj_map, boundaryWord_eq_letters]
    simp only [Bool.not_not]
  have hχ₁' (a : Fin n) (x : D₁) (hx : P.mirror.face x ≠ P.face c₁) :
      HEq (χ₁ a (P.mirror.face x)) (ψ (R.mirror.face (κ₁ x))) := by
    have := hχ₁ a (P.flip x) hx
    rwa [h.flip_left] at this
  have hχ₂' (a : Fin n) (x : D₂) (hx : Q.mirror.face x ≠ Q.face c₂) :
      HEq (χ₂ a (Q.mirror.face x)) (ψ (R.mirror.face (κ₂ x))) := by
    have := hχ₂ a (Q.flip x) hx
    rwa [h.flip_right] at this
  let z₁ : 𝟙_ C ⟶ boundaryWord P.mirror (mirrorOrientation P o₁) (mirrorBase P base₁).1 X₁
      (P.face c₁) := z ≫ eqToHom (by rw [face_mirror_rot])
  have hz₁z : HEq z₁ z := cast_heq _ _
  let v := z₁ ≫ eqToHom e₁
  have hv : HEq z₁ v := (cast_heq _ _).symm
  have hQv (a : Fin n) : graphEvaluation k Q.mirror hQ.mirror (mirrorOrientation Q o₂)
      (mirrorBase Q base₂) X₂ (χ₂ a) =
        faceDuality Q o₂ k X₂ base₂ (Q.face c₂) (χ₂ a (Q.face c₂)) v := by
    rw [hz₂ (χ₂ a) (v ≫ eqToHom e₂.symm) ((cast_heq _ _).trans (hv.symm.trans hz₁z))]
    · refine faceDuality_reverse k ?_ (cast_heq _ _) ?_
      · rw [face_mirror_rot]
        exact faceLetters_mirror Q o₂ X₂ base₂ _
      · rw [face_mirror_rot]
    · exact fun x hx => hχ₂' a x (by rwa [face_mirror_rot] at hx)
  -- the other colours of the first part
  have hw₁ (x : D₁) (hx : P.mirror.face x ≠ P.face c₁) :
      walk R.mirror ((mirrorBase R base).1 (R.mirror.face (κ₁ x))) =
        (walk P.mirror ((mirrorBase P base₁).1 (P.mirror.face x))).map κ₁ := by
    have hx' : P.mirror.face x ≠ P.mirror.face (P.rot c₁) := by rwa [face_mirror_rot]
    rw [hbase₁' x hx', h.mirror.map_walk_left]
    exact ((mirrorBase P base₁).2 _).trans_ne hx'
  obtain ⟨χ₀, hχ₀⟩ := exists_colours_map (M := R.mirror) (M' := P.mirror)
    (fun x => congrArg₂ signed (ho₁ x) (hX₁ x)) (A := {f | f ≠ P.face c₁}) hw₁
    (mirrorBase R base).2 ψ
  obtain ⟨u, hu⟩ : ∃ u : 𝟙_ C ⟶ boundaryWord P o₁ base₁.1 X₁ (P.face c₁),
      ∀ w, graphEvaluation k P.mirror hP.mirror (mirrorOrientation P o₁) (mirrorBase P base₁) X₁
        (Function.update χ₀ (P.face c₁) w) = faceDuality P o₁ k X₁ base₁ (P.face c₁) w u := by
    have := IsLocallyFinite.finite_hom (k := k) (𝟙_ C) (boundaryWord P o₁ base₁.1 X₁ (P.face c₁))
    let L := (graphEvaluation k P.mirror hP.mirror (mirrorOrientation P o₁) (mirrorBase P base₁)
      X₁).toLinearMap χ₀ (P.face c₁)
    let e := faceDuality P o₁ k X₁ base₁ (P.face c₁)
    refine ⟨(Module.evalEquiv k _).symm (L ∘ₗ e.symm.toLinearMap), fun w => ?_⟩
    have h' := LinearMap.congr_fun
      ((Module.evalEquiv k _).apply_symm_apply (L ∘ₗ e.symm.toLinearMap)) (e w)
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply] at h'
    exact h'.symm
  have hP₁ (a : Fin n) : graphEvaluation k P.mirror hP.mirror (mirrorOrientation P o₁)
      (mirrorBase P base₁) X₁ (χ₁ a) =
        faceDuality P o₁ k X₁ base₁ (P.face c₁) (χ₁ a (P.face c₁)) u := by
    rw [← hu]
    refine congrArg _ (funext fun f => ?_)
    by_cases hf : f = P.face c₁
    · subst hf
      exact (Function.update_self (P.face c₁) (χ₁ a (P.face c₁)) χ₀).symm
    · obtain ⟨x, rfl⟩ := P.mirror.face_surjective f
      exact (eq_of_heq ((hχ₁' a x hf).trans (hχ₀ x hf).symm)).trans
        (Function.update_of_ne hf _ _).symm
  simp only [hP₁, hQv]
  rw [← hχ u v z₁ hv, ← hu]
  refine hz₁ _ (eq_of_heq ?_) fun x hx => ?_
  · refine (congr_arg_heq (Function.update χ₀ (P.face c₁) z₁) (P.face_mirror_rot c₁)).trans
      (HEq.trans (heq_of_eq ?_) hz₁z)
    exact Function.update_self (P.face c₁) z₁ χ₀
  · rw [face_mirror_rot] at hx
    exact (heq_of_eq (Function.update_of_ne hx z₁ χ₀)).trans (hχ₀ x hx)

end StringNet
