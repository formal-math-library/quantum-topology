/-
Motions of punctures act on the states of the sphere by the braiding.
-/
import Canon.BraidRep.Basic
import Canon.Lemmas.Braid.GeneratorInduction
import Canon.Lemmas.DefectTQFT.RT.MappingCylinder.Operator
import Canon.Lemmas.RibbonDiagram.Eval
import Canon.Lemmas.RefinedNotions.PunctureMotions.Expressions
import Canon.Lemmas.RefinedNotions.PunctureMotions.MappingCylinder

/-!
# Motions of punctures act on the states of the sphere

Let a theory with values in vector spaces respect the graphical calculus.  A solid ball with one
coupon gives a state of its boundary sphere with punctures.  A motion of the punctures that an
expression draws ends in a diffeomorphism of the sphere, and the mapping cylinder of that
diffeomorphism takes the ball with the coupon `v` to the ball with `v` followed by the value of the
expression.  The expressions for the braiding of neighbours give all braids.

## Main definitions

* `RefinedNotions.PunctureMotions.sphere`, `RefinedNotions.PunctureMotions.ball`: the sphere with
  punctures, the ball with a coupon.

## Main results

* `RefinedNotions.PunctureMotions.exists_isMappingCylinder_cylinder`: a drawn motion is a mapping
  cylinder.
* `RefinedNotions.PunctureMotions.exists_operator_braid`: braids of the punctures act by the braiding.
-/

universe v u

open BordismB BraidRep CategoryTheory DGGPR Supplements FurtherTheorems.GeneralisedOrbifolds
  MonoidalCategory RibbonDiagramB RibbonGraphB
open DefectTQFT.MappingCylinder

noncomputable section

namespace RefinedNotions.PunctureMotions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (B : BallModel)
  {X Y : FreeMonoidalCategory (C × Bool)}

/-- The sphere with the points of a row as punctures. -/
abbrev sphere (X : FreeMonoidalCategory (C × Bool)) : DecoratedSurface C :=
  B.disc.surface B.sphere (boundary X)

/-- The solid ball with the coupon `v`, from which the strands lead to the punctures. -/
def ball (v : 𝟙_ C ⟶ obj X) : DecoratedCobordism .empty (sphere B X) where
  toBordismB := B.ball
  graph := PlaneDisc.collarGraph B.sphere B.disc B.ball one_pos
    (drawing ((RibbonDiagramB.id .unit).comp (.coupon .unit X v)))
  weight := 0

/-- The cylinder over the sphere with the drawing `T`. -/
def cylinder (T : RibbonDiagramB C X Y) : DecoratedCobordism (sphere B X) (sphere B Y) where
  toBordismB := .cylinder _
  graph := PlaneDisc.cylinderGraph B.sphere B.disc exists_isCylinderReparam.choose_spec
    (drawing (T.comp (.id Y)))
  weight := 0

/-- **A drawn motion is a mapping cylinder.** -/
theorem exists_isMappingCylinder_cylinder {T : RibbonDiagramB C X Y} (hT : IsMotion T) :
    ∃ f : SurfaceIso (sphere B X) (sphere B Y),
      (cylinder B T).IsMappingCylinder f.toDiffeomorph := by
  obtain ⟨κ, _, P, A, hP, hX, hY, h⟩ := hT.comp_id
  exact exists_isMappingCylinder _ _ _ hP A hX hY _ ((figure_drawing _).trans h)

variable {k : Type v} [Field k] [Preadditive C] [Linear k C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {S : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S₁ S₂ : DecoratedSurface C}, DecoratedCobordism S₁ S₂ → (S S₁ ⟶ S S₂)}
  {μ : ∀ S₁ S₂ : DecoratedSurface C, S S₁ ⊗ S S₂ ≅ S (S₁.sum S₂)}
  {ε : 𝟙_ (ModuleCat.{v} k) ≅ S DecoratedSurface.empty} (hZ : IsGraphFunctor S map μ ε)
  (hcalc : ∀ {S₁ S₂ : DecoratedSurface C} (M N : DecoratedCobordism S₁ S₂),
    IsEqualInCalculus k θ M N → map M = map N)

include hZ hcalc

/-- **The action of the cylinders** on the balls. -/
theorem map_ball_comp_map_cylinder (T : RibbonDiagramB C X Y) (v : 𝟙_ C ⟶ obj X) :
    map (ball B v) ≫ map (cylinder B T) = map (ball B (v ≫ T.eval θ)) := by
  have key : ∀ {X : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X Y) (v : 𝟙_ C ⟶ obj X),
      ∃ H : Diagram Boundary.empty (boundary Y),
        H.figure = (((RibbonDiagramB.id .unit).comp (.coupon .unit X v)).comp
          (T.comp (.id Y))).figure ∧
        map (ball B v) ≫ map (cylinder B T) = map (S₁ := .empty) (S₂ := sphere B Y)
          ⟨B.ball, PlaneDisc.collarGraph B.sphere B.disc B.ball two_pos H, 0⟩ := fun {X} T v => by
    obtain ⟨H, hH⟩ := (drawing ((RibbonDiagramB.id .unit).comp
      (.coupon .unit X v))).exists_isStack (drawing (T.comp (.id Y)))
    have hH' := Diagram.isStack_iff.1 hH
    rw [figure_drawing, figure_drawing] at hH'
    exact ⟨H, hH', (hZ.map_comp _ _ _ (PlaneDisc.isGluing_collarGraph _ _ _ _ hH 0)).symm⟩
  obtain ⟨H, hH, e⟩ := key T v
  obtain ⟨H', hH', e'⟩ := key (.id Y) (v ≫ T.eval θ)
  rw [hZ.map_id _ (cylinder B (.id Y)) (PlaneDisc.isMappingCylinder_cylinderGraph B.sphere B.disc _
    ((figure_drawing _).trans (cylinder_sup _))), Category.comp_id] at e'
  have hrel := PlaneDisc.isSkeinRelation_collarGraph (θ := θ) B.sphere B.disc B.ball two_pos
    (X := ![X, Y]) (![1, -1] : Fin 2 → k)
    (Fin.cons (.coupon .unit X v) (Fin.cons (.coupon .unit Y (v ≫ T.eval θ)) finZeroElim))
    (Fin.cons T (Fin.cons (.id Y) finZeroElim)) ![H, H']
    (Fin.forall_fin_two.2 ⟨hH, hH'⟩) (by
      rw [Fin.sum_univ_two]
      exact (by simp : (1 : k) • (v ≫ T.eval θ) + (-1 : k) • ((v ≫ T.eval θ) ≫ 𝟙 (obj Y)) = 0))
  have hmap := hcalc (S₁ := .empty) (S₂ := sphere B Y)
    ⟨B.ball, PlaneDisc.collarGraph B.sphere B.disc B.ball two_pos H, 0⟩
    ⟨B.ball, PlaneDisc.collarGraph B.sphere B.disc B.ball two_pos H', 0⟩
    ⟨BordismB.Equiv.refl _, Submodule.subset_span (Or.inr ⟨B.ball, 0, 2, ![1, -1], _, hrel, by
      simp [sub_eq_add_neg]⟩)⟩
  exact e.trans (hmap.trans e'.symm)

/-- **Motions act by their values.** -/
theorem exists_operator_of_isMotion {T : RibbonDiagramB C X Y} (hT : IsMotion T) :
    ∃ f : SurfaceIso (sphere B X) (sphere B Y), ∀ v : 𝟙_ C ⟶ obj X,
      map (ball B v) ≫ (operator hZ f).hom = map (ball B (v ≫ T.eval θ)) := by
  obtain ⟨f, hf⟩ := exists_isMappingCylinder_cylinder B hT
  exact ⟨f, fun v => (congrArg (map (ball B v) ≫ ·) (map_eq_operator hZ hf).symm).trans
    (map_ball_comp_map_cylinder B hZ hcalc T v)⟩

omit hZ hcalc

/-- Composites of the values of drawn motions. -/
inductive IsValue (θ : 𝟭 C ≅ 𝟭 C) :
    ∀ {X Y : FreeMonoidalCategory (C × Bool)}, (obj X ⟶ obj Y) → Prop
  | of {X Y : FreeMonoidalCategory (C × Bool)} {T : RibbonDiagramB C X Y} (h : IsMotion T) :
    IsValue θ (T.eval θ)
  | comp {X Y Z : FreeMonoidalCategory (C × Bool)} {f : obj X ⟶ obj Y} {g : obj Y ⟶ obj Z} :
    IsValue θ f → IsValue θ g → IsValue θ (f ≫ g)

omit [Preadditive C] in
/-- Motions of the other points of a row. -/
theorem IsValue.whiskerLeft {f : obj X ⟶ obj Y} (h : IsValue θ f)
    (W : FreeMonoidalCategory (C × Bool)) :
    IsValue θ (X := W.tensor X) (Y := W.tensor Y) (obj W ◁ f) := by
  induction h with
  | @of X Y T h =>
    have h := IsValue.of (θ := θ) ((isMotion_id W).tensor h)
    rw [eval_tensor, eval_id, id_tensorHom] at h
    exact h
  | comp _ _ h₁ h₂ =>
    have h := h₁.comp h₂
    exact (whiskerLeft_comp (obj W) _ _).symm ▸ h

/-- The row of `n` points of one colour. -/
def row (X : C) : ℕ → FreeMonoidalCategory (C × Bool)
  | 0 => .unit
  | n + 1 => (FreeMonoidalCategory.of (X, true)).tensor (row X n)

/-- Its object is the power of the colour. -/
def rowPow (X : C) : ∀ n, obj (row X n) ≅ tensorPow X n
  | 0 => Iso.refl (𝟙_ C)
  | n + 1 => whiskerLeftIso X (rowPow X n)

omit [Preadditive C] in
/-- **Two neighbours change places.** -/
theorem isValue_gen (X : C) : ∀ (n : ℕ) (i : Fin n), IsValue θ (X := row X (n + 1))
    (Y := row X (n + 1)) ((rowPow X (n + 1)).hom ≫ (gen X n i).hom ≫ (rowPow X (n + 1)).inv)
  | 0, i => i.elim0
  | n + 1, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · have h₁ := IsValue.of (θ := θ) (isMotion_struct (C := C)
        (α_ (FreeMonoidalCategory.of (X, true)) (FreeMonoidalCategory.of (X, true)) (row X n)).inv)
      have h₂ := IsValue.of (θ := θ) ((isMotion_crossing (C := C)
        (FreeMonoidalCategory.of (X, true))
        (FreeMonoidalCategory.of (X, true))).tensor (isMotion_id (row X n)))
      have h₃ := IsValue.of (θ := θ) (isMotion_struct (C := C)
        (α_ (FreeMonoidalCategory.of (X, true)) (FreeMonoidalCategory.of (X, true)) (row X n)).hom)
      have key : (X ◁ X ◁ (rowPow X n).hom) ≫ (braidFirst X (tensorPow X n)).hom ≫
          (X ◁ X ◁ (rowPow X n).inv) = (α_ X X (obj (row X n))).inv ≫
            ((β_ X X).hom ⊗ₘ 𝟙 (obj (row X n))) ≫ (α_ X X (obj (row X n))).hom := by
        simp only [braidFirst_hom, tensorHom_id, Category.assoc]
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
          associator_naturality_right_assoc, ← whiskerLeft_comp, ← whiskerLeft_comp,
          Iso.hom_inv_id]
        simp
      exact (key.symm ▸ h₁.comp (h₂.comp h₃) :)
    · have h := (isValue_gen X n j).whiskerLeft (FreeMonoidalCategory.of (X, true))
      have key : X ◁ ((rowPow X (n + 1)).hom ≫ (gen X n j).hom ≫ (rowPow X (n + 1)).inv) =
          (X ◁ (rowPow X (n + 1)).hom) ≫ (X ◁ (gen X n j).hom) ≫ (X ◁ (rowPow X (n + 1)).inv) := by
        simp
      exact (key ▸ h :)

include hZ hcalc

/-- Composites of motions act by their values. -/
theorem IsValue.exists_operator {f : obj X ⟶ obj Y} (h : IsValue θ f) :
    ∃ g : SurfaceIso (sphere B X) (sphere B Y), ∀ v : 𝟙_ C ⟶ obj X,
      map (ball B v) ≫ (operator hZ g).hom = map (ball B (v ≫ f)) := by
  induction h with
  | of h => exact exists_operator_of_isMotion B hZ hcalc h
  | comp _ _ h₁ h₂ =>
    obtain ⟨g₁, h₁⟩ := h₁
    obtain ⟨g₂, h₂⟩ := h₂
    exact ⟨g₁.trans g₂, fun v => by
      rw [operator_trans, Iso.trans_hom, ← Category.assoc, h₁, h₂, Category.assoc]⟩

/-- **Braids of the punctures act by the braiding.**  In every theory that respects graphical
calculus, a braid `β` of `n` punctures of one colour is realised by a diffeomorphism of the sphere
whose mapping cylinder takes the ball with the coupon `v` to the ball with `v` followed by `β`. -/
theorem exists_operator_braid (X : C) (n : ℕ) (β : Braid.BraidGroup n) :
    ∃ g : SurfaceIso (sphere B (row X n)) (sphere B (row X n)), ∀ v : 𝟙_ C ⟶ tensorPow X n,
      map (ball B (v ≫ (rowPow X n).inv)) ≫ (operator hZ g).hom =
        map (ball B (v ≫ (rep X n β).hom ≫ (rowPow X n).inv)) := by
  have one : ∃ g : SurfaceIso (sphere B (row X n)) (sphere B (row X n)),
      ∀ v : 𝟙_ C ⟶ tensorPow X n, map (ball B (v ≫ (rowPow X n).inv)) ≫ (operator hZ g).hom =
        map (ball B (v ≫ (rowPow X n).inv)) :=
    ⟨.refl _, fun v => by rw [operator_refl, Iso.refl_hom, Category.comp_id]⟩
  obtain _ | n := n
  · obtain ⟨g, hg⟩ := one
    exact ⟨g, fun v => (hg v).trans (congrArg (fun f => map (ball B (v ≫ f)))
      (Category.id_comp _).symm)⟩
  induction β using Braid.BraidGroup.induction_σ with
  | one =>
    obtain ⟨g, hg⟩ := one
    refine ⟨g, fun v => (hg v).trans (congrArg (fun f => map (ball B (v ≫ f))) ?_)⟩
    rw [map_one]
    exact (Category.id_comp _).symm
  | gen i =>
    obtain ⟨g, hg⟩ := (isValue_gen (θ := θ) X n i).exists_operator B hZ hcalc
    refine ⟨g, fun v => (hg _).trans (congrArg (fun f => map (ball B f)) ?_)⟩
    have hσ : rep X (n + 1) (Braid.BraidGroup.σ i) = gen X n i :=
      Braid.BraidGroup.lift_σ (n := n + 1) (hcomm := gen_comm X n) (hbraid := gen_braid X n) _ i
    rw [hσ, Category.assoc, Iso.inv_hom_id_assoc]
  | mul x y hx hy =>
    obtain ⟨g, hg⟩ := hx
    obtain ⟨h, hh⟩ := hy
    have hm : (rep X (n + 1) (x * y)).hom = (rep X (n + 1) y).hom ≫ (rep X (n + 1) x).hom := by
      rw [map_mul]
      rfl
    refine ⟨h.trans g, fun v => ?_⟩
    rw [operator_trans, Iso.trans_hom, ← Category.assoc, hh, ← Category.assoc, hg, hm,
      Category.assoc, Category.assoc]
  | inv x hx =>
    obtain ⟨g, hg⟩ := hx
    let r : tensorPow X (n + 1) ≅ tensorPow X (n + 1) := rep X (n + 1) x
    have hi : (rep X (n + 1) x⁻¹).hom = r.inv := by
      rw [map_inv]
      rfl
    have hs : (operator hZ g).hom ≫ (operator hZ g.symm).hom = 𝟙 _ := by
      rw [← Iso.trans_hom, ← operator_trans, g.trans_symm, operator_refl]
      rfl
    refine ⟨g.symm, fun v => ?_⟩
    have h : map (ball B ((v ≫ r.inv) ≫ (rowPow X (n + 1)).inv)) ≫ (operator hZ g).hom =
        map (ball B ((v ≫ r.inv) ≫ r.hom ≫ (rowPow X (n + 1)).inv)) := hg (v ≫ r.inv)
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc] at h
    rw [← h, Category.assoc, hs, Category.comp_id, hi]

end RefinedNotions.PunctureMotions

end
