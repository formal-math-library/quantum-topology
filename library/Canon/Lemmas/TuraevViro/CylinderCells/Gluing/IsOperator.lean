/-
Composition of the operators of combinatorial cobordisms.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.Gluing.OperatorLaw

/-!
# The operators of a cobordism

The operator of a combinatorial cobordism is written with an orientation of the edges and first
sides of the 2-cells of the manifold. Such choices on two cobordisms that agree on their common
surface give choices on the composite, so the operators compose.

## Main definitions

* `TuraevViro.CombinatorialCobordism.IsOperator`: a linear map is the operator of a cobordism, for
  some choices on the manifold.

## Main results

* `TuraevViro.CombinatorialCobordism.IsOperator.trans`: operators compose.
-/

universe w v u

namespace TuraevViro.CombinatorialCobordism

open CategoryTheory MonoidalCategory TensorCat StringNet CellGluing.Seam

section Choices

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D₃ V₃ E₃ F₃ : Type} [Finite D₁] [Finite D₂] [Finite D₃]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {N₃ : CombinatorialMapB D₃ V₃ E₃ F₃} (W : CombinatorialCobordism N₁ N₂)
  (W' : CombinatorialCobordism N₂ N₃)

variable {o : W.manifold.EdgeOrientation} {o' : W'.manifold.EdgeOrientation}
  (ho : W.target.orientation o = W'.sourceOrientation o')
include ho

/-- The orientations of glued sides of the common surface are opposite. -/
theorem orientation_right (d : D₂) :
    o'.1 ((W.seam W').right d) = !o.1 ((W.seam W').left d) :=
  (congrFun (congrArg Subtype.val ho) (N₂.flip d)).symm.trans ((W.target.orientation o).2 d)

omit ho in
/-- An orientation of each part. -/
def sumOrientation (o : W.manifold.EdgeOrientation) (o' : W'.manifold.EdgeOrientation)
    (x : Σ p, (W.seam W').cells.Dart p) : Bool :=
  Sum.rec (motive := fun p => (W.seam W').cells.Dart p → Bool) (fun p d => o.1 ⟨p, d⟩)
    (fun p d => o'.1 ⟨p, d⟩) x.1 x.2

theorem sumOrientation_glue (x : Σ p, (W.seam W').cells.Dart p)
    (hx : (W.seam W').cells.IsInterior x) :
    W.sumOrientation W' o o' ((W.seam W').glue x) = !W.sumOrientation W' o o' x := by
  obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := exists_dart x
  · obtain ha | ⟨d, rfl⟩ := (W.seam W').isInterior_inl.1 hx
    · rw [(W.seam W').glue_inl ((W.seam W').notMem_left ha)]
      exact o.2.2 a ha
    · rw [(W.seam W').glue_left]
      exact W.orientation_right W' ho d
  · obtain ha | ⟨d, rfl⟩ := (W.seam W').isInterior_inr.1 hx
    · rw [(W.seam W').glue_inr ((W.seam W').notMem_right ha)]
      exact o'.2.2 a ha
    · rw [(W.seam W').glue_right]
      exact (Bool.not_eq_eq_eq_not.1 (W.orientation_right W' ho d).symm)

/-- Orientations of the edges of both parts that agree on the common surface. -/
def orientationSum : (W.trans W').manifold.EdgeOrientation :=
  ⟨W.sumOrientation W' o o', fun x => by
    obtain ⟨d, rfl⟩ | ⟨d, rfl⟩ := exists_dart x
    · exact o.2.1 d
    · exact o'.2.1 d, W.sumOrientation_glue W' ho⟩

omit ho

variable {b : W.manifold.FirstSides} {b' : W'.manifold.FirstSides}
  (hb : W.target.base b = W'.sourceBase b')

/-- The first side of a face of the common surface in the first manifold. -/
theorem left_base (f : F₂) :
    (W.seam W').left ((W.target.base b).1 f) = W.manifold.firstSide b (W.target.face f).1 :=
  (W.target.exists_base b f).choose_spec.2

include hb in
/-- The first side of a face of the common surface in the second manifold is glued to the side
before the first side in the first. -/
theorem right_base (f : F₂) :
    (W.seam W').right ((W.seam W').next.symm ((W.target.base b).1 f)) =
      W'.manifold.firstSide b' (W'.source.face f).1 := by
  refine Eq.trans ?_ (W'.source.exists_base b' f).choose_spec.2
  refine congrArg (fun d => (W'.side (.inl d)).1) ?_
  rw [hb]
  exact (N₂.flip.apply_symm_apply _).trans (N₂.rot.apply_symm_apply _)

omit hb in
/-- First sides of each part. -/
noncomputable def sumBase (b : W.manifold.FirstSides) (b' : W'.manifold.FirstSides) :
    ∀ p, {s : (W.seam W').cells.Face p → (W.seam W').cells.Dart p //
      ∀ f, ((W.seam W').cells.sphere p).face (s f) = f} :=
  Sum.rec b.1 b'.1

/-- The first side of the 2-cell of a side. -/
noncomputable def sumFirst (b : W.manifold.FirstSides) (b' : W'.manifold.FirstSides)
    (x : Σ p, (W.seam W').cells.Dart p) : Σ p, (W.seam W').cells.Dart p :=
  ⟨x.1, (W.sumBase W' b b' x.1).1 (((W.seam W').cells.sphere x.1).face x.2)⟩

theorem sumFirst_inl (a : Σ p, W.manifold.Dart p) : W.sumFirst W' b b' (inl _ _ a) =
    inl _ _ (W.manifold.firstSide b (W.manifold.toCellGluing.faceOf a)) :=
  rfl

theorem sumFirst_inr (a : Σ p, W'.manifold.Dart p) : W.sumFirst W' b b' (inr _ _ a) =
    inr _ _ (W'.manifold.firstSide b' (W'.manifold.toCellGluing.faceOf a)) :=
  rfl

/-- A first side is glued to the side before a first side. -/
theorem _root_.TuraevViro.CombinatorialThreeManifold.firstSide_glue {M : CombinatorialThreeManifold}
    (b : M.FirstSides) {a : Σ p, M.Dart p} (ha : M.toCellGluing.IsInterior a)
    (h : M.firstSide b (M.toCellGluing.faceOf a) = a) :
    M.firstSide b (M.toCellGluing.faceOf (M.glue (M.toCellGluing.step.symm a))) =
      M.glue (M.toCellGluing.step.symm a) := by
  have ha' : M.toCellGluing.IsInterior (M.firstSide b (M.toCellGluing.faceOf a)) := by rwa [h]
  have h' := b.2 a.1 ((M.sphere a.1).face a.2) (M.glue (M.toCellGluing.step.symm a)).1
    (M.glue (M.toCellGluing.step.symm a)).2 ha'
    (congrArg (fun x => M.glue (M.toCellGluing.step.symm x)) h)
  exact congrArg (Sigma.mk _) h'

include hb in
/-- A first side is glued to the side before a first side, also along the common surface. -/
theorem sumFirst_glue (x : Σ p, (W.seam W').cells.Dart p) (hx : (W.seam W').cells.IsInterior x)
    (h : W.sumFirst W' b b' x = x) :
    W.sumFirst W' b b' ((W.seam W').glue ((W.seam W').cells.step.symm x)) =
      (W.seam W').glue ((W.seam W').cells.step.symm x) := by
  obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := exists_dart x
  · have h' : W.manifold.firstSide b (W.manifold.toCellGluing.faceOf a) = a := inl_injective h
    rw [step_symm_inl]
    obtain ha | ⟨d, rfl⟩ := (W.seam W').isInterior_inl.1 hx
    · rw [(W.seam W').glue_inl ((W.seam W').notMem_left (W.manifold.isInterior_step_symm.2 ha)),
        sumFirst_inl]
      exact congrArg (inl _ _) (W.manifold.firstSide_glue b ha h')
    · have hd : (W.target.base b).1 (N₂.face d) = d := (W.seam W').left_injective <| by
        rw [W.left_base W', W.target.face_apply]
        exact h'
      have h₁ : W.manifold.toCellGluing.step.symm ((W.seam W').left d) =
          (W.seam W').left ((W.seam W').next.symm d) := by
        rw [Equiv.symm_apply_eq, (W.seam W').step_left, Equiv.apply_symm_apply]
      have h₂ := W.right_base W' hb (N₂.face d)
      rw [hd] at h₂
      rw [h₁, (W.seam W').glue_left, h₂, sumFirst_inr, W'.manifold.faceOf_firstSide]
  · have h' : W'.manifold.firstSide b' (W'.manifold.toCellGluing.faceOf a) = a := inr_injective h
    rw [step_symm_inr]
    obtain ha | ⟨d, rfl⟩ := (W.seam W').isInterior_inr.1 hx
    · rw [(W.seam W').glue_inr ((W.seam W').notMem_right (W'.manifold.isInterior_step_symm.2 ha)),
        sumFirst_inr]
      exact congrArg (inr _ _) (W'.manifold.firstSide_glue b' ha h')
    · have hf : (W'.source.face (N₂.face d)).1 =
          W'.manifold.toCellGluing.faceOf ((W.seam W').right d) := by
        refine Eq.trans ?_ (W'.source.face_apply (N₂.flip d))
        exact congrArg (fun d => (W'.source.face (N₂.face d)).1) (N₂.flip_flip d).symm
      have hd : (W.seam W').next.symm ((W.target.base b).1 (N₂.face d)) = d :=
        (W.seam W').right_injective <| by
          rw [W.right_base W' hb, hf]
          exact h'
      have h₁ : W'.manifold.toCellGluing.step.symm ((W.seam W').right d) =
          (W.seam W').right ((W.seam W').next d) := by
        rw [Equiv.symm_apply_eq, (W.seam W').step_right]
      have h₂ := W.left_base W' (b := b) (N₂.face d)
      rw [(Equiv.symm_apply_eq _).1 hd] at h₂
      rw [h₁, (W.seam W').glue_right, h₂, sumFirst_inl, W.manifold.faceOf_firstSide]

include hb in
/-- First sides of the 2-cells of both parts that agree on the common surface. -/
noncomputable def baseSum : (W.trans W').manifold.FirstSides :=
  ⟨W.sumBase W' b b', fun (p : (W.seam W').cells.Cell) f q d hi hd => by
    have h := W.sumFirst_glue W' hb ⟨p, (W.sumBase W' b b' p).1 f⟩ hi
      (congrArg (fun f => (⟨p, (W.sumBase W' b b' p).1 f⟩ : Σ p, (W.seam W').cells.Dart p))
        ((W.sumBase W' b b' p).2 f))
    have hd' : (W.seam W').glue ((W.seam W').cells.step.symm ⟨p, (W.sumBase W' b b' p).1 f⟩) =
      ⟨q, d⟩ := hd
    rw [hd'] at h
    exact eq_of_heq (Sigma.mk.inj h).2⟩

/-- The first sides that first sides of the composite give on the first surface. -/
theorem source_base_trans (b : (W.trans W').manifold.FirstSides) :
    (W.trans W').source.base b = W.source.base (firstSidesInl (W.isManifold_seam W') b) := by
  refine Subtype.ext (funext fun f => (W.trans W').source.injective (Subtype.ext ?_))
  exact ((W.trans W').source.exists_base b f).choose_spec.2.trans (congrArg (inl _ _)
    (W.source.exists_base (firstSidesInl (W.isManifold_seam W') b) f).choose_spec.2).symm

/-- The first sides that first sides of the composite give on the third surface. -/
theorem target_base_trans (b : (W.trans W').manifold.FirstSides) :
    (W.trans W').target.base b = W'.target.base (firstSidesInr (W.isManifold_seam W') b) := by
  refine Subtype.ext (funext fun f => (W.trans W').target.injective (Subtype.ext ?_))
  exact ((W.trans W').target.exists_base b f).choose_spec.2.trans (congrArg (inr _ _)
    (W'.target.exists_base (firstSidesInr (W.isManifold_seam W') b) f).choose_spec.2).symm

variable {W W'} in
/-- Choices on a composite restrict to the outer surfaces as those of the parts do. -/
theorem Restricts.trans {o : (W.trans W').manifold.EdgeOrientation}
    {b : (W.trans W').manifold.FirstSides} {o₁ : Orientation N₁}
    {b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}} {o₂ : Orientation N₂}
    {b₂ : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}} {o₃ : Orientation N₃}
    {b₃ : {s : F₃ → D₃ // ∀ f, N₃.face (s f) = f}}
    (h : W.Restricts (orientationInl (W.isManifold_seam W') o)
      (firstSidesInl (W.isManifold_seam W') b) o₁ b₁ o₂ b₂)
    (h' : W'.Restricts (orientationInr (W.isManifold_seam W') o)
      (firstSidesInr (W.isManifold_seam W') b) o₂ b₂ o₃ b₃) :
    (W.trans W').Restricts o b o₁ b₁ o₃ b₃ where
  sourceOrientation_eq := h.sourceOrientation_eq
  sourceBase_eq := Subtype.ext <| (congrArg (fun b f => N₁.rot⁻¹ (b.1 f))
    (W.source_base_trans W' b)).trans (congrArg Subtype.val h.sourceBase_eq)
  targetOrientation_eq := h'.targetOrientation_eq
  targetBase_eq := (W.target_base_trans W' b).trans h'.targetBase_eq

end Choices

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i})
  (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})
  {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D₃ V₃ E₃ F₃ : Type} [Finite D₁] [Finite D₂] [Finite D₃]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {N₃ : CombinatorialMapB D₃ V₃ E₃ F₃}

/-- A linear map between the state spaces of two surfaces is the operator of the cobordism `M`,
written with some choices on the manifold that give those on the surfaces. -/
def IsOperator (M : CombinatorialCobordism N₁ N₂) {o₁ : Orientation N₁}
    {b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}} {o₂ : Orientation N₂}
    {b₂ : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}}
    (f : surfaceStateSpace k C N₁ o₁ b₁ →ₗ[k] surfaceStateSpace k C N₂ o₂ b₂) : Prop :=
  ∃ o b, ∃ h : M.Restricts o b o₁ b₁ o₂ b₂, f = operatorOf h k r Dg

/-- The operator of a cobordism is one. -/
theorem isOperator_operator (M : CombinatorialCobordism N₁ N₂) (o : M.manifold.EdgeOrientation)
    (b : M.manifold.FirstSides) : M.IsOperator k r Dg (M.operator k o b r Dg) :=
  ⟨o, b, M.restricts o b, M.operator_eq k r Dg o b⟩

variable {k r Dg}

/-- **Operators of cobordisms compose.** -/
theorem IsOperator.trans {W : CombinatorialCobordism N₁ N₂} {W' : CombinatorialCobordism N₂ N₃}
    {o₁ : Orientation N₁} {b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}} {o₂ : Orientation N₂}
    {b₂ : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}} {o₃ : Orientation N₃}
    {b₃ : {s : F₃ → D₃ // ∀ f, N₃.face (s f) = f}}
    {f : surfaceStateSpace k C N₁ o₁ b₁ →ₗ[k] surfaceStateSpace k C N₂ o₂ b₂}
    {g : surfaceStateSpace k C N₂ o₂ b₂ →ₗ[k] surfaceStateSpace k C N₃ o₃ b₃}
    (hf : W.IsOperator k r Dg f) (hg : W'.IsOperator k r Dg g) :
    (W.trans W').IsOperator k r Dg (g ∘ₗ f) := by
  obtain ⟨o, b, h, rfl⟩ := hf
  obtain ⟨o', b', h', rfl⟩ := hg
  have ho := h.targetOrientation_eq.trans h'.sourceOrientation_eq.symm
  have hb := h.targetBase_eq.trans h'.sourceBase_eq.symm
  have h₁ : W.Restricts (orientationInl (W.isManifold_seam W') (W.orientationSum W' ho))
    (firstSidesInl (W.isManifold_seam W') (W.baseSum W' hb)) o₁ b₁ o₂ b₂ := h
  have h₂ : W'.Restricts (orientationInr (W.isManifold_seam W') (W.orientationSum W' ho))
    (firstSidesInr (W.isManifold_seam W') (W.baseSum W' hb)) o₂ b₂ o₃ b₃ := h'
  exact ⟨_, _, h₁.trans h₂, (W.operatorOf_trans W' h₁ h₂ (h₁.trans h₂) k r Dg).symm⟩

end TuraevViro.CombinatorialCobordism
