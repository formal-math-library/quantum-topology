/-
Vertices and edges drawn on the ends of a cobordism with the state sum of the cylinder.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.CylinderSum

/-!
# Moves on the ends and the state sum of the cylinder

When a vertex or an edge is drawn on an end of a combinatorial cobordism between two decompositions
of a closed surface, its state sum is the operator of the cylinder exactly when it was before.

## Main results

* `TuraevViro.isCylinderSum_subdivideTarget_iff`, `isCylinderSum_subdivideSource_iff`: a vertex.
* `TuraevViro.isCylinderSum_cutTarget_iff`, `isCylinderSum_cutSource_iff`: an edge.
-/

universe w s v u

namespace TuraevViro

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat BordismPresentation.StringNet CombinatorialMapB
open BordismPresentation.StringNets
open scoped Manifold

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsAlgClosed k] [CharZero k] [IsSpherical C] [IsFusion k C]
  {r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i}}
  {Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out}}
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F D' V' E' F' : Type} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Δ : CellDecomposition σ M base}
  {Δ' : CellDecomposition σ M' base'}
  {D₁ V₁ E₁ F₁ : Type} [Finite D₁] {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
  {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}} {Δ₁ : CellDecomposition σ M₁ base₁}
  {o : StringNet.Orientation M} {o₁ : StringNet.Orientation M₁}

/-- A change of the second end by an injective operator. -/
theorem isCylinderSum_target_iff [T2Space S] {W : CombinatorialCobordism M' M₁}
    {W' : CombinatorialCobordism M' M}
    {A : StringNet.stateSpace k C M₁ o₁ base₁ →ₗ[k] StringNet.stateSpace k C M o base}
    (hA : Function.Injective A) (hW : ∀ (o' : StringNet.Orientation M')
      (f : StringNet.stateSpace k C M' o' base' →ₗ[k] StringNet.stateSpace k C M₁ o₁ base₁),
        W.IsOperator k r Dg f → W'.IsOperator k r Dg (A ∘ₗ f))
    (h : IsCylinderOperator k r Dg Δ₁ o₁ Δ o (A ∘ₗ StringNet.cylinderStateSum k M₁ o₁ base₁ r)) :
    IsCylinderSum r Dg Δ' Δ W' ↔ IsCylinderSum r Dg Δ' Δ₁ W := by
  obtain ⟨⟨o'⟩, -⟩ := StringNet.nonempty_orientation_and_firstSides M'
  obtain ⟨f, hf, -⟩ := existsUnique_isCylinderOperator (k := k) (C := C) (r := r) (Dg := Dg)
    Δ' Δ₁ o' o₁
  have hg : IsCylinderOperator k r Dg Δ' o' Δ o (A ∘ₗ f) := by
    have e := (existsUnique_isCylinderOperator Δ' Δ₁ o' o₁).unique (.glue hf (.product Δ₁ o₁)) hf
    rw [← e, ← LinearMap.comp_assoc]
    exact .glue hf h
  refine ⟨fun h' => ?_, fun h' => ⟨o', o, _, hg, hW o' f (h'.isOperator_iff.2 hf)⟩⟩
  obtain ⟨f₀, hf₀⟩ := W.exists_isOperator k r Dg o' base' o₁ base₁
  have e := (h'.isOperator_iff.2 hg).unique (hW o' f₀ hf₀)
  obtain rfl : f = f₀ := LinearMap.ext fun x => hA (LinearMap.congr_fun e x)
  exact ⟨o', o₁, f, hf, hf₀⟩

/-- A change of the first end by a surjective operator. -/
theorem isCylinderSum_source_iff [T2Space S] {W : CombinatorialCobordism M₁ M'}
    {W' : CombinatorialCobordism M M'}
    {A : StringNet.stateSpace k C M o base →ₗ[k] StringNet.stateSpace k C M₁ o₁ base₁}
    (hA : Function.Surjective A) (hW : ∀ (o' : StringNet.Orientation M')
      (f : StringNet.stateSpace k C M₁ o₁ base₁ →ₗ[k] StringNet.stateSpace k C M' o' base'),
        W.IsOperator k r Dg f → W'.IsOperator k r Dg (f ∘ₗ A))
    (h : IsCylinderOperator k r Dg Δ o Δ₁ o₁ (StringNet.cylinderStateSum k M₁ o₁ base₁ r ∘ₗ A)) :
    IsCylinderSum r Dg Δ Δ' W' ↔ IsCylinderSum r Dg Δ₁ Δ' W := by
  obtain ⟨⟨o'⟩, -⟩ := StringNet.nonempty_orientation_and_firstSides M'
  obtain ⟨f, hf, -⟩ := existsUnique_isCylinderOperator (k := k) (C := C) (r := r) (Dg := Dg)
    Δ₁ Δ' o₁ o'
  have hg : IsCylinderOperator k r Dg Δ o Δ' o' (f ∘ₗ A) := by
    have e := (existsUnique_isCylinderOperator Δ₁ Δ' o₁ o').unique (.glue (.product Δ₁ o₁) hf) hf
    rw [← e, LinearMap.comp_assoc]
    exact .glue h hf
  refine ⟨fun h' => ?_, fun h' => ⟨o, o', _, hg, hW o' f (h'.isOperator_iff.2 hf)⟩⟩
  obtain ⟨f₀, hf₀⟩ := W.exists_isOperator k r Dg o₁ base₁ o' base'
  have e := (h'.isOperator_iff.2 hg).unique (hW o' f₀ hf₀)
  obtain rfl : f = f₀ := LinearMap.ext fun x => by
    obtain ⟨y, rfl⟩ := hA x
    exact LinearMap.congr_fun e y
  exact ⟨o₁, o', f, hf, hf₀⟩

/-- A decomposition drawn with other first sides. -/
theorem exists_redraw (Δ : CellDecomposition σ M base) (b : {b : F → D // ∀ f, M.face (b f) = f}) :
    ∃ Δ₂ : CellDecomposition σ M b, Extends Δ Δ₂ id ∧ Extends Δ₂ Δ id := by
  obtain ⟨L, hL⟩ := exists_layout_of_decomposition Δ
  obtain ⟨Δ₂, hΔ₂⟩ := L.exists_decomposition b
  exact ⟨Δ₂, extends_of_arc_eq fun x t ht => (hL x t ht).symm.trans (hΔ₂ x t ht).symm,
    extends_of_arc_eq fun x t ht => (hΔ₂ x t ht).trans (hL x t ht)⟩

/-- The first sides on the second end do not matter. -/
theorem isCylinderSum_redraw_target [T2Space S] {W : CombinatorialCobordism M' M}
    {b : {b : F → D // ∀ f, M.face (b f) = f}} {Δ₂ : CellDecomposition σ M b}
    (h : Extends Δ Δ₂ id ∧ Extends Δ₂ Δ id) :
    IsCylinderSum r Dg Δ' Δ W ↔ IsCylinderSum r Dg Δ' Δ₂ W :=
  ⟨fun H => H.of_extends (extends_of_arc_eq fun _ _ _ => rfl) h.2,
    fun H => H.of_extends (extends_of_arc_eq fun _ _ _ => rfl) h.1⟩

/-- The first sides on the first end do not matter. -/
theorem isCylinderSum_redraw_source [T2Space S] {W : CombinatorialCobordism M M'}
    {b : {b : F → D // ∀ f, M.face (b f) = f}} {Δ₂ : CellDecomposition σ M b}
    (h : Extends Δ Δ₂ id ∧ Extends Δ₂ Δ id) :
    IsCylinderSum r Dg Δ Δ' W ↔ IsCylinderSum r Dg Δ₂ Δ' W :=
  ⟨fun H => H.of_extends h.1 (extends_of_arc_eq fun _ _ _ => rfl),
    fun H => H.of_extends h.2 (extends_of_arc_eq fun _ _ _ => rfl)⟩

section Vertex

variable {ι : D₁ → D} {d : D} (h : M.IsVertexErasure M₁ ι d) {e : E₁}
  (he : ∀ x, M₁.edge x = e ↔ M.flip (ι x) ∉ Set.range ι) (hE : Extends Δ₁ Δ ι)
include hE

/-- **A new vertex on the second end.** -/
theorem isCylinderSum_subdivideTarget_iff [T2Space S] {W : CombinatorialCobordism M' M₁} :
    IsCylinderSum r Dg Δ' Δ (W.subdivideTarget h.isSubdivision he) ↔
      IsCylinderSum r Dg Δ' Δ₁ W := by
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have : Finite F₁ := Finite.of_surjective _ M₁.face_surjective
  have hr : ∀ i, r.1 i ^ 2 = PivotalCategoryB.scalarDim k i.out := fun i =>
    StringNet.sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)
  have hD := StringNet.sq_eq_finsum_scalarDim_sq k Dg.2
  obtain ⟨⟨o₁⟩, -⟩ := StringNet.nonempty_orientation_and_firstSides M₁
  have ho := StringNet.liftOrientation_apply h o₁
  have hb := StringNet.liftBase_face h base₁.2
  obtain ⟨Δ₂, h₂⟩ := exists_redraw Δ ⟨_, StringNet.face_liftBase h base₁.2⟩
  refine (isCylinderSum_redraw_target h₂).trans (isCylinderSum_target_iff
    (StringNet.weightedAddVertex_injective k h ho hb base₁.2 r.1 hr Dg.1 hD)
      (fun o' f hf => hf.subdivideTarget h ho hb he) ?_)
  exact (congrArg (IsCylinderOperator k r Dg Δ₁ o₁ Δ₂ _)
    (StringNet.weightedCylinderSum_comp_weightedAddVertex_comp_weightedCylinderSum k h ho hb base₁.2
      (StringNet.face_liftBase h base₁.2) r.1 hr Dg.1 hD)).mp
        (.addVertex h ho hb (extends_trans hE h₂.1 : Extends Δ₁ Δ₂ (id ∘ ι)))

/-- **A new vertex on the first end.** -/
theorem isCylinderSum_subdivideSource_iff [T2Space S] {W : CombinatorialCobordism M₁ M'} :
    IsCylinderSum r Dg Δ Δ' (W.subdivideSource h.isSubdivision he) ↔
      IsCylinderSum r Dg Δ₁ Δ' W := by
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have : Finite F₁ := Finite.of_surjective _ M₁.face_surjective
  have : Finite F' := Finite.of_surjective _ M'.face_surjective
  have hr : ∀ i, r.1 i ^ 2 = PivotalCategoryB.scalarDim k i.out := fun i =>
    StringNet.sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)
  have hD := StringNet.sq_eq_finsum_scalarDim_sq k Dg.2
  obtain ⟨⟨o₁⟩, -⟩ := StringNet.nonempty_orientation_and_firstSides M₁
  have ho := StringNet.liftOrientation_apply h o₁
  have hb := StringNet.liftBase_face h base₁.2
  obtain ⟨Δ₂, h₂⟩ := exists_redraw Δ ⟨_, StringNet.face_liftBase h base₁.2⟩
  refine (isCylinderSum_redraw_source h₂).trans (isCylinderSum_source_iff
    (StringNet.weightedEraseVertex_surjective k h ho hb base₁.2 r.1 hr Dg.1 hD)
      (fun o' f hf => hf.subdivideSource h ho hb he) ?_)
  exact (congrArg (IsCylinderOperator k r Dg Δ₂ _ Δ₁ o₁)
    ((StringNet.eraseVertexStateSum_eq_weightedEraseVertex_comp k h ho
      (StringNet.face_liftBase h base₁.2) hb base₁.2 r Dg).trans
        (StringNet.weightedEraseVertex_comp_weightedCylinderSum k h ho
          (StringNet.face_liftBase h base₁.2) hb base₁.2 r.1 hr Dg.1))).mp
            (.eraseVertex h ho hb (extends_trans hE h₂.1 : Extends Δ₁ Δ₂ (id ∘ ι)))

end Vertex

section Edge

variable {ι : D₁ → D} {d : D} (h : M.IsEdgeErasure M₁ ι d) (hE : Extends Δ₁ Δ ι)
include hE

/-- **A new edge on the second end.** -/
theorem isCylinderSum_cutTarget_iff [T2Space S] {W : CombinatorialCobordism M' M₁} :
    IsCylinderSum r Dg Δ' Δ (W.cutTarget h) ↔ IsCylinderSum r Dg Δ' Δ₁ W := by
  have hr : ∀ i, r.1 i ^ 2 = PivotalCategoryB.scalarDim k i.out := fun i =>
    StringNet.sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)
  obtain ⟨⟨o⟩, -⟩ := StringNet.nonempty_orientation_and_firstSides M
  obtain ⟨-, ho, hd, hd', hb', hb⟩ := StringNet.eraseCompatible_split_merged h base₁.2 o
  let b : {b : F → D // ∀ f, M.face (b f) = f} := ⟨_, StringNet.face_splitFirstSide h base₁.2⟩
  let b₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f} := ⟨_, hb'⟩
  obtain ⟨Δ₂, h₂⟩ := exists_redraw Δ b
  obtain ⟨Δ₃, h₃⟩ := exists_redraw Δ₁ b₁
  have hA : Function.Injective (StringNet.weightedAddEdge k (C := C) h ho hd hd' hb hb' r.1) :=
    Function.LeftInverse.injective (g := StringNet.weightedEraseEdge k h ho hd hd' hb hb' r.1)
      (LinearMap.congr_fun (StringNet.weightedEraseEdge_comp_weightedAddEdge k h ho hd hd' hb hb'
        r.1 hr))
  have hE' : Extends Δ₃ Δ₂ ((id ∘ ι) ∘ id) := extends_trans h₃.2 (extends_trans hE h₂.1)
  exact (isCylinderSum_redraw_target h₂).trans ((isCylinderSum_target_iff (base₁ := b₁) hA
    (fun o' f hf => hf.cutTarget hd hd' h ho hb) (.addEdge h ho hd hd' hb hE')).trans
      (isCylinderSum_redraw_target h₃).symm)

/-- **A new edge on the first end.** -/
theorem isCylinderSum_cutSource_iff [T2Space S] {W : CombinatorialCobordism M₁ M'} :
    IsCylinderSum r Dg Δ Δ' (W.cutSource h) ↔ IsCylinderSum r Dg Δ₁ Δ' W := by
  have hr : ∀ i, r.1 i ^ 2 = PivotalCategoryB.scalarDim k i.out := fun i =>
    StringNet.sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)
  obtain ⟨⟨o⟩, -⟩ := StringNet.nonempty_orientation_and_firstSides M
  obtain ⟨-, ho, hd, hd', hb', hb⟩ := StringNet.eraseCompatible_split_merged h base₁.2 o
  let b : {b : F → D // ∀ f, M.face (b f) = f} := ⟨_, StringNet.face_splitFirstSide h base₁.2⟩
  let b₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f} := ⟨_, hb'⟩
  obtain ⟨Δ₂, h₂⟩ := exists_redraw Δ b
  obtain ⟨Δ₃, h₃⟩ := exists_redraw Δ₁ b₁
  have hA : Function.Surjective (StringNet.weightedEraseEdge k (C := C) h ho hd hd' hb hb' r.1) :=
    fun y => ⟨StringNet.weightedAddEdge k h ho hd hd' hb hb' r.1 y, LinearMap.congr_fun
      (StringNet.weightedEraseEdge_comp_weightedAddEdge k h ho hd hd' hb hb' r.1 hr) y⟩
  have hE' : Extends Δ₃ Δ₂ ((id ∘ ι) ∘ id) := extends_trans h₃.2 (extends_trans hE h₂.1)
  have e : StringNet.eraseEdgeStateSum k (C := C) h ho hd hd' hb hb' r =
      StringNet.cylinderStateSum k M₁ _ b₁ r ∘ₗ
        StringNet.weightedEraseEdge k h ho hd hd' hb hb' r.1 :=
    StringNet.weightedEraseEdge_comp_weightedCylinderSum k h ho b.2 hd hd' hb hb' r.1 hr
  have hK : IsCylinderOperator k r Dg Δ₂ o Δ₃ _ (StringNet.cylinderStateSum k M₁ _ b₁ r ∘ₗ
      StringNet.weightedEraseEdge k h ho hd hd' hb hb' r.1) :=
    e ▸ .eraseEdge h ho hd hd' hb hE'
  have hW : ∀ (o' : StringNet.Orientation M') (f : StringNet.stateSpace k C M₁
      (StringNet.restrictOrientation h o) b₁ →ₗ[k] StringNet.stateSpace k C M' o' base'),
      W.IsOperator k r Dg f → (W.cutSource h).IsOperator k r Dg (b₁ := b)
        (f ∘ₗ StringNet.weightedEraseEdge k h ho hd hd' hb hb' r.1) :=
    fun o' f hf => hf.cutSource hd hd' h ho hb
  exact (isCylinderSum_redraw_source h₂).trans ((isCylinderSum_source_iff (base₁ := b₁) hA hW
    hK).trans (isCylinderSum_redraw_source h₃).symm)

end Edge

end TuraevViro
