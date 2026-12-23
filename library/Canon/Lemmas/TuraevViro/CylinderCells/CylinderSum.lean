/-
Cobordisms whose state sum is the operator of the cylinder.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Chain.Choices
import Canon.Lemmas.CombinatorialMap.VertexReduction
import Canon.Lemmas.StringNet.EdgeMoveFlip
import Canon.Lemmas.TuraevViro.CylinderCells.IsCylinder

/-!
# Cobordisms with the state sum of the cylinder

A combinatorial cobordism between two decompositions drawn on a closed surface may have the operator
of the cylinder as its state sum. This depends neither on the first sides of the two decompositions
nor on the parametrisations of their edges, since the product over a decomposition is the cylinder
between any two of its drawings with the same edges.

## Main definitions

* `TuraevViro.IsCylinderSum`: the state sum is the operator of the cylinder.

## Main results

* `TuraevViro.isCylinderSum_product`: the product between two drawings of one decomposition.
* `TuraevViro.IsCylinderSum.of_extends`: other drawings of the ends.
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

section Choices

variable {D V E F D' V' E' F' : Type} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {o₁ o : StringNet.Orientation M}
  {o₁' o' : StringNet.Orientation M'} {b₁ b : {b : F → D // ∀ f, M.face (b f) = f}}
  {b₁' b' : {b : F' → D' // ∀ f, M'.face (b f) = f}}

/-- Two cobordisms with the same operator for some choices have the same operators. -/
theorem CombinatorialCobordism.IsOperator.of_isOperator {W W' : CombinatorialCobordism M M'}
    {f : StringNet.stateSpace k C M o₁ b₁ →ₗ[k] StringNet.stateSpace k C M' o₁' b₁'}
    (hf : W.IsOperator k r Dg f) (hf' : W'.IsOperator k r Dg f)
    {g : StringNet.stateSpace k C M o b →ₗ[k] StringNet.stateSpace k C M' o' b'}
    (hg : W.IsOperator k r Dg g) : W'.IsOperator k r Dg g :=
  (congrArg (W'.IsOperator k r Dg) ((hf.stateReorientRebase o b o' b').unique hg)).mp
    (hf'.stateReorientRebase o b o' b')

end Choices

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F D' V' E' F' : Type} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Δ : CellDecomposition σ M base}
  {Δ' : CellDecomposition σ M' base'}

variable (r Dg) in
/-- The state sum of the cobordism `W` between the drawings `Δ` and `Δ'` on one surface is the
operator of the cylinder. -/
def IsCylinderSum (Δ : CellDecomposition σ M base) (Δ' : CellDecomposition σ M' base')
    (W : CombinatorialCobordism M M') : Prop :=
  ∃ o o' f, IsCylinderOperator k r Dg Δ o Δ' o' f ∧ W.IsOperator k r Dg f

/-- For all orientations of the edges. -/
theorem IsCylinderSum.isOperator_iff [T2Space S] {W : CombinatorialCobordism M M'}
    (hW : IsCylinderSum r Dg Δ Δ' W) {o : StringNet.Orientation M} {o' : StringNet.Orientation M'}
    {f : StringNet.stateSpace k C M o base →ₗ[k] StringNet.stateSpace k C M' o' base'} :
    W.IsOperator k r Dg f ↔ IsCylinderOperator k r Dg Δ o Δ' o' f := by
  refine ⟨fun h => ?_, isOperator_of_exists hW⟩
  obtain ⟨g, hg, -⟩ := existsUnique_isCylinderOperator (k := k) (C := C) (r := r) (Dg := Dg)
    Δ Δ' o o'
  rwa [h.unique (isOperator_of_exists hW hg)]

/-- The state sums of glued cobordisms. -/
theorem IsCylinderSum.trans [T2Space S] {D₂ V₂ E₂ F₂ : Type} [Finite D₂]
    {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}}
    {Δ₂ : CellDecomposition σ M₂ base₂} {W : CombinatorialCobordism M M'}
    {W' : CombinatorialCobordism M' M₂} (hW : IsCylinderSum r Dg Δ Δ' W)
    (hW' : IsCylinderSum r Dg Δ' Δ₂ W') : IsCylinderSum r Dg Δ Δ₂ (W.trans W') := by
  obtain ⟨o, o', f, hf, h⟩ := hW
  obtain ⟨-, o₂, -, -, -⟩ := id hW'
  obtain ⟨g, hg, -⟩ := existsUnique_isCylinderOperator (k := k) (C := C) (r := r) (Dg := Dg)
    Δ' Δ₂ o' o₂
  exact ⟨o, o₂, _, .glue hf hg, h.trans (hW'.isOperator_iff.2 hg)⟩

omit [CharZero k] [IsSpherical C] in
/-- The isomorphism for other first sides and the same orientation. -/
theorem stateReorientRebase_eq_stateRebase (o : StringNet.Orientation M)
    (b b₁ : {b : F → D // ∀ f, M.face (b f) = f}) (x : StringNet.stateSpace k C M o b) :
    StringNet.stateReorientRebase k o o (fun f => (b.2 f).trans (b₁.2 f).symm) x =
      StringNet.stateRebase k o (fun f => (b.2 f).trans (b₁.2 f).symm) x :=
  congrArg (StringNet.stateRebase k o fun f => (b.2 f).trans (b₁.2 f).symm)
    ((StringNet.stateRebase_self k o _ _).symm.trans (StringNet.stateReorientRebase_self k o b x))

/-- The first side of one face is turned to another vertex. -/
theorem isCylinderSum_update {base₁ : {b : F → D // ∀ f, M.face (b f) = f}}
    {Δ₁ : CellDecomposition σ M base₁} (hΔ : Extends Δ₁ Δ id) [DecidableEq F] {g : F} {y : D}
    (h₁ : base₁.1 = Function.update base.1 g y) (hv : M.vert (base.1 g) ≠ M.vert y) :
    IsCylinderSum r Dg Δ Δ₁ (.product M) := by
  have : Finite F := Finite.of_surjective _ M.face_surjective
  obtain ⟨⟨o⟩, -⟩ := StringNet.nonempty_orientation_and_firstSides M
  obtain ⟨L, hL⟩ := exists_layout_of_decomposition Δ
  obtain ⟨V₂, E₂, F₂, M₂, o₂, base₂, L₂, H, H', hpath⟩ := L.exists_compatible o h₁ hv
  obtain ⟨Δ₂, hΔ₂⟩ := L₂.exists_decomposition base₂
  have h : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, Δ.arc x t = Δ₂.arc (Sum.inl x) t := fun x t ht =>
    (hL x t ht).symm.trans ((hpath x t ht).symm.trans (hΔ₂ _ t ht).symm)
  have hE : Extends Δ₁ Δ₂ Sum.inl := fun x => by
    obtain ⟨φ, h0, hφ, hc, hm, e⟩ := hΔ x
    exact ⟨φ, h0, hφ, hc, hm, fun t ht => (e t ht).trans (h x t ht)⟩
  refine ⟨o, o, _, .glue (.addEdge H'.1 H'.2.1 H'.2.2.1 H'.2.2.2.1 H'.2.2.2.2.2
    (extends_of_arc_eq h)) (.eraseEdge H.1 H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2.2 hE), ?_⟩
  have e := StringNet.stateRebase_eraseEdgeStateSum_flip k (C := C) r H H' fun f =>
    (base₁.2 f).trans (base.2 f).symm
  have e' := StringNet.eraseEdgeStateSum_comp_addEdgeStateSum k (C := C) H'.1 H'.2.1 base₂.2
    H'.2.2.1 H'.2.2.2.1 H'.2.2.2.2.2 H'.2.2.2.2.1 r
  have hP := (isOperator_product M o base k (C := C) r Dg).stateReorientRebase o base o base₁
  refine (congrArg (CombinatorialCobordism.IsOperator k r Dg _) (LinearMap.ext fun x => ?_)).mp hP
  let T := StringNet.stateReorientRebase k (C := C) o o fun f => (base.2 f).trans (base₁.2 f).symm
  have h₀ := (LinearEquiv.symm_apply_eq _).2 (StringNet.stateReorientRebase_self k o base x).symm
  refine (congrArg (fun y => T (StringNet.weightedCylinderSum k M o base.1 r.1 y)) h₀).trans ?_
  refine (stateReorientRebase_eq_stateRebase o base base₁ _).trans ?_
  refine (congrArg _ ((LinearMap.congr_fun e' x).symm.trans
    (LinearMap.congr_fun e _).symm)).trans ?_
  exact (StringNet.stateRebase_stateRebase k o _ _ _).trans (StringNet.stateRebase_self k o _ _)

/-- The product is the cylinder between two drawings when this is so with a new vertex. -/
theorem isCylinderSum_of_isVertexErasure [T2Space S] {ι : D' → D} {d : D}
    (h : M.IsVertexErasure M' ι d) {base₁ : {b : F → D // ∀ f, M.face (b f) = f}}
    {base₁' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Δ₁ : CellDecomposition σ M base₁}
    {Δ₁' : CellDecomposition σ M' base₁'} (hΔ : IsCylinderSum r Dg Δ Δ₁ (.product M))
    (hb : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f))
    (hb₁ : ∀ f, base₁.1 (M.face (ι (base₁'.1 f))) = ι (base₁'.1 f)) (hE : Extends Δ' Δ ι)
    (hE₁ : Extends Δ₁' Δ₁ ι) : IsCylinderSum r Dg Δ' Δ₁' (.product M') := by
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have : Finite F' := Finite.of_surjective _ M'.face_surjective
  obtain ⟨e, he⟩ := h.exists_edge
  obtain ⟨⟨o'⟩, -⟩ := StringNet.nonempty_orientation_and_firstSides M'
  have ho := StringNet.liftOrientation_apply h o'
  obtain ⟨f, hf, -⟩ := existsUnique_isCylinderOperator (k := k) (C := C) (r := r) (Dg := Dg)
    Δ Δ₁ (StringNet.liftOrientation h o') (StringNet.liftOrientation h o')
  refine ⟨o', o', _, .glue (.glue (.addVertex h ho hb hE) hf) (.eraseVertex h ho hb₁ hE₁), ?_⟩
  have hA := isOperator_addVertexStateSum k (C := C) r Dg h ho hb he
  refine ((hA.trans (isOperator_product M _ base k r Dg)).trans
    (isOperator_eraseVertexStateSum k (C := C) r Dg h ho hb he)).of_isOperator ?_
    ((hA.trans (hΔ.isOperator_iff.2 hf)).trans
      (isOperator_eraseVertexStateSum k (C := C) r Dg h ho hb₁ he))
  refine (congrArg (CombinatorialCobordism.IsOperator k r Dg _) (LinearMap.ext fun x => ?_)).mp
    (isOperator_product M' o' base' k r Dg)
  refine (LinearMap.congr_fun (StringNet.eraseVertexStateSum_comp_addVertexStateSum k (C := C) h ho
    base.2 hb base'.2 r Dg) x).symm.trans (congrArg (StringNet.eraseVertexStateSum k h ho hb base'.2
      r Dg) ?_)
  exact (LinearMap.congr_fun (StringNet.cylinderStateSum_comp_addVertexStateSum k (C := C) h ho
    base.2 hb base'.2 r Dg) x).symm

omit [CharZero k] [IsSpherical C] [IsFusion k C] [IsAlgClosed k] in
/-- Extensions compose. -/
theorem extends_trans {D₂ V₂ E₂ F₂ : Type} [Finite D₂] {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
    {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}} {Δ₂ : CellDecomposition σ M₂ base₂}
    {ι : D → D'} {κ : D' → D₂} (h : Extends Δ Δ' ι) (h' : Extends Δ' Δ₂ κ) :
    Extends Δ Δ₂ (κ ∘ ι) := fun x => by
  obtain ⟨φ, h0, hφ, hc, hm, e⟩ := h x
  obtain ⟨ψ, h0', hψ, hc', hm', e'⟩ := h' (ι x)
  exact ⟨φ ∘ ψ, (congrArg φ h0').trans h0, hφ.comp hψ hm', hc.comp hc' hm', hm.comp hm',
    fun t ht => (e _ (hm' ht)).trans (e' t ht)⟩

/-- The product glued to itself. -/
theorem IsCylinderSum.trans_product [T2Space S] {base₁ base₂ : {b : F → D // ∀ f, M.face (b f) = f}}
    {Δ₁ : CellDecomposition σ M base₁} {Δ₂ : CellDecomposition σ M base₂}
    (h : IsCylinderSum r Dg Δ Δ₁ (.product M)) (h' : IsCylinderSum r Dg Δ₁ Δ₂ (.product M)) :
    IsCylinderSum r Dg Δ Δ₂ (.product M) := by
  have : Finite F := Finite.of_surjective _ M.face_surjective
  obtain ⟨o, o', f, hf, hW⟩ := h.trans h'
  refine ⟨o, o', f, hf, .of_isOperator (((isOperator_product M o base k r Dg).trans
    (isOperator_product M o base k r Dg))) ?_ hW⟩
  exact (congrArg (CombinatorialCobordism.IsOperator k r Dg _)
    (StringNet.cylinderStateSum_comp_cylinderStateSum k M o base.1 base.2 ⟨r.1, r.2.1⟩)).mpr
      (isOperator_product M o base k r Dg)

/-- The first side of one face is turned. -/
theorem isCylinderSum_turn [T2Space S] {base₁ : {b : F → D // ∀ f, M.face (b f) = f}}
    {Δ₁ : CellDecomposition σ M base₁} (hΔ : Extends Δ₁ Δ id) [DecidableEq F] {g : F} {y : D}
    (h₁ : base₁.1 = Function.update base.1 g y) : IsCylinderSum r Dg Δ Δ₁ (.product M) := by
  classical
  obtain ⟨L, hL⟩ := exists_layout_of_decomposition Δ
  obtain ⟨V₂, E₂, F₂, M₂, h, L₂, hflip, -, hpath, -⟩ := L.exists_insertVertex (base.1 g)
    (u := 1 / 2) ⟨by norm_num, by norm_num⟩ (Q := 2 * 4) (by norm_num) fit_half
  have hz : M₂.face (Sum.inr false) = M₂.face (Sum.inl (base.1 g)) := by
    rw [← face_nextDart M₂ (Sum.inl (base.1 g)), (insertVertex_steps h hflip).2.2.2.1, if_pos rfl]
  have hy : M₂.face (Sum.inl y) = M₂.face (Sum.inl (base.1 g)) :=
    (h.face_eq_iff _ _).1 (by rw [base.2, ← base₁.2 g, h₁, Function.update_self])
  let base₂ : {b : F₂ → D ⊕ Bool // ∀ f, M₂.face (b f) = f} :=
    ⟨StringNet.liftBase h base.2, StringNet.face_liftBase h base.2⟩
  let base₂' : {b : F₂ → D ⊕ Bool // ∀ f, M₂.face (b f) = f} :=
    ⟨StringNet.liftBase h base₁.2, StringNet.face_liftBase h base₁.2⟩
  let bz : {b : F₂ → D ⊕ Bool // ∀ f, M₂.face (b f) = f} :=
    ⟨Function.update base₂.1 (M₂.face (Sum.inl (base.1 g))) (Sum.inr false), fun f => by
      by_cases hf : f = M₂.face (Sum.inl (base.1 g))
      · rw [hf, Function.update_self, hz]
      · rw [Function.update_of_ne hf, base₂.2]⟩
  have hbz : bz.1 (M₂.face (Sum.inl (base.1 g))) = Sum.inr false := by
    simp only [bz, Function.update_self]
  have hb := StringNet.liftBase_face h base.2
  have e : base₂'.1 = Function.update bz.1 (M₂.face (Sum.inl (base.1 g))) (Sum.inl y) := by
    refine StringNet.liftBase_eq h base₁.2 fun f => ?_
    by_cases hf : f = g
    · rw [hf, h₁, Function.update_self, hy, Function.update_self]
    · have hne : M₂.face (Sum.inl (base.1 f)) ≠ M₂.face (Sum.inl (base.1 g)) := fun e =>
        hf (by rw [← base.2 f, ← base.2 g]; exact (h.face_eq_iff _ _).2 e)
      rw [h₁, Function.update_of_ne hf, Function.update_of_ne hne]
      exact (Function.update_of_ne hne _ _).trans (hb f)
  obtain ⟨Δ₂, hΔ₂⟩ := L₂.exists_decomposition base₂
  obtain ⟨Δz, hΔz⟩ := L₂.exists_decomposition bz
  obtain ⟨Δ₂', hΔ₂'⟩ := L₂.exists_decomposition base₂'
  have hE : ∀ {b} {Δ₃ : CellDecomposition σ M₂ b}, (∀ d, ∀ t ∈ Set.Icc (0 : ℝ) 1, Δ₃.arc d t =
      L₂.path d t) → Extends Δ Δ₃ Sum.inl := fun hΔ₃ x => by
    obtain ⟨c, hc, hx⟩ := hpath x
    have hm : ∀ t ∈ Set.Icc (0 : ℝ) 1, c * t ∈ Set.Icc (0 : ℝ) 1 := fun t ht =>
      ⟨mul_nonneg hc.1.le ht.1, mul_le_one₀ hc.2 ht.1 ht.2⟩
    exact ⟨fun t => c * t, mul_zero c, fun a _ b _ hab => mul_lt_mul_of_pos_left hab hc.1,
      continuousOn_const.mul continuousOn_id, hm, fun t ht =>
        (hL x _ (hm t ht)).symm.trans ((hx t ht).trans (hΔ₃ _ t ht).symm)⟩
  have h₂ := h.vert_apply_ne
  refine isCylinderSum_of_isVertexErasure h (IsCylinderSum.trans_product (Δ₁ := Δz)
    (isCylinderSum_update (extends_of_arc_eq fun x t ht => (hΔz x t ht).trans (hΔ₂ x t ht).symm)
      rfl ?_) (isCylinderSum_update (extends_of_arc_eq fun x t ht =>
        (hΔ₂' x t ht).trans (hΔz x t ht).symm) e ?_)) hb (StringNet.liftBase_face h base₁.2)
          (hE hΔ₂) (extends_trans hΔ (hE hΔ₂'))
  · exact (congrArg M₂.vert (hb g)).trans_ne (h₂ _)
  · exact (congrArg M₂.vert hbz).trans_ne (h₂ y).symm

/-- **The product is the cylinder between two drawings of one decomposition**, whatever their first
sides and the parametrisations of their edges. -/
theorem isCylinderSum_product [T2Space S] {base₁ : {b : F → D // ∀ f, M.face (b f) = f}}
    {Δ₁ : CellDecomposition σ M base₁} (hΔ : Extends Δ₁ Δ id) :
    IsCylinderSum r Dg Δ Δ₁ (.product M) := by
  classical
  have : Finite F := Finite.of_surjective _ M.face_surjective
  induction hn : {f | base.1 f ≠ base₁.1 f}.ncard using Nat.strong_induction_on
    generalizing base with
  | _ n ih =>
    rcases isEmpty_or_nonempty F with hF | ⟨⟨g⟩⟩
    · have : IsEmpty D := M.face.isEmpty
      have : IsEmpty V := Function.isEmpty (Function.surjInv M.vert_surjective)
      obtain ⟨⟨o⟩, -⟩ := StringNet.nonempty_orientation_and_firstSides M
      obtain rfl : base = base₁ := Subsingleton.elim _ _
      obtain rfl : Δ = Δ₁ := by
        cases Δ; cases Δ₁
        congr <;> exact Subsingleton.elim _ _
      exact ⟨o, o, _, .product Δ o, isOperator_product M o base k r Dg⟩
    by_cases h : ∀ f, base.1 f = base₁.1 f
    · refine isCylinderSum_turn hΔ (g := g) (y := base₁.1 g) ?_
      rw [← h, Function.update_eq_self, funext h]
    obtain ⟨g, hg⟩ := not_forall.1 h
    let b : {b : F → D // ∀ f, M.face (b f) = f} :=
      ⟨Function.update base.1 g (base₁.1 g), fun f => by
        by_cases hf : f = g
        · rw [hf, Function.update_self, base₁.2]
        · rw [Function.update_of_ne hf, base.2]⟩
    obtain ⟨L, hL⟩ := exists_layout_of_decomposition Δ
    obtain ⟨Δ₂, hΔ₂⟩ := L.exists_decomposition b
    have h₂ : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, Δ₂.arc x t = Δ.arc x t := fun x t ht =>
      (hΔ₂ x t ht).trans (hL x t ht)
    refine (isCylinderSum_turn (extends_of_arc_eq h₂) (g := g) (y := base₁.1 g) rfl).trans_product
      (ih _ ?_ (extends_trans hΔ (extends_of_arc_eq fun x t ht => (h₂ x t ht).symm)) rfl)
    rw [← hn]
    refine Set.ncard_lt_ncard ⟨fun f hf => ?_, fun hsub => hsub hg (by simp [b])⟩
    by_cases hfg : f = g
    · exact absurd (by simp [b, hfg]) hf
    · simpa [b, Function.update_of_ne hfg] using hf

/-- **Other drawings of the ends**: the first sides and the parametrisations of the edges do not
matter. -/
theorem IsCylinderSum.of_extends [T2Space S] {W : CombinatorialCobordism M M'}
    {base₁ : {b : F → D // ∀ f, M.face (b f) = f}}
    {base₁' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Δ₁ : CellDecomposition σ M base₁}
    {Δ₁' : CellDecomposition σ M' base₁'} (hW : IsCylinderSum r Dg Δ Δ' W)
    (hΔ : Extends Δ Δ₁ id) (hΔ' : Extends Δ₁' Δ' id) : IsCylinderSum r Dg Δ₁ Δ₁' W := by
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have : Finite F' := Finite.of_surjective _ M'.face_surjective
  obtain ⟨o₁, o₁', g, hg, hg'⟩ := ((isCylinderSum_product hΔ).trans hW).trans
    (isCylinderSum_product hΔ')
  obtain ⟨o, o', f, hf, h⟩ := hW
  refine ⟨o₁, o₁', g, hg, (((isOperator_product M o base k r Dg).trans h).trans
    (isOperator_product M' o' base' k r Dg)).of_isOperator ?_ hg'⟩
  exact (congrArg (CombinatorialCobordism.IsOperator k r Dg _)
    ((existsUnique_isCylinderOperator Δ Δ' o o').unique hf
      (.glue (.glue (.product Δ o) hf) (.product Δ' o')))).mp h

end TuraevViro
