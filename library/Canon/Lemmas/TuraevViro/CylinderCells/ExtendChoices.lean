/-
Choices on the surfaces of a combinatorial cobordism extend to the manifold.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.Gluing.IsOperator

/-!
# Choices on the surfaces extend to the cobordism

An orientation of the edges and first sides of the faces of the two surfaces of a combinatorial
cobordism come from an orientation of the edges and first sides of the 2-cells of the manifold,
which can be prescribed on the interior edges and on the interior 2-cells.

## Main results

* `TuraevViro.CombinatorialThreeManifold.exists_firstSide_eq`: any side of an interior 2-cell can be
  the first one.
* `TuraevViro.CombinatorialCobordism.exists_restricts`: choices on the surfaces extend.
* `TuraevViro.CombinatorialCobordism.exists_restricts_firstSide_eq`: they extend so that a given
  side of an interior 2-cell is the first one.
* `TuraevViro.CombinatorialCobordism.exists_isOperator`: a cobordism has an operator, for any
  choices on the surfaces.
-/

universe w v u

namespace TuraevViro

open CategoryTheory MonoidalCategory TensorCat StringNet

namespace CombinatorialThreeManifold

variable (M : CombinatorialThreeManifold)

/-- First sides are sides of the 2-cells that agree across the interior ones. -/
theorem exists_firstSides (c : (Σ p, M.Face p) → Σ p, M.Dart p)
    (hc : ∀ i, M.toCellGluing.faceOf (c i) = i)
    (hg : ∀ i, M.toCellGluing.IsInterior (c i) →
      c (M.toCellGluing.faceOf (M.glue (c i))) = M.glue (M.toCellGluing.step.symm (c i))) :
    ∃ b : M.FirstSides, ∀ i, M.firstSide b i = c i := by
  have hex : ∀ i : Σ p, M.Face p, ∃ x : M.Dart i.1, c i = ⟨i.1, x⟩ ∧
      (M.sphere i.1).face x = i.2 := by
    intro i
    have h := hc i
    revert h
    generalize c i = d
    rintro rfl
    exact ⟨d.2, rfl, rfl⟩
  choose x hx hxf using hex
  refine ⟨⟨fun p => ⟨fun f => x ⟨p, f⟩, fun f => hxf ⟨p, f⟩⟩, fun p f q d hd hq => ?_⟩,
    fun i => (hx i).symm⟩
  have hi : c ⟨p, f⟩ = ⟨p, x ⟨p, f⟩⟩ := hx _
  rw [← hi] at hd
  replace hq : M.glue (M.toCellGluing.step.symm (c ⟨p, f⟩)) = ⟨q, d⟩ := by rw [hi]; exact hq
  have h := hg _ hd
  have hj : M.toCellGluing.faceOf (M.glue (c ⟨p, f⟩)) = ⟨q, (M.sphere q).face d⟩ := by
    rw [← M.faceOf_step, ← M.glue_step_symm hd, hq]
    rfl
  rw [hj, hq, hx] at h
  exact eq_of_heq (Sigma.mk.inj h).2

/-- The first side of the 2-cell glued to an interior 2-cell. -/
theorem firstSide_faceOf_glue (b : M.FirstSides) {i : Σ p, M.Face p}
    (h : M.toCellGluing.IsInterior (M.firstSide b i)) :
    M.firstSide b (M.toCellGluing.faceOf (M.glue (M.firstSide b i))) =
      M.glue (M.toCellGluing.step.symm (M.firstSide b i)) :=
  M.firstSide_partner b fun h' => (M.partner_eq_self_iff b i).1 h' _ (M.faceOf_firstSide b i) h

open Classical in
/-- Any side of an interior 2-cell can be its first side, without a change at the other 2-cells. -/
theorem exists_firstSide_eq (b : M.FirstSides) {a : Σ p, M.Dart p}
    (ha : M.toCellGluing.IsInterior a) :
    ∃ b' : M.FirstSides, M.firstSide b' (M.toCellGluing.faceOf a) = a ∧
      ∀ i, i ≠ M.toCellGluing.faceOf a → i ≠ M.toCellGluing.faceOf (M.glue a) →
        M.firstSide b' i = M.firstSide b i := by
  let i₀ := M.toCellGluing.faceOf a
  let i₁ := M.toCellGluing.faceOf (M.glue a)
  let c : (Σ p, M.Face p) → Σ p, M.Dart p := fun i =>
    if i = i₀ then a else if i = i₁ then M.glue (M.toCellGluing.step.symm a) else M.firstSide b i
  have h₁ : i₁ ≠ i₀ := M.faceOf_glue_ne a ha
  have hc₀ : c i₀ = a := if_pos rfl
  have hc₁ : c i₁ = M.glue (M.toCellGluing.step.symm a) := (if_neg h₁).trans (if_pos rfl)
  have hc₂ : ∀ i, i ≠ i₀ → i ≠ i₁ → c i = M.firstSide b i := fun i h h' =>
    (if_neg h).trans (if_neg h')
  have hp₀ : M.partner b i₀ = i₁ := M.partner_faceOf b a
  have hp₁ : M.partner b i₁ = i₀ := by rw [← hp₀, M.involutive_partner b i₀]
  have hstep : M.toCellGluing.step.symm (M.glue (M.toCellGluing.step.symm a)) = M.glue a := by
    rw [Equiv.symm_apply_eq, M.glue_step_symm ha]
  have hc : ∀ i, M.toCellGluing.faceOf (c i) = i := fun i => by
    by_cases h₀ : i = i₀
    · rw [h₀, hc₀]
    by_cases h₁ : i = i₁
    · rw [h₁, hc₁, M.glue_step_symm ha, M.faceOf_step]
    · rw [hc₂ i h₀ h₁, M.faceOf_firstSide]
  have hg : ∀ i, M.toCellGluing.IsInterior (c i) →
      c (M.toCellGluing.faceOf (M.glue (c i))) = M.glue (M.toCellGluing.step.symm (c i)) := by
    intro i hi
    by_cases h₀ : i = i₀
    · rw [h₀, hc₀]
      exact hc₁
    by_cases h₁ : i = i₁
    · rw [h₁, hc₁, M.glue_glue, ← M.faceOf_step (M.toCellGluing.step.symm a),
        Equiv.apply_symm_apply, hstep, M.glue_glue]
      exact hc₀
    · rw [hc₂ i h₀ h₁] at hi ⊢
      have h₂ : M.partner b i ≠ i₀ := fun h => h₁ (by rw [← hp₀, ← h, M.involutive_partner b i])
      have h₃ : M.partner b i ≠ i₁ := fun h => h₀ (by rw [← hp₁, ← h, M.involutive_partner b i])
      exact (hc₂ _ h₂ h₃).trans (M.firstSide_faceOf_glue b hi)
  obtain ⟨b', hb'⟩ := M.exists_firstSides c hc hg
  exact ⟨b', (hb' i₀).trans hc₀, fun i h h' => (hb' i).trans (hc₂ i h h')⟩

open Classical in
/-- The first sides of the free 2-cells can be changed. -/
theorem exists_firstSides_free (b : M.FirstSides) (s : M.BoundaryFace → Σ p, M.Dart p)
    (hs : ∀ t, M.toCellGluing.faceOf (s t) = t.1) :
    ∃ b' : M.FirstSides, (∀ t, M.firstSide b' t.1 = s t) ∧
      ∀ d, M.toCellGluing.IsInterior d →
        M.firstSide b' (M.toCellGluing.faceOf d) = M.firstSide b (M.toCellGluing.faceOf d) := by
  let c : (Σ p, M.Face p) → Σ p, M.Dart p := fun i =>
    if h : ∀ d, M.toCellGluing.faceOf d = i → ¬ M.toCellGluing.IsInterior d then s ⟨i, h⟩
    else M.firstSide b i
  have hc : ∀ i, M.toCellGluing.faceOf (c i) = i := fun i => by
    by_cases h : ∀ d, M.toCellGluing.faceOf d = i → ¬ M.toCellGluing.IsInterior d
    · exact (congrArg _ (dif_pos h)).trans (hs _)
    · exact (congrArg _ (dif_neg h)).trans (M.faceOf_firstSide b i)
  have hi : ∀ d, M.toCellGluing.IsInterior d →
      c (M.toCellGluing.faceOf d) = M.firstSide b (M.toCellGluing.faceOf d) := fun d hd =>
    dif_neg fun h => h d rfl hd
  have hg : ∀ i, M.toCellGluing.IsInterior (c i) →
      c (M.toCellGluing.faceOf (M.glue (c i))) = M.glue (M.toCellGluing.step.symm (c i)) := by
    intro i h
    have h' := hi _ h
    rw [hc] at h'
    rw [h'] at h ⊢
    refine (hi _ fun h' => h ?_).trans (M.firstSide_faceOf_glue b h)
    rw [M.glue_glue] at h'
    exact h'.symm
  obtain ⟨b', hb'⟩ := M.exists_firstSides c hc hg
  exact ⟨b', fun t => (hb' t.1).trans (dif_pos t.2), fun d hd => (hb' _).trans (hi d hd)⟩

end CombinatorialThreeManifold

namespace CombinatorialCobordism

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  (M : CombinatorialCobordism N₁ N₂)

open Classical in
/-- The orientations of the edges of the surfaces extend. -/
theorem exists_orientation (o : M.manifold.EdgeOrientation) (s : D₁ ⊕ D₂ → Bool)
    (hs : ∀ x, s (Sum.map N₁.flip N₂.flip x) = !s x) :
    ∃ o' : M.manifold.EdgeOrientation, (∀ x, o'.1 (M.side x).1 = s x) ∧
      ∀ d, ¬ M.manifold.toCellGluing.IsBoundaryEdge (M.manifold.toCellGluing.edgeOf d) →
        o'.1 d = o.1 d := by
  let A : M.manifold.toCellGluing.MEdge → Bool := fun e =>
    if h : ∃ x, M.manifold.toCellGluing.edgeOf (M.side x).1 = e then
      o.1 (M.side h.choose).1 == s h.choose
    else true
  have hA : ∀ x, A (M.manifold.toCellGluing.edgeOf (M.side x).1) = (o.1 (M.side x).1 == s x) := by
    intro x
    have hx : ∃ y, M.manifold.toCellGluing.edgeOf (M.side y).1 =
        M.manifold.toCellGluing.edgeOf (M.side x).1 := ⟨x, rfl⟩
    refine (dif_pos hx).trans ?_
    obtain h | h := M.manifold.eqvGen_or_of_edgeOf_eq hx.choose_spec
    · rw [M.side.injective (M.manifold.freeDart_eq_of_eqvGen h)]
    · rw [M.side.injective (M.manifold.freeDart_eq_of_eqvGen
        (h.trans _ _ _ (.symm _ _ (M.flip_class x)))), hs, o.eq_of_eqvGen (M.flip_class x), o.2.1]
      cases o.1 (M.side x).1 <;> cases s x <;> rfl
  have hnot : ∀ a b : Bool, ((!a) == b) = !(a == b) := by decide
  refine ⟨⟨fun d => o.1 d == A (M.manifold.toCellGluing.edgeOf d),
      fun d => (congrArg₂ (· == A ·) (o.2.1 d) (M.manifold.edgeOf_flip d)).trans (hnot _ _),
      fun d hd => (congrArg₂ (· == A ·) (o.2.2 d hd) (M.manifold.edgeOf_glue hd)).trans (hnot _ _)⟩,
    fun x => ?_, fun d hd => ?_⟩
  · refine (congrArg (_ == ·) (hA x)).trans ?_
    cases o.1 (M.side x).1 <;> cases s x <;> rfl
  · have h : A (M.manifold.toCellGluing.edgeOf d) = true := dif_neg fun ⟨x, hx⟩ =>
      hd ⟨(M.side x).1, (M.side x).2, hx⟩
    exact (congrArg (_ == ·) h).trans (beq_true _)

/-- The first sides of the faces of the surfaces extend. -/
theorem exists_base (b : M.manifold.FirstSides) (b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f})
    (b₂ : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}) :
    ∃ b' : M.manifold.FirstSides, M.sourceBase b' = b₁ ∧ M.target.base b' = b₂ ∧
      ∀ d, M.manifold.toCellGluing.IsInterior d →
        M.manifold.firstSide b' (M.manifold.toCellGluing.faceOf d) =
          M.manifold.firstSide b (M.manifold.toCellGluing.faceOf d) := by
  let e := Equiv.ofBijective _ M.bijective_face
  let s : F₁ ⊕ F₂ → Σ p, M.manifold.Dart p := Sum.elim
    (fun f => (M.source.side ((mirrorBase N₁ b₁).1 f)).1) fun f => (M.target.side (b₂.1 f)).1
  have hs : ∀ x, M.manifold.toCellGluing.faceOf (s x) = (e x).1 := by
    rintro (f | f)
    · refine (M.source.face_apply _).symm.trans ?_
      rw [(mirrorBase N₁ b₁).2]
      rfl
    · refine (M.target.face_apply _).symm.trans ?_
      rw [b₂.2]
      rfl
  obtain ⟨b', hb', hb⟩ := M.manifold.exists_firstSides_free b (fun t => s (e.symm t)) fun t => by
    rw [hs, e.apply_symm_apply]
  have h : ∀ x, M.manifold.firstSide b' (e x).1 = s x := fun x => by
    rw [hb', e.symm_apply_apply]
  refine ⟨b', Subtype.ext (funext fun f => ?_), Subtype.ext (funext fun f => ?_), hb⟩
  · have h' := M.source.injective (Subtype.ext
      ((M.source.exists_base b' f).choose_spec.2.trans (h (.inl f))))
    exact (congrArg (N₁.rot⁻¹ ·) h').trans (N₁.rot.symm_apply_apply _)
  · exact M.target.injective (Subtype.ext
      ((M.target.exists_base b' f).choose_spec.2.trans (h (.inr f))))

/-- **Choices on the surfaces extend.** They can be prescribed inside. -/
theorem exists_restricts (o : M.manifold.EdgeOrientation) (b : M.manifold.FirstSides)
    (o₁ : Orientation N₁) (b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}) (o₂ : Orientation N₂)
    (b₂ : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}) :
    ∃ o' b', M.Restricts o' b' o₁ b₁ o₂ b₂ ∧
      (∀ d, ¬ M.manifold.toCellGluing.IsBoundaryEdge (M.manifold.toCellGluing.edgeOf d) →
        o'.1 d = o.1 d) ∧
      ∀ d, M.manifold.toCellGluing.IsInterior d →
        M.manifold.firstSide b' (M.manifold.toCellGluing.faceOf d) =
          M.manifold.firstSide b (M.manifold.toCellGluing.faceOf d) := by
  obtain ⟨o', ho', ho⟩ := M.exists_orientation o (Sum.elim o₁.1 o₂.1) (by
    rintro (d | d)
    · exact o₁.2 d
    · exact o₂.2 d)
  obtain ⟨b', h₁, h₂, hb⟩ := M.exists_base b b₁ b₂
  exact ⟨o', b', ⟨Subtype.ext (funext fun d => ho' (.inl d)), h₁,
    Subtype.ext (funext fun d => ho' (.inr d)), h₂⟩, ho, hb⟩

/-- Choices on the surfaces extend so that a given side of an interior 2-cell is the first one. -/
theorem exists_restricts_firstSide_eq {a : Σ p, M.manifold.Dart p}
    (ha : M.manifold.toCellGluing.IsInterior a) (o₁ : Orientation N₁)
    (b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}) (o₂ : Orientation N₂)
    (b₂ : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}) :
    ∃ o b, M.Restricts o b o₁ b₁ o₂ b₂ ∧
      M.manifold.firstSide b (M.manifold.toCellGluing.faceOf a) = a := by
  obtain ⟨o⟩ := M.manifold.nonempty_edgeOrientation
  obtain ⟨b₀⟩ := M.manifold.nonempty_firstSides
  obtain ⟨b, hb, -⟩ := M.manifold.exists_firstSide_eq b₀ ha
  obtain ⟨o', b', h, -, h'⟩ := M.exists_restricts o b o₁ b₁ o₂ b₂
  exact ⟨o', b', h, (h' a ha).trans hb⟩

/-- **A cobordism has an operator**, for any choices on the surfaces. -/
theorem exists_isOperator (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [RigidCategory C]
    [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i})
    (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
      ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})
    (o₁ : Orientation N₁) (b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}) (o₂ : Orientation N₂)
    (b₂ : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}) :
    ∃ f : surfaceStateSpace k C N₁ o₁ b₁ →ₗ[k] surfaceStateSpace k C N₂ o₂ b₂,
      M.IsOperator k r Dg f := by
  obtain ⟨o⟩ := M.manifold.nonempty_edgeOrientation
  obtain ⟨b⟩ := M.manifold.nonempty_firstSides
  obtain ⟨o', b', h, -⟩ := M.exists_restricts o b o₁ b₁ o₂ b₂
  exact ⟨_, o', b', h, rfl⟩

end CombinatorialCobordism

end TuraevViro
