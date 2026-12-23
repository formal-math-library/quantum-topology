import Canon.Lemmas.CombinatorialMap.EdgeInsertion
import Canon.Lemmas.StringNet.EdgeErasureLift
import Canon.Lemmas.StringNet.TransitionCompose
import Canon.Lemmas.StringNet.VertexErasureLift

/-!
# Sequences of moves between any orientations and first sides

A sequence of elementary moves carries orientations of the edges and first sides of the faces
that match at each move. This is no restriction: moves lead from any choices of a decomposition
to any others, so every move applies to any choices of the two decompositions.

A first side is moved from `x` to `y` by adding an edge across the face from the corner of `x` to
the corner of `y` and erasing it from its other side, after a vertex is put on the edge of `x` if
the two corners are at one vertex. An edge is turned by putting a vertex on it and, for each half,
adding a second edge beside it with the other orientation and erasing the first.

## Main results

* `StringNet.exists_isTransition_of_choices`: from any choices to any choices.
* `StringNet.exists_isTransition_eraseVertex_of_choices`,
  `StringNet.exists_isTransition_eraseEdge_of_choices`: the two moves, for any choices; their
  inverses follow by `StringNet.exists_isTransition_symm`.
-/

universe w v u t

namespace CombinatorialMapB.IsVertexErasure

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}

/-- A dart of the erased vertex is at no vertex of the new map. -/
theorem vert_ne_of_notMem_range (h : M.IsVertexErasure M' ι d) {z : D} (hz : z ∉ Set.range ι)
    (x : D') : M.vert z ≠ M.vert (ι x) := by
  have h1 : M.vert z = M.vert d := by
    rcases h.mem_of_notMem_range hz with rfl | rfl
    · rfl
    · rw [M.vert_rot_eq]
  intro h2
  have h3 : h.vertMap (M'.vert x) ∈ Set.range h.vertMap := ⟨_, rfl⟩
  rw [h.range_vertMap, h.vertMap_vert, ← h2, h1] at h3
  exact h3 rfl

end CombinatorialMapB.IsVertexErasure

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i})
  (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {o : Orientation M} {o' : Orientation M'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}

/-- Two sequences of moves one after the other. -/
theorem exists_isTransition_trans {D'' V'' E'' F'' : Type t} [Finite D'']
    {M'' : CombinatorialMapB D'' V'' E'' F''} {o'' : Orientation M''}
    {base'' : {b : F'' → D'' // ∀ f, M''.face (b f) = f}}
    (h : ∃ f R, IsTransition k r Dg M o base M' o' base' f R)
    (h' : ∃ f R, IsTransition k r Dg M' o' base' M'' o'' base'' f R) :
    ∃ f R, IsTransition k r Dg M o base M'' o'' base'' f R := by
  obtain ⟨f, R, hf⟩ := h
  obtain ⟨g, S, hg⟩ := h'
  exact ⟨_, _, hf.trans k r Dg M o base hg⟩

/-- A sequence of moves can be run backwards. -/
theorem exists_isTransition_symm (h : ∃ f R, IsTransition k r Dg M o base M' o' base' f R) :
    ∃ f R, IsTransition k r Dg M' o' base' M o base f R := by
  obtain ⟨f, R, hf⟩ := h
  obtain ⟨g, hg, -⟩ := hf.exists_symm k r Dg M o base
  exact ⟨_, _, hg⟩

/-- No move. -/
theorem exists_isTransition_refl :
    ∃ f R, IsTransition k (C := C) r Dg M o base M o base f R :=
  ⟨_, _, .refl⟩

/-- The first side of a face moves between two corners at different vertices. -/
theorem exists_isTransition_update_of_vert_ne (o : Orientation M) [DecidableEq F]
    (base base₁ : {b : F → D // ∀ f, M.face (b f) = f}) {g : F} {y : D}
    (h₁ : base₁.1 = Function.update base.1 g y) (hv : M.vert (base.1 g) ≠ M.vert y) :
    ∃ f R, IsTransition k (C := C) r Dg M o base M o base₁ f R := by
  have hy : M.face y = g := by
    have h2 := base₁.2 g
    rwa [h₁, Function.update_self] at h2
  obtain ⟨V₂, E₂, F₂, M₂, h, hflip, hnext, hnext'⟩ :=
    M.exists_isEdgeErasure_inl ((base.2 g).trans hy.symm) hv
  let o₂ : Orientation M₂ := ⟨Sum.elim o.1 fun b => !b, by
    rintro (a | (_ | _))
    · rw [← h.flip_apply a]
      exact o.2 a
    · rw [hflip]; rfl
    · rw [← hflip, M₂.flip_flip, hflip]; rfl⟩
  have hc : (exists_next_eq h).choose = y :=
    h.injective ((exists_next_eq h).choose_spec.trans hnext)
  have hg : h.faceMap (M₂.face (Sum.inr false)) = g := by
    rw [← face_choose_next h, hc, hy]
  have hm : mergedFirstSide h base.1 = Function.update base.1 g y := by
    funext f
    rw [mergedFirstSide, hg, hc]
    by_cases hf : f = g
    · rw [if_pos hf, hf, Function.update_self]
    · rw [if_neg hf, Function.update_of_ne hf]
  have hd : splitFirstSide h base.1 (M₂.face (Sum.inr false)) = Sum.inr false :=
    splitFirstSide_face h
  have hd' : splitFirstSide h base.1 (M₂.face (M₂.flip (Sum.inr false))) =
      M₂.flip (Sum.inr false) := splitFirstSide_face_flip h
  have hd'' : splitFirstSide h base.1 (M₂.face (M₂.flip (M₂.flip (Sum.inr false)))) =
      M₂.flip (M₂.flip (Sum.inr false)) := by rw [M₂.flip_flip]; exact hd
  -- adding the edge from the other side keeps the first side of `g`
  have hb : ∀ f, Sum.inl (base.1 f) = (M₂.rot⁻¹ * M₂.flip) (M₂.flip (Sum.inr false)) ∨
      splitFirstSide h base.1 (M₂.face (Sum.inl (base.1 f))) = Sum.inl (base.1 f) := fun f => by
    by_cases hf : f = g
    · left
      rw [hflip, hnext', hf]
    · rcases mergedFirstSide_spec h base.2 f with h1 | h1 <;>
        rw [hm, Function.update_of_ne hf] at h1
      · rw [hnext] at h1
        exact absurd ((base.2 f).symm.trans ((congrArg M.face (Sum.inl_injective h1)).trans hy)) hf
      · exact Or.inr h1
  have h1 := IsTransition.addEdge (Dg := Dg) h.symm (o₁ := o) (o₂ := o₂) (fun _ => rfl)
    (base₁ := base) (base₂ := ⟨splitFirstSide h base.1, face_splitFirstSide h base.2⟩) hd' hd'' hb
    (IsTransition.refl (k := k) (C := C) (r := r) (M := M) (o := o) (base := base))
  obtain rfl : base₁ = ⟨mergedFirstSide h base.1, face_mergedFirstSide h base.2⟩ :=
    Subtype.ext (h₁.trans hm.symm)
  exact ⟨_, _, IsTransition.eraseEdge h (fun _ => rfl) hd hd' (mergedFirstSide_spec h base.2) h1⟩

/-- A vertex is added on an edge, with matching orientations and any first sides of the map
without it. -/
theorem exists_isTransition_addVertex {ι : D' → D} {d : D} (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (base' : {b : F' → D' // ∀ f, M'.face (b f) = f}) :
    ∃ f R, IsTransition k (C := C) r Dg M' o' base'
      M o ⟨liftBase h base'.2, face_liftBase h base'.2⟩ f R :=
  ⟨_, _, IsTransition.addVertex h ho (liftBase_face h base'.2) .refl⟩

/-- The first side of a face moves to any side of that face. -/
theorem exists_isTransition_update (o : Orientation M) [DecidableEq F]
    (base base₁ : {b : F → D // ∀ f, M.face (b f) = f}) {g : F} {y : D}
    (h₁ : base₁.1 = Function.update base.1 g y) :
    ∃ f R, IsTransition k (C := C) r Dg M o base M o base₁ f R := by
  classical
  by_cases hv : M.vert (base.1 g) ≠ M.vert y
  · exact exists_isTransition_update_of_vert_ne k r Dg o base base₁ h₁ hv
  have hy : M.face y = g := by
    have h2 := base₁.2 g
    rwa [h₁, Function.update_self] at h2
  -- both corners are at one vertex: go through a new vertex on the edge of `base g`
  obtain ⟨V₂, E₂, F₂, M₂, h, hflip⟩ := M.exists_isVertexErasure_inl (base.1 g)
  set z := (M₂.rot⁻¹ * M₂.flip) (Sum.inl (base.1 g)) with hz
  have hzr : M₂.rot z = Sum.inr true := by simp [hz, hflip]
  have hzn : z ∉ Set.range (Sum.inl : D → D ⊕ Bool) := by
    rintro ⟨x, hx⟩
    rw [← hx, ← h.rot_apply] at hzr
    exact Sum.inl_ne_inr hzr
  have hzg : M₂.face z = h.faceEquiv g := by
    rw [← base.2 g, h.faceEquiv_face, eq_comm, M₂.face_eq_iff]
    exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
  -- the lifted first sides differ in the face of `g` only
  let b₀ : {b : F₂ → D ⊕ Bool // ∀ f, M₂.face (b f) = f} :=
    ⟨liftBase h base.2, face_liftBase h base.2⟩
  let b₁ : {b : F₂ → D ⊕ Bool // ∀ f, M₂.face (b f) = f} :=
    ⟨liftBase h base₁.2, face_liftBase h base₁.2⟩
  have hb₀ : b₀.1 (h.faceEquiv g) = Sum.inl (base.1 g) := by
    have h2 := liftBase_face h base.2 g
    rwa [← h.faceEquiv_face, base.2] at h2
  let bz : {b : F₂ → D ⊕ Bool // ∀ f, M₂.face (b f) = f} :=
    ⟨Function.update b₀.1 (h.faceEquiv g) z, fun f => by
      by_cases hf : f = h.faceEquiv g
      · rw [hf, Function.update_self, hzg]
      · rw [Function.update_of_ne hf, b₀.2]⟩
  have hbz : bz.1 (h.faceEquiv g) = z := by
    change Function.update b₀.1 (h.faceEquiv g) z (h.faceEquiv g) = z
    rw [Function.update_self]
  have hb₁ : b₁.1 = Function.update bz.1 (h.faceEquiv g) (Sum.inl y) :=
    liftBase_eq h base₁.2 fun f => by
      change Function.update (Function.update b₀.1 (h.faceEquiv g) z) (h.faceEquiv g)
        (Sum.inl y) _ = _
      rw [Function.update_idem, ← h.faceEquiv_face, base₁.2]
      by_cases hf : f = g
      · rw [hf, Function.update_self, h₁, Function.update_self]
      · rw [Function.update_of_ne (h.faceEquiv.injective.ne hf), h₁, Function.update_of_ne hf]
        have h2 := liftBase_face h base.2 f
        rwa [← h.faceEquiv_face, base.2] at h2
  have h2 := exists_isTransition_update_of_vert_ne k (C := C) r Dg (liftOrientation h o) b₀ bz rfl
    (by rw [hb₀]; exact fun h3 => h.vert_ne_of_notMem_range hzn _ h3.symm)
  have h3 := exists_isTransition_update_of_vert_ne k (C := C) r Dg (liftOrientation h o) bz b₁ hb₁
    (by rw [hbz]; exact h.vert_ne_of_notMem_range hzn _)
  exact exists_isTransition_trans k r Dg
    (exists_isTransition_addVertex k r Dg h (liftOrientation_apply h o) base)
    (exists_isTransition_trans k r Dg h2 (exists_isTransition_trans k r Dg h3
      (exists_isTransition_symm k r Dg
        (exists_isTransition_addVertex k r Dg h (liftOrientation_apply h o) base₁))))

/-- Moves lead from any first sides to any others. -/
theorem exists_isTransition_of_firstSides (o : Orientation M)
    (base base₁ : {b : F → D // ∀ f, M.face (b f) = f}) :
    ∃ f R, IsTransition k (C := C) r Dg M o base M o base₁ f R := by
  classical
  have : Finite F := Finite.of_surjective _ M.face_surjective
  induction hn : {f | base.1 f ≠ base₁.1 f}.ncard using Nat.strong_induction_on generalizing base
    with
  | _ n ih =>
    by_cases h : ∀ f, base.1 f = base₁.1 f
    · obtain rfl : base = base₁ := Subtype.ext (funext h)
      exact exists_isTransition_refl k r Dg
    obtain ⟨g, hg⟩ := not_forall.1 h
    let b : {b : F → D // ∀ f, M.face (b f) = f} :=
      ⟨Function.update base.1 g (base₁.1 g), fun f => by
        by_cases hf : f = g
        · rw [hf, Function.update_self, base₁.2]
        · rw [Function.update_of_ne hf, base.2]⟩
    refine exists_isTransition_trans k r Dg
      (exists_isTransition_update k r Dg o base b rfl) (ih _ ?_ b rfl)
    rw [← hn]
    refine Set.ncard_lt_ncard ⟨fun f hf => ?_, fun hsub => ?_⟩
    · by_cases hfg : f = g
      · exact absurd (by simp [b, hfg]) hf
      · simpa [b, Function.update_of_ne hfg] using hf
    · exact hsub hg (by simp [b])

/-- An edge is erased, with matching orientations and any first sides. -/
theorem exists_isTransition_eraseEdge {ι : D' → D} {d : D} (h : M.IsEdgeErasure M' ι d)
    (o : Orientation M) (base : {b : F → D // ∀ f, M.face (b f) = f})
    (base' : {b : F' → D' // ∀ f, M'.face (b f) = f}) :
    ∃ f R, IsTransition k (C := C) r Dg M o base M' (restrictOrientation h o) base' f R := by
  let bs : {b : F → D // ∀ f, M.face (b f) = f} :=
    ⟨splitFirstSide h base'.1, face_splitFirstSide h base'.2⟩
  let bm : {b : F' → D' // ∀ f, M'.face (b f) = f} :=
    ⟨mergedFirstSide h base'.1, face_mergedFirstSide h base'.2⟩
  refine exists_isTransition_trans k r Dg (exists_isTransition_of_firstSides k r Dg o base bs)
    (exists_isTransition_trans k r Dg (base' := bm) ?_
      (exists_isTransition_of_firstSides k r Dg _ bm base'))
  exact ⟨_, _, IsTransition.eraseEdge h (fun _ => rfl) (splitFirstSide_face h)
    (splitFirstSide_face_flip h) (mergedFirstSide_spec h base'.2) .refl⟩

/-- A regular edge turns around. -/
theorem exists_isTransition_turn_of_vert_ne {o₁ : Orientation M} {a : D}
    (hv : M.vert a ≠ M.vert (M.flip a))
    (ha : o₁.1 a = !o.1 a) (hrest : ∀ x, x ≠ a → x ≠ M.flip a → o₁.1 x = o.1 x)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) :
    ∃ f R, IsTransition k (C := C) r Dg M o base M o₁ base f R := by
  classical
  obtain ⟨V₂, E₂, F₂, M₂, ι, h, h', hflip, hιa, hιa', hι⟩ := M.exists_isEdgeErasure_parallel hv
  let o₂ : Orientation M₂ := ⟨Sum.elim o.1 fun t => bif t then o.1 a else !o.1 a, by
    rintro (b | (_ | _))
    · rw [← h.flip_apply b]
      exact o.2 b
    · rw [hflip]; exact (Bool.not_not _).symm
    · rw [← hflip, M₂.flip_flip, hflip]; rfl⟩
  have ho : restrictOrientation h o₂ = o := rfl
  have ho₁ : restrictOrientation h' o₂ = o₁ := by
    refine Subtype.ext (funext fun x => ?_)
    change Sum.elim o.1 (fun t => bif t then o.1 a else !o.1 a) (ι x) = o₁.1 x
    by_cases h1 : x = a
    · rw [h1, hιa]
      exact ha.symm
    by_cases h2 : x = M.flip a
    · rw [h2, hιa', o₁.2, ha, Bool.not_not]
      rfl
    rw [hι x h1 h2]
    exact (hrest x h1 h2).symm
  let b₂ : {b : F₂ → D ⊕ Bool // ∀ f, M₂.face (b f) = f} :=
    ⟨splitFirstSide h base.1, face_splitFirstSide h base.2⟩
  have h1 := exists_isTransition_eraseEdge k (C := C) r Dg h o₂ b₂ base
  have h2 := exists_isTransition_eraseEdge k (C := C) r Dg h' o₂ b₂ base
  rw [ho] at h1
  rw [ho₁] at h2
  exact exists_isTransition_trans k r Dg (exists_isTransition_symm k r Dg h1) h2

/-- Any edge turns around. -/
theorem exists_isTransition_turn {o₁ : Orientation M} {a : D} (ha : o₁.1 a = !o.1 a)
    (hrest : ∀ x, x ≠ a → x ≠ M.flip a → o₁.1 x = o.1 x)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) :
    ∃ f R, IsTransition k (C := C) r Dg M o base M o₁ base f R := by
  classical
  obtain ⟨V₂, E₂, F₂, M₂, h, hflip⟩ := M.exists_isVertexErasure_inl a
  have hd : M₂.rot (Sum.inr false) = Sum.inr true := by
    rcases hr : M₂.rot (Sum.inr false) with b | (_ | _)
    · exact absurd hr.symm (h.ne_right b)
    · exact absurd hr h.rot_ne
    · rfl
  have hflip' : M₂.flip (Sum.inr false) = Sum.inl (M.flip a) := by
    rw [h.flip_apply_flip_rot a]
    rw [hd, ← hflip, M₂.flip_flip]
  have hflipt : M₂.flip (Sum.inr true) = Sum.inl a := by rw [← hflip, M₂.flip_flip]
  have hn : ∀ t, Sum.inr t ∉ Set.range (Sum.inl : D → D ⊕ Bool) := fun t ⟨b, hb⟩ =>
    Sum.inl_ne_inr hb
  let o₂ := liftOrientation h o
  let o₂' := liftOrientation h o₁
  have ho : ∀ x, o.1 x = o₂.1 (Sum.inl x) := liftOrientation_apply h o
  have ho' : ∀ x, o₁.1 x = o₂'.1 (Sum.inl x) := liftOrientation_apply h o₁
  -- turn the half at `a`, then the other half
  let o₃ : Orientation M₂ :=
    ⟨fun y => if y = Sum.inl a ∨ y = Sum.inr true then !o₂.1 y else o₂.1 y, fun y => by
      beta_reduce
      by_cases hy : y = Sum.inl a ∨ y = Sum.inr true
      · rw [if_pos hy, if_pos (by rcases hy with rfl | rfl <;> simp [hflip, hflipt]), o₂.2]
      · rw [if_neg hy, if_neg (fun h1 => hy ?_), o₂.2]
        rcases h1 with h1 | h1 <;>
          [(right; rw [← M₂.flip_flip y, h1, hflip]); (left; rw [← M₂.flip_flip y, h1, hflipt])]⟩
  let b₂ : {b : F₂ → D ⊕ Bool // ∀ f, M₂.face (b f) = f} :=
    ⟨liftBase h base.2, face_liftBase h base.2⟩
  have h1 := exists_isTransition_turn_of_vert_ne k (C := C) r Dg (o := o₂) (o₁ := o₃)
    (a := Sum.inl a) (by rw [hflip]; exact fun h1 => h.vert_ne_of_notMem_range (hn _) _ h1.symm)
    (if_pos (Or.inl rfl))
    (fun x hx hx' => if_neg (not_or.2 ⟨hx, by rwa [hflip] at hx'⟩)) b₂
  have hf : ∀ (p : Orientation M) (q : Orientation M₂), (∀ x, p.1 x = q.1 (Sum.inl x)) →
      q.1 (Sum.inr false) = p.1 a ∧ q.1 (Sum.inr true) = !p.1 a := fun p q hpq => by
    refine ⟨?_, ?_⟩
    · rw [← M₂.flip_flip (Sum.inr false), q.2, hflip', ← hpq, p.2, Bool.not_not]
    · rw [← hflip, q.2, ← hpq]
  have h2 := exists_isTransition_turn_of_vert_ne k (C := C) r Dg (o := o₃) (o₁ := o₂')
    (a := Sum.inr false) (by rw [hflip']; exact h.vert_ne_of_notMem_range (hn _) _)
    (by
      rw [show o₃.1 (Sum.inr false) = o₂.1 (Sum.inr false) from by simp [o₃],
        (hf o₁ o₂' ho').1, (hf o o₂ ho).1, ha])
    (fun x hx hx' => by
      rw [hflip'] at hx'
      rcases x with b | (_ | _)
      · by_cases hb : b = a
        · subst hb
          rw [show o₃.1 (Sum.inl b) = !o₂.1 (Sum.inl b) from by simp [o₃],
            ← ho', ← ho, ha]
        · rw [show o₃.1 (Sum.inl b) = o₂.1 (Sum.inl b) from by simp [o₃, hb],
            ← ho', ← ho]
          exact hrest b hb fun h3 => hx' (by rw [h3])
      · exact absurd rfl hx
      · rw [show o₃.1 (Sum.inr true) = !o₂.1 (Sum.inr true) from by simp [o₃],
          (hf o₁ o₂' ho').2, (hf o o₂ ho).2, ha]) b₂
  exact exists_isTransition_trans k r Dg (exists_isTransition_addVertex k r Dg h ho base)
    (exists_isTransition_trans k r Dg h1 (exists_isTransition_trans k r Dg h2
      (exists_isTransition_symm k r Dg (exists_isTransition_addVertex k r Dg h ho' base))))

/-- **Moves lead from any orientation and first sides to any others.** -/
theorem exists_isTransition_of_choices (o o₁ : Orientation M)
    (base base₁ : {b : F → D // ∀ f, M.face (b f) = f}) :
    ∃ f R, IsTransition k (C := C) r Dg M o base M o₁ base₁ f R := by
  classical
  refine exists_isTransition_trans k r Dg ?_
    (exists_isTransition_of_firstSides k r Dg o₁ base base₁)
  induction hn : {x | o.1 x ≠ o₁.1 x}.ncard using Nat.strong_induction_on generalizing o with
  | _ n ih =>
    by_cases h : ∀ x, o.1 x = o₁.1 x
    · obtain rfl : o = o₁ := Subtype.ext (funext h)
      exact exists_isTransition_refl k r Dg
    obtain ⟨a, ha⟩ := not_forall.1 h
    let o₂ : Orientation M :=
      ⟨fun x => if x = a ∨ x = M.flip a then o₁.1 x else o.1 x, fun x => by
        beta_reduce
        by_cases hx : x = a ∨ x = M.flip a
        · rw [if_pos hx, if_pos (by rcases hx with rfl | rfl <;> simp [M.flip_flip]), o₁.2]
        · rw [if_neg hx, if_neg (fun h1 => hx ?_), o.2]
          rcases h1 with h1 | h1 <;>
            [(right; rw [← M.flip_flip x, h1]); (left; exact M.flip.injective h1)]⟩
    refine exists_isTransition_trans k r Dg (exists_isTransition_turn k r Dg (o₁ := o₂) (a := a)
      ?_ (fun x hx hx' => if_neg (not_or.2 ⟨hx, hx'⟩)) base) (ih _ ?_ o₂ rfl)
    · change (if a = a ∨ _ then _ else _) = _
      rw [if_pos (Or.inl rfl)]
      exact Bool.eq_not.2 (Ne.symm ha)
    rw [← hn]
    refine Set.ncard_lt_ncard ⟨fun x hx => ?_, fun hsub => ?_⟩
    · change (if _ then _ else _) ≠ _ at hx
      by_cases h1 : x = a ∨ x = M.flip a
      · exact absurd (if_pos h1) hx
      · rwa [if_neg h1] at hx
    · exact hsub ha (if_pos (Or.inl rfl))

/-- **An edge is erased for any choices** of orientations and first sides of the two maps. -/
theorem exists_isTransition_eraseEdge_of_choices {ι : D' → D} {d : D}
    (h : M.IsEdgeErasure M' ι d) (o : Orientation M) (o' : Orientation M')
    (base : {b : F → D // ∀ f, M.face (b f) = f})
    (base' : {b : F' → D' // ∀ f, M'.face (b f) = f}) :
    ∃ f R, IsTransition k (C := C) r Dg M o base M' o' base' f R :=
  exists_isTransition_trans k r Dg (exists_isTransition_eraseEdge k r Dg h o base base')
    (exists_isTransition_of_choices k r Dg _ o' base' base')

/-- **A vertex is erased for any choices** of orientations and first sides of the two maps. -/
theorem exists_isTransition_eraseVertex_of_choices {ι : D' → D} {d : D}
    (h : M.IsVertexErasure M' ι d) (o : Orientation M) (o' : Orientation M')
    (base : {b : F → D // ∀ f, M.face (b f) = f})
    (base' : {b : F' → D' // ∀ f, M'.face (b f) = f}) :
    ∃ f R, IsTransition k (C := C) r Dg M o base M' o' base' f R :=
  exists_isTransition_trans k r Dg
    (exists_isTransition_of_choices k r Dg o (liftOrientation h o') base
      ⟨liftBase h base'.2, face_liftBase h base'.2⟩)
    (exists_isTransition_symm k r Dg
      (exists_isTransition_addVertex k r Dg h (liftOrientation_apply h o') base'))

end StringNet
