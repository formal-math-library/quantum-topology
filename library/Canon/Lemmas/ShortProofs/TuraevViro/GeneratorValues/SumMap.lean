/-
Two cell decompositions side by side.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelUnion
import Canon.Lemmas.StringNet.EdgeErase

/-!
# Two cell decompositions side by side

The disjoint sum of two cell decompositions has the two as its parts; the whole of any union of
two parts is isomorphic to it; an erasure of an edge or of a vertex in one summand is one of the
sum.

## Main definitions

* `sumMap`, `sumOrientation`, `sumBase`, `sumInl`, `sumInr`: the disjoint sum and its parts.
* `unionRelabel`: the sum and the whole of a union of two parts are isomorphic.

## Main results

* `isUnion_sumMap`: the two parts make up the sum.
* `EraseCompatible.sum_left`, `isVertexErasure_sum_left`, and the two on the right: erasures.
-/

universe t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CombinatorialMapB StringNet
open ShortProofs.TuraevViro (CellEmbedding)
open TuraevViro.Excision (CellRelabel)

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D V E F D₁' V₁' E₁' F₁' D₂' V₂' E₂' F₂' : Type t}
  [Finite D₁] [Finite D₂] [Finite D] [Finite D₁'] [Finite D₂']

omit [Finite D₁] [Finite D₂] in
/-- A power of a permutation of a sum made of two. -/
theorem sumCongr_zpow_inl (p : Equiv.Perm D₁) (q : Equiv.Perm D₂) (n : ℤ) (x : D₁) :
    (Equiv.Perm.sumCongr p q ^ n) (Sum.inl x) = Sum.inl ((p ^ n) x) := by
  rw [show Equiv.Perm.sumCongr p q = Equiv.Perm.sumCongrHom D₁ D₂ (p, q) from rfl, ← map_zpow]
  rfl

omit [Finite D₁] [Finite D₂] in
/-- A power of a permutation of a sum made of two, on the second summand. -/
theorem sumCongr_zpow_inr (p : Equiv.Perm D₁) (q : Equiv.Perm D₂) (n : ℤ) (x : D₂) :
    (Equiv.Perm.sumCongr p q ^ n) (Sum.inr x) = Sum.inr ((q ^ n) x) := by
  rw [show Equiv.Perm.sumCongr p q = Equiv.Perm.sumCongrHom D₁ D₂ (p, q) from rfl, ← map_zpow]
  rfl

omit [Finite D₁] [Finite D₂] in
/-- The orbits of a permutation of a sum made of two are those of the two. -/
theorem sumCongr_sameCycle_iff {α β : Type t} (p : Equiv.Perm D₁) (q : Equiv.Perm D₂)
    {u : D₁ → α} {v : D₂ → β} (hu : ∀ x y, u x = u y ↔ p.SameCycle x y)
    (hv : ∀ x y, v x = v y ↔ q.SameCycle x y) (x y : D₁ ⊕ D₂) :
    Sum.map u v x = Sum.map u v y ↔ (Equiv.Perm.sumCongr p q).SameCycle x y := by
  rcases x with x | x <;> rcases y with y | y <;>
    simp [Equiv.Perm.SameCycle, sumCongr_zpow_inl, sumCongr_zpow_inr, hu, hv]

variable (M₁ : CombinatorialMapB D₁ V₁ E₁ F₁) (M₂ : CombinatorialMapB D₂ V₂ E₂ F₂)

/-- The two decompositions side by side. -/
def sumMap : CombinatorialMapB (D₁ ⊕ D₂) (V₁ ⊕ V₂) (E₁ ⊕ E₂) (F₁ ⊕ F₂) where
  rot := Equiv.Perm.sumCongr M₁.rot M₂.rot
  flip := Equiv.Perm.sumCongr M₁.flip M₂.flip
  vert := Sum.map M₁.vert M₂.vert
  edge := Sum.map M₁.edge M₂.edge
  face := Sum.map M₁.face M₂.face
  flip_flip d := by cases d <;> simp [M₁.flip_flip, M₂.flip_flip]
  flip_ne d := by cases d <;> simp [M₁.flip_ne, M₂.flip_ne]
  vert_surjective := M₁.vert_surjective.sumMap M₂.vert_surjective
  edge_surjective := M₁.edge_surjective.sumMap M₂.edge_surjective
  face_surjective := M₁.face_surjective.sumMap M₂.face_surjective
  vert_eq_iff := sumCongr_sameCycle_iff _ _ M₁.vert_eq_iff M₂.vert_eq_iff
  edge_eq_iff x y := by
    rcases x with x | x <;> rcases y with y | y <;>
      simp [M₁.edge_eq_iff, M₂.edge_eq_iff]
  face_eq_iff x y := by
    rw [Equiv.Perm.sumCongr_inv, Equiv.Perm.sumCongr_mul]
    exact sumCongr_sameCycle_iff _ _ M₁.face_eq_iff M₂.face_eq_iff x y

/-- The next side of the sum is the next side in a summand. -/
theorem sumMap_next :
    (sumMap M₁ M₂).rot⁻¹ * (sumMap M₁ M₂).flip =
      Equiv.Perm.sumCongr (M₁.rot⁻¹ * M₁.flip) (M₂.rot⁻¹ * M₂.flip) := by
  simp [sumMap, Equiv.Perm.sumCongr_inv, Equiv.Perm.sumCongr_mul]

variable {M₁ M₂}

/-- The orientations of the two summands as one of the sum. -/
def sumOrientation (o₁ : Orientation M₁) (o₂ : Orientation M₂) : Orientation (sumMap M₁ M₂) :=
  ⟨Sum.elim o₁.1 o₂.1, fun d => by
    rcases d with d | d
    exacts [o₁.2 d, o₂.2 d]⟩

/-- The first sides of the two summands as those of the sum. -/
def sumBase (b₁ : F₁ → D₁) (b₂ : F₂ → D₂) : F₁ ⊕ F₂ → D₁ ⊕ D₂ :=
  Sum.map b₁ b₂

/-- The first sides of the sum lie on their cells. -/
theorem face_sumBase {b₁ : F₁ → D₁} {b₂ : F₂ → D₂} (h₁ : ∀ f, M₁.face (b₁ f) = f)
    (h₂ : ∀ f, M₂.face (b₂ f) = f) : ∀ f, (sumMap M₁ M₂).face (sumBase b₁ b₂ f) = f
  | Sum.inl f => congrArg Sum.inl (h₁ f)
  | Sum.inr f => congrArg Sum.inr (h₂ f)

variable (o₁ : Orientation M₁) (o₂ : Orientation M₂) (b₁ : F₁ → D₁) (b₂ : F₂ → D₂)

/-- The first summand as a part of the sum. -/
def sumInl : CellEmbedding M₁ o₁ b₁ (sumMap M₁ M₂) (sumOrientation o₁ o₂) (sumBase b₁ b₂) where
  dart := Sum.inl
  vert := Sum.inl
  edge := Sum.inl
  face := Sum.inl
  dart_injective := Sum.inl_injective
  map_rot _ := rfl
  map_flip _ := rfl
  map_vert _ := rfl
  map_edge _ := rfl
  map_base _ := rfl
  map_orientation _ := rfl

/-- The second summand as a part of the sum. -/
def sumInr : CellEmbedding M₂ o₂ b₂ (sumMap M₁ M₂) (sumOrientation o₁ o₂) (sumBase b₁ b₂) where
  dart := Sum.inr
  vert := Sum.inr
  edge := Sum.inr
  face := Sum.inr
  dart_injective := Sum.inr_injective
  map_rot _ := rfl
  map_flip _ := rfl
  map_vert _ := rfl
  map_edge _ := rfl
  map_base _ := rfl
  map_orientation _ := rfl

/-- The two summands make up the sum. -/
theorem isUnion_sumMap :
    CellEmbedding.IsUnion (sumInl o₁ o₂ b₁ b₂) (sumInr o₁ o₂ b₁ b₂) where
  vert := by simp [sumInl, sumInr, Sum.elim_inl_inr, Function.bijective_id]
  edge := by simp [sumInl, sumInr, Sum.elim_inl_inr, Function.bijective_id]
  face := by simp [sumInl, sumInr, Sum.elim_inl_inr, Function.bijective_id]

section Union

variable {o₁ o₂} {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
  {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {ι₁ : CellEmbedding M₁ o₁ base₁.1 M o base.1} {ι₂ : CellEmbedding M₂ o₂ base₂.1 M o base.1}
  (h : CellEmbedding.IsUnion ι₁ ι₂)

include h in
/-- The darts of two parts that share no edge and cover the whole. -/
theorem bijective_dart_union : Function.Bijective (Sum.elim ι₁.dart ι₂.dart) := by
  refine ⟨ι₁.dart_injective.sumElim ι₂.dart_injective fun a b hab => ?_, fun d => ?_⟩
  · have he : Sum.elim ι₁.edge ι₂.edge (Sum.inl (M₁.edge a)) =
        Sum.elim ι₁.edge ι₂.edge (Sum.inr (M₂.edge b)) :=
      (ι₁.map_edge a).trans ((congrArg M.edge hab).trans (ι₂.map_edge b).symm)
    exact Sum.inl_ne_inr (h.edge.injective he)
  · obtain ⟨e | e, he⟩ := h.edge.surjective (M.edge d)
    · obtain ⟨x, rfl⟩ := M₁.edge_surjective e
      rcases (M.edge_eq_iff _ _).1 ((ι₁.map_edge x).symm.trans he) with hd | hd
      · exact ⟨Sum.inl x, hd.symm⟩
      · exact ⟨Sum.inl (M₁.flip x), ((ι₁.map_flip x).trans hd.symm)⟩
    · obtain ⟨x, rfl⟩ := M₂.edge_surjective e
      rcases (M.edge_eq_iff _ _).1 ((ι₂.map_edge x).symm.trans he) with hd | hd
      · exact ⟨Sum.inr x, hd.symm⟩
      · exact ⟨Sum.inr (M₂.flip x), ((ι₂.map_flip x).trans hd.symm)⟩

/-- **The sum and the whole of a union are isomorphic.** -/
def unionRelabel : CellRelabel (sumMap M₁ M₂) M where
  dart := Equiv.ofBijective _ (bijective_dart_union h)
  vert := Equiv.ofBijective _ h.vert
  edge := Equiv.ofBijective _ h.edge
  face := Equiv.ofBijective _ h.face
  map_rot d := by
    rcases d with d | d
    exacts [ι₁.map_rot d, ι₂.map_rot d]
  map_flip d := by
    rcases d with d | d
    exacts [ι₁.map_flip d, ι₂.map_flip d]
  map_vert d := by
    rcases d with d | d
    exacts [ι₁.map_vert d, ι₂.map_vert d]
  map_edge d := by
    rcases d with d | d
    exacts [ι₁.map_edge d, ι₂.map_edge d]
  map_face d := by
    rcases d with d | d
    exacts [(CellRelabel.part_face_dart ι₁ d).symm, (CellRelabel.part_face_dart ι₂ d).symm]

/-- The isomorphism keeps orientations. -/
theorem unionRelabel_orientation (d : D₁ ⊕ D₂) :
    (sumOrientation o₁ o₂).1 d = o.1 ((unionRelabel h).dart d) := by
  rcases d with d | d
  exacts [ι₁.map_orientation d, ι₂.map_orientation d]

/-- The isomorphism keeps first sides. -/
theorem unionRelabel_base (f : F₁ ⊕ F₂) :
    (unionRelabel h).dart (sumBase base₁.1 base₂.1 f) = base.1 ((unionRelabel h).face f) := by
  rcases f with f | f
  exacts [ι₁.map_base f, ι₂.map_base f]

end Union

section Erasures

variable {M₁' : CombinatorialMapB D₁' V₁' E₁' F₁'} {M₂' : CombinatorialMapB D₂' V₂' E₂' F₂'}
  {ι : D₁' → D₁} {d : D₁} {κ : D₂' → D₂} {v : D₂} {o₁ : Orientation M₁} {o₂ : Orientation M₂}
  {o₁' : Orientation M₁'} {o₂' : Orientation M₂'} {b₁ : F₁ → D₁} {b₂ : F₂ → D₂}
  {b₁' : F₁' → D₁'} {b₂' : F₂' → D₂'}

omit [Finite D₁] [Finite D₂] [Finite D₁'] in
/-- The image of the map of darts that erases a pair of darts of the first summand. -/
theorem range_map_inl {a b : D₁} (h : Set.range ι = {a, b}ᶜ) :
    Set.range (Sum.map ι (id : D₂ → D₂)) = {Sum.inl a, Sum.inl b}ᶜ := by
  ext y
  rcases y with y | y
  · have := Set.ext_iff.1 h y
    simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at this
    simpa using this
  · simp

omit [Finite D₁] [Finite D₂] [Finite D₂'] in
/-- The image of the map of darts that erases a pair of darts of the second summand. -/
theorem range_map_inr {a b : D₂} (h : Set.range κ = {a, b}ᶜ) :
    Set.range (Sum.map (id : D₁ → D₁) κ) = {Sum.inr a, Sum.inr b}ᶜ := by
  ext y
  rcases y with y | y
  · simp
  · have := Set.ext_iff.1 h y
    simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at this
    simpa using this

/-- An edge erased in the first summand is erased in the sum. -/
theorem isEdgeErasure_sum_left (h : M₁.IsEdgeErasure M₁' ι d) :
    (sumMap M₁ M₂).IsEdgeErasure (sumMap M₁' M₂) (Sum.map ι id) (Sum.inl d) where
  vert_ne := fun e => h.vert_ne (Sum.inl_injective e)
  face_ne := fun e => h.face_ne (Sum.inl_injective e)
  injective := h.injective.sumMap Function.injective_id
  range_eq := range_map_inl h.range_eq
  flip_apply x := by
    rcases x with x | x
    exacts [congrArg Sum.inl (h.flip_apply x), rfl]
  rot_apply x := by
    rcases x with x | x
    · obtain ⟨n, hn, hlt⟩ := h.rot_apply x
      have hit : ∀ (m : ℕ) (z : D₁),
          (⇑(sumMap M₁ M₂).rot)^[m] (Sum.inl z) = Sum.inl (M₁.rot^[m] z) := fun m z =>
        (Function.Semiconj.iterate_right (f := Sum.inl) (ga := ⇑M₁.rot)
          (gb := ⇑(sumMap M₁ M₂).rot) (fun _ => rfl) m z).symm
      refine ⟨n, ?_, fun m hm => ?_⟩
      · rw [show Sum.map ι id (Sum.inl x) = (Sum.inl (ι x) : D₁ ⊕ D₂) from rfl, hit, ← hn]
        rfl
      · rw [show Sum.map ι id (Sum.inl x) = (Sum.inl (ι x) : D₁ ⊕ D₂) from rfl, hit]
        rcases hlt m hm with e | e
        · exact Or.inl (congrArg Sum.inl e)
        · exact Or.inr (congrArg Sum.inl e)
    · exact ⟨0, rfl, fun m hm => absurd hm m.not_lt_zero⟩

/-- An edge erased in the second summand is erased in the sum. -/
theorem isEdgeErasure_sum_right (h : M₂.IsEdgeErasure M₂' κ v) :
    (sumMap M₁ M₂).IsEdgeErasure (sumMap M₁ M₂') (Sum.map id κ) (Sum.inr v) where
  vert_ne := fun e => h.vert_ne (Sum.inr_injective e)
  face_ne := fun e => h.face_ne (Sum.inr_injective e)
  injective := Function.injective_id.sumMap h.injective
  range_eq := range_map_inr h.range_eq
  flip_apply x := by
    rcases x with x | x
    exacts [rfl, congrArg Sum.inr (h.flip_apply x)]
  rot_apply x := by
    rcases x with x | x
    · exact ⟨0, rfl, fun m hm => absurd hm m.not_lt_zero⟩
    · obtain ⟨n, hn, hlt⟩ := h.rot_apply x
      have hit : ∀ (m : ℕ) (z : D₂),
          (⇑(sumMap M₁ M₂).rot)^[m] (Sum.inr z) = Sum.inr (M₂.rot^[m] z) := fun m z =>
        (Function.Semiconj.iterate_right (f := Sum.inr) (ga := ⇑M₂.rot)
          (gb := ⇑(sumMap M₁ M₂).rot) (fun _ => rfl) m z).symm
      refine ⟨n, ?_, fun m hm => ?_⟩
      · rw [show Sum.map id κ (Sum.inr x) = (Sum.inr (κ x) : D₁ ⊕ D₂) from rfl, hit, ← hn]
        rfl
      · rw [show Sum.map id κ (Sum.inr x) = (Sum.inr (κ x) : D₁ ⊕ D₂) from rfl, hit]
        rcases hlt m hm with e | e
        · exact Or.inl (congrArg Sum.inr e)
        · exact Or.inr (congrArg Sum.inr e)

/-- **An erasure of an edge in the first summand is compatible in the sum.** -/
theorem EraseCompatible.sum_left (hc : EraseCompatible M₁ M₁' ι d o₁ o₁' b₁ b₁')
    (h₂ : ∀ f, M₂.face (b₂ f) = f) :
    EraseCompatible (sumMap M₁ M₂) (sumMap M₁' M₂) (Sum.map ι id) (Sum.inl d)
      (sumOrientation o₁ o₂) (sumOrientation o₁' o₂) (sumBase b₁ b₂) (sumBase b₁' b₂) := by
  refine ⟨isEdgeErasure_sum_left hc.1, ?_, congrArg Sum.inl hc.2.2.1,
    congrArg Sum.inl hc.2.2.2.1, face_sumBase hc.2.2.2.2.1 h₂, fun f => ?_⟩
  · rintro (x | x)
    exacts [hc.2.1 x, rfl]
  · rcases f with f | f
    · rcases hc.2.2.2.2.2 f with e | e
      · exact Or.inl (by rw [sumMap_next]; exact congrArg Sum.inl e)
      · exact Or.inr (congrArg Sum.inl e)
    · exact Or.inr (congrArg Sum.inr (by rw [id, h₂]))

/-- **An erasure of an edge in the second summand is compatible in the sum.** -/
theorem EraseCompatible.sum_right (hc : EraseCompatible M₂ M₂' κ v o₂ o₂' b₂ b₂')
    (h₁ : ∀ f, M₁.face (b₁ f) = f) :
    EraseCompatible (sumMap M₁ M₂) (sumMap M₁ M₂') (Sum.map id κ) (Sum.inr v)
      (sumOrientation o₁ o₂) (sumOrientation o₁ o₂') (sumBase b₁ b₂) (sumBase b₁ b₂') := by
  refine ⟨isEdgeErasure_sum_right hc.1, ?_, congrArg Sum.inr hc.2.2.1,
    congrArg Sum.inr hc.2.2.2.1, face_sumBase h₁ hc.2.2.2.2.1, fun f => ?_⟩
  · rintro (x | x)
    exacts [rfl, hc.2.1 x]
  · rcases f with f | f
    · exact Or.inr (congrArg Sum.inl (by rw [id, h₁]))
    · rcases hc.2.2.2.2.2 f with e | e
      · exact Or.inl (by rw [sumMap_next]; exact congrArg Sum.inr e)
      · exact Or.inr (congrArg Sum.inr e)

/-- **A vertex erased in the first summand is erased in the sum.** -/
theorem isVertexErasure_sum_left (h : M₁.IsVertexErasure M₁' ι d) :
    (sumMap M₁ M₂).IsVertexErasure (sumMap M₁' M₂) (Sum.map ι id) (Sum.inl d) where
  rot_rot := congrArg Sum.inl h.rot_rot
  rot_ne := fun e => h.rot_ne (Sum.inl_injective e)
  rot_ne_flip := fun e => h.rot_ne_flip (Sum.inl_injective e)
  injective := h.injective.sumMap Function.injective_id
  range_eq := range_map_inl h.range_eq
  rot_apply x := by
    rcases x with x | x
    exacts [congrArg Sum.inl (h.rot_apply x), rfl]
  flip_apply x := by
    rcases x with x | x
    · exact fun e e' => congrArg Sum.inl
        (h.flip_apply x (fun q => e (congrArg Sum.inl q)) fun q => e' (congrArg Sum.inl q))
    · exact fun _ _ => rfl
  flip_apply_flip x := by
    rcases x with x | x
    · exact fun e => congrArg Sum.inl (h.flip_apply_flip x (Sum.inl_injective e))
    · exact fun e => absurd e Sum.inr_ne_inl

/-- **A vertex erased in the second summand is erased in the sum.** -/
theorem isVertexErasure_sum_right (h : M₂.IsVertexErasure M₂' κ v) :
    (sumMap M₁ M₂).IsVertexErasure (sumMap M₁ M₂') (Sum.map id κ) (Sum.inr v) where
  rot_rot := congrArg Sum.inr h.rot_rot
  rot_ne := fun e => h.rot_ne (Sum.inr_injective e)
  rot_ne_flip := fun e => h.rot_ne_flip (Sum.inr_injective e)
  injective := Function.injective_id.sumMap h.injective
  range_eq := range_map_inr h.range_eq
  rot_apply x := by
    rcases x with x | x
    exacts [rfl, congrArg Sum.inr (h.rot_apply x)]
  flip_apply x := by
    rcases x with x | x
    · exact fun _ _ => rfl
    · exact fun e e' => congrArg Sum.inr
        (h.flip_apply x (fun q => e (congrArg Sum.inr q)) fun q => e' (congrArg Sum.inr q))
  flip_apply_flip x := by
    rcases x with x | x
    · exact fun e => absurd e Sum.inl_ne_inr
    · exact fun e => congrArg Sum.inr (h.flip_apply_flip x (Sum.inr_injective e))

end Erasures

end ShortProofs.TuraevViroExtended

end
