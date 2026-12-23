import Canon.Lemmas.CombinatorialMap.Coarsening
import Canon.Lemmas.StringNet.JoinedVertices

/-!
# The evaluation on the sphere and several erased edges

When edges of a cell decomposition of the sphere are erased, no two of them at one face, the two
vertices of a coloured graph at the ends of the strand across every erased edge are joined, and the
evaluation of the graph does not change.

## Main definitions

* `StringNet.IsJoint`: a dart whose two ends are the last side and the first side of their faces.

## Main results

* `StringNet.graphEvaluation_coarsening`: the evaluation does not change.
* `StringNet.graphEvaluation_mirror_coarsening`: the same for the faces seen from outside.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat CombinatorialMapB

section Joint

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] (M : CombinatorialMapB D V E F)
  {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} (base : F → D) {base' : F' → D'}

/-- The dart `d` is the last side of its face, and the other dart of its edge is the first side of
its own face. -/
def IsJoint (d : D) : Prop :=
  base (M.face d) = (M.rot⁻¹ * M.flip) d ∧ base (M.face (M.flip d)) = M.flip d

variable {M base}

/-- The walk around the face of which a joint is the last side. -/
theorem IsJoint.walk_face {d : D} (h : IsJoint M base d) :
    walk M (base (M.face d)) = (walk M d).tail ++ [d] := by
  rw [h.1, walk_next]

/-- The walk around the face of which the other dart of a joint is the first side. -/
theorem IsJoint.walk_face_flip {d : D} (h : IsJoint M base d) :
    walk M (base (M.face (M.flip d))) = M.flip d :: (walk M (M.flip d)).tail := by
  rw [h.2]
  exact iterate_eq_cons_tail _ _ (walk_period_pos M (M.flip d))

variable {C : Type u} {o : Orientation M} {o' : Orientation M'}
  (ho : ∀ x, o'.1 x = o.1 (ι x)) {X : E → C} {X' : E' → C}
  (hX : ∀ x, X' (M'.edge x) = X (M.edge (ι x)))
include ho hX

/-- The letters of a face whose sides are known. -/
theorem faceLetters_of_map {f : F'} {l : List D} (h : (walk M' (base' f)).map ι = l) :
    faceLetters M' o' X' base' f = l.map fun d => (o.1 d, X (M.edge d)) := by
  rw [← h, List.map_map]
  exact List.map_congr_left fun x _ => Prod.ext (ho x) (hX x)

/-- The letters of a face without erased sides. -/
theorem faceLetters_coarsening (h : M.IsCoarsening M' ι) {f : F'}
    (hb : base (M.face (ι (base' f))) = ι (base' f))
    (hf : ∀ y ∉ Set.range ι, M.face y ≠ M.face (ι (base' f))) :
    faceLetters M' o' X' base' f = faceLetters M o X base (M.face (ι (base' f))) := by
  rw [faceLetters_of_map ho hX (h.map_iterate_faceStep hf), faceLetters, hb]

omit hX in
/-- The letters of a face that is made of two faces, for all labels of the erased edges. -/
theorem exists_faceLetters_append (h : M.IsCoarsening M' ι) {y : D} (hy : y ∉ Set.range ι)
    (hj : IsJoint M base y) {f : F'} (hf : ι (base' f) = (M.rot⁻¹ * M.flip) y) :
    ∃ A B : List (Bool × C), faceLetters M' o' X' base' f = A ++ B ∧
      ∀ X : E → C, (∀ x, X' (M'.edge x) = X (M.edge (ι x))) →
        faceLetters M o X base (M.face y) = A ++ [(o.1 y, X (M.edge y))] ∧
        faceLetters M o X base (M.face (M.flip y)) = (!o.1 y, X (M.edge y)) :: B := by
  refine ⟨_, _, (List.take_append_drop (walk M y).tail.length _).symm, fun X hX => ?_⟩
  have hl := faceLetters_of_map ho hX (h.map_iterate_faceStep_joined hy hf)
  rw [List.map_append] at hl
  rw [hl, List.take_left' (List.length_map _), List.drop_left' (List.length_map _), faceLetters,
    faceLetters, hj.walk_face, hj.walk_face_flip]
  exact ⟨List.map_append, congrArg (· :: _) (Prod.ext (o.2 y) (congrArg X (M.edge_flip_eq y)))⟩

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The word of a face whose sides are known. -/
theorem boundaryWord_of_map {f : F'} {l : List D} (h : (walk M' (base' f)).map ι = l) :
    boundaryWord M' o' base' X' f = listObj (leg M o X) l := by
  rw [boundaryWord_eq_letters, faceLetters_of_map ho hX h, listObj_leg]

variable [PivotalCategoryB C]

/-- Two vertices at the ends of the strand across an erased edge can be joined. -/
theorem exists_isJoined (h : M.IsCoarsening M' ι) {y : D} (hy : y ∉ Set.range ι)
    (hj : IsJoint M base y) {f : F'} (hf : ι (base' f) = (M.rot⁻¹ * M.flip) y)
    (φ₁ : 𝟙_ C ⟶ boundaryWord M o base X (M.face y))
    (φ₂ : 𝟙_ C ⟶ boundaryWord M o base X (M.face (M.flip y))) :
    ∃ φ : 𝟙_ C ⟶ boundaryWord M' o' base' X' f, IsJoined (faceLetters M o X base (M.face y))
      (faceLetters M o X base (M.face (M.flip y))) φ₁ φ₂ φ := by
  have h₁ := hj.walk_face
  have h₂ := hj.walk_face_flip
  have e : leg M o X y = leg M o X (M.flip (M.flip y)) := by rw [M.flip_flip]
  have hw := boundaryWord_of_map ho hX (h.map_iterate_faceStep_joined hy hf)
  have hJ := isJoined_joinWords (fun d => (o.1 d, X (M.edge d)))
    (Prod.ext (o.2 y) (congrArg X (M.edge_flip_eq y)))
    ((eqToHom_comp_heq (legPairing o X (M.flip y)) (congrArg (fun P : C => P ⊗ _) e)).trans
      (heq_legPairing_flip o X y)) (φ₁ ≫ eqToHom (congrArg (listObj (leg M o X)) h₁))
    (φ₂ ≫ eqToHom (congrArg (listObj (leg M o X)) h₂))
  exact ⟨_ ≫ eqToHom hw.symm, hJ.congr (congrArg (List.map _) h₁) (congrArg (List.map _) h₂)
    (comp_eqToHom_heq _ _).symm (comp_eqToHom_heq _ _).symm (comp_eqToHom_heq _ _)⟩

end Joint

/-- Seen from the other side the joints are the same. -/
theorem isJoint_mirror_iff {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (d : D) :
    IsJoint M.mirror (mirrorBase M base).1 d ↔ IsJoint M base.1 d := by
  change M.rot (base.1 (M.face (M.flip d))) = M.rot⁻¹⁻¹ (M.flip d) ∧
    M.rot (base.1 (M.face (M.flip (M.flip d)))) = M.flip d ↔ _
  rw [inv_inv, M.rot.apply_eq_iff_eq, M.flip_flip, and_comm, ← M.rot.eq_symm_apply]
  rfl

section Sphere

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- The evaluation on the sphere when one edge is erased. -/
theorem graphEvaluation_eraseEdge_of_isJoined {D V E F D' V' E' F' : Type} [Finite D] [Finite D']
    {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
    {o : Orientation M} {o' : Orientation M'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
    {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} (hM : M.HasGenus 0) (hM' : M'.HasGenus 0)
    (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x)) (hd : IsJoint M base.1 d)
    (hb : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) {X : E → C} {X' : E' → C}
    (hX : ∀ x, X' (M'.edge x) = X (M.edge (ι x)))
    {ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f}
    {ψ' : ∀ f, 𝟙_ C ⟶ boundaryWord M' o' base'.1 X' f}
    (hψ₀ : ∀ f, M.face (ι (base'.1 f)) = M.face d →
      IsJoined (faceLetters M o X base.1 (M.face d)) (faceLetters M o X base.1 (M.face (M.flip d)))
        (ψ (M.face d)) (ψ (M.face (M.flip d))) (ψ' f))
    (hψ : ∀ f, M.face (ι (base'.1 f)) ≠ M.face d → HEq (ψ' f) (ψ (M.face (ι (base'.1 f))))) :
    graphEvaluation k M' hM' o' base' X' ψ' = graphEvaluation k M hM o base X ψ := by
  have h₁ := hd.walk_face
  have h₂ : walk M (M.flip d) = M.flip d :: (walk M (M.flip d)).tail :=
    iterate_eq_cons_tail _ _ (walk_period_pos M (M.flip d))
  have h₂' := hd.walk_face_flip
  have e : leg M o X d = leg M o X (M.flip (M.flip d)) := by rw [M.flip_flip]
  have he := eqToHom_comp_heq (legPairing o X (M.flip d))
    (congrArg (fun P : C => P ⊗ leg M o X (M.flip d)) e)
  refine graphEvaluation_eraseEdge k hM hM' h ho hd.1 hd.2 hb hX (walk_next M d) h₂ he
    (comp_eqToHom_heq (ψ (M.face d)) (congrArg (listObj (leg M o X)) h₁))
    (comp_eqToHom_heq (ψ (M.face (M.flip d))) (congrArg (listObj (leg M o X)) h₂'))
    (fun f hf => ?_) hψ
  exact (hψ₀ f hf).heq ((isJoined_joinWords (fun d => (o.1 d, X (M.edge d)))
    (Prod.ext (o.2 d) (congrArg X (M.edge_flip_eq d))) (he.trans (heq_legPairing_flip o X d))
    _ _).congr (congrArg (List.map _) h₁) (congrArg (List.map _) h₂') HEq.rfl HEq.rfl HEq.rfl)
    (comp_eqToHom_heq _ _).symm (comp_eqToHom_heq _ _).symm

/-- **The evaluation on the sphere when edges are erased**, no two of them at one face: the two
vertices at the ends of the strand across every erased edge are joined. -/
theorem graphEvaluation_coarsening {D V E F D' V' E' F' : Type} [Finite D] [Finite D']
    {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D}
    {o : Orientation M} {o' : Orientation M'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
    {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} (hM : M.HasGenus 0) (hM' : M'.HasGenus 0)
    (h : M.IsCoarsening M' ι) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hd : ∀ y ∉ Set.range ι, IsJoint M base.1 y ∨ IsJoint M base.1 (M.flip y))
    (hb : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) {X : E → C} {X' : E' → C}
    (hX : ∀ x, X' (M'.edge x) = X (M.edge (ι x)))
    {ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f}
    {ψ' : ∀ f, 𝟙_ C ⟶ boundaryWord M' o' base'.1 X' f}
    (hψ₀ : ∀ y ∉ Set.range ι, IsJoint M base.1 y → ∀ f, M.face (ι (base'.1 f)) = M.face y →
      IsJoined (faceLetters M o X base.1 (M.face y)) (faceLetters M o X base.1 (M.face (M.flip y)))
        (ψ (M.face y)) (ψ (M.face (M.flip y))) (ψ' f))
    (hψ : ∀ f, (∀ y ∉ Set.range ι, M.face y ≠ M.face (ι (base'.1 f))) →
      HEq (ψ' f) (ψ (M.face (ι (base'.1 f))))) :
    graphEvaluation k M' hM' o' base' X' ψ' = graphEvaluation k M hM o base X ψ := by
  induction hn : Nat.card D using Nat.strong_induction_on generalizing D V E F with | _ n ih
  by_cases hs : Function.Surjective ι
  · exact graphEvaluation_renaming k hM hM' (h.isRenaming hs) ho hb hX fun f =>
      hψ f fun y hy => absurd (hs y) hy
  obtain ⟨d, hd₀, hd₁⟩ : ∃ d ∉ Set.range ι, IsJoint M base.1 d := by
    obtain ⟨d, hd₀⟩ := not_forall.1 hs
    exact (hd d hd₀).elim (fun h' => ⟨d, hd₀, h'⟩) fun h' => ⟨M.flip d, h.flip_notMem hd₀, h'⟩
  obtain ⟨D₁, V₁, E₁, F₁, _, M₁, κ, ι₁, hκ, h₁, hι₁, hcard⟩ := h.exists_isEdgeErasure hd₀
  let o₁ : Orientation M₁ := ⟨fun y => o.1 (κ y), fun y =>
    (congrArg o.1 (hκ.flip_apply y)).trans (o.2 _)⟩
  let X₁ : E₁ → C := fun e => X (hκ.edgeMap e)
  have hX₁ (y : D₁) : X₁ (M₁.edge y) = X (M.edge (κ y)) := congrArg X (hκ.edgeMap_edge y)
  have hmem {y : D₁} (hy : y ∉ Set.range ι₁) : κ y ∉ Set.range ι := by
    rintro ⟨x, hx⟩
    exact hy ⟨x, hκ.injective ((hι₁ x).trans hx)⟩
  have hface (y : D) : M.face ((M.rot⁻¹ * M.flip) y) = M.face y :=
    (M.face_eq_iff _ _).2 ⟨-1, by simp⟩
  have hstep : (M.rot⁻¹ * M.flip) d ≠ d := fun e => hκ.vert_ne (by
    rw [← M.vert_rot_eq d]
    exact congrArg M.vert (M.rot.symm_apply_eq.1 e).symm)
  -- first sides of the map in between
  have hb₀ (y : D₁) (hy : base.1 (M.face (κ y)) = κ y) : M.face (M.flip d) ≠ M.face (κ y) :=
    fun e => hκ.ne_right y (by rw [← hy, ← e, hd₁.2])
  have hbase (f₁ : F₁) : ∃ y, M₁.face y = f₁ ∧ base.1 (M.face (κ y)) = κ y := by
    obtain ⟨z, rfl⟩ := M₁.face_surjective f₁
    by_cases hz : M.face (M.flip d) = M.face (κ z)
    · obtain ⟨y, hy⟩ := hκ.exists_eq hstep fun e => hκ.face_ne (by rw [← hface, e])
      exact ⟨y, (hκ.face_eq_iff y z).2 (Or.inr ⟨Or.inl (by rw [hy, hface]), Or.inr hz⟩), by
        rw [hy, hface, hd₁.1]⟩
    · obtain ⟨y, hy⟩ := hκ.exists_eq (y := base.1 (M.face (κ z)))
        (fun e => hstep (by rw [← hd₁.1, ← congrArg M.face e, base.2, e]))
        fun e => hz (by rw [← e, base.2])
      have hy' : M.face (κ y) = M.face (κ z) := by rw [hy, base.2]
      exact ⟨y, (hκ.face_eq_iff y z).2 (Or.inl hy'), by rw [hy', hy]⟩
  choose b₁ hb₁ hb₁' using hbase
  have hf₁ {y : D₁} (hy : M.face (M.flip d) ≠ M.face (κ y)) :
      M.face (κ (b₁ (M₁.face y))) = M.face (κ y) := by
    rcases (hκ.face_eq_iff _ _).1 (hb₁ (M₁.face y)) with e | ⟨e, e'⟩
    · exact e
    · exact (e.resolve_right (hb₀ _ (hb₁' _))).symm.trans (e'.resolve_right hy)
  have hb₂ (f : F') : b₁ (M₁.face (ι₁ (base'.1 f))) = ι₁ (base'.1 f) := hκ.injective (by
    rw [← hb₁', hf₁ (hb₀ _ (by rw [hι₁, hb])), hι₁, hb])
  -- the other erased edges
  have hne {y : D₁} (hy : y ∉ Set.range ι₁) : M.face d ≠ M.face (κ y) ∧
      M.face (M.flip d) ≠ M.face (κ y) :=
    ⟨fun e => hκ.ne_left y (h.face_injOn hd₀ (hmem hy) e).symm, fun e =>
      hκ.ne_right y (h.face_injOn (h.flip_notMem hd₀) (hmem hy) e).symm⟩
  have hb₃ {y : D₁} (hy : y ∉ Set.range ι₁) : κ (b₁ (M₁.face y)) = base.1 (M.face (κ y)) := by
    rw [← hb₁', hf₁ (hne hy).2]
  have hj {y : D₁} (hy : y ∉ Set.range ι₁) : IsJoint M₁ b₁ y ↔ IsJoint M base.1 (κ y) := by
    have hs : κ ((M₁.rot⁻¹ * M₁.flip) y) = (M.rot⁻¹ * M.flip) (κ y) :=
      hκ.isCoarsening.faceStep_apply (hκ.exists_eq (fun e => (hne hy).1 (by rw [← e, hface]))
        fun e => (hne hy).2 (by rw [← e, hface]))
    rw [IsJoint, IsJoint, ← hκ.injective.eq_iff, hb₃ hy, hs, ← hκ.injective.eq_iff,
      hb₃ (h₁.flip_notMem hy), hκ.flip_apply]
  -- the vertices in between
  have hψ₁ (f₁ : F₁) : ∃ φ : 𝟙_ C ⟶ boundaryWord M₁ o₁ b₁ X₁ f₁,
      (M.face (κ (b₁ f₁)) = M.face d → IsJoined (faceLetters M o X base.1 (M.face d))
        (faceLetters M o X base.1 (M.face (M.flip d))) (ψ (M.face d)) (ψ (M.face (M.flip d))) φ) ∧
      (M.face (κ (b₁ f₁)) ≠ M.face d → HEq φ (ψ (M.face (κ (b₁ f₁))))) := by
    by_cases hf : M.face (κ (b₁ f₁)) = M.face d
    · obtain ⟨φ, hφ⟩ := exists_isJoined (o := o) (o' := o₁) (fun _ => rfl) hX₁ hκ.isCoarsening
        (fun ⟨x, hx⟩ => hκ.ne_left x hx) hd₁ (by rw [← hb₁', hf, hd₁.1]) (ψ (M.face d))
        (ψ (M.face (M.flip d)))
      exact ⟨φ, fun _ => hφ, fun h' => absurd hf h'⟩
    · have hw : boundaryWord M o base.1 X (M.face (κ (b₁ f₁))) =
          boundaryWord M₁ o₁ b₁ X₁ f₁ := by
        rw [boundaryWord_eq_letters, boundaryWord_eq_letters,
          faceLetters_coarsening (o := o) (o' := o₁) (fun _ => rfl) hX₁ hκ.isCoarsening (hb₁' f₁)
            fun y hy e => ?_]
        obtain rfl | rfl := hκ.mem_of_notMem_range hy
        exacts [hf e.symm, hb₀ _ (hb₁' f₁) e]
      exact ⟨ψ _ ≫ eqToHom hw, fun h' => absurd h' hf, fun _ => comp_eqToHom_heq _ _⟩
  choose ψ₁ hψ₁ hψ₁' using hψ₁
  have hM₁ := (hκ.hasGenus_iff 0).2 hM
  refine Eq.trans ?_ (graphEvaluation_eraseEdge_of_isJoined k hM hM₁ hκ (o' := o₁)
    (base' := ⟨b₁, hb₁⟩) (fun _ => rfl) hd₁ hb₁' hX₁ hψ₁ hψ₁')
  refine ih _ (hcard.trans_eq hn) hM₁ h₁ (fun x => ?_) (fun y hy => ?_) hb₂ (fun x => ?_)
    (fun y hy hy' f hf => ?_) (fun f hf => ?_) rfl
  · exact (ho x).trans (congrArg o.1 (hι₁ x).symm)
  · rw [hj hy, hj (h₁.flip_notMem hy), hκ.flip_apply]
    exact hd _ (hmem hy)
  · rw [hX, hX₁, hι₁]
  · have hf' : M.face (ι (base'.1 f)) = M.face (κ y) := by
      rw [← hι₁, ← hf₁ (hne hy).2, ← hf, hb₂]
    have hl {y : D₁} (hy : y ∉ Set.range ι₁) : faceLetters M₁ o₁ X₁ b₁ (M₁.face y) =
        faceLetters M o X base.1 (M.face (κ y)) := by
      rw [faceLetters_coarsening (o := o) (o' := o₁) (fun _ => rfl) hX₁ hκ.isCoarsening (hb₁' _),
        hf₁ (hne hy).2]
      intro z hz
      rw [hf₁ (hne hy).2]
      obtain rfl | rfl := hκ.mem_of_notMem_range hz
      exacts [(hne hy).1, (hne hy).2]
    have hψ {y : D₁} (hy : y ∉ Set.range ι₁) :
        HEq (ψ₁ (M₁.face y)) (ψ (M.face (κ y))) := by
      have e := hf₁ (hne hy).2
      refine (hψ₁' _ (by rw [e]; exact (hne hy).1.symm)).trans ?_
      rw [e]
    have hy₂ := h₁.flip_notMem hy
    refine (hψ₀ (κ y) (hmem hy) ((hj hy).1 hy') f hf').congr (hl hy) ?_ (hψ hy) ?_ HEq.rfl
    · rw [hl hy₂, hκ.flip_apply]
    · refine (hψ hy₂).trans ?_
      rw [hκ.flip_apply]
  · have hι : κ (b₁ (M₁.face (ι₁ (base'.1 f)))) = ι (base'.1 f) := by rw [hb₂, hι₁]
    by_cases h' : M.face (ι (base'.1 f)) = M.face d
    · exact (hψ₀ d hd₀ hd₁ f h').heq (hψ₁ _ (by rw [hι, h'])) HEq.rfl HEq.rfl
    · refine (hψ f fun y hy e => ?_).trans (HEq.trans (by rw [hι]) (hψ₁' _ (by rwa [hι])).symm)
      by_cases hy' : y ∈ Set.range κ
      · obtain ⟨z, rfl⟩ := hy'
        refine hf z ?_ ((hκ.face_eq_iff _ _).2 (Or.inl (by rw [e, hι₁])))
        rintro ⟨x, rfl⟩
        exact hy ⟨x, (hι₁ x).symm⟩
      · obtain rfl | rfl := hκ.mem_of_notMem_range hy'
        · exact h' e.symm
        · exact hb₀ (ι₁ (base'.1 f)) (by rw [hι₁, hb]) (by rw [e, hι₁])

/-- **The evaluation on the sphere when edges are erased**, for the faces seen from outside. -/
theorem graphEvaluation_mirror_coarsening {D V E F D' V' E' F' : Type} [Finite D] [Finite D']
    {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D}
    {o : Orientation M} {o' : Orientation M'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
    {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} (hM : M.HasGenus 0) (hM' : M'.HasGenus 0)
    (h : M.IsCoarsening M' ι) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hd : ∀ y ∉ Set.range ι, IsJoint M base.1 y ∨ IsJoint M base.1 (M.flip y))
    (hb : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) {X : E → C} {X' : E' → C}
    (hX : ∀ x, X' (M'.edge x) = X (M.edge (ι x)))
    {ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f}
    {ψ' : ∀ f, 𝟙_ C ⟶ boundaryWord M'.mirror (mirrorOrientation M' o') (mirrorBase M' base').1 X' f}
    (hψ₀ : ∀ y ∉ Set.range ι, IsJoint M base.1 y → ∀ f, M.face (ι (base'.1 f)) = M.face y →
      IsJoined ((faceLetters M o X base.1 (M.face (M.flip y))).reverse.map fun p => (!p.1, p.2))
        ((faceLetters M o X base.1 (M.face y)).reverse.map fun p => (!p.1, p.2))
        (ψ (M.face (M.flip y))) (ψ (M.face y)) (ψ' f))
    (hψ : ∀ f, (∀ y ∉ Set.range ι, M.face y ≠ M.face (ι (base'.1 f))) →
      HEq (ψ' f) (ψ (M.face (ι (base'.1 f))))) :
    graphEvaluation k M'.mirror hM'.mirror (mirrorOrientation M' o') (mirrorBase M' base') X' ψ' =
      graphEvaluation k M.mirror hM.mirror (mirrorOrientation M o) (mirrorBase M base) X ψ := by
  have hstep (y : D) : M.face (M.flip (M.rot y)) = M.face y := by
    rw [M.face_flip_eq, M.rot.symm_apply_apply]
  have h₁ {f : F'} (hf : ∀ y ∉ Set.range ι, M.face y ≠ M.face (ι (base'.1 f))) :
      ι (M'.rot (base'.1 f)) = M.rot (ι (base'.1 f)) :=
    h.rot_apply _ (by_contra fun hr => hf _ (h.flip_notMem hr) (hstep _))
  have h₂ {f : F'} {y : D} (hy : y ∉ Set.range ι) (hf : M.face (ι (base'.1 f)) = M.face y) :
      IsJoint M base.1 y ∧ ι (M'.rot (base'.1 f)) = M.rot (M.flip y) := by
    have hz := hb f
    rw [hf] at hz
    have hj := (hd y hy).resolve_right fun hj => hy ⟨_, hz.symm.trans (by
      have hj := hj.2
      rwa [M.flip_flip] at hj)⟩
    have hr : M.rot (ι (base'.1 f)) = M.flip y := by
      rw [← hz, hj.1]
      exact M.rot.apply_symm_apply _
    refine ⟨hj, ?_⟩
    rw [h.rot_apply_of_notMem _ (by rw [hr]; exact h.flip_notMem hy), hr]
  have h₃ {f : F'} {y : D} (hy : y ∉ Set.range ι) (hf : M.face (ι (base'.1 f)) = M.face y) :
      M.mirror.face (ι ((mirrorBase M' base').1 f)) = M.face (M.flip y) :=
    (congrArg (fun x => M.face (M.flip x)) (h₂ hy hf).2).trans (hstep _)
  refine graphEvaluation_coarsening k hM.mirror hM'.mirror h.mirror (o := mirrorOrientation M o)
    (o' := mirrorOrientation M' o') ho (fun y hy => ?_) (fun f => ?_) hX (fun y hy hj f hf => ?_)
    fun f hf => ?_
  · exact (hd y hy).imp (isJoint_mirror_iff M base _).2 (isJoint_mirror_iff M base _).2
  · by_cases hf : ∀ y ∉ Set.range ι, M.face y ≠ M.face (ι (base'.1 f))
    · have h' : ι ((mirrorBase M' base').1 f) = M.rot (ι (base'.1 f)) := h₁ hf
      rw [h']
      change M.rot (base.1 (M.face (M.flip (M.rot _)))) = _
      rw [hstep, hb]
    · push Not at hf
      obtain ⟨y, hy, hf⟩ := hf
      have h' := h₂ hy hf.symm
      rw [h₃ hy hf.symm]
      exact (congrArg M.rot h'.1.2).trans h'.2.symm
  · obtain ⟨z, hz, hf'⟩ : ∃ z ∉ Set.range ι, M.face z = M.face (ι (base'.1 f)) := by
      by_contra! h'
      refine h' _ (h.flip_notMem hy) (hf.symm.trans ?_)
      exact (congrArg (fun x => M.face (M.flip x)) (h₁ h')).trans (hstep _)
    have e := h.face_injOn (h.flip_notMem hz) (h.flip_notMem hy) ((h₃ hz hf'.symm).symm.trans hf)
    obtain rfl := M.flip.injective e
    have e' : M.mirror.face (M.mirror.flip z) = M.face z := congrArg M.face (M.flip_flip z)
    exact (hψ₀ z hy ((isJoint_mirror_iff M base z).1 hj) f hf'.symm).congr
      (faceLetters_mirror M o X base _) ((faceLetters_mirror M o X base _).trans (by rw [e']))
      HEq.rfl (congr_arg_heq ψ e') HEq.rfl
  · have hf' : ∀ y ∉ Set.range ι, M.face y ≠ M.face (ι (base'.1 f)) := fun y hy e =>
      hf _ hy (h₃ hy e.symm).symm
    have e : M.mirror.face (ι ((mirrorBase M' base').1 f)) = M.face (ι (base'.1 f)) :=
      (congrArg (fun x => M.face (M.flip x)) (h₁ hf')).trans (hstep _)
    rw [e]
    exact hψ f hf'

end Sphere

end StringNet
