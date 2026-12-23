/-
A band through the two surfaces of a merge.
-/
import Canon.Lemmas.CombinatorialMap.VertexReduction
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.Replacement
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandInvariance
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.MergeCut

/-!
# A band and a merge inside it

After the erasure of one edge at the merged vertex, the merged surface is reached by erasing the
vertex and then the merged edge.  A band whose spine avoids that vertex passes to the merged
surface with the same shape, and so do its first sides and weights.

## Main results

* `bandWeight_mergeVertex`: the weight of a band through the two erasures.
* `colours_eq_of_sides`: corresponding sides have equally coloured 2-cells.
* `exists_mergeBases`: matching first sides.
* `exists_keepsSpine_mergeVertex`: the spine through the two erasures.
* `IsBandIn.exists_mergeVertex`: the band after the merge.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat StringNet PreAbstractSimplicialComplex
open _root_.TuraevViro (DiscClosure)
open IsBandIn (bandWeight)

section Weight

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]
  {D V E F D' V' E' F' D'' V'' E'' F'' Rm : Type t} [Finite D] [Finite D'] [Finite D'']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {M'' : CombinatorialMapB D'' V'' E'' F''} {ι : D' → D} {d : D} {κ : D'' → D'} {x : D'}

omit [Linear k C] [MonoidalCategory C] in
/-- **The weight of a band through the erasure of a vertex off the rim and of the merged edge**:
the two edges at the vertex and the vertex leave. -/
theorem bandWeight_mergeVertex (he : M.IsVertexErasure M' ι d)
    (hE : M'.IsEdgeErasure M'' κ x) (hm : isMerged M ι d x = true) {Γ : Set E} {Γ'' : Set E''}
    (hx : M.edge (ι x) ∉ Γ) (hx' : M.edge (ι (M'.flip x)) ∉ Γ)
    (hΓ : ∀ y, M''.edge y ∈ Γ'' ↔ M.edge (ι (κ y)) ∈ Γ) {j : Rm → D} {j'' : Rm → D''}
    (hj : ∀ b, ι (κ (j'' b)) = j b) (r : SimpleClass C → k) (w : k) (l : E → SimpleClass C)
    (l'' : E'' → SimpleClass C) (hl : ∀ y, l'' (M''.edge y) = l (M.edge (ι (κ y)))) :
    bandWeight Γ j M r w l =
      r (l (M.edge (ι x))) * r (l (M.edge (ι (M'.flip x)))) * w *
        bandWeight Γ'' j'' M'' r w l'' := by
  classical
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  have hnm : ∀ y : D'', isMerged M ι d (κ y) = false := fun y => Bool.eq_false_iff.2 fun h =>
    ((M'.edge_eq_iff _ _).1 ((isMerged_eq_true_iff_edge_eq he hm _).1 h)).elim
      (fun e => hE.ne_left y e.symm) fun e => hE.ne_right y (by rw [e, M'.flip_flip])
  have hflip : ∀ y, ι (κ (M''.flip y)) = M.flip (ι (κ y)) := fun y => by
    rw [hE.flip_apply]
    have h := hnm y
    rw [Bool.eq_false_iff, ne_eq, isMerged_eq_true_iff, not_or] at h
    exact he.flip_apply _ h.1 h.2
  -- the edges
  let φ : E'' → E := fun e => M.edge (ι (κ (Function.surjInv M''.edge_surjective e)))
  have hφ : ∀ y, φ (M''.edge y) = M.edge (ι (κ y)) := fun y => by
    show M.edge (ι (κ (Function.surjInv M''.edge_surjective (M''.edge y)))) = _
    rcases (M''.edge_eq_iff _ _).1 (Function.surjInv_eq M''.edge_surjective (M''.edge y)) with
      e | e
    · rw [← e]
    · conv_rhs => rw [e, hflip, M.edge_flip_eq]
  have hφi : Function.Injective φ := by
    intro e e' h
    obtain ⟨y, rfl⟩ := M''.edge_surjective e
    obtain ⟨y', rfl⟩ := M''.edge_surjective e'
    rw [hφ, hφ, M.edge_eq_iff] at h
    refine (M''.edge_eq_iff _ _).2 (h.imp (fun e => hE.injective (he.injective e)) fun e => ?_)
    rw [← hflip] at e
    exact hE.injective (he.injective e)
  have hne : ∀ y, φ (M''.edge y) ≠ M.edge (ι x) ∧ φ (M''.edge y) ≠ M.edge (ι (M'.flip x)) := by
    intro y
    have h := hnm y
    rw [Bool.eq_false_iff, ne_eq, isMerged_eq_true_iff, not_or] at h
    have key : ∀ z, isMerged M ι d z = true → φ (M''.edge y) ≠ M.edge (ι z) := fun z hz e => by
      rw [hφ] at e
      rcases (M.edge_eq_iff _ _).1 e with e | e
      · rw [he.injective e, hnm] at hz
        exact Bool.false_ne_true hz
      · rw [← hflip] at e
        rw [he.injective e, hnm] at hz
        exact Bool.false_ne_true hz
    exact ⟨key x hm, key _ ((isMerged_flip he x).trans hm)⟩
  have hxx : M.edge (ι x) ≠ M.edge (ι (M'.flip x)) := fun e => by
    have hm' := (isMerged_eq_true_iff x).1 hm
    rcases (M.edge_eq_iff _ _).1 e with e | e
    · exact M'.flip_ne x (he.injective e)
    · rcases hm' with h | h
      · rw [he.flip_apply_flip x h, h, M.flip_flip] at e
        exact he.flip_rot_ne e
      · rw [he.flip_apply_flip_rot x h, h, M.flip_flip] at e
        exact he.rot_ne_flip e.symm
  have hset : Γᶜ = insert (M.edge (ι x)) (insert (M.edge (ι (M'.flip x))) (φ '' Γ''ᶜ)) := by
    ext e
    constructor
    · intro heΓ
      obtain ⟨z, rfl⟩ := he.exists_edge_eq e
      by_cases hz : z = x
      · exact Or.inl (by rw [hz])
      by_cases hz' : z = M'.flip x
      · exact Or.inr (Or.inl (by rw [hz']))
      obtain ⟨y, rfl⟩ := hE.exists_eq hz hz'
      exact Or.inr (Or.inr ⟨M''.edge y, fun h => heΓ ((hΓ y).1 h), hφ y⟩)
    · rintro (rfl | rfl | ⟨e', he', rfl⟩)
      · exact hx
      · exact hx'
      · obtain ⟨y, rfl⟩ := M''.edge_surjective e'
        rw [hφ]
        exact fun h => he' ((hΓ y).2 h)
  have hnot : ∀ z, (∀ y, φ (M''.edge y) ≠ z) → z ∉ φ '' Γ''ᶜ := by
    rintro z hz ⟨e', -, he'⟩
    obtain ⟨y, rfl⟩ := M''.edge_surjective e'
    exact hz y he'
  have hl' : ∀ e, l (φ e) = l'' e := fun e => by
    obtain ⟨y, rfl⟩ := M''.edge_surjective e
    rw [hφ, hl]
  -- the vertices
  let ψ : V'' → V := fun v => he.vertMap (hE.vertEquiv v)
  have hψ : ∀ y, ψ (M''.vert y) = M.vert (ι (κ y)) := fun y => by
    show he.vertMap (hE.vertEquiv (M''.vert y)) = _
    rw [hE.vertEquiv_vert, he.vertMap_vert]
  have hψi : Function.Injective ψ := he.vertMap_injective.comp hE.vertEquiv.injective
  have hcard : Nat.card {v : V // ∀ b, M.vert (j b) ≠ v} =
      Nat.card {v : V'' // ∀ b, M''.vert (j'' b) ≠ v} + 1 := by
    have hS : {v : V | ∀ b, M.vert (j b) ≠ v} =
        insert (M.vert d) (ψ '' {v : V'' | ∀ b, M''.vert (j'' b) ≠ v}) := by
      ext v
      constructor
      · intro hv
        by_cases hvd : v = M.vert d
        · exact Or.inl hvd
        obtain ⟨v', rfl⟩ : v ∈ Set.range he.vertMap := by
          rw [he.range_vertMap]
          exact hvd
        refine Or.inr ⟨hE.vertEquiv.symm v', fun b hb => hv b ?_, ?_⟩
        · have := congrArg ψ hb
          rw [hψ, hj] at this
          rw [this]
          show he.vertMap (hE.vertEquiv (hE.vertEquiv.symm v')) = _
          rw [Equiv.apply_symm_apply]
        · show he.vertMap (hE.vertEquiv (hE.vertEquiv.symm v')) = _
          rw [Equiv.apply_symm_apply]
      · rintro (rfl | ⟨v', hv', rfl⟩) b
        · rw [← hj]
          exact he.vert_apply_ne _
        · rw [← hj, ← hψ]
          exact fun e => hv' b (hψi e)
    have hd : M.vert d ∉ ψ '' {v : V'' | ∀ b, M''.vert (j'' b) ≠ v} := by
      rintro ⟨v', -, e⟩
      obtain ⟨y, rfl⟩ := M''.vert_surjective v'
      rw [hψ] at e
      exact he.vert_apply_ne _ e
    show Set.ncard {v : V | ∀ b, M.vert (j b) ≠ v} = Set.ncard _ + 1
    rw [hS, Set.ncard_insert_of_notMem hd (Set.toFinite _),
      Set.ncard_image_of_injective _ hψi]
    rfl
  simp only [bandWeight]
  rw [hcard, hset, finprod_mem_insert _ (fun h => h.elim hxx (hnot _ fun y => (hne y).1))
      (Set.toFinite _),
    finprod_mem_insert _ (hnot _ fun y => (hne y).2) (Set.toFinite _),
    finprod_mem_image hφi.injOn, pow_succ]
  simp only [hl']
  ring

end Weight

section Surfaces

variable {n₁ n₂ mM : ℕ} {ι : Type}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι → Fin n₂}
  (T : DiscClosure K₁ P₁ v₁) (T' : DiscClosure K₂ P₂ v₂) {q : Fin n₁ → Fin mM}
  {q' : Fin n₂ → Fin mM} (hq : StrictMono q) (hq' : StrictMono q')
  (hdisc : ∀ j : ι, (walk T.toMap (T.base.1 (Sum.inr j))).map (fun d => (q d.1.1, q d.1.2)) =
    (walk T'.toMap (T'.base.1 (Sum.inr j))).map fun d => (q' d.1.1, q' d.1.2))

include hdisc

/-- A side of a disc has its ends on both surfaces. -/
theorem mem_range_of_face_eq_inr {d : K₁.Dart} {j : ι} (hd : T.face d = Sum.inr j) :
    q d.1.1 ∈ Set.range q' ∧ q d.1.2 ∈ Set.range q' := by
  have : (q d.1.1, q d.1.2) ∈ (walk T'.toMap (T'.base.1 (Sum.inr j))).map
      fun d => (q' d.1.1, q' d.1.2) := by
    rw [← hdisc]
    exact List.mem_map.2 ⟨d, (mem_walk_base_iff T.toMap T.base.2 _ _).2 hd, rfl⟩
  obtain ⟨y, -, hy⟩ := List.mem_map.1 this
  exact ⟨⟨_, (Prod.ext_iff.1 hy).1⟩, ⟨_, (Prod.ext_iff.1 hy).2⟩⟩

include hq hq'

/-- Corresponding sides are sides of one disc at the same time. -/
theorem face_eq_inr_iff {d : K₁.Dart} {d' : K₂.Dart}
    (hd : q d.1.1 = q' d'.1.1 ∧ q d.1.2 = q' d'.1.2) (j : ι) :
    T.face d = Sum.inr j ↔ T'.face d' = Sum.inr j := by
  constructor <;> intro hf
  · have hm : (q d.1.1, q d.1.2) ∈ (walk T'.toMap (T'.base.1 (Sum.inr j))).map
        fun d => (q' d.1.1, q' d.1.2) := by
      rw [← hdisc]
      exact List.mem_map.2 ⟨d, (mem_walk_base_iff T.toMap T.base.2 _ _).2 hf, rfl⟩
    obtain ⟨y, hy, he⟩ := List.mem_map.1 hm
    obtain rfl : y = d' := Subtype.ext (Prod.ext (hq'.injective ((Prod.ext_iff.1 he).1.trans hd.1))
      (hq'.injective ((Prod.ext_iff.1 he).2.trans hd.2)))
    exact (mem_walk_base_iff T'.toMap T'.base.2 _ _).1 hy
  · have hm : (q' d'.1.1, q' d'.1.2) ∈ (walk T.toMap (T.base.1 (Sum.inr j))).map
        fun d => (q d.1.1, q d.1.2) := by
      rw [hdisc]
      exact List.mem_map.2 ⟨d', (mem_walk_base_iff T'.toMap T'.base.2 _ _).2 hf, rfl⟩
    obtain ⟨y, hy, he⟩ := List.mem_map.1 hm
    obtain rfl : y = d := Subtype.ext (Prod.ext
      (hq.injective ((Prod.ext_iff.1 he).1.trans hd.1.symm))
      (hq.injective ((Prod.ext_iff.1 he).2.trans hd.2.symm)))
    exact (mem_walk_base_iff T.toMap T.base.2 _ _).1 hy

omit hq hq' in
/-- The first sides of a disc correspond. -/
theorem base_disc_ends (j : ι) :
    q (T.base.1 (Sum.inr j)).1.1 = q' (T'.base.1 (Sum.inr j)).1.1 ∧
      q (T.base.1 (Sum.inr j)).1.2 = q' (T'.base.1 (Sum.inr j)).1.2 := by
  have hhead : ∀ {D V E F : Type} [Finite D] (N : CombinatorialMapB D V E F) (d : D),
      (walk N d).head? = some d := fun N d => by
    rw [show walk N d = d :: (walk N d).tail from CombinatorialMapB.iterate_eq_cons_tail _ _
      (Function.minimalPeriod_pos_of_mem_periodicPts
        ((N.rot⁻¹ * N.flip).injective.mem_periodicPts d))]
    rfl
  have hs := congrArg List.head? (hdisc j)
  rw [List.head?_map, List.head?_map, hhead, hhead] at hs
  simpa only [Option.map_some, Option.some.injEq, Prod.mk.injEq] using hs

/-- **Corresponding sides have equally coloured 2-cells.** -/
theorem colours_eq_of_sides {C : Type u} [Category.{v} C] [MonoidalCategory C] (Y : ι → Center C)
    {d : K₁.Dart} {d' : K₂.Dart} (hd : q d.1.1 = q' d'.1.1 ∧ q d.1.2 = q' d'.1.2) :
    T.colours Y (T.face d) = T'.colours Y (T'.face d') := by
  rcases h : T'.face d' with t' | j
  · rcases h' : T.face d with t | j
    · rfl
    · have := (face_eq_inr_iff T T' hq hq' hdisc hd j).1 h'
      rw [h] at this
      exact absurd this Sum.inl_ne_inr
  · rw [(face_eq_inr_iff T T' hq hq' hdisc hd j).2 h]
    rfl

variable {D₀ V₀ E₀ F₀ D₁ V₁ E₁ F₁ : Type} [Finite D₀] [Finite D₁]
  {M₀ : CombinatorialMapB D₀ V₀ E₀ F₀} {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
  {o₀ : StringNet.Orientation M₀} {ι₁ : D₀ → K₁.Dart} {dT : K₁.Dart}
  {b₁ : {b : K₁.OrdTriangle ⊕ ι → K₁.Dart // ∀ f, T.toMap.face (b f) = f}}
  {b₀ : {b : F₀ → D₀ // ∀ f, M₀.face (b f) = f}}
  (hc₁ : EraseCompatible T.toMap M₀ ι₁ dT T.orientation o₀ b₁.1 b₀.1)
  {ιv : D₁ → D₀} {dv : D₀} (he : M₀.IsVertexErasure M₁ ιv dv) {κ : K₂.Dart → D₁} {x : D₁}
  (hE : M₁.IsEdgeErasure T'.toMap κ x)
  (hι : ∀ y, q (ι₁ (ιv (κ y))).1.1 = q' y.1.1 ∧ q (ι₁ (ιv (κ y))).1.2 = q' y.1.2)
  {u₀ u₁ u₂ : Fin n₁} (hx : (ι₁ (ιv x)).1 = (u₂, u₁))
  (hx' : (ι₁ (ιv (M₁.flip x))).1 = (u₀, u₁)) (hu : q u₁ ∉ Set.range q')

include hc₁ hι

omit hdisc [Finite D₁] in
/-- The signs of the merged surface are those below. -/
theorem orientation_mergeVertex (y : K₂.Dart) :
    T'.orientation.1 y = o₀.1 (ιv (κ y)) := by
  rw [hc₁.2.1]
  have h' : (ι₁ (ιv (κ y))).1.2 < (ι₁ (ιv (κ y))).1.1 ↔ y.1.2 < y.1.1 := by
    rw [← hq.lt_iff_lt, (hι y).1, (hι y).2, hq'.lt_iff_lt]
  simp [DiscClosure.orientation, h']

omit hdisc hq hq' hι in
include he hx hx' in
/-- The edge left at the vertex is the merged one. -/
theorem isMerged_mergeVertex : isMerged M₀ ιv dv x = true := by
  by_contra h
  rw [isMerged_eq_true_iff, not_or] at h
  have e := congrArg ι₁ (he.flip_apply x h.1 h.2)
  rw [hc₁.1.flip_apply] at e
  have e' : (ι₁ (ιv (M₁.flip x))).1 = (u₁, u₂) := by
    rw [e]
    exact Prod.ext (congrArg Prod.snd hx) (congrArg Prod.fst hx)
  rw [hx'] at e'
  exact (ι₁ (ιv (M₁.flip x))).2.1 (by rw [hx']; exact (Prod.ext_iff.1 e').1)

omit hι hq hq' in
include hx hx' hu in
/-- The cells at the merged edge are triangles. -/
theorem colours_merged_eq_none {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {Y : ι → Center C} {Y₀ : F₀ → Option (Center C)}
    (hY₁ : ∀ f, T.colours Y f = Y₀ (hc₁.1.faceMap f)) :
    Y₀ (M₀.face (ιv x)) = none ∧ Y₀ (M₀.face (ιv (M₁.flip x))) = none := by
  have key : ∀ z : D₁, (ι₁ (ιv z)).1.2 = u₁ → Y₀ (M₀.face (ιv z)) = none := by
    intro z hz
    rw [← hc₁.1.faceMap_face, ← hY₁]
    show T.colours Y (T.face (ι₁ (ιv z))) = none
    rcases hf : T.face (ι₁ (ιv z)) with t | j
    · rfl
    · exact absurd (hz ▸ (mem_range_of_face_eq_inr T T' hdisc hf).2) hu
  exact ⟨key x (by rw [hx]), key _ (by rw [hx'])⟩

include he hE hx hx' hu

/-- **Matching first sides**: those of the two cells at the merged edge start there, that of the
merged cell follows it, and the others correspond. -/
theorem exists_mergeBases {C : Type u} [Category.{v} C] [MonoidalCategory C] {Y : ι → Center C}
    {Y₀ : F₀ → Option (Center C)} (hb₁ : ∀ j : ι, T.base.1 (Sum.inr j) = b₁.1 (Sum.inr j))
    (hY₁ : ∀ f, T.colours Y f = Y₀ (hc₁.1.faceMap f))
    (hnone₁ : Y₀ (hc₁.1.faceMap (T.toMap.face dT)) = none) :
    ∃ (b₀' : {b : F₀ → D₀ // ∀ f, M₀.face (b f) = f})
      (b₂ : {b : K₂.OrdTriangle ⊕ ι → K₂.Dart // ∀ f, T'.toMap.face (b f) = f}),
      b₀'.1 (M₀.face (ιv x)) = ιv x ∧
      b₀'.1 (M₀.face (ιv (M₁.flip x))) = ιv (M₁.flip x) ∧
      (∀ g, g ≠ M₀.face (ιv x) → g ≠ M₀.face (ιv (M₁.flip x)) → b₀'.1 g = b₀.1 g) ∧
      (∀ f, κ (b₂.1 f) ≠ (M₁.rot⁻¹ * M₁.flip) x →
        b₀'.1 (M₀.face (ιv (κ (b₂.1 f)))) = ιv (κ (b₂.1 f))) ∧
      (∀ f, κ (b₂.1 f) ≠ (M₁.rot⁻¹ * M₁.flip) x → M₀.face (ιv (κ (b₂.1 f))) ≠ M₀.face (ιv x) ∧
        M₀.face (ιv (κ (b₂.1 f))) ≠ M₀.face (ιv (M₁.flip x))) ∧
      ∀ j : ι, b₂.1 (Sum.inr j) = T'.base.1 (Sum.inr j) := by
  classical
  have hm := isMerged_mergeVertex T hc₁ he hx hx'
  obtain ⟨hn, hn'⟩ := colours_merged_eq_none T T' hdisc hc₁ hx hx' hu hY₁
  have hne₁ : M₀.face (ιv x) ≠ M₀.face (ιv (M₁.flip x)) := fun e =>
    hE.face_ne ((he.face_eq_iff _ _).2 e)
  let b : F₀ → D₀ := fun g => if g = M₀.face (ιv x) then ιv x
    else if g = M₀.face (ιv (M₁.flip x)) then ιv (M₁.flip x) else b₀.1 g
  have hb : ∀ g, M₀.face (b g) = g := fun g => by
    simp only [b]
    split_ifs with h h'
    exacts [h.symm, h'.symm, b₀.2 g]
  have hface : ∀ (y : K₂.Dart), (M₀.face (ιv (κ y)) = M₀.face (ιv x) ∨
      M₀.face (ιv (κ y)) = M₀.face (ιv (M₁.flip x))) ↔
        T'.toMap.face y = hE.faceMap (M₁.face x) := fun y => by
    rw [← hE.faceMap_face, hE.faceMap_eq_iff, ← he.face_eq_iff, ← he.face_eq_iff]
    tauto
  have hstep : ∀ f, ∃ y : K₂.Dart, T'.toMap.face y = f ∧
      (κ y = (M₁.rot⁻¹ * M₁.flip) x ∧ f = hE.faceMap (M₁.face x) ∨
        f ≠ hE.faceMap (M₁.face x) ∧ ιv (κ y) = b₀.1 (M₀.face (ιv (κ y)))) := by
    intro f
    by_cases hf : f = hE.faceMap (M₁.face x)
    · have hnx : (M₁.rot⁻¹ * M₁.flip) x ≠ x ∧ (M₁.rot⁻¹ * M₁.flip) x ≠ M₁.flip x := by
        have hfx := face_next M₁ x
        refine ⟨fun e => hE.vert_ne ?_, fun e => hE.face_ne ?_⟩
        · rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq] at e
          rw [e, M₁.vert_rot_eq]
        · rw [← hfx, e]
      obtain ⟨y, hy⟩ := hE.exists_eq hnx.1 hnx.2
      exact ⟨y, by rw [hf, ← hE.faceMap_face, hy, face_next], Or.inl ⟨hy, hf⟩⟩
    · obtain ⟨y₀, rfl⟩ := T'.toMap.face_surjective f
      have hg : M₀.face (ιv (κ y₀)) ≠ M₀.face (ιv x) ∧
          M₀.face (ιv (κ y₀)) ≠ M₀.face (ιv (M₁.flip x)) :=
        ⟨fun e => hf ((hface y₀).1 (Or.inl e)), fun e => hf ((hface y₀).1 (Or.inr e))⟩
      have hrot : M₀.face (M₀.flip (M₀.rot dv)) = M₀.face dv := by
        rw [M₀.face_flip_eq, M₀.rot.symm_apply_apply]
      have hdv : ∀ z, (z = dv ∨ z = M₀.rot dv) →
          M₀.face z = M₀.face (ιv x) ∨ M₀.face z = M₀.face (ιv (M₁.flip x)) := by
        have hd : M₀.face (M₀.flip dv) = M₀.face (M₀.rot dv) := by
          rw [M₀.face_flip_eq, show M₀.rot.symm dv = M₀.rot dv from by
            rw [Equiv.symm_apply_eq, he.rot_rot]]
        rintro z (rfl | rfl) <;> rcases (isMerged_eq_true_iff x).1 hm with h | h
        · exact Or.inr (by rw [he.flip_apply_flip x h, hrot])
        · exact Or.inl (by rw [h, hrot])
        · exact Or.inl (by rw [h, hd])
        · exact Or.inr (by rw [he.flip_apply_flip_rot x h, hd])
      obtain ⟨z, hz⟩ := he.exists_eq (y := b₀.1 (M₀.face (ιv (κ y₀))))
        (fun e => (hdv _ (Or.inl e)).elim (fun h => hg.1 ((b₀.2 _).symm.trans h)) fun h =>
          hg.2 ((b₀.2 _).symm.trans h))
        (fun e => (hdv _ (Or.inr e)).elim (fun h => hg.1 ((b₀.2 _).symm.trans h)) fun h =>
          hg.2 ((b₀.2 _).symm.trans h))
      have hzf : M₀.face (ιv z) = M₀.face (ιv (κ y₀)) := by rw [hz, b₀.2]
      obtain ⟨y, rfl⟩ := hE.exists_eq (y := z) (fun e => hg.1 (by rw [← hzf, e]))
        (fun e => hg.2 (by rw [← hzf, e]))
      refine ⟨y, ?_, Or.inr ⟨hf, by rw [hzf]; exact hz⟩⟩
      rw [← hE.faceMap_face, ← hE.faceMap_face, (he.face_eq_iff _ _).2 hzf]
  choose b₂ hb₂f hb₂ using hstep
  refine ⟨⟨b, hb⟩, ⟨b₂, hb₂f⟩, if_pos rfl, ?_, fun g h h' => ?_, fun f hne => ?_, fun f hne => ?_,
    fun j => ?_⟩
  · exact (if_neg hne₁.symm).trans (if_pos rfl)
  · exact (if_neg h).trans (if_neg h')
  · obtain ⟨hf, hbf⟩ := (hb₂ f).resolve_left fun h => hne h.1
    have hg := not_or.1 fun h => hf ((hb₂f f).symm.trans ((hface _).1 h))
    show b (M₀.face (ιv (κ (b₂ f)))) = ιv (κ (b₂ f))
    simp only [b]
    rw [if_neg hg.1, if_neg hg.2]
    exact hbf.symm
  · obtain ⟨hf, -⟩ := (hb₂ f).resolve_left fun h => hne h.1
    exact not_or.1 fun h => hf ((hb₂f f).symm.trans ((hface _).1 h))
  · show b₂ (Sum.inr j) = _
    have hcorr : T.face (ι₁ (ιv (κ (b₂ (Sum.inr j))))) = Sum.inr j :=
      (face_eq_inr_iff T T' hq hq' hdisc (hι _) j).2 (hb₂f _)
    have hsome : Y₀ (M₀.face (ιv (κ (b₂ (Sum.inr j))))) = some (Y j) := by
      rw [← hc₁.1.faceMap_face, ← hY₁]
      show T.colours Y (T.face _) = _
      rw [hcorr]
      rfl
    rcases hb₂ (Sum.inr j) with ⟨hy, -⟩ | ⟨-, hy⟩
    · rw [hy, (he.face_eq_iff _ _).1 (face_next M₁ x), hn] at hsome
      exact absurd hsome (Option.some_ne_none _).symm
    · have hnew : ι₁ (b₀.1 (M₀.face (ιv (κ (b₂ (Sum.inr j)))))) ≠
          (T.rot⁻¹ * Dart.flip K₁) dT := fun e => by
        rw [hc₁.eq_faceMap_of_new _ e, hnone₁] at hsome
        exact Option.some_ne_none _ hsome.symm
      have hold := hc₁.base_old _ hnew
      rw [← hy] at hold
      rw [show T.toMap.face (ι₁ (ιv (κ (b₂ (Sum.inr j))))) = Sum.inr j from hcorr, ← hb₁] at hold
      obtain ⟨e₁, e₂⟩ := base_disc_ends T T' hdisc j
      rw [hold] at e₁ e₂
      exact Subtype.ext (Prod.ext (hq'.injective ((hι _).1.symm.trans e₁))
        (hq'.injective ((hι _).2.symm.trans e₂)))

omit hu in
omit he hE hx hx' hdisc hc₁ [Finite D₀] [Finite D₁] in
/-- The edge of a side of the merged surface is one of the edges of a spine exactly when the edge
below it is. -/
theorem edge_mem_merged_iff (Γ : Set K₁.OrdEdge) (y : K₂.Dart) :
    T'.toMap.edge y ∈ {a : K₂.OrdEdge | ∃ b ∈ Γ, q' a.1.1 = q b.1.1 ∧ q' a.1.2 = q b.1.2} ↔
      T.toMap.edge (ι₁ (ιv (κ y))) ∈ Γ := by
  have key : q' (Dart.edge y).1.1 = q (Dart.edge (ι₁ (ιv (κ y)))).1.1 ∧
      q' (Dart.edge y).1.2 = q (Dart.edge (ι₁ (ιv (κ y)))).1.2 := by
    obtain ⟨h₁, h₂⟩ := hι y
    rcases lt_or_gt_of_ne y.2.1 with hlt | hlt
    · have hlt' : (ι₁ (ιv (κ y))).1.1 < (ι₁ (ιv (κ y))).1.2 :=
        hq.lt_iff_lt.1 (by rw [h₁, h₂]; exact hq' hlt)
      rw [show (Dart.edge y).1 = y.1 from congrArg Subtype.val (dif_pos hlt),
        show (Dart.edge (ι₁ (ιv (κ y)))).1 = _ from congrArg Subtype.val (dif_pos hlt')]
      exact ⟨h₁.symm, h₂.symm⟩
    · have hlt' : (ι₁ (ιv (κ y))).1.2 < (ι₁ (ιv (κ y))).1.1 :=
        hq.lt_iff_lt.1 (by rw [h₁, h₂]; exact hq' hlt)
      rw [show (Dart.edge y).1 = (y.1.2, y.1.1) from congrArg Subtype.val (dif_neg hlt.not_gt),
        show (Dart.edge (ι₁ (ιv (κ y)))).1 = ((ι₁ (ιv (κ y))).1.2, (ι₁ (ιv (κ y))).1.1) from
          congrArg Subtype.val (dif_neg hlt'.not_gt)]
      exact ⟨h₂.symm, h₁.symm⟩
  refine ⟨fun ⟨b, hb, e₁, e₂⟩ => ?_, fun h => ⟨_, h, key⟩⟩
  obtain rfl : b = Dart.edge (ι₁ (ιv (κ y))) := Subtype.ext (Prod.ext
    (hq.injective (e₁.symm.trans key.1)) (hq.injective (e₂.symm.trans key.2)))
  exact hb

/-- **The spine is kept by the two erasures of a merge.** -/
theorem exists_keepsSpine_mergeVertex {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {Y : ι → Center C} {Y₀ : F₀ → Option (Center C)}
    (hY₁ : ∀ f, T.colours Y f = Y₀ (hc₁.1.faceMap f)) {Γ : Set K₁.OrdEdge}
    (hG : ∀ z : K₁.Dart, z.1.1 = u₁ → T.toMap.edge z ∉ Γ) {Γ₀ : Set E₀}
    (hΓ₀ : ∀ e, e ∈ Γ₀ ↔ hc₁.1.edgeMap e ∈ Γ) :
    ∃ (A₁ : Set F₁) (Γ₁ : Set E₁), KeepsSpineVertex he {f | Y₀ f = none} Γ₀ A₁ Γ₁ ∧
      KeepsSpine hE A₁ Γ₁ {f | T'.colours Y f = none}
        {a : K₂.OrdEdge | ∃ b ∈ Γ, q' a.1.1 = q b.1.1 ∧ q' a.1.2 = q b.1.2} := by
  have hm := isMerged_mergeVertex T hc₁ he hx hx'
  obtain ⟨hn, hn'⟩ := colours_merged_eq_none T T' hdisc hc₁ hx hx' hu hY₁
  have hmem : ∀ z, M₀.edge z ∈ Γ₀ ↔ T.toMap.edge (ι₁ z) ∈ Γ := fun z => by
    rw [hΓ₀, hc₁.1.edgeMap_edge]
  have hend : ∀ z : D₁, (ι₁ (ιv z)).1.2 = u₁ → M₀.edge (ιv z) ∉ Γ₀ := fun z hz h => by
    rw [hmem, ← T.toMap.edge_flip_eq] at h
    exact hG _ hz h
  have hxΓ := hend x (by rw [hx])
  have hxΓ' := hend _ (show (ι₁ (ιv (M₁.flip x))).1.2 = u₁ by rw [hx'])
  have hd : M₀.face (M₀.flip dv) = M₀.face (M₀.rot dv) := by
    rw [M₀.face_flip_eq, show M₀.rot.symm dv = M₀.rot dv from by
      rw [Equiv.symm_apply_eq, he.rot_rot]]
  have hd' : M₀.face (M₀.flip (M₀.rot dv)) = M₀.face dv := by
    rw [M₀.face_flip_eq, M₀.rot.symm_apply_apply]
  have hfour : M₀.edge dv ∉ Γ₀ ∧ M₀.edge (M₀.rot dv) ∉ Γ₀ ∧ Y₀ (M₀.face dv) = none ∧
      Y₀ (M₀.face (M₀.rot dv)) = none := by
    rcases (isMerged_eq_true_iff x).1 hm with h | h
    · have h' := he.flip_apply_flip x h
      rw [h, M₀.edge_flip_eq] at hxΓ
      rw [h', M₀.edge_flip_eq] at hxΓ'
      rw [h, hd] at hn
      rw [h', hd'] at hn'
      exact ⟨hxΓ, hxΓ', hn', hn⟩
    · have h' := he.flip_apply_flip_rot x h
      rw [h, M₀.edge_flip_eq] at hxΓ
      rw [h', M₀.edge_flip_eq] at hxΓ'
      rw [h, hd'] at hn
      rw [h', hd] at hn'
      exact ⟨hxΓ', hxΓ, hn, hn'⟩
  let Γ₁ : Set E₁ := {e | ∃ z, M₁.edge z = e ∧ M₀.edge (ιv z) ∈ Γ₀}
  have hk₁ : KeepsSpineVertex he {f | Y₀ f = none} Γ₀
      {f | Y₀ (he.faceEquiv f) = none} Γ₁ := by
    refine ⟨hfour.1, hfour.2.1, hfour.2.2.1, hfour.2.2.2, fun z => ?_, fun z => ?_⟩
    · show Y₀ (he.faceEquiv (M₁.face z)) = none ↔ _
      rw [he.faceEquiv_face]
      rfl
    · refine ⟨?_, fun h => ⟨z, rfl, h⟩⟩
      rintro ⟨z', hz', h⟩
      rcases (M₁.edge_eq_iff _ _).1 hz' with rfl | rfl
      · exact h
      · by_cases h' : ιv z' = M₀.flip dv ∨ ιv z' = M₀.flip (M₀.rot dv)
        · rcases h' with e | e <;> rw [e, M₀.edge_flip_eq] at h
          exacts [absurd h hfour.1, absurd h hfour.2.1]
        · rw [not_or] at h'
          rwa [he.flip_apply z' h'.1 h'.2, M₀.edge_flip_eq]
  have hΓ' : ∀ y, T'.toMap.edge y ∈
        {a : K₂.OrdEdge | ∃ b ∈ Γ, q' a.1.1 = q b.1.1 ∧ q' a.1.2 = q b.1.2} ↔
      M₁.edge (κ y) ∈ Γ₁ := fun y => by
    rw [hk₁.edge_mem_iff, hmem]
    exact edge_mem_merged_iff T T' hq hq' hι Γ y
  have hk₂ : KeepsSpine hE {f | Y₀ (he.faceEquiv f) = none} Γ₁ {f | T'.colours Y f = none}
      {a : K₂.OrdEdge | ∃ b ∈ Γ, q' a.1.1 = q b.1.1 ∧ q' a.1.2 = q b.1.2} := by
    refine ⟨fun h => hxΓ ((hk₁.edge_mem_iff x).1 h), ?_, fun f => ?_, fun e => ?_⟩
    · show Y₀ (he.faceEquiv (M₁.face x)) = none
      rw [he.faceEquiv_face]
      exact hn
    · have key : ∀ y, T'.colours Y (T'.face y) = Y₀ (M₀.face (ιv (κ y))) := fun y => by
        rw [← hc₁.1.faceMap_face, ← hY₁]
        exact (colours_eq_of_sides T T' hq hq' hdisc Y (hι y)).symm
      obtain ⟨z, rfl⟩ := M₁.face_surjective f
      show T'.colours Y (hE.faceMap (M₁.face z)) = none ↔ Y₀ (he.faceEquiv (M₁.face z)) = none
      rw [he.faceEquiv_face]
      by_cases hz : z = x ∨ z = M₁.flip x
      · obtain ⟨y, hy⟩ := hE.exists_face_eq
        have hyx : hE.faceMap (M₁.face z) = hE.faceMap (M₁.face (κ y)) :=
          (hE.faceMap_eq_iff _ _).2 (Or.inr ⟨hz.imp (congrArg M₁.face) (congrArg M₁.face),
            hy.imp Eq.symm Eq.symm⟩)
        refine iff_of_true ?_ ?_
        · rw [hyx, hE.faceMap_face]
          refine (key y).trans ?_
          rcases hy with e | e <;> rw [← (he.face_eq_iff _ _).1 e]
          exacts [hn, hn']
        · rcases hz with rfl | rfl
          exacts [hn, hn']
      · rw [not_or] at hz
        obtain ⟨y, rfl⟩ := hE.exists_eq hz.1 hz.2
        rw [hE.faceMap_face]
        exact iff_of_eq (congrArg (· = none) (key y))
    · obtain ⟨y, rfl⟩ := T'.toMap.edge_surjective e
      rw [hE.edgeMap_edge]
      exact hΓ' y
  exact ⟨_, _, hk₁, hk₂⟩

/-- **The band after a merge.** -/
theorem IsBandIn.exists_mergeVertex {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {Rm : Type} [Finite Rm] {ι'' : Type*} {Sh : BandShape C Rm ι''}
    {σ : ι'' → ι} {Y : ι → Center C} {Y₀ : F₀ → Option (Center C)}
    (hY₁ : ∀ f, T.colours Y f = Y₀ (hc₁.1.faceMap f)) {Γ : Set K₁.OrdEdge} {j : Rm → K₁.Dart}
    (hband : IsBandIn Sh T.toMap T.orientation T.base (T.colours Y) Γ j fun i => Sum.inr (σ i))
    (hG : ∀ z : K₁.Dart, z.1.1 = u₁ → T.toMap.edge z ∉ Γ) {Γ₀ : Set E₀} {j₀ : Rm → D₀}
    (hΓ₀ : ∀ e, e ∈ Γ₀ ↔ hc₁.1.edgeMap e ∈ Γ) (hj₀ : ∀ b, ι₁ (j₀ b) = j b)
    (h₀ : IsCutRim M₀ {f | Y₀ f = none} Γ₀ j₀ Sh.next) :
    ∃ (A₁ : Set F₁) (Γ₁ : Set E₁) (j₁ : Rm → D₁) (j' : Rm → K₂.Dart)
      (_ : KeepsSpineVertex he {f | Y₀ f = none} Γ₀ A₁ Γ₁)
      (_ : KeepsSpine hE A₁ Γ₁ {f | T'.colours Y f = none}
        {a : K₂.OrdEdge | ∃ b ∈ Γ, q' a.1.1 = q b.1.1 ∧ q' a.1.2 = q b.1.2})
      (_ : IsCutRim M₁ A₁ Γ₁ j₁ Sh.next)
      (_ : IsBandIn Sh T'.toMap T'.orientation T'.base (T'.colours Y)
        {a : K₂.OrdEdge | ∃ b ∈ Γ, q' a.1.1 = q b.1.1 ∧ q' a.1.2 = q b.1.2} j'
        fun i => Sum.inr (σ i)),
      (∀ b, ιv (j₁ b) = j₀ b) ∧ ∀ b, κ (j' b) = j₁ b := by
  obtain ⟨A₁, Γ₁, hk₁, hk₂⟩ :=
    exists_keepsSpine_mergeVertex T T' hq hq' hdisc hc₁ he hE hι hx hx' hu hY₁ hG hΓ₀
  obtain ⟨j₁, hj₁, h₁⟩ := h₀.exists_eraseVertex hk₁
  obtain ⟨j', hj', h'⟩ := h₁.exists_erase hk₂
  have hends : ∀ b, q (j b).1.1 = q' (j' b).1.1 ∧ q (j b).1.2 = q' (j' b).1.2 := fun b => by
    rw [← hj₀ b, ← hj₁ b, ← hj' b]
    exact hι _
  refine ⟨_, Γ₁, j₁, j', hk₁, hk₂, h₁, ⟨h', fun b => ?_,
    fun _ _ e => hband.disc_injective (congrArg Sum.inr (Sum.inr.inj e)),
    fun i => hband.colour_eq i, fun f hf => ?_, fun i => ?_⟩, hj₁, hj'⟩
  · rw [T'.orientation.2, orientation_mergeVertex T T' hq hq' hc₁ hι, hj', hj₁, hc₁.2.1, hj₀,
      ← T.orientation.2]
    exact hband.sign_eq b
  · rcases f with t | i
    · exact absurd rfl hf
    · exact hband.exists_disc (Sum.inr i) hf |>.imp fun _ e => congrArg Sum.inr (Sum.inr.inj e)
  · have hinj : Function.Injective fun d : K₂.Dart => (q' d.1.1, q' d.1.2) := fun d d' e =>
      Subtype.ext (Prod.ext (hq'.injective (Prod.ext_iff.1 e).1)
        (hq'.injective (Prod.ext_iff.1 e).2))
    refine List.map_injective_iff.2 hinj ?_
    rw [← hdisc, ← hband.side_eq i, List.map_map, List.map_map]
    exact List.map_congr_left fun b _ =>
      (Prod.ext (hends b).2.symm (hends b).1.symm : (_, _) = (_, _))

end Surfaces

end ShortProofs.TuraevViroExtended
