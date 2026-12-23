/-
A closed surface with an annular band between two circles as a merge into a tube.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.BandCombinatorics
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeInsertion
import Canon.Lemmas.TuraevViro.Extended.Composition.Embedding

/-!
# A band of triangles between two circles

Two circles of a triangulated surface closed by discs are joined by an annular band of triangles.
When the edges inside the band are erased except one cut between the marked vertices, the band
becomes the tube between the two discs: the closure of the joined surface, with the band merged,
is the decomposition with the tube.

* `TuraevViro.Excision.MergePlan.flatMap_word_perm`: the sides of a band are the sides of the
  merged 2-cell and the erased ones.
* `TuraevViro.Excision.IsBandClosure`: a surface joined to itself by a band.
* `TuraevViro.Excision.IsBandClosure.isMerged`: **the band merges into the tube**.
-/

open CategoryTheory MonoidalCategory Autonomous StringNet PreAbstractSimplicialComplex
open ShortProofs.TuraevViroExtended (tubeMap tubeBase tubeOrientation tubeColours)

universe v u t s

noncomputable section

namespace TuraevViro.Excision

namespace MergePlan

variable {α : Type t} {J : Type s} {word : J → List α} {L : List α}

/-- The sides of the 2-cells used are those of the merged 2-cell and those of the erased edges. -/
theorem flatMap_word_perm (P : MergePlan word L) :
    (P.faces.flatMap word).Perm (L ++ P.spokes.flatMap fun p => [p.1, p.2]) := by
  induction P with
  | start j => simp [MergePlan.faces, MergePlan.spokes]
  | turn L₁ L₂ P ih =>
    exact ih.trans (List.Perm.append_right _ List.perm_append_comm)
  | @merge a L j R₁ b R₂ h P ih =>
    classical
    refine List.perm_iff_count.2 fun x => ?_
    have := List.perm_iff_count.1 ih x
    simp only [MergePlan.faces, MergePlan.spokes, List.flatMap_cons, h, List.count_append,
      List.count_cons, List.count_nil] at this ⊢
    omega

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {base : F → D}
  {emb : α → D} {cell : J → F}

/-- No side of a band occurs twice. -/
theorem IsBand.nodup_sides {P : MergePlan word L} (hP : P.IsBand M base emb cell)
    (hbase : ∀ f, M.face (base f) = f) :
    ((L ++ P.spokes.flatMap fun p => [p.1, p.2]).map emb).Nodup := by
  refine ((P.flatMap_word_perm.map emb).nodup_iff).1 ?_
  rw [List.map_flatMap]
  refine List.nodup_flatMap.2 ⟨fun j _ => ?_, hP.nodup.imp fun {i j} hij => ?_⟩
  · rw [hP.walk_eq]
    exact nodup_walk _ _
  · show List.Disjoint ((word i).map emb) ((word j).map emb)
    rw [hP.walk_eq, hP.walk_eq]
    intro x hx hx'
    exact hij (hP.cell_injective (((mem_walk_base_iff M hbase _ _).1 hx).symm.trans
      ((mem_walk_base_iff M hbase _ _).1 hx')))

end MergePlan

variable {n₀ n : ℕ} {ι₀ ι : Type} {K₀ : PreAbstractSimplicialComplex (Fin n₀)}
  {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι₀ → Fin n₀} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {α : Type} {J : Type s} {word : J → List α} {L : List α}

/-- The surface `T` is `U` with the circles of its discs `a` and `b` joined by an annular band of
triangles, merged by the plan to a 2-cell with the sides of the circle of `a`, a cut `c`, the
sides of the circle of `b` and the cut backwards.  The cut runs to a smaller vertex. -/
structure IsBandClosure (Pl : MergePlan word L) (U : DiscClosure K₀ P₀ v₀)
    (T : DiscClosure K P v) (a b : ι₀) (i : Fin n₀ → Fin n) (jD : ι → ι₀) (emb : α → K.Dart)
    (tri : J → K.OrdTriangle) (c : K.Dart) : Prop where
  /-- The surface `U` is a subcomplex of `T`, with the order of the vertices. -/
  strictMono : StrictMono i
  image_mem : ∀ s ∈ K₀.faces, s.image i ∈ K.faces
  orientation : ∀ t : K₀.OrdTriangle,
    ![i t.1.1, i t.1.2.1, i t.1.2.2] ∈ P ↔ ![t.1.1, t.1.2.1, t.1.2.2] ∈ P₀
  ne : a ≠ b
  /-- The discs of `T` are those of `U` other than `a` and `b`, with the same sides. -/
  disc_injective : Function.Injective jD
  exists_disc : ∀ j₀, j₀ ≠ a → j₀ ≠ b → ∃ j, jD j = j₀
  disc_ne : ∀ j, jD j ≠ a ∧ jD j ≠ b
  disc_sides : ∀ j, (walk T.toMap (T.base.1 (Sum.inr j))).map (·.1) =
    (walk U.toMap (U.base.1 (Sum.inr (jD j)))).map fun d => (i d.1.1, i d.1.2)
  /-- The triangles of `T` are those of `U` and those of the band. -/
  band : Pl.IsBand T.toMap T.base.1 emb (Sum.inl ∘ tri)
  triangle_cases : ∀ t, (∃ t₀, RelativeComplex.mapTriangle i strictMono image_mem t₀ = t) ∨
    ∃ j ∈ Pl.faces, tri j = t
  triangle_ne : ∀ t₀, ∀ j ∈ Pl.faces,
    RelativeComplex.mapTriangle i strictMono image_mem t₀ ≠ tri j
  /-- The merged band has the sides of the two circles and the cut. -/
  merged_sides : (L.map emb).map (·.1) =
    (walk U.toMap (U.base.1 (Sum.inr a))).map (fun d => (i d.1.1, i d.1.2)) ++
      c.1 :: ((walk U.toMap (U.base.1 (Sum.inr b))).map (fun d => (i d.1.1, i d.1.2)) ++ [c.swap.1])
  /-- The cut runs to a smaller vertex, so that it is oriented as the new edge of the tube. -/
  cut_lt : c.1.2 < c.1.1

namespace IsBandClosure

variable {Pl : MergePlan word L} {U : DiscClosure K₀ P₀ v₀} {T : DiscClosure K P v} {a b : ι₀}
  {i : Fin n₀ → Fin n} {jD : ι → ι₀} {emb : α → K.Dart} {tri : J → K.OrdTriangle} {c : K.Dart}
  (h : IsBandClosure Pl U T a b i jD emb tri c)

include h

/-- A dart of the surface in the joined surface. -/
def oldDart (d : K₀.Dart) : K.Dart :=
  ⟨(i d.1.1, i d.1.2), fun e => d.2.1 (h.strictMono.injective e),
    by simpa using h.image_mem _ d.2.2⟩

/-- A dart of the decomposition with the tube in the joined surface: the new edge is the cut. -/
def dartMap : K₀.Dart ⊕ Bool → K.Dart :=
  Sum.elim h.oldDart fun e => bif e then c.swap else c

/-- An edge of the decomposition with the tube in the joined surface. -/
def edgeMap : K₀.OrdEdge ⊕ PUnit.{1} → K.OrdEdge :=
  Sum.elim (RelativeComplex.mapEdge i h.strictMono h.image_mem) fun _ => Dart.edge c

open Classical in
/-- A 2-cell of the decomposition with the tube in the joined surface. -/
def keep : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b} → K.OrdTriangle ⊕ ι
  | ⟨Sum.inl t, _⟩ => Sum.inl (RelativeComplex.mapTriangle i h.strictMono h.image_mem t)
  | ⟨Sum.inr j₀, _⟩ => if hj : ∃ j, jD j = j₀ then Sum.inr hj.choose else T.face c

/-- Another disc keeps its number. -/
theorem keep_inr (j : ι) (hj : (Sum.inr (jD j) : K₀.OrdTriangle ⊕ ι₀) ≠ Sum.inr b) :
    h.keep ⟨Sum.inr (jD j), hj⟩ = Sum.inr j := by
  have hex : ∃ j', jD j' = jD j := ⟨j, rfl⟩
  simp only [keep, dif_pos hex]
  exact congrArg Sum.inr (h.disc_injective hex.choose_spec)

/-- The two discs are different. -/
theorem inr_ne : (Sum.inr a : K₀.OrdTriangle ⊕ ι₀) ≠ Sum.inr b :=
  fun e => h.ne (Sum.inr.inj e)

/-- A triangle keeps its sides. -/
theorem walk_mapTriangle (t : K₀.OrdTriangle) :
    (walk U.toMap (U.base.1 (Sum.inl t))).map h.oldDart =
      walk T.toMap
        (T.base.1 (Sum.inl (RelativeComplex.mapTriangle i h.strictMono h.image_mem t))) := by
  classical
  rw [U.walk_triangle, T.walk_triangle]
  have hs : ∀ e m, h.oldDart (t.side e m) =
      (RelativeComplex.mapTriangle i h.strictMono h.image_mem t).side e m := by
    intro e m
    cases e <;> fin_cases m <;> rfl
  have hd : decide (![i t.1.1, i t.1.2.1, i t.1.2.2] ∈ P) =
      decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P₀) := decide_eq_decide.2 (h.orientation t)
  simp only [List.map_cons, List.map_nil, hs]
  rw [show decide (![(RelativeComplex.mapTriangle i h.strictMono h.image_mem t).1.1,
      (RelativeComplex.mapTriangle i h.strictMono h.image_mem t).1.2.1,
      (RelativeComplex.mapTriangle i h.strictMono h.image_mem t).1.2.2] ∈ P) = _ from hd]

/-- Another disc keeps its sides. -/
theorem walk_disc (j : ι) : (walk U.toMap (U.base.1 (Sum.inr (jD j)))).map h.oldDart =
    walk T.toMap (T.base.1 (Sum.inr j)) :=
  (List.map_injective_iff.2 Subtype.val_injective)
    (by rw [List.map_map]; exact (h.disc_sides j).symm)

/-- A 2-cell off the tube keeps its sides. -/
theorem walk_keep (f : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b}) (hf : f.1 ≠ Sum.inr a) :
    (walk U.toMap (U.base.1 f.1)).map h.oldDart = walk T.toMap (T.base.1 (h.keep f)) := by
  obtain ⟨t | j₀, hb⟩ := f
  · exact h.walk_mapTriangle t
  · obtain ⟨j, rfl⟩ := h.exists_disc j₀ (fun e => hf (congrArg Sum.inr e))
      (fun e => hb (congrArg Sum.inr e))
    rw [h.keep_inr]
    exact h.walk_disc j

/-- The sides of the tube are those of the merged 2-cell. -/
theorem walk_tube :
    (walk (tubeMap U.toMap U.base h.inr_ne) (Sum.inl (U.base.1 (Sum.inr a)))).map h.dartMap =
      L.map emb := by
  refine (List.map_injective_iff.2 Subtype.val_injective) ?_
  rw [h.merged_sides, ShortProofs.TuraevViroExtended.walk_tubeMap]
  simp only [List.map_append, List.map_cons, List.map_map, List.map_nil]
  rfl

/-- No 2-cell off the tube lies in the band. -/
theorem keep_ne (f : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b}) (hf : f.1 ≠ Sum.inr a) :
    ∀ j ∈ Pl.faces, h.keep f ≠ Sum.inl (tri j) := by
  obtain ⟨t | j₀, hb⟩ := f
  · exact fun j hj e => h.triangle_ne t j hj (Sum.inl.inj e)
  · obtain ⟨j', rfl⟩ := h.exists_disc j₀ (fun e => hf (congrArg Sum.inr e))
      (fun e => hb (congrArg Sum.inr e))
    intro j _
    rw [h.keep_inr]
    exact Sum.inr_ne_inl

/-- A dart of the surface lies on the tube or in a 2-cell that is kept. -/
theorem oldDart_cases (d : K₀.Dart) :
    Sum.inl d ∈ walk (tubeMap U.toMap U.base h.inr_ne) (Sum.inl (U.base.1 (Sum.inr a))) ∨
      ∀ j ∈ Pl.faces, T.toMap.face (h.oldDart d) ≠ Sum.inl (tri j) := by
  have hd : d ∈ walk U.toMap (U.base.1 (U.toMap.face d)) :=
    (mem_walk_base_iff U.toMap U.base.2 _ _).2 rfl
  by_cases hab : U.toMap.face d = Sum.inr a ∨ U.toMap.face d = Sum.inr b
  · left
    rw [ShortProofs.TuraevViroExtended.walk_tubeMap]
    rcases hab with he | he <;> rw [he] at hd
    · exact List.mem_append_left _ (List.mem_map_of_mem hd)
    · exact List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hd)))
  · right
    intro j hj
    have hne := not_or.1 hab
    have hm := List.mem_map_of_mem (f := h.oldDart) hd
    rw [h.walk_keep ⟨_, hne.2⟩ hne.1] at hm
    rw [(mem_walk_base_iff T.toMap T.base.2 _ _).1 hm]
    exact h.keep_ne ⟨_, hne.2⟩ hne.1 j hj

/-- The sides of the merged 2-cell are sides of the band. -/
theorem exists_face_eq {x : K.Dart} (hx : x ∈ L.map emb) :
    ∃ j ∈ Pl.faces, T.toMap.face x = Sum.inl (tri j) := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨j, hj, hyj⟩ := Pl.exists_mem_word hy
  refine ⟨j, hj, (mem_walk_base_iff T.toMap T.base.2 _ _).1 ?_⟩
  show emb y ∈ walk T.toMap (T.base.1 ((Sum.inl ∘ tri) j))
  rw [← h.band.walk_eq]
  exact List.mem_map_of_mem hyj

/-- The two sides of the cut are sides of the tube. -/
theorem inr_mem_walk (e : Bool) :
    Sum.inr e ∈ walk (tubeMap U.toMap U.base h.inr_ne) (Sum.inl (U.base.1 (Sum.inr a))) := by
  rw [ShortProofs.TuraevViroExtended.walk_tubeMap]
  cases e <;> simp

/-- The two sides of the cut are no darts of the surface. -/
theorem oldDart_ne (d : K₀.Dart) (e : Bool) : h.oldDart d ≠ h.dartMap (Sum.inr e) := by
  intro he
  have hnd : (L.map emb).Nodup := by
    have := h.band.nodup_sides T.base.2
    rw [List.map_append] at this
    exact (List.nodup_append'.1 this).1
  rw [← h.walk_tube] at hnd
  rcases h.oldDart_cases d with hd | hd
  · exact Sum.inl_ne_inr (List.inj_on_of_nodup_map hnd hd (h.inr_mem_walk e) he)
  · have hcut := List.mem_map_of_mem (f := h.dartMap) (h.inr_mem_walk e)
    rw [h.walk_tube] at hcut
    obtain ⟨j, hj, hjf⟩ := h.exists_face_eq hcut
    exact hd j hj ((congrArg T.toMap.face he).trans hjf)

/-- **The band merges into the tube.** -/
theorem isMerged : Pl.IsMerged T.toMap T.base.1 emb (Sum.inl ∘ tri)
    (tubeMap U.toMap U.base h.inr_ne) (tubeBase U.toMap U.base h.inr_ne).1 h.dartMap
    ⟨Sum.inr a, h.inr_ne⟩ h.keep h.edgeMap := by
  classical
  have hnd := h.band.nodup_sides T.base.2
  rw [List.map_append, List.nodup_append'] at hnd
  obtain ⟨hndL, -, hdisj⟩ := hnd
  have hspoke : ∀ p ∈ Pl.spokes, ∀ q, (q = p.1 ∨ q = p.2) →
      emb q ∈ (Pl.spokes.flatMap fun p => [p.1, p.2]).map emb := fun p hp q hq =>
    List.mem_map_of_mem (List.mem_flatMap.2 ⟨p, hp, by simpa using hq⟩)
  have hmem : ∀ z ∈ walk (tubeMap U.toMap U.base h.inr_ne)
      (Sum.inl (U.base.1 (Sum.inr a))), h.dartMap z ∈ L.map emb := fun z hz => by
    rw [← h.walk_tube]
    exact List.mem_map_of_mem hz
  have hflip : ∀ x, h.dartMap ((tubeMap U.toMap U.base h.inr_ne).flip x) =
      T.toMap.flip (h.dartMap x) := by
    rintro (d | (_ | _)) <;> rfl
  constructor
  · rintro (d | e) (d' | e') he
    · exact congrArg Sum.inl (Subtype.ext (Prod.ext
        (h.strictMono.injective (congrArg (fun x : K.Dart => x.1.1) he))
        (h.strictMono.injective (congrArg (fun x : K.Dart => x.1.2) he))))
    · exact absurd he (h.oldDart_ne d e')
    · exact absurd he.symm (h.oldDart_ne d' e)
    · cases e <;> cases e' <;> first | rfl | exact absurd he.symm (Dart.swap_ne c) |
        exact absurd he (Dart.swap_ne c)
  · ext x
    constructor
    · rintro ⟨z, rfl⟩ p hp
      have hkey : ∀ q, (q = p.1 ∨ q = p.2) → h.dartMap z ≠ emb q := by
        intro q hq he
        rcases z with d | e
        · rcases h.oldDart_cases d with hd | hd
          · exact hdisj (hmem _ hd) (he ▸ hspoke p hp q hq)
          · obtain ⟨⟨i₁, hi₁, hi₁'⟩, i₂, hi₂, hi₂'⟩ := Pl.exists_mem_word_spoke hp
            have hface : ∀ j ∈ Pl.faces, q ∈ word j → False := fun j hj hqj =>
              hd j hj ((congrArg T.toMap.face he).trans
                ((mem_walk_base_iff T.toMap T.base.2 _ _).1
                  (h.band.walk_eq j ▸ List.mem_map_of_mem hqj :
                    emb q ∈ walk T.toMap (T.base.1 ((Sum.inl ∘ tri) j)))))
            rcases hq with rfl | rfl
            exacts [hface i₁ hi₁ hi₁', hface i₂ hi₂ hi₂']
        · exact hdisj (hmem _ (h.inr_mem_walk e)) (he ▸ hspoke p hp q hq)
      exact ⟨hkey p.1 (Or.inl rfl), hkey p.2 (Or.inr rfl)⟩
    · intro hx
      rcases hf : T.toMap.face x with t | j
      · have hxw : x ∈ walk T.toMap (T.base.1 (Sum.inl t)) :=
          (mem_walk_base_iff T.toMap T.base.2 _ _).2 hf
        rcases h.triangle_cases t with ⟨t₀, rfl⟩ | ⟨j, hj, rfl⟩
        · rw [← h.walk_mapTriangle] at hxw
          obtain ⟨d, -, rfl⟩ := List.mem_map.1 hxw
          exact ⟨Sum.inl d, rfl⟩
        · have hxb : x ∈ (word j).map emb := by rw [h.band.walk_eq]; exact hxw
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hxb
          have hmem := (Pl.flatMap_word_perm.mem_iff).1 (List.mem_flatMap.2 ⟨j, hj, hy⟩)
          rcases List.mem_append.1 hmem with hy' | hy'
          · have hz := List.mem_map_of_mem (f := emb) hy'
            rw [← h.walk_tube] at hz
            obtain ⟨z, -, hz⟩ := List.mem_map.1 hz
            exact ⟨z, hz⟩
          · obtain ⟨p, hp, hyp⟩ := List.mem_flatMap.1 hy'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hyp
            rcases hyp with rfl | rfl
            exacts [absurd rfl (hx p hp).1, absurd rfl (hx p hp).2]
      · have hxw : x ∈ walk T.toMap (T.base.1 (Sum.inr j)) :=
          (mem_walk_base_iff T.toMap T.base.2 _ _).2 hf
        rw [← h.walk_disc] at hxw
        obtain ⟨d, -, rfl⟩ := List.mem_map.1 hxw
        exact ⟨Sum.inl d, rfl⟩
  · exact hflip
  · rintro (d | (_ | _))
    · show RelativeComplex.mapEdge i h.strictMono h.image_mem d.edge = (h.oldDart d).edge
      by_cases hd : d.1.1 < d.1.2
      · simp [Dart.edge, oldDart, hd, h.strictMono.lt_iff_lt]; rfl
      · simp [Dart.edge, Dart.swap, oldDart, hd, h.strictMono.lt_iff_lt]; rfl
    · rfl
    · exact (T.toMap.edge_flip_eq c).symm
  · exact (tubeBase U.toMap U.base h.inr_ne).2
  · exact h.walk_tube
  · intro f hf
    have hfa : f.1 ≠ Sum.inr a := fun e => hf (Subtype.ext e)
    show (walk (tubeMap U.toMap U.base h.inr_ne) (Sum.inl (U.base.1 f.1))).map h.dartMap = _
    rw [ShortProofs.TuraevViroExtended.walk_tubeMap_of_ne _ _ _ hfa f.2, List.map_map]
    exact h.walk_keep f hfa
  · intro f hf
    exact h.keep_ne f fun e => hf (Subtype.ext e)

/-- The orientation of the tube is that of the joined surface. -/
theorem orientation_dartMap (x : K₀.Dart ⊕ Bool) :
    (tubeOrientation U.base U.orientation h.inr_ne).1 x = T.orientation.1 (h.dartMap x) := by
  rcases x with d | (_ | _)
  · exact decide_eq_decide.2 h.strictMono.lt_iff_lt.symm
  · exact (decide_eq_true h.cut_lt).symm
  · exact (decide_eq_false h.cut_lt.not_gt).symm

/-- The colours of the 2-cells off the tube are kept. -/
theorem tubeColours_eq {C : Type u} [Category.{v} C] [MonoidalCategory C] (Y : ι → Center C)
    (Y₀ : ι₀ → Center C) (hY : ∀ j, Y₀ (jD j) = Y j)
    (f : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b}) (hf : f ≠ ⟨Sum.inr a, h.inr_ne⟩) :
    tubeColours (Sum.inr a) (Sum.inr b) (U.colours Y₀) f = T.colours Y (h.keep f) := by
  have hfa : f.1 ≠ Sum.inr a := fun e => hf (Subtype.ext e)
  rw [tubeColours, if_neg hfa]
  obtain ⟨t | j₀, hb⟩ := f
  · rfl
  · obtain ⟨j, rfl⟩ := h.exists_disc j₀ (fun e => hfa (congrArg Sum.inr e))
      (fun e => hb (congrArg Sum.inr e))
    rw [h.keep_inr]
    exact congrArg some (hY j)

end IsBandClosure

end TuraevViro.Excision
