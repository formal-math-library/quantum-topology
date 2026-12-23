import Canon.Lemmas.Links3.Proofs.SimplicialComplex.GluedManifold
import Canon.Lemmas.Links3.Proofs.Tangle.Encircling
import Canon.Lemmas.Links3.Proofs.Tangle.SlicedOperations
import Canon.Lemmas.Links3.Proofs.Tangle.TetrahedralTangle
import Canon.Published3.Tangle.ChainMail

/-!
# The chain mail of a triangulation

A proof in the library draws the chain mail of an oriented singular three-manifold with ordered
simplices as one particular sliced diagram.  This diagram is an official chain mail of the
triangulation by the glued tetrahedra of the manifold, with the same colours of the edges and faces.

## Main result

* `Published3.Links.ChainMailWord.isChainMail_word`: the diagram of the proof is a chain mail.
-/

open Canon Diagram.Layered QuantumTeichmuller
open Published3.Links.GluedManifold

universe u v w

noncomputable section

namespace Published3.Links.ChainMailWord

variable {κ : Type v} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w}

section Slices

variable {s t : List (TangleEnd κ)} (d : Canon.SlicedTangle κ Coupon s t)

/-- The simple tangles of a diagram with vertical strands on its left. -/
lemma map_slices_whiskerLeft (l : List (TangleEnd κ)) :
    (d.whiskerLeft l).slices.map simpleEquiv =
      (d.slices.map simpleEquiv).map (Layer.whisker l []) :=
  congrArg Subtype.val (SlicedOperations.slicedTangleEquiv_whiskerLeft l d)

/-- The simple tangles of a diagram with vertical strands on its right. -/
lemma map_slices_whiskerRight (l : List (TangleEnd κ)) :
    (d.whiskerRight l).slices.map simpleEquiv =
      (d.slices.map simpleEquiv).map (Layer.whisker [] l) :=
  congrArg Subtype.val (SlicedOperations.slicedTangleEquiv_whiskerRight d l)

end Slices

section Bundles

variable {K : Type*}

/-- Vertical strands are added on both sides in two steps. -/
lemma whisker_comp_whisker (p q p' q' : List (TangleEnd κ)) :
    (Layer.whisker p q ∘ Layer.whisker p' q' : SimpleTangle κ K → SimpleTangle κ K) =
      Layer.whisker (p ++ p') (q' ++ q) :=
  funext fun l => by simp [Layer.whisker]

/-- No strands are added. -/
lemma whisker_nil : (Layer.whisker [] [] : SimpleTangle κ K → SimpleTangle κ K) = id :=
  funext fun l => by simp [Layer.whisker]

/-- A bundle is carried across another one in two parts, the right one first. -/
lemma crossingWord_append (o : Bool) (s s' t : List (TangleEnd κ)) :
    (SlicedTangle.crossingWord o (s ++ s') t : List (SimpleTangle κ K)) =
      (SlicedTangle.crossingWord o s' t).map (Layer.whisker s []) ++
        (SlicedTangle.crossingWord o s t).map (Layer.whisker [] s') := by
  induction s with
  | nil => simp [SlicedTangle.crossingWord, whisker_nil]
  | cons a s ih =>
    simp [SlicedTangle.crossingWord, ih, whisker_comp_whisker]

open ChainMail (BundleStep)
open Relation (ReflTransGen)

variable {β : Type*} {ends : β → List (TangleEnd κ)} {P Q : List β × List (SimpleTangle κ K)}

/-- A diagram may stand below, and further bundles on the left. -/
lemma reflTransGen_whisker {L L' : List β} {v : List (SimpleTangle κ K)}
    (h : ReflTransGen (BundleStep ends) (L, []) (L', v)) (l : List β)
    (w : List (SimpleTangle κ K)) :
    ReflTransGen (BundleStep ends) (l ++ L, w)
      (l ++ L', w ++ v.map (Layer.whisker (l.flatMap ends) [])) := by
  have h' := h.lift (p := BundleStep ends)
    (fun P => (l ++ P.1, w ++ P.2.map (Layer.whisker (l.flatMap ends) []))) ?_
  · simpa [Function.onFun] using h'
  rintro ⟨_, v⟩ _ ⟨L, R, x, y, o, rfl, rfl⟩
  exact ⟨l ++ L, R, x, y, o, by simp, by simp [whisker_comp_whisker]⟩

/-- Some bundles are carried across one bundle. -/
lemma reflTransGen_cross (o : Bool) (x : β) (A B : List β) (w : List (SimpleTangle κ K)) :
    ReflTransGen (BundleStep ends) (A ++ x :: B, w)
      (x :: (A ++ B), w ++ (SlicedTangle.crossingWord o (A.flatMap ends) (ends x)).map
        (Layer.whisker [] (B.flatMap ends))) := by
  induction A using List.reverseRecOn generalizing B w with
  | nil => simpa [SlicedTangle.crossingWord] using ReflTransGen.refl
  | append_singleton A a ih =>
    refine .head ⟨A, B, a, x, o, by simp, rfl⟩ ?_
    have h := ih (a :: B) (w ++ (SlicedTangle.crossingWord o (ends a) (ends x)).map
      (Layer.whisker (A.flatMap ends) (B.flatMap ends)))
    rw [List.append_assoc w] at h
    simpa [crossingWord_append, whisker_comp_whisker] using h

/-- The bundles may be named in another way, and a diagram may stand below. -/
lemma reflTransGen_map {γ : Type*} {ends' : γ → List (TangleEnd κ)} (f : β → γ)
    (hf : ∀ x, ends' (f x) = ends x) (h : ReflTransGen (BundleStep ends) P Q)
    (w : List (SimpleTangle κ K)) :
    ReflTransGen (BundleStep ends') (P.1.map f, w ++ P.2) (Q.1.map f, w ++ Q.2) := by
  refine h.lift (fun P => (P.1.map f, w ++ P.2)) ?_
  rintro ⟨_, v⟩ _ ⟨L, R, x, y, o, rfl, rfl⟩
  exact ⟨L.map f, R.map f, f x, f y, o, by simp, by simp [List.flatMap_map, hf]⟩

/-- The word of the proof that sorts bundles carries them past one another. -/
lemma reflTransGen_sortBundles [DecidableEq β] (L L' : List β) (h : L.Perm L') :
    ReflTransGen (BundleStep ends) (L, []) (L',
      (Canon.ChainMail.sortBundles (Coupon := Coupon) ends L L' h).slices.map simpleEquiv) := by
  induction L' generalizing L with
  | nil =>
    obtain rfl := h.eq_nil
    exact .refl
  | cons x L' ih =>
    have hL := Canon.ChainMail.eq_take_cons_drop (h.mem_iff.2 List.mem_cons_self : x ∈ L)
    have h' := (reflTransGen_cross (K := CouponName Coupon) (ends := ends) true x
      (L.take (L.idxOf x)) (L.drop (L.idxOf x + 1)) []).trans
        (reflTransGen_whisker (ih _ (Canon.ChainMail.perm_take_append_drop h)) [x] _)
    rw [← hL] at h'
    rw [Canon.ChainMail.sortBundles]
    simp only [Canon.SlicedTangle.slices_comp, Canon.SlicedTangle.slices_copy, List.map_append,
      map_slices_whiskerLeft, map_slices_whiskerRight, map_simpleEquiv_braidWord]
    simpa [SlicedTangle.bundleCrossing] using h'

end Bundles

variable {V : Type u} [DecidableEq V] [Fintype V] (T : OrientedSingularManifold V)
  (ec : T.Simplex 1 → κ) (dc : T.Simplex 2 → κ)

/-- The colours of the edges of the glued tetrahedra. -/
abbrev edgeColours (a : (triangulation T).Edge) : κ := ec (edgeEquiv T a)

/-- The colour of an edge of a tetrahedron. -/
lemma edgeColour_eq (t : (triangulation T).Tet) {a b : Fin 4} (h : a < b) :
    ChainMail.edgeColour (triangulation T) (edgeColours T ec) t a b h.ne =
      ec ((tet T t).edge a b h) := by
  refine congrArg ec (OrderedSimplicialComplex.Simplex.eq_of_vertices_eq
    ((vertices_edgeOf T (t, _)).trans ?_))
  change Finset.image (tet T t).1 {a, b} = Finset.univ.image ![(tet T t).1 a, (tet T t).1 b]
  ext v
  simp [Fin.exists_fin_two, eq_comm]

/-- The ends at a side of a tetrahedron. -/
lemma sideEnds_eq (s : (triangulation T).Tet × Fin 4) :
    ChainMail.sideEnds (triangulation T) (edgeColours T ec) s =
      Canon.ChainMail.sideEnds T ec (side T s) := by
  have h (j k : Fin 3) (hjk : j < k) : ChainMail.edgeColour (triangulation T) (edgeColours T ec) s.1
      (s.2.succAbove j) (s.2.succAbove k) (Fin.succAbove_right_injective.ne hjk.ne) =
        ec ((side T s).1.edge j k hjk) :=
    edgeColour_eq T ec s.1 (s.2.strictMono_succAbove hjk)
  have h' : (triangulation T).sideSign s = 1 ↔ (side T s).2 = true :=
    (side_snd_eq_true_iff T s).symm
  simp only [ChainMail.sideEnds, Canon.ChainMail.sideEnds, h', h 0 1 (by decide),
    h 0 2 (by decide), h 1 2 (by decide)]
  rfl

/-- The sides of a tetrahedron in order. -/
lemma map_sides (t : (triangulation T).Tet) :
    (ChainMail.sides (triangulation T) t).map (side T) =
      Canon.ChainMail.blockSides T (tet T t) := by
  have hs : (triangulation T).sign t = T.sign (tet T t) := rfl
  rw [ChainMail.sides, Canon.ChainMail.blockSides, Canon.ChainMail.blockOrder, hs]
  split_ifs <;> rfl

/-- The tetrahedral tangle of a tetrahedron. -/
lemma map_block (t : (triangulation T).Tet) :
    (Canon.ChainMail.block (Coupon := Coupon) T ec (tet T t)).slices.map simpleEquiv =
      ChainMail.tetrahedronWord (triangulation T) (edgeColours T ec) t := by
  have h {a b : Fin 4} (h : a < b) := edgeColour_eq T ec t h
  have hs : (triangulation T).sign t = T.sign (tet T t) := rfl
  rw [ChainMail.tetrahedronWord, Canon.ChainMail.block, hs, h (show (0 : Fin 4) < 1 by decide),
    h (show (0 : Fin 4) < 2 by decide), h (show (0 : Fin 4) < 3 by decide),
    h (show (1 : Fin 4) < 2 by decide), h (show (1 : Fin 4) < 3 by decide),
    h (show (2 : Fin 4) < 3 by decide)]
  split_ifs
  · exact congrArg Subtype.val (TetrahedralTangle.slicedTangleEquiv_positiveBlock _ _ _ _ _ _)
  · exact congrArg Subtype.val (TetrahedralTangle.slicedTangleEquiv_negativeBlock _ _ _ _ _ _)

/-- The tetrahedral tangles side by side. -/
lemma map_blocks (ts : List (T.Simplex 3)) :
    (Canon.ChainMail.blocks (Coupon := Coupon) T ec ts).slices.map simpleEquiv =
      ChainMail.tetrahedraWord (triangulation T) (edgeColours T ec) (ts.map (tet T).symm) := by
  induction ts with
  | nil => rfl
  | cons τ ts ih =>
    obtain ⟨t, rfl⟩ := (tet T).surjective τ
    have h : ChainMail.sideEnds (triangulation T) (edgeColours T ec) =
        Canon.ChainMail.sideEnds T ec ∘ side T := funext (sideEnds_eq T ec)
    rw [Canon.ChainMail.blocks, Canon.SlicedTangle.slices_copy, Canon.SlicedTangle.tensor,
      Canon.SlicedTangle.slices_comp, List.map_append, map_slices_whiskerLeft,
      map_slices_whiskerRight, map_block, ih, whisker_nil, List.map_id, List.map_cons,
      Equiv.symm_apply_apply, ChainMail.tetrahedraWord, ← map_sides, List.flatMap_map, h]
    rfl

/-- The colours of the faces of the glued tetrahedra. -/
abbrev faceColours (f : (triangulation T).Face) : κ := dc (faceEquiv T f)

/-- The arcs and the circle of a triangle. -/
lemma map_triangleCaps (f : T.Simplex 2) :
    (Canon.ChainMail.triangleCaps (Coupon := Coupon) T ec dc f).slices.map simpleEquiv =
      ChainMail.faceWord (triangulation T) (edgeColours T ec) (faceColours T dc)
        ((side T).symm (f, true)) := by
  have h1 : ChainMail.sideEnds (triangulation T) (edgeColours T ec) ((side T).symm (f, true)) =
      Canon.ChainMail.sideEnds T ec (f, true) := by
    rw [sideEnds_eq, Equiv.apply_symm_apply]
  have h2 : ChainMail.sideEnds (triangulation T) (edgeColours T ec)
      ((triangulation T).partner ((side T).symm (f, true))) =
        Canon.ChainMail.sideEnds T ec (f, false) := by
    rw [sideEnds_eq, side_partner, Equiv.apply_symm_apply]
    rfl
  have h3 : faceColours T dc ((triangulation T).face ((side T).symm (f, true)).1
      ((side T).symm (f, true)).2) = dc f :=
    congrArg dc ((faceEquiv T).apply_symm_apply f)
  have h4 (s : List (TangleEnd κ)) (δ : κ) :
      (Canon.ChainMail.meridian (Coupon := Coupon) s δ).slices.map simpleEquiv =
        SlicedTangle.encirclingWord true s δ :=
    congrArg Subtype.val (Encircling.slicedTangleEquiv_meridian s δ)
  rw [ChainMail.faceWord, h1, h2, h3, Canon.ChainMail.triangleCaps, Canon.SlicedTangle.slices_copy]
  refine List.map_append.trans (congrArg₂ (· ++ ·) ((map_slices_whiskerRight _ _).trans ?_) rfl)
  rw [h4]

/-- The row of the two sides of each triangle. -/
lemma map_triangleSides (fs : List (T.Simplex 2)) :
    ((fs.map fun f => (side T).symm (f, true)).flatMap fun s => [s, (triangulation T).partner s]) =
      (fs.flatMap (Canon.ChainMail.triangleSides T)).map (side T).symm := by
  rw [List.flatMap_map, List.map_flatMap]
  refine congrArg (fun F => List.flatMap F fs) (funext fun f => ?_)
  simp [Canon.ChainMail.triangleSides]

/-- The arcs and circles of the triangles side by side. -/
lemma map_caps (fs : List (T.Simplex 2)) :
    (Canon.ChainMail.caps (Coupon := Coupon) T ec dc fs).slices.map simpleEquiv =
      ChainMail.facesWord (triangulation T) (edgeColours T ec) (faceColours T dc)
        (fs.map fun f => (side T).symm (f, true)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have h : (fs.flatMap (Canon.ChainMail.triangleSides T)).flatMap
        (Canon.ChainMail.sideEnds T ec) = (fs.map fun f => (side T).symm (f, true)).flatMap
          fun s => ChainMail.sideEnds (triangulation T) (edgeColours T ec) s ++
            ChainMail.sideEnds (triangulation T) (edgeColours T ec)
              ((triangulation T).partner s) := by
      have h' := congrArg (List.flatMap (ChainMail.sideEnds (triangulation T) (edgeColours T ec)))
        (map_triangleSides T fs)
      simpa [List.flatMap_assoc, List.flatMap_map, sideEnds_eq] using h'.symm
    rw [Canon.ChainMail.caps, Canon.SlicedTangle.slices_copy, Canon.SlicedTangle.tensor,
      Canon.SlicedTangle.slices_comp, List.map_append, map_slices_whiskerLeft,
      map_slices_whiskerRight, map_triangleCaps, ih, whisker_nil, List.map_id, List.map_cons,
      ChainMail.facesWord, h]

/-- The row of the sides of the tetrahedra. -/
lemma flatMap_sides (ts : List (T.Simplex 3)) :
    (ts.map (tet T).symm).flatMap (ChainMail.sides (triangulation T)) =
      (ts.flatMap (Canon.ChainMail.blockSides T)).map (side T).symm := by
  rw [List.flatMap_map, List.map_flatMap]
  refine congrArg (fun F => List.flatMap F ts) (funext fun τ => ?_)
  obtain ⟨t, rfl⟩ := (tet T).surjective τ
  rw [← map_sides, Equiv.symm_apply_apply, List.map_map, Equiv.symm_comp_self, List.map_id]

/-- **The chain mail of the proof** is an official chain mail of the glued tetrahedra. -/
theorem isChainMail_word :
    IsChainMail (triangulation T) (edgeColours T ec) (faceColours T dc)
      (slicedTangleEquiv (Canon.ChainMail.word (Coupon := Coupon) T ec dc)) := by
  have h := reflTransGen_map (side T).symm
    (ends' := ChainMail.sideEnds (triangulation T) (edgeColours T ec))
    (fun x => by rw [sideEnds_eq, Equiv.apply_symm_apply])
    (reflTransGen_sortBundles (Coupon := Coupon) _ _ (Canon.ChainMail.blockRow_perm_capRow T))
    (ChainMail.tetrahedraWord (triangulation T) (edgeColours T ec)
      ((Finset.univ : Finset (T.Simplex 3)).toList.map (tet T).symm))
  have h1 : (Canon.ChainMail.blockRow T).map (side T).symm = _ := (flatMap_sides T _).symm
  have h2 : (Canon.ChainMail.capRow T).map (side T).symm = _ := (map_triangleSides T _).symm
  rw [h1, h2, List.append_nil] at h
  refine ⟨_, _, _, (Finset.nodup_toList _).map (tet T).symm.injective,
    fun t => List.mem_map.2 ⟨tet T t, Finset.mem_toList.2 (Finset.mem_univ _),
      Equiv.symm_apply_apply _ _⟩,
    (Finset.nodup_toList _).map fun f f' h => (Prod.mk.inj ((side T).symm.injective h)).1,
    fun s => ?_, h, ?_⟩
  · rw [List.mem_map]
    refine Iff.trans ⟨?_, fun h => ⟨(side T s).1, Finset.mem_toList.2 (Finset.mem_univ _), ?_⟩⟩
      (side_snd_eq_true_iff T s)
    · rintro ⟨f, -, rfl⟩
      rw [Equiv.apply_symm_apply]
    · exact (side T).symm_apply_eq.2 (Prod.ext rfl h.symm)
  · rw [← map_blocks (Coupon := Coupon), ← map_caps (Coupon := Coupon), List.append_assoc,
      ← List.map_append, ← List.map_append]
    rfl

end Published3.Links.ChainMailWord

end
