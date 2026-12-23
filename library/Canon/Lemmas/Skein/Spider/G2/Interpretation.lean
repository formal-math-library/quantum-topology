/-
The interpretation of the G2 spider in representations of U_q(g_2).
-/
import Canon.Lemmas.Skein.Spider.G2.Realization
import Canon.Lemmas.Skein.Spider.G2.SingleRelations
import Canon.Skein.Spider.G2Spider

/-!
# The interpretation of the G2 spider

A combination of webs from nothing is realized by an invariant, so it acts by zero when its
coefficients at the paths of weight zero vanish.  This verifies the relations of the spider, and
the state model gives a functor to representations of `U_q(g_2)`.

* `Skein.G2.stateOp_relation`: the relations act by zero.
* `Skein.G2.interpretation`: the functor, a `SpiderFunctor`.
* `Skein.G2.wordCoord_map`: a combination of webs acts by the value of its morphism.
-/

open CategoryTheory MonoidalCategory QuantumGroup PresentedBicategory

namespace Skein.G2

open PlanarWebSignature

/-- The coefficient at a final state of a list of layers from nothing, turned `i` times. -/
def backRotated : ℕ → List singleSignature.Layer → List Label → List B2.Mono
  | 0, d, o => ((evalWith pieceBack d.reverse o).filter fun r => r.2 = []).map Prod.fst
  | i + 1, d, o => match o.getLast? with
    | some b => (backRotated i d (b :: o.dropLast)).map (turnWeight b * ·)
    | none => []

/-- The formal test that turned lists of layers cancel at a final state. -/
def cancelsAt (l : List (B2.Mono × ℕ × List singleSignature.Layer)) (o : List Label) : Bool :=
  B2.Mono.cancels (l.flatMap fun c => (backRotated c.2.1 c.2.2 o).map (c.1 * ·))

noncomputable section

variable {K : Type} [Field K] (q : Kˣ) [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The coefficients of turned lists of layers. -/
theorem stateOp_rotated_iterate (d : List singleSignature.Layer) {k : ℕ} (hk : 0 < k) : ∀ (i : ℕ)
    {o : List Label}, o.length = k →
    stateOp (model q).loc ((rotated k)^[i] (layerProd K d)) (Finsupp.single [] 1) o =
      ((backRotated i d o).map (B2.Mono.eval q)).sum
  | 0, o, _ => by
    rw [Function.iterate_zero_apply, stateOp_apply_back, Finsupp.sum_single_index (zero_mul _),
      one_mul, vec_apply, backRotated]
  | i + 1, o, ho => by
    obtain ⟨s, b, rfl⟩ : ∃ s b, o = s ++ [b] := by
      rcases List.eq_nil_or_concat o with rfl | ⟨s, b, rfl⟩
      · simp at ho; omega
      · exact ⟨s, b, by simp⟩
    rw [Function.iterate_succ_apply', stateOp_rotated_apply q k _ b (by simpa using ho),
      stateOp_rotated_iterate d hk i (by simpa using ho)]
    simp only [backRotated, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      List.dropLast_concat, List.map_map, Function.comp_def,
      B2.Mono.eval_mul q (qInt_two_ne_zero q)]
    rw [List.sum_map_mul_left]

/-- A combination of webs from nothing acts by zero when it cancels at the paths. -/
theorem stateOp_eq_zero_of_paths {k : ℕ} {m : singleSignature.Diagram K} (hk : 0 < k)
    (hm : m ∈ webSpan K [] (strands k)) (l : List (B2.Mono × ℕ × List singleSignature.Layer))
    (he : m = (l.map fun c => B2.Mono.eval q c.1 • (rotated k)^[c.2.1] (layerProd K c.2.2)).sum)
    (h : (pathList k).all (cancelsAt l) = true) :
    stateOp (model q).loc m (Finsupp.single [] 1) = 0 := by
  obtain ⟨φ, hφ⟩ := StrandRealization.exists_realizes (exists_realizes_piece q) hm
  have hone : (realization q).wordCoord (strands k) (φ.1 (1 : K)) =
      stateOp (model q).loc m (Finsupp.single [] 1) := hφ (1 : K)
  suffices h0 : φ = 0 by
    rw [← hone, h0]
    exact map_zero _
  refine (pathData q).eq_zero_of_paths hq.out φ fun s hs ht => ?_
  refine (congrArg (fun w : List Label →₀ K => w s) hone).trans ?_
  change stateOp (model q).loc m (Finsupp.single [] 1) s = 0
  rw [he]
  have hl : s.length = k := by
    simpa using ((mem_finalSegments q hs).1).symm
  have hc := B2.Mono.sum_eq_zero q (qInt_two_ne_zero q)
    (List.all_eq_true.1 h s (by simpa using mem_pathList q hs ht))
  rw [← hc]
  clear h hc he hone
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.map_cons, List.sum_cons, map_add, LinearMap.add_apply, Finsupp.add_apply, ih,
      List.flatMap_cons, List.map_append, List.sum_append, map_smul, LinearMap.smul_apply,
      Finsupp.smul_apply, stateOp_rotated_iterate q c.2.2 hk c.2.1 hl, smul_eq_mul, List.map_map,
      ← List.sum_map_mul_left]
    simp [Function.comp_def, B2.Mono.eval_mul q (qInt_two_ne_zero q)]

omit hq in
/-- Turning is linear. -/
theorem rotated_iterate_sub : ∀ (i : ℕ) (a b : singleSignature.Diagram K),
    (rotated 5)^[i] (a - b) = (rotated 5)^[i] a - (rotated 5)^[i] b
  | 0, _, _ => rfl
  | i + 1, a, b => by
    rw [Function.iterate_succ_apply', rotated_iterate_sub i, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    simp [rotated, map_sub, mul_sub, sub_mul]

/-- The relation of the five-sided face acts by zero. -/
theorem stateOp_pentagon
    (hm : layerProd K (polygonLayers 3) - ∑ i ∈ Finset.range 5,
      (rotated 5)^[i] (layerProd K fiveTreeLayers - layerProd K strandVertexLayers) ∈
        webSpan K [] (strands 5)) :
    stateOp (model q).loc (layerProd K (polygonLayers 3) - ∑ i ∈ Finset.range 5,
      (rotated 5)^[i] (layerProd K fiveTreeLayers - layerProd K strandVertexLayers))
      (Finsupp.single [] 1) = 0 := by
  refine stateOp_eq_zero_of_paths q (by omega) hm ((1, 0, polygonLayers 3) ::
    (List.range 5).flatMap fun i =>
      [(⟨-1, 0, 0⟩, i, fiveTreeLayers), (1, i, strandVertexLayers)]) ?_ (by decide +kernel)
  simp only [rotated_iterate_sub, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.flatMap_cons,
    List.flatMap_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Function.iterate_zero_apply, B2.Mono.eval_mk, B2.Mono.eval_one, zpow_zero, Units.val_one,
    mul_one, Int.cast_neg, Int.cast_one, one_smul, neg_smul, add_zero]
  abel

/-- A relation of the spider acts by zero. -/
theorem stateOp_relation {x y : List singleSignature.Colour} {m : singleSignature.Diagram K}
    (h : m ∈ singleRelations q x y) (hm : m ∈ webSpan K x y) {s : List Label}
    (hs : s ∈ (model q).states x) :
    stateOp (model q).loc m (Finsupp.single s 1) = 0 := by
  revert hm s
  refine singleRelations_induction (P := fun x y m => m ∈ webSpan K x y → ∀ {s : List Label},
    s ∈ (model q).states x → stateOp (model q).loc m (Finsupp.single s 1) = 0) h ?zero ?loop
    ?monogon ?bigon ?triangle ?square ?pentagon
  case zero => simp
  case loop =>
    intro hm s hs
    refine stateOp_eq_zero_of_terms q [(1, loopLayers), (⟨-1, 10, 0⟩, []), (⟨-1, 8, 0⟩, []),
      (⟨-1, 2, 0⟩, []), (⟨-1, 0, 0⟩, []), (⟨-1, -2, 0⟩, []), (⟨-1, -8, 0⟩, []),
      (⟨-1, -10, 0⟩, [])] ?_ (by decide +kernel) hs
    simp [B2.Mono.eval_mk, layerProd, power, add_smul, sub_eq_add_neg, neg_smul]
    abel
  case monogon =>
    intro hm s hs
    exact stateOp_eq_zero_of_terms q [(1, monogonLayers)] (by simp) (by decide +kernel) hs
  case bigon =>
    intro hm s hs
    refine stateOp_eq_zero_of_terms q [(1, bigonLayers), (⟨1, 6, 0⟩, []), (⟨1, 4, 0⟩, []),
      (⟨1, 2, 0⟩, []), (⟨1, -2, 0⟩, []), (⟨1, -4, 0⟩, []), (⟨1, -6, 0⟩, [])] ?_
      (by decide +kernel) hs
    simp [B2.Mono.eval_mk, layerProd, power, add_smul, add_assoc]
  case triangle =>
    intro hm s hs
    obtain rfl := List.length_eq_zero_iff.1 ((mem_states_iff q).1 hs)
    refine stateOp_eq_zero_of_paths q (by omega) hm [(1, 0, polygonLayers 1),
      (⟨-1, 4, 0⟩, 0, [between 0 (.vertex ()) 0]), (⟨-1, 0, 0⟩, 0, [between 0 (.vertex ()) 0]),
      (⟨-1, -4, 0⟩, 0, [between 0 (.vertex ()) 0])] ?_ (by decide +kernel)
    simp [B2.Mono.eval_mk, power, add_smul, sub_eq_add_neg]
    abel
  case square =>
    intro hm s hs
    obtain rfl := List.length_eq_zero_iff.1 ((mem_states_iff q).1 hs)
    refine stateOp_eq_zero_of_paths q (by omega) hm [(1, 0, polygonLayers 2),
      (⟨1, 2, 0⟩, 0, treeLayers), (⟨1, -2, 0⟩, 0, treeLayers),
      (⟨1, 2, 0⟩, 1, treeLayers), (⟨1, -2, 0⟩, 1, treeLayers),
      (⟨-1, 2, 0⟩, 0, [between 0 (.cup ()) 0, between 2 (.cup ()) 0]),
      (⟨-1, 0, 0⟩, 0, [between 0 (.cup ()) 0, between 2 (.cup ()) 0]),
      (⟨-1, -2, 0⟩, 0, [between 0 (.cup ()) 0, between 2 (.cup ()) 0]),
      (⟨-1, 2, 0⟩, 0, [between 0 (.cup ()) 0, between 1 (.cup ()) 1]),
      (⟨-1, 0, 0⟩, 0, [between 0 (.cup ()) 0, between 1 (.cup ()) 1]),
      (⟨-1, -2, 0⟩, 0, [between 0 (.cup ()) 0, between 1 (.cup ()) 1])] ?_ (by decide +kernel)
    simp [B2.Mono.eval_mk, power, add_smul, smul_add, sub_eq_add_neg]
    abel
  case pentagon =>
    intro hm s hs
    obtain rfl := List.length_eq_zero_iff.1 ((mem_states_iff q).1 hs)
    exact stateOp_pentagon q hm

/-- What vanishes in the spider acts by zero. -/
theorem stateOp_ideal {x y : List singleSignature.Colour} {m : singleSignature.Diagram K}
    (hm : m ∈ ideal K (fun _ _ => ()) (fun _ => ()) Piece.dom Piece.cod
      (PlanarWebCategory.allRelations (singleRelations q)) () x y)
    {w : List Label →₀ K} (hw : w ∈ Finsupp.supported K K ((model q).states x)) :
    stateOp (model q).loc m w = 0 := by
  refine (model q).stateOp_eq_zero ?_ hm hw
  rintro _ a b ρ (⟨d, d', h, rfl⟩ | h) hρ s hs
  · rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact stateOp_isotopyMove q h hs
  · exact stateOp_relation q h hρ hs

/-- The functor of the state model. -/
def interpretationFunctor :
    Spider q ⥤ Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeG2)) :=
  StrandRealization.functor (R := realization q) (rel := singleRelations q)
    (exists_realizes_piece q) fun hm _ hw => stateOp_ideal q hm hw

instance : (interpretationFunctor q).Monoidal :=
  StrandRealization.functorMonoidal ..

instance : (interpretationFunctor q).Linear K :=
  StrandRealization.functor_linear ..

/-- A combination of webs acts by the value of its morphism. -/
theorem wordCoord_map {X Y : Spider q} {m : singleSignature.Diagram K}
    (hm : m ∈ webSpan K X.word Y.word) (a : (tensorWord (fun _ => G2Fundamental.V q) X.word).V) :
    (realization q).wordCoord Y.word
        (((interpretationFunctor q).map (PlanarWebCategory.homMk m hm)).1 a) =
      stateOp (model q).loc m ((realization q).wordCoord X.word a) :=
  StrandRealization.realizes_map (R := realization q)
    (exists_realizes_piece q) (fun hm _ hw => stateOp_ideal q hm hw) hm a

/-- The interpretation does not kill the vertex. -/
theorem map_vertex_ne_zero :
    (interpretationFunctor q).map (PlanarWebCategory.vertex (singleRelations q) ()) ≠ 0 := by
  intro h
  have hm : (layer K [] (.vertex ()) [] : singleSignature.Diagram K) ∈
      webSpan K (S := singleSignature) [] (singleSignature.legs ()) :=
    ι_mem_cells ⟨rfl, rfl, by simp [Piece.dom], by simp [isDiag_nil_iff, Piece.cod]⟩
  have e : PlanarWebCategory.vertex (singleRelations q) () =
      PlanarWebCategory.homMk (s := (⟨[]⟩ : Spider q)) (t := ⟨singleSignature.legs ()⟩) _ hm := by
    rw [PlanarWebCategory.vertex, PlanarWebCategory.eqToHom_eq_homMk]
    exact Hom₂.mk_congr (mul_one _)
  have h' := wordCoord_map q (X := ⟨[]⟩) (Y := ⟨singleSignature.legs ()⟩) hm (1 : K)
  rw [← e, h] at h'
  change (realization q).wordCoord (singleSignature.legs ()) 0 =
    stateOp (model q).loc (layer K [] (.vertex ()) []) (Finsupp.single [] 1) at h'
  rw [map_zero, stateOp_piece] at h'
  have h'' := congrArg (fun v : List Label →₀ K => v [6, 3, 0]) h'
  simp [vec_apply, pieceList, vertexList, B2.Mono.eval_mk] at h''
  exact qInt_two_ne_zero q h''.symm

/-- The interpretation of the spider. -/
def interpretation : SpiderFunctor q singleSignature where
  functor := interpretationFunctor q
  additive := StrandRealization.functor_additive ..
  strandIso c := ρ_ (G2Fundamental.V q)
  map_vertex_ne_zero := map_vertex_ne_zero q

end

end Skein.G2
