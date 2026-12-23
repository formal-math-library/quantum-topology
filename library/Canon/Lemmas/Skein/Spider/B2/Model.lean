/-
The state model of the B2 spider.
-/
import Canon.Lemmas.Skein.Spider.B2.Action

/-!
# The state model of the B2 spider

Cups, caps and vertices are read as invariant tensors of the two fundamental modules of
`U_q(sp_4)`, normalised so that the bigon relation holds.  All relations of the spider and the
equivariance of the pieces are checked by evaluating finite state sums.

* `Skein.B2.pieceList`, `Skein.B2.model`: the model.
* `Skein.B2.evalMono`, `Skein.B2.stateOp_layerProd`: evaluation of lists of layers.
* `Skein.B2.stateOp_ideal`: what vanishes in the spider acts by zero.
* `Skein.B2.interpretation`: the functor to representations, a `SpiderFunctor`.
-/

open CategoryTheory MonoidalCategory QuantumGroup PresentedBicategory

namespace Skein.B2

open PlanarWebSignature

/-- The states of a cup of a colour, with their weights. -/
def cupList : Strand → List (Mono × List Label)
  | .single => [(⟨1, -2, 0⟩, [3, 0]), (⟨-1, 2, 0⟩, [0, 3]), (⟨1, 1, 0⟩, [1, 2]),
      (⟨-1, -1, 0⟩, [2, 1])]
  | .double => [(⟨1, -4, 1⟩, [8, 4]), (⟨1, 2, 1⟩, [4, 8]), (⟨-1, 0, 1⟩, [5, 7]), (1, [6, 6]),
      (⟨-1, -2, 1⟩, [7, 5])]

/-- The weight of a cap on two labels. -/
def capList : Strand → List Label → List (Mono × List Label)
  | .single, [0, 3] => [(⟨1, 2, 0⟩, [])]
  | .single, [3, 0] => [(⟨-1, -2, 0⟩, [])]
  | .single, [2, 1] => [(⟨1, -1, 0⟩, [])]
  | .single, [1, 2] => [(⟨-1, 1, 0⟩, [])]
  | .double, [4, 8] => [(⟨1, 4, -1⟩, [])]
  | .double, [8, 4] => [(⟨1, -2, -1⟩, [])]
  | .double, [7, 5] => [(⟨-1, 0, -1⟩, [])]
  | .double, [6, 6] => [(1, [])]
  | .double, [5, 7] => [(⟨-1, 2, -1⟩, [])]
  | _, _ => []

/-- The invariant tensor of the vertex with the legs `1, 1, 2`. -/
def vertexBase : List (Mono × List Label) :=
  [(⟨1, -4, 1⟩, [3, 2, 4]), (⟨-1, 3, 1⟩, [0, 1, 8]), (⟨1, 1, 1⟩, [0, 2, 7]),
    (⟨-1, 0, 0⟩, [0, 3, 6]), (⟨1, 2, 1⟩, [1, 0, 8]), (⟨-1, 1, 0⟩, [1, 2, 6]),
    (⟨1, -1, 1⟩, [1, 3, 5]), (⟨-1, 0, 1⟩, [2, 0, 7]), (⟨1, -1, 0⟩, [2, 1, 6]),
    (⟨-1, -3, 1⟩, [2, 3, 4]), (1, [3, 0, 6]), (⟨-1, -2, 1⟩, [3, 1, 5])]

/-- The factor collected when a leg with this label is turned from the first place to the
last. -/
def turnFactor : Label → Mono :=
  ![⟨-1, -4, 0⟩, ⟨-1, -2, 0⟩, ⟨-1, 2, 0⟩, ⟨-1, 4, 0⟩,
    ⟨1, -6, 0⟩, ⟨1, -2, 0⟩, 1, ⟨1, 2, 0⟩, ⟨1, 6, 0⟩]

/-- A list of states with the first leg turned to the last place. -/
def turnList (l : List (Mono × List Label)) : List (Mono × List Label) :=
  l.map fun p => match p.2 with
    | a :: s => (turnFactor a * p.1, s ++ [a])
    | [] => p

/-- The weighted states that a piece makes of a state of its lower word. -/
def pieceList : signature.Piece → List Label → List (Mono × List Label)
  | .cup c, [] => cupList c
  | .cap c, s => capList c s
  | .vertex i, [] => turnList^[i.val] vertexBase
  | _, _ => []

/-- The weighted states that a list of layers makes of a state. -/
def evalMono : List signature.Layer → List Label → List (Mono × List Label)
  | [], s => [(1, s)]
  | x :: d, s =>
      if x.1.length + x.2.2.length ≤ s.length then
        (pieceList x.2.1 ((s.drop x.1.length).take (s.length - x.2.2.length - x.1.length))).flatMap
          fun p => (evalMono d (s.take x.1.length ++ p.2 ++ s.drop (s.length - x.2.2.length))).map
            fun r => (p.1 * r.1, r.2)
      else []

/-- The lists of the labels allowed on a word. -/
def stateList : List Strand → List (List Label)
  | [] => [[]]
  | c :: x => ((List.finRange 9).filter fun a => decide (Allowed c a)).flatMap fun a =>
      (stateList x).map (a :: ·)

/-- Every state of a word is listed. -/
theorem mem_stateList : ∀ {x : List Strand} {s : List Label}, List.Forall₂ Allowed x s →
    s ∈ stateList x
  | [], _, .nil => List.mem_singleton.2 rfl
  | _ :: _, _, .cons h h' => List.mem_flatMap.2 ⟨_, List.mem_filter.2 ⟨List.mem_finRange _,
      decide_eq_true h⟩, List.mem_map.2 ⟨_, mem_stateList h', rfl⟩⟩

/-- The pieces. -/
def allPieces : List signature.Piece :=
  [.cup .single, .cup .double, .cap .single, .cap .double, .vertex 0, .vertex 1, .vertex 2]

/-- Every piece is listed. -/
theorem mem_allPieces (p : signature.Piece) : p ∈ allPieces := by
  rcases p with (_ | _) | (_ | _) | i <;>
    first | (fin_cases i <;> simp [allPieces]) | simp [allPieces]

/-- The formal test that a weighted list of states vanishes. -/
def vanishes (l : List (Mono × List Label)) : Bool :=
  l.all fun p => Mono.cancels ((l.filter fun r => r.2 = p.2).map Prod.fst)

noncomputable section

variable {K : Type} [Field K] (q : Kˣ)

/-- The pieces send states to states. -/
theorem pieceList_forall₂ (p : signature.Piece) {t : List Label}
    (ht : List.Forall₂ Allowed (Piece.dom (S := signature) p) t) :
    ∀ r ∈ pieceList p t, List.Forall₂ Allowed (Piece.cod (S := signature) p) r.2 := by
  have h : ∀ p ∈ allPieces, ∀ t ∈ stateList (Piece.dom (S := signature) p),
      ∀ r ∈ pieceList p t, r.2 ∈ stateList (Piece.cod (S := signature) p) := by decide +kernel
  have h' : ∀ (x : List Strand) (s : List Label), s ∈ stateList x → List.Forall₂ Allowed x s := by
    intro x
    induction x with
    | nil => simp [stateList]
    | cons c x ih =>
      intro s hs
      obtain ⟨a, ha, hs⟩ := List.mem_flatMap.1 hs
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hs
      exact .cons (of_decide_eq_true (List.mem_filter.1 ha).2) (ih u hu)
  exact fun r hr => h' _ _ (h p (mem_allPieces p) t (mem_stateList ht) r hr)

/-- The state model. -/
def model : StrandModel K (Piece.dom (S := signature)) (Piece.cod (S := signature)) Label where
  ok := Allowed
  loc := StateSum.locOf fun p t => (pieceList p t).map fun r => (Mono.eval q r.1, r.2)
  loc_mem p t ht := by
    have key := pieceList_forall₂ p ht
    simp only [StateSum.locOf]
    generalize pieceList p t = l at key ⊢
    induction l with
    | nil => simp [StateSum.toFinsupp]
    | cons r l ih =>
      simp only [List.map_cons, StateSum.toFinsupp, List.sum_cons] at ih ⊢
      exact add_mem (Finsupp.single_mem_supported K _ (key r List.mem_cons_self))
        (ih fun r hr => key r (List.mem_cons_of_mem _ hr))

/-- The states of a word of the model. -/
theorem mem_stateList_of_mem {x : List Strand} {s : List Label} (h : s ∈ (model q).states x) :
    s ∈ stateList x :=
  mem_stateList h

variable [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The operator of a list of layers is its evaluation. -/
theorem stateOp_layerProd (d : List signature.Layer) (s : List Label) :
    stateOp (model q).loc (layerProd K d) (Finsupp.single s 1) = Mono.vec q (evalMono d s) := by
  refine (StateSum.stateOp_prod _ d s).trans (congrArg StateSum.toFinsupp ?_)
  induction d generalizing s with
  | nil => simp [StateSum.evalLayers, evalMono]
  | cons x d ih =>
    simp only [StateSum.evalLayers, evalMono]
    split
    · simp [List.map_flatMap, List.flatMap_map, ih, Function.comp_def,
        Mono.eval_mul q (qInt_two_ne_zero q)]
    · rfl

/-- The combination of a list of terms. -/
theorem stateOp_terms (d : List (Mono × List signature.Layer)) (s : List Label) :
    stateOp (model q).loc ((d.map fun c => Mono.eval q c.1 • layerProd K c.2).sum)
        (Finsupp.single s 1) =
      Mono.vec q (d.flatMap fun c => (evalMono c.2 s).map fun r => (c.1 * r.1, r.2)) := by
  induction d with
  | nil => simp
  | cons c d ih =>
    rw [List.map_cons, List.sum_cons, map_add, LinearMap.add_apply, ih, map_smul,
      LinearMap.smul_apply, stateOp_layerProd, List.flatMap_cons, Mono.vec_append,
      Mono.vec_map_mul q (qInt_two_ne_zero q)]

/-- A combination of terms that passes the test acts by zero. -/
theorem stateOp_eq_zero_of_terms {m : signature.Diagram K}
    (d : List (Mono × List signature.Layer))
    (hm : m = (d.map fun c => Mono.eval q c.1 • layerProd K c.2).sum) {x : List Strand}
    (h : ((stateList x).all fun s => vanishes
      (d.flatMap fun c => (evalMono c.2 s).map fun r => (c.1 * r.1, r.2))) = true)
    {s : List Label} (hs : s ∈ (model q).states x) :
    stateOp (model q).loc m (Finsupp.single s 1) = 0 := by
  rw [hm, stateOp_terms]
  exact Mono.vec_eq_zero q (qInt_two_ne_zero q)
    (List.all_eq_true.1 h s (mem_stateList_of_mem q hs))

/-- A difference of two lists of layers that passes the test acts by zero. -/
theorem stateOp_eq_of_check {x : List Strand} (a b : List signature.Layer)
    (h : ((stateList x).all fun s => vanishes
      ([((1 : Mono), a), (⟨-1, 0, 0⟩, b)].flatMap fun c =>
        (evalMono c.2 s).map fun r => (c.1 * r.1, r.2))) = true)
    {s : List Label} (hs : s ∈ (model q).states x) :
    stateOp (model q).loc (layerProd K a) (Finsupp.single s 1) =
      stateOp (model q).loc (layerProd K b) (Finsupp.single s 1) := by
  have := stateOp_eq_zero_of_terms q (m := layerProd K a - layerProd K b)
    [((1 : Mono), a), (⟨-1, 0, 0⟩, b)] (by simp [Mono.eval_mk, sub_eq_add_neg]) h hs
  rwa [map_sub, LinearMap.sub_apply, sub_eq_zero] at this

/-- The two sides of a move of isotopy have the same operator. -/
theorem stateOp_isotopyMove {x y : List signature.Colour} {a b : List signature.Layer}
    (h : signature.IsotopyMove x y a b) {s : List Label} (hs : s ∈ (model q).states x) :
    stateOp (model q).loc (layerProd K a) (Finsupp.single s 1) =
      stateOp (model q).loc (layerProd K b) (Finsupp.single s 1) := by
  cases h with
  | exchange l p m p' r =>
    have h := (model q).stateOp_exch (act := fun _ _ => ()) (reg := fun _ => ()) (a := ())
      (y := l ++ p.cod ++ m ++ p'.cod ++ r)
      (ρ := FreeAlgebra.ι K (l, p, m ++ p'.dom ++ r) * FreeAlgebra.ι K (l ++ p.cod ++ m, p', r) -
        FreeAlgebra.ι K (l ++ p.dom ++ m, p', r) * FreeAlgebra.ι K (l, p, m ++ p'.cod ++ r))
      ⟨l, p, m, p', r, by simp [isDiag_cons_iff, isDiag_nil_iff],
        by simp [isDiag_cons_iff, isDiag_nil_iff], rfl⟩ hs
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h
    simpa [layerProd] using h
  | zigzagLeft c => cases c <;> exact stateOp_eq_of_check q _ _ (by decide +kernel) hs
  | zigzagRight c => cases c <;> exact stateOp_eq_of_check q _ _ (by decide +kernel) hs
  | turn v c t hv =>
    fin_cases v <;> obtain ⟨rfl, rfl⟩ := List.cons.inj hv.symm <;>
      exact stateOp_eq_of_check q _ _ (by decide +kernel) hs

/-- A relation of the spider acts by zero. -/
theorem stateOp_relation {x y : List Strand} {m : signature.Diagram K}
    (h : Relation q x y m) {s : List Label} (hs : s ∈ (model q).states x) :
    stateOp (model q).loc m (Finsupp.single s 1) = 0 := by
  cases h with
  | singleLoop =>
    refine stateOp_eq_zero_of_terms q [(1, [([], .cup .single, []), ([], .cap .single, [])]),
      (⟨1, 4, 0⟩, []), (⟨1, 2, 0⟩, []), (⟨1, -2, 0⟩, []), (⟨1, -4, 0⟩, [])] ?_
      (by decide +kernel) hs
    simp [Mono.eval_mk, layer, layerProd, add_smul, add_assoc]
  | doubleLoop =>
    refine stateOp_eq_zero_of_terms q [(1, [([], .cup .double, []), ([], .cap .double, [])]),
      (⟨-1, 6, 0⟩, []), (⟨-1, 2, 0⟩, []), (⟨-1, 0, 0⟩, []), (⟨-1, -2, 0⟩, []), (⟨-1, -6, 0⟩, [])]
      ?_ (by decide +kernel) hs
    simp [Mono.eval_mk, layer, layerProd, add_smul, sub_eq_add_neg]
    abel
  | lollipop =>
    exact stateOp_eq_zero_of_terms q [(1, lollipopLayers)] (by simp) (by decide +kernel) hs
  | bigon =>
    refine stateOp_eq_zero_of_terms q [(1, bigonLayers), (⟨1, 0, 2⟩, [])] ?_ (by decide +kernel) hs
    simp [Mono.eval_mk, layerProd, sq]
  | triangle =>
    exact stateOp_eq_zero_of_terms q [(1, triangleLayers)] (by simp) (by decide +kernel) hs
  | flip =>
    refine stateOp_eq_zero_of_terms q
      [(1, ([], .cup .single, []) :: whiskLayers [Strand.single] [Strand.single] hLayers ++
          [([], .cap .single, [.single, .single, .single, .single])]),
        (⟨-1, 0, 0⟩,
          ([], .cup .single, []) :: whiskLayers [Strand.single] [Strand.single] aLayers ++
          [([], .cap .single, [.single, .single, .single, .single])]),
        (⟨-1, 0, 0⟩, hLayers), (1, aLayers)] ?_ (by decide +kernel) hs
    simp [Mono.eval_mk, rotated, crossWeb, layerProd, whiskLayers, hLayers, aLayers, layer,
      map_sub, mul_sub, sub_mul, mul_assoc]
    abel

/-- What vanishes in the spider acts by zero. -/
theorem stateOp_ideal {x y : List Strand} {m : signature.Diagram K}
    (hm : m ∈ ideal K (fun _ _ => ()) (fun _ => ()) Piece.dom Piece.cod
      (PlanarWebCategory.allRelations (relations q)) () x y)
    {w : List Label →₀ K} (hw : w ∈ Finsupp.supported K K ((model q).states x)) :
    stateOp (model q).loc m w = 0 := by
  refine (model q).stateOp_eq_zero ?_ hm hw
  rintro _ a b ρ (⟨d, d', h, rfl⟩ | h) hρ s hs
  · rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact stateOp_isotopyMove q h hs
  · exact stateOp_relation q h hs

/-- The formal test that a piece commutes with a generator on a state. -/
def commutesAt (p : signature.Piece) (g : Gen) (s : List Label) : Bool :=
  vanishes (((pieceList p s).flatMap fun r => (g.act r.2).map fun o => (r.1 * o.1, o.2)) ++
    ((g.act s).flatMap fun r => (pieceList p r.2).map fun o => (⟨-1, 0, 0⟩ * (r.1 * o.1), o.2)))

/-- The combination of a list pushed through lists. -/
theorem vec_flatMap (f : List Label → List (Mono × List Label)) (l : List (Mono × List Label)) :
    Mono.vec q (l.flatMap fun r => (f r.2).map fun o => (r.1 * o.1, o.2)) =
      Finsupp.linearCombination K (fun s => Mono.vec q (f s)) (Mono.vec q l) := by
  induction l with
  | nil => simp
  | cons r l ih =>
    obtain ⟨n, t⟩ := r
    rw [List.flatMap_cons, Mono.vec_append, ih, Mono.vec_cons, map_add,
      Finsupp.linearCombination_single, Mono.vec_map_mul q (qInt_two_ne_zero q)]

/-- Every piece is a morphism of tensor words. -/
theorem exists_realizes_piece (p : signature.Piece) :
    ∃ φ : tensorWord (strandModelRealization q (model q) rfl).obj p.dom ⟶
        tensorWord (strandModelRealization q (model q) rfl).obj p.cod,
      (strandModelRealization q (model q) rfl).Realizes (layer K [] p []) φ := by
  have hcheck : ∀ p ∈ allPieces, ∀ g ∈ Gen.all, ∀ s ∈ stateList (Piece.dom (S := signature) p),
      commutesAt p g s = true := by decide +kernel
  have hL : ∀ t, stateOp (model q).loc (layer K [] p []) (Finsupp.single t 1) =
      Mono.vec q (pieceList p t) := fun t => by
    rw [show (layer K [] p [] : signature.Diagram K) = layerProd K [([], p, [])] by
      simp [layer, layerProd], stateOp_layerProd]
    refine congrArg (Mono.vec q) ?_
    have e : ∀ m : Mono, m * 1 = m := fun m => by
      change Mono.mk (m.c * 1) (m.a + 0) (m.b + 0) = m
      simp
    simp [evalMono, e]
  refine exists_hom_of_commutes q rfl (stateOp (model q).loc (layer K [] p []))
    (fun w hw => (model q).stateOp_mem
      (show layer K [] p [] ∈ webSpan K p.dom p.cod from
        ι_mem_cells ⟨rfl, rfl, by simp, by simp [isDiag_nil_iff]⟩) hw)
    (fun g s hs => ?_)
  have h := Mono.vec_eq_zero q (qInt_two_ne_zero q)
    (hcheck p (mem_allPieces p) g (Gen.mem_all g) s (mem_stateList_of_mem q hs))
  have hv : ∀ (l : List (Mono × List Label)), Mono.vec q (l.flatMap fun r =>
      (pieceList p r.2).map fun o => ((⟨-1, 0, 0⟩ : Mono) * (r.1 * o.1), o.2)) =
        -Mono.vec q (l.flatMap fun r => (pieceList p r.2).map fun o => (r.1 * o.1, o.2)) := by
    intro l
    rw [show (l.flatMap fun r => (pieceList p r.2).map fun o =>
        ((⟨-1, 0, 0⟩ : Mono) * (r.1 * o.1), o.2)) =
        (l.flatMap fun r => (pieceList p r.2).map fun o => (r.1 * o.1, o.2)).map
          fun o => ((⟨-1, 0, 0⟩ : Mono) * o.1, o.2) by simp [List.map_flatMap, Function.comp_def],
      Mono.vec_map_mul q (qInt_two_ne_zero q)]
    simp [Mono.eval_mk]
  rw [Mono.vec_append, hv, vec_flatMap, vec_flatMap, ← sub_eq_add_neg, sub_eq_zero] at h
  rw [actOp_single, hL]
  refine h.trans ?_
  induction Mono.vec (K := K) q (g.act s) using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' => rw [map_add, map_add, hf, hf']
  | single t c => rw [← Finsupp.smul_single_one, map_smul, map_smul]; simp [hL]

/-- The interpretation of B2 webs in representations of `U_q(sp_4)`. -/
def interpretationFunctor :
    Spider q ⥤ Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeB2)) :=
  StrandRealization.functor (R := strandModelRealization q (model q) rfl) (rel := relations q)
    (exists_realizes_piece q) fun hm _ hw => stateOp_ideal q hm hw

instance : (interpretationFunctor q).Monoidal :=
  StrandRealization.functorMonoidal ..

instance : (interpretationFunctor q).Linear K :=
  StrandRealization.functor_linear ..

/-- A combination of webs acts by the value of its morphism. -/
theorem wordCoord_map {X Y : Spider q} {m : signature.Diagram K}
    (hm : m ∈ webSpan K X.word Y.word) (a : (tensorWord (strandRep q) X.word).V) :
    (strandModelRealization q (model q) rfl).wordCoord Y.word
        (((interpretationFunctor q).map (PlanarWebCategory.homMk m hm)).1 a) =
      stateOp (model q).loc m ((strandModelRealization q (model q) rfl).wordCoord X.word a) :=
  StrandRealization.realizes_map (R := strandModelRealization q (model q) rfl)
    (exists_realizes_piece q) (fun hm _ hw => stateOp_ideal q hm hw) hm a

/-- The interpretation does not kill the vertices. -/
theorem map_vertex_ne_zero (i : signature.Vertex) :
    (interpretationFunctor q).map (PlanarWebCategory.vertex (relations q) i) ≠ 0 := by
  intro h
  have hm : (layer K [] (.vertex i) [] : signature.Diagram K) ∈
      webSpan K (S := signature) [] (signature.legs i) :=
    ι_mem_cells ⟨rfl, rfl, by simp [Piece.dom], by simp [isDiag_nil_iff, Piece.cod]⟩
  have e : PlanarWebCategory.vertex (relations q) i =
      PlanarWebCategory.homMk (s := (⟨[]⟩ : Spider q)) (t := ⟨signature.legs i⟩) _ hm := by
    rw [PlanarWebCategory.vertex, PlanarWebCategory.eqToHom_eq_homMk]
    exact Hom₂.mk_congr (mul_one _)
  have h' := wordCoord_map q (X := ⟨[]⟩) (Y := ⟨signature.legs i⟩) hm (1 : K)
  rw [← e, h] at h'
  change (strandModelRealization q (model q) rfl).wordCoord (signature.legs i) 0 =
    stateOp (model q).loc (layer K [] (.vertex i) []) (Finsupp.single [] 1) at h'
  rw [map_zero, show (layer K [] (.vertex i) [] : signature.Diagram K) =
    layerProd K [([], .vertex i, [])] by simp [layer, layerProd], stateOp_layerProd] at h'
  have hq0 : ∀ n : ℤ, ((q ^ n : Kˣ) : K) ≠ 0 := fun n => Units.ne_zero _
  have h2 := qInt_two_ne_zero q
  have h'' := congrArg (fun v : List Label →₀ K => v
    (![[3, 2, 4], [2, 4, 3], [4, 3, 2]] i)) h'
  fin_cases i <;>
    simp [evalMono, pieceList, turnList, turnFactor, vertexBase, Mono.vec, StateSum.toFinsupp,
      Mono.eval_mul q h2, Mono.eval_mk, h2] at h''

/-- The interpretation of the spider. -/
def interpretation : SpiderFunctor q where
  functor := interpretationFunctor q
  additive := StrandRealization.functor_additive ..
  strandIso c := ρ_ (strandRep q c)
  map_vertex_ne_zero := map_vertex_ne_zero q

end

end Skein.B2
