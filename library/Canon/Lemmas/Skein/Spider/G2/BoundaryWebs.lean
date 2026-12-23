/-
Basis webs of the G2 spider that may end in double strands.
-/
import Canon.Lemmas.WebCategory.SignatureMap
import Canon.Lemmas.WebCategory.Vanishing
import Canon.Skein.Spider.G2Web
import Mathlib.Data.ZMod.Basic

/-!
# Formal angles on webs with double ends

A corner between two single strands has exterior angle one sixth of a full turn at a vertex of
three single strands and two sixths at a vertex with a double strand outside.  A web on both
kinds of strands is then non-elliptic when it has no internal double edge, no loop and no face of
less than a full turn.  On webs of single strands this is `Skein.G2.IsNonElliptic`; the pentagon
with one double leg is an example with a double end.

* `Skein.G2.BoundaryWebs.IsNonEllipticWeb`: the notion on both kinds of strands.
* `Skein.G2.BoundaryWebs.isNonElliptic_iff`: it restricts to `Skein.G2.IsNonElliptic`.
* `Skein.G2.BoundaryWebs.flatPentagon_isNonEllipticWeb`: the flat pentagon is non-elliptic.
-/

open PresentedBicategory

namespace Skein.G2.BoundaryWebs

open PlanarWebSignature

/-- Webs of single strands among all webs. -/
abbrev embedMap : SignatureMap singleSignature signature where
  colour _ := Strand.single
  vertex _ := none
  colour_dual _ := rfl
  legs_vertex _ := rfl
  turn_vertex _ := rfl

/-- All strands read as single ones. -/
abbrev forgetMap : SignatureMap signature singleSignature where
  colour _ := ()
  vertex _ := ()
  colour_dual _ := rfl
  legs_vertex v := by revert v; decide
  turn_vertex _ := rfl

/-- The vertex of a corner whose outer leg has the colour `c` and is read in the place `i`. -/
def cornerVertex (i : Fin 3) : Strand → signature.Vertex
  | Strand.single => none
  | Strand.double => some i

/-- The exterior angle of a face in sixths of a full turn, from the colours of the outer legs at
its corners. -/
def exteriorAngle (w : List Strand) : ℕ :=
  (w.map fun c => if c = Strand.double then 2 else 1).sum

/-- The middle corners of a face inserted from left to right, and the final cap. -/
def middleLayers (last : Strand) : List Strand → List Strand → List signature.Layer
  | acc, [] => [(acc, .cap Strand.single, [last])]
  | acc, c :: cs =>
      (acc ++ [Strand.single], .vertex (cornerVertex 1 c), [Strand.single, last]) ::
        (acc, .cap Strand.single, [c, Strand.single, Strand.single, last]) ::
          middleLayers last (acc ++ [c]) cs

/-- A face with single sides and at least two corners, with the colours of its outer legs. -/
def faceLayers (first : Strand) (mids : List Strand) (last : Strand) : List signature.Layer :=
  ([], .vertex (cornerVertex 2 first), []) ::
    ([first, Strand.single, Strand.single], .vertex (cornerVertex 0 last), []) ::
      ([first, Strand.single], .cap Strand.single, [Strand.single, last]) ::
        middleLayers last [first] mids

/-- The middle layers fit together. -/
theorem middleLayers_isWeb (last : Strand) : ∀ (mids acc : List Strand),
    signature.IsWeb (acc ++ [Strand.single, Strand.single, last]) (acc ++ mids ++ [last])
      (middleLayers last acc mids)
  | [], acc => by simp [middleLayers, IsWeb, isDiag_cons_iff, isDiag_nil_iff, Piece.dom, Piece.cod]
  | c :: cs, acc => by
    have h := middleLayers_isWeb last cs (acc ++ [c])
    cases c <;>
      simpa [middleLayers, IsWeb, isDiag_cons_iff, Piece.dom, Piece.cod, cornerVertex] using h

/-- A face is a web. -/
theorem faceLayers_isWeb (first : Strand) (mids : List Strand) (last : Strand) :
    signature.IsWeb [] (first :: mids ++ [last]) (faceLayers first mids last) := by
  have h := middleLayers_isWeb last mids [first]
  cases first <;> cases last <;>
    simpa [faceLayers, IsWeb, isDiag_cons_iff, Piece.dom, Piece.cod, cornerVertex] using h

/-- A monogon at a vertex with a double leg. -/
def doubleMonogonLayers : List signature.Layer :=
  [([], .vertex (some 0), []), ([], .cap Strand.single, [Strand.double])]

/-- The monogon with a double leg is a web. -/
theorem doubleMonogon_isWeb : signature.IsWeb [] [Strand.double] doubleMonogonLayers := by
  repeat' constructor

/-- An upright double edge between two vertices is a web. -/
theorem doubleEdge_isWeb :
    signature.IsWeb (singleWord (strands 2)) (singleWord (strands 2)) doubleEdgeLayers := by
  repeat' constructor

/-- A loop of a double strand is a web. -/
theorem doubleLoop_isWeb : signature.IsWeb [] [] doubleLoopLayers := by
  repeat' constructor

/-- A web on both kinds of strands is non-elliptic when no web in its class has a double edge
between two vertices, a loop, or a face with exterior angle less than a full turn. -/
def IsNonEllipticWeb {s t : List signature.Colour} (c : signature.WebClass s t) : Prop :=
  ∀ d : signature.Web s t, Quot.mk _ d = c →
    ¬ Contains d (⟨_, doubleEdge_isWeb⟩ : signature.Web _ _) ∧
    ¬ Contains d (⟨_, doubleLoop_isWeb⟩ : signature.Web [] []) ∧
    ¬ Contains d (embedMap.web (⟨_, loopLayers_isWeb⟩ : singleSignature.Web [] [])) ∧
    ¬ Contains d (embedMap.web (⟨_, monogonLayers_isWeb⟩ : singleSignature.Web [] (strands 1))) ∧
    ¬ Contains d (embedMap.web
      (⟨_, bigonLayers_isWeb⟩ : singleSignature.Web (strands 1) (strands 1))) ∧
    (∀ m : Fin 3, ¬ Contains d (embedMap.web
      (⟨_, polygonLayers_isWeb m⟩ : singleSignature.Web [] (strands (m.1 + 3))))) ∧
    ¬ Contains d (⟨_, doubleMonogon_isWeb⟩ : signature.Web [] [Strand.double]) ∧
    ∀ first mids last, Strand.double ∈ first :: mids ++ [last] →
      exteriorAngle (first :: mids ++ [last]) < 6 →
        ¬ Contains d (⟨_, faceLayers_isWeb first mids last⟩ : signature.Web [] _)

/-- Whether a vertex has a double leg, as a number. -/
def doubleLegs : signature.Vertex → ℕ
  | none => 0
  | some _ => 1

/-- Turning keeps the double legs. -/
theorem doubleLegs_turn (v : signature.Vertex) : doubleLegs (signature.turn v) = doubleLegs v := by
  cases v <;> rfl

/-- A web of single strands has no vertex with a double leg. -/
theorem weight_embed (d : List singleSignature.Layer) :
    weight doubleLegs (embedMap.layers d) = 0 := by
  refine List.sum_eq_zero fun x hx => ?_
  simp only [SignatureMap.layers, List.mem_map, exists_exists_and_eq_and] at hx
  obtain ⟨⟨l, p, r⟩, -, rfl⟩ := hx
  rcases p with c | c | c <;> rfl

/-- A corner adds one exactly when its leg is double. -/
theorem doubleLegs_corner (i : Fin 3) (c : Strand) :
    doubleLegs (cornerVertex i c) = [c].count Strand.double := by
  cases c <;> rfl

/-- The middle layers have as many vertices with double legs as double middle legs. -/
theorem weight_middleLayers (last : Strand) : ∀ mids acc : List Strand,
    weight doubleLegs (middleLayers last acc mids) = mids.count Strand.double
  | [], acc => rfl
  | c :: cs, acc => by
    have h := weight_middleLayers last cs (acc ++ [c])
    simp only [weight, middleLayers, List.map_cons, List.sum_cons, Piece.weight,
      doubleLegs_corner] at h ⊢
    rw [h, show c :: cs = [c] ++ cs from rfl, List.count_append, zero_add]

/-- A face with a double leg has a vertex with a double leg. -/
theorem weight_face_pos {first : Strand} {mids : List Strand} {last : Strand}
    (h : Strand.double ∈ first :: mids ++ [last]) :
    0 < weight doubleLegs (faceLayers first mids last) := by
  have e : weight doubleLegs (faceLayers first mids last) =
      (first :: mids ++ [last]).count Strand.double := by
    have h' := weight_middleLayers last mids [first]
    simp only [weight, faceLayers, List.map_cons, List.sum_cons, Piece.weight,
      doubleLegs_corner] at h' ⊢
    rw [h', show first :: mids ++ [last] = [first] ++ mids ++ [last] from rfl, List.count_append,
      List.count_append]
    omega
  rw [e]
  exact List.count_pos_iff.2 h

/-- The image of a picture in a web is one in every web with the image's layers. -/
theorem contains_forget {s t s' t' : List signature.Colour} {d : signature.Web s t}
    {w : signature.Web s' t'} (h : Contains d w) {a b a' b' : List singleSignature.Colour}
    (hs : forgetMap.word s = a) (ht : forgetMap.word t = b) (hs' : forgetMap.word s' = a')
    (ht' : forgetMap.word t' = b') {d₀ : singleSignature.Web a b} {w₀ : singleSignature.Web a' b'}
    (hd : d₀.1 = forgetMap.layers d.1) (hw : w₀.1 = forgetMap.layers w.1) : Contains d₀ w₀ := by
  subst hs ht hs' ht'
  rw [show d₀ = forgetMap.web d from Subtype.ext hd, show w₀ = forgetMap.web w from Subtype.ext hw]
  exact forgetMap.contains h

/-- Reading single strands as single ones changes nothing. -/
theorem word_forget_embed (s : List singleSignature.Colour) :
    forgetMap.word (embedMap.word s) = s := by
  induction s with
  | nil => rfl
  | cons c s ih => exact congrArg (c :: ·) ih

/-- Reading the layers of single strands as single ones changes nothing. -/
theorem layers_forget_embed (d : List singleSignature.Layer) :
    forgetMap.layers (embedMap.layers d) = d := by
  induction d with
  | nil => rfl
  | cons x d ih =>
    obtain ⟨l, p, r⟩ := x
    have e : forgetMap.piece (embedMap.piece p) = p := by rcases p with c | c | c <;> rfl
    exact congrArg₂ List.cons (Prod.ext (word_forget_embed l) (Prod.ext e (word_forget_embed r)))
      ih

/-- On webs of single strands the notion is `Skein.G2.IsNonElliptic`. -/
theorem isNonElliptic_iff {s t : List singleSignature.Colour} (c : singleSignature.WebClass s t) :
    IsNonElliptic c ↔ IsNonEllipticWeb (embedMap.webClass c) := by
  constructor
  · intro h d hd
    obtain ⟨d₀, rfl⟩ := Quot.exists_rep c
    have hi : Isotopic d (embedMap.web d₀) := Quot.eqvGen_exact hd
    have move : ∀ {s' t' : List signature.Colour} {w : signature.Web s' t'},
        Contains d w → Contains (embedMap.web d₀) w :=
      fun ⟨l, r, below, above, d', hb, ha, e, hd'⟩ =>
        ⟨l, r, below, above, d', hb, ha, e, .trans _ _ _ (.symm _ _ hi) hd'⟩
    have back : ∀ {a b : List singleSignature.Colour} {w : singleSignature.Web a b},
        Contains d (embedMap.web w) → Contains d₀ w := fun {a b w} hc =>
      contains_forget (move hc) (word_forget_embed s) (word_forget_embed t) (word_forget_embed a)
        (word_forget_embed b) (layers_forget_embed d₀.1).symm (layers_forget_embed w.1).symm
    have none_double : ∀ {s' t' : List signature.Colour} {w : signature.Web s' t'},
        Contains d w → weight doubleLegs w.1 = 0 := fun hc => by
      have := (move hc).weight_le doubleLegs_turn
      rw [show (embedMap.web d₀).1 = embedMap.layers d₀.1 from rfl, weight_embed] at this
      omega
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h d₀ rfl
    refine ⟨fun hc => ?_, fun hc => h₁ ?_, fun hc => h₁ (back hc), fun hc => h₂ (back hc),
      fun hc => h₃ (back hc), fun m hc => h₄ m (back hc), fun hc => ?_,
      fun first mids last hm _ hc => ?_⟩
    · exact absurd (none_double hc) (by decide)
    · exact contains_forget (move hc) (word_forget_embed s) (word_forget_embed t) rfl rfl
        (layers_forget_embed d₀.1).symm rfl
    · exact absurd (none_double hc) (by decide)
    · exact absurd (none_double hc) (weight_face_pos hm).ne'
  · intro h d hd
    subst hd
    obtain ⟨-, -, h₁, h₂, h₃, h₄, -, -⟩ := h (embedMap.web d) rfl
    exact ⟨fun hc => h₁ (embedMap.contains hc), fun hc => h₂ (embedMap.contains hc),
      fun hc => h₃ (embedMap.contains hc), fun m hc => h₄ m (embedMap.contains hc)⟩

/-- Directions in sixths of a turn: opposite on the two ends of a strand, a third of a turn apart
at a vertex of single strands, a sixth apart between the single legs at a double one, whose
double leg always gets the direction `0`. -/
def directionValue : signature.Piece → List (Fin 6) → List (ZMod 3 × List (Fin 6))
  | .cup _, _ => (List.finRange 6).map fun a => (1, [a, a + 3])
  | .cap _, [a, b] => if b = a + 3 then [(1, [])] else []
  | .cap _, _ => []
  | .vertex none, _ => (List.finRange 6).map fun a => (1, [a, a + 2, a + 4])
  | .vertex (some i), _ => (List.finRange 6).map fun a => (1, [a, a + 1, 0].rotate i)

/-- The strand model of the directions. -/
noncomputable def directionModel :
    StrandModel (ZMod 3) Piece.dom (Piece.cod (S := signature)) (Fin 6) where
  ok _ _ := True
  loc := StateSum.locOf directionValue
  loc_mem p t _ := by
    have key : ∀ q ∈ directionValue p t, q.2.length = p.cod.length := by
      intro q hq
      rcases p with c | c | _ | i
      · simp only [directionValue, List.mem_map] at hq
        obtain ⟨a, -, rfl⟩ := hq
        rfl
      · match t, hq with
        | [a, b], hq =>
          simp only [directionValue] at hq
          split_ifs at hq with hab
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            subst hq
            rfl
          · simp at hq
        | [], hq => simp [directionValue] at hq
        | [_], hq => simp [directionValue] at hq
        | _ :: _ :: _ :: _, hq => simp [directionValue] at hq
      · simp only [directionValue, List.mem_map] at hq
        obtain ⟨a, -, rfl⟩ := hq
        rfl
      · simp only [directionValue, List.mem_map] at hq
        obtain ⟨a, -, rfl⟩ := hq
        simp [Piece.cod]
    rw [StateSum.locOf, StateSum.toFinsupp]
    refine list_sum_mem fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    exact Finsupp.single_mem_supported (ZMod 3) _
      (List.forall₂_iff_get.2 ⟨(key q hq).symm, fun _ _ _ => trivial⟩)

/-- The directions respect isotopy. -/
theorem direction_vanishes {x y : List signature.Colour} {ρ : signature.Diagram (ZMod 3)}
    (hρ : ρ ∈ signature.isotopyRelations (ZMod 3) x y)
    {s : List (Fin 6)} (hs : s ∈ directionModel.states x) :
    stateOp directionModel.loc ρ (Finsupp.single s 1) = 0 := by
  have hs' := (List.Forall₂.length_eq hs).symm
  obtain ⟨u, w, hm, rfl⟩ := hρ
  cases hm with
  | exchange a p b p' c =>
    refine directionModel.stateOp_exch (act := fun _ _ => ()) (reg := fun _ => ()) (a := ())
      (y := a ++ p.cod ++ b ++ p'.cod ++ c)
      ⟨a, p, b, p', c, ⟨rfl, rfl, by simp [List.append_assoc], rfl, rfl,
        by simp [List.append_assoc], by simp [isDiag_nil_iff]⟩, ⟨rfl, rfl,
        by simp [List.append_assoc], rfl, rfl, by simp [List.append_assoc],
        by simp [isDiag_nil_iff]⟩, ?_⟩ hs
    simp [layerProd]
  | zigzagLeft c =>
    refine StateSum.stateOp_eq_zero_of_evalTerms directionValue
      [(1, [([], .cup c, [c]), ([c], .cap c, [])]), (-1, [])] s
      (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) ?_
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hs'
    clear hs hs'
    cases c <;> (revert i; decide +kernel)
  | zigzagRight c =>
    refine StateSum.stateOp_eq_zero_of_evalTerms directionValue
      [(1, [([c], .cup c, []), ([], .cap c, [c])]), (-1, [])] s
      (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) ?_
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hs'
    clear hs hs'
    cases c <;> (revert i; decide +kernel)
  | turn e c t h =>
    obtain rfl := List.length_eq_zero_iff.1 hs'
    refine StateSum.stateOp_eq_zero_of_evalTerms directionValue
      [(1, [([], .cup c, []), ([c], .vertex e, [c]), ([], .cap c, t ++ [c])]),
        (-1, [([], .vertex (signature.turn e), [])])] []
      (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) ?_
    rcases e with _ | e
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h.symm
      decide +kernel
    · fin_cases e <;> (obtain ⟨rfl, rfl⟩ := List.cons.inj h.symm; decide +kernel)

/-- A pentagon with one double leg. -/
def flatPentagon : signature.Web []
    [Strand.single, Strand.single, Strand.single, Strand.double, Strand.single] :=
  ⟨_, faceLayers_isWeb Strand.single [Strand.single, Strand.single, Strand.double] Strand.single⟩

/-- The exterior angle of the flat pentagon is a full turn. -/
theorem flatPentagon_angle :
    exteriorAngle [Strand.single, Strand.single, Strand.single, Strand.double, Strand.single] = 6 :=
  rfl

/-- An upper bound for the corners in the exterior angle. -/
theorem length_le_exteriorAngle (w : List Strand) : w.length ≤ exteriorAngle w := by
  induction w with
  | nil => rfl
  | cons c w ih => cases c <;> simp_all [exteriorAngle] <;> omega

/-- The flat pentagon is non-elliptic. -/
theorem flatPentagon_isNonEllipticWeb : IsNonEllipticWeb (Quot.mk _ flatPentagon) := by
  intro d hd
  have hi : Isotopic d flatPentagon := Quot.eqvGen_exact hd
  have hiso : ∀ x y ρ, ρ ∈ signature.isotopyRelations (ZMod 3) x y →
      ρ ∈ webSpan (ZMod 3) x y →
      ∀ s ∈ directionModel.states x, stateOp directionModel.loc ρ (Finsupp.single s 1) = 0 :=
    fun x y ρ hρ _ s hs => direction_vanishes hρ hs
  have hne : stateOp directionModel.loc (layerProd (ZMod 3) d.1) (Finsupp.single [] 1) ≠ 0 := by
    rw [PlanarWebCategory.stateOp_eq_of_homMk_eq
      (rel := fun _ _ => (∅ : Set (signature.Diagram (ZMod 3)))) directionModel
      (fun x y ρ hρ hc τ hτ => hρ.elim (fun h => hiso x y ρ h hc τ hτ) False.elim)
      (PlanarWebCategory.homMk_eq_of_isotopic (K := ZMod 3)
        (s := (⟨[]⟩ : PlanarWebCategory signature fun _ _ =>
            (∅ : Set (signature.Diagram (ZMod 3)))))
        (t := ⟨_⟩) hi) (σ := []) List.Forall₂.nil]
    rw [layerProd, show directionModel.loc = StateSum.locOf directionValue from rfl,
      StateSum.stateOp_prod]
    intro h
    have h' := DFunLike.congr_fun h [0, 1, 2, 0, 5]
    rw [StateSum.toFinsupp_apply] at h'
    revert h'
    decide +kernel
  have hzero : ∀ (w : List signature.Layer) (σ : List (Fin 6)),
      (∀ o ∈ (StateSum.evalTerms directionValue [((1 : ZMod 3), w)] σ).map Prod.snd,
        StateSum.coeffOf (StateSum.evalTerms directionValue [((1 : ZMod 3), w)] σ) o = 0) →
      stateOp directionModel.loc (layerProd (ZMod 3) w) (Finsupp.single σ 1) = 0 := fun w σ h =>
    StateSum.stateOp_eq_zero_of_evalTerms directionValue [((1 : ZMod 3), w)] σ
      (by simp [layerProd]) h
  refine ⟨?_, ?_, ?_, ?_, ?_, fun m => ?_, ?_, fun first mids last hm hlt => ?_⟩ <;>
    refine not_contains_of_stateOp_eq_zero directionModel hiso (σ := []) List.Forall₂.nil hne
      fun τ hτ => hzero _ _ ?_
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 (directionModel.length_eq hτ)
    clear hτ
    revert a b
    decide +kernel
  · obtain rfl := List.length_eq_zero_iff.1 (directionModel.length_eq hτ)
    decide +kernel
  · obtain rfl := List.length_eq_zero_iff.1 (directionModel.length_eq hτ)
    decide +kernel
  · obtain rfl := List.length_eq_zero_iff.1 (directionModel.length_eq hτ)
    decide +kernel
  · obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 (directionModel.length_eq hτ)
    clear hτ
    revert i
    decide +kernel
  · obtain rfl := List.length_eq_zero_iff.1 (directionModel.length_eq hτ)
    fin_cases m <;> decide +kernel
  · obtain rfl := List.length_eq_zero_iff.1 (directionModel.length_eq hτ)
    decide +kernel
  · obtain rfl := List.length_eq_zero_iff.1 (directionModel.length_eq hτ)
    have hl := (length_le_exteriorAngle _).trans_lt hlt
    rcases mids with _ | ⟨a, _ | ⟨b, _ | ⟨e, mids⟩⟩⟩
    · clear hτ hl
      cases first <;> cases last <;> revert hm hlt <;> decide +kernel
    · clear hτ hl
      cases first <;> cases last <;> cases a <;> revert hm hlt <;> decide +kernel
    · clear hτ hl
      cases first <;> cases last <;> cases a <;> cases b <;> revert hm hlt <;> decide +kernel
    · exfalso
      have h₁ : 1 ≤ [first].count Strand.double + [a].count Strand.double +
          [b].count Strand.double + [e].count Strand.double + mids.count Strand.double +
          [last].count Strand.double := by
        have := List.count_pos_iff.2 hm
        rw [show first :: a :: b :: e :: mids ++ [last] = [first] ++ [a] ++ [b] ++ [e] ++ mids ++
          [last] from rfl] at this
        simp only [List.count_append] at this
        omega
      have h₂ : ∀ w : List Strand, exteriorAngle w = w.length + w.count Strand.double := by
        intro w
        induction w with
        | nil => rfl
        | cons c w ih =>
          have : exteriorAngle (c :: w) = exteriorAngle [c] + exteriorAngle w := by
            simp [exteriorAngle]
          rw [this, ih, show c :: w = [c] ++ w from rfl, List.count_append, List.length_append]
          cases c <;> simp [exteriorAngle] <;> omega
      rw [h₂, show first :: a :: b :: e :: mids ++ [last] = [first] ++ [a] ++ [b] ++ [e] ++ mids ++
          [last] from rfl] at hlt
      simp only [List.count_append, List.length_append, List.length_cons, List.length_nil] at hlt
      omega

end Skein.G2.BoundaryWebs
