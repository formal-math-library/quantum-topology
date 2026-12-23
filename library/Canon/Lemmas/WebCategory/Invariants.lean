/-
Two invariants of planar webs up to isotopy.
-/
import Canon.Lemmas.WebCategory.StateSum

/-!
# The number of vertices and the parity state sum

For a signature whose vertices have one to four legs, the state sum over two labels with the
identity pairings and the constant vertices is an invariant of isotopy over `ℤ`.  It tells webs
apart that contain a local picture of even state sum from webs of odd state sum.

* `Skein.PlanarWebSignature.vertexCount`: the number of vertices of a list of layers.
* `Skein.PlanarWebSignature.parityValue`: the state sum over two labels.
* `Skein.PlanarWebSignature.not_contains_of_even`: a web of odd state sum contains no picture of
  even state sum.
-/

open PresentedBicategory

namespace Skein.PlanarWebSignature

variable {S : PlanarWebSignature}

/-- Whether a piece is a vertex, as a number. -/
def Piece.vertexNumber : S.Piece → ℕ
  | .vertex _ => 1
  | _ => 0

/-- The number of vertices of a list of layers. -/
def vertexCount (d : List S.Layer) : ℕ :=
  (d.map fun x => x.2.1.vertexNumber).sum

/-- Isotopic webs have the same number of vertices. -/
theorem Isotopic.vertexCount_eq {s t : List S.Colour} {d d' : S.Web s t} (h : Isotopic d d') :
    vertexCount d.1 = vertexCount d'.1 := by
  induction h with
  | rel x y h =>
    obtain ⟨l, r, s', t', u, w, below, above, hm, -, -, -, -, e, e'⟩ := h
    have key : vertexCount u = vertexCount w := by
      cases hm <;> simp [vertexCount, Piece.vertexNumber, add_comm]
    simp only [vertexCount, e, e', whiskLayers, List.map_append, List.map_map, List.sum_append,
      Function.comp_def] at key ⊢
    rw [key]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A web has at least as many vertices as a picture that it contains. -/
theorem Contains.vertexCount_le {s t s' t' : List S.Colour} {d : S.Web s t} {w : S.Web s' t'}
    (h : Contains d w) : vertexCount w.1 ≤ vertexCount d.1 := by
  obtain ⟨l, r, below, above, d', -, -, e, hi⟩ := h
  rw [hi.vertexCount_eq]
  simp only [vertexCount, e, whiskLayers, List.map_append, List.map_map, List.sum_append,
    Function.comp_def]
  omega

/-- The shape of a piece: cup, cap or a vertex with a number of legs. -/
inductive Shape where
  /-- A cup. -/
  | cup
  /-- A cap. -/
  | cap
  /-- A vertex with `m` legs. -/
  | vertex (m : ℕ)
  deriving DecidableEq

/-- The shape of a piece. -/
def Piece.shape : S.Piece → Shape
  | .cup _ => .cup
  | .cap _ => .cap
  | .vertex v => .vertex (S.legs v).length

/-- The parity state sum of a shape. -/
def Shape.value : Shape → List (Fin 2) → List (ℤ × List (Fin 2))
  | .cup, _ => [(1, [0, 0]), (1, [1, 1])]
  | .cap, [a, b] => if a = b then [(1, [])] else []
  | .cap, _ => []
  | .vertex m, _ => (allLists m).map fun l => (1, l)
where
  /-- All lists of two labels of a given length. -/
  allLists : ℕ → List (List (Fin 2))
    | 0 => [[]]
    | m + 1 => (allLists m).flatMap fun l => [0 :: l, 1 :: l]

/-- The layer of shapes of a layer. -/
def shapeLayer (x : S.Layer) : PresentedBicategory.Layer Unit Shape :=
  (x.1.map fun _ => (), x.2.1.shape, x.2.2.map fun _ => ())

/-- The parity state sum of a piece. -/
def pieceValue (p : S.Piece) : List (Fin 2) → List (ℤ × List (Fin 2)) :=
  p.shape.value

/-- The state sum only depends on the shapes of the layers. -/
theorem evalLayers_shape (d : List S.Layer) (s : List (Fin 2)) :
    StateSum.evalLayers pieceValue d s =
      StateSum.evalLayers Shape.value (d.map shapeLayer) s := by
  induction d generalizing s with
  | nil => rfl
  | cons x d ih =>
    simp only [List.map_cons, StateSum.evalLayers, ih, shapeLayer, List.length_map, pieceValue]

/-- The lists of two labels of length `m` have length `m`. -/
theorem length_of_mem_allLists {m : ℕ} {l : List (Fin 2)} (h : l ∈ Shape.value.allLists m) :
    l.length = m := by
  induction m generalizing l with
  | zero => simp_all [Shape.value.allLists]
  | succ m ih =>
    simp only [Shape.value.allLists, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at h
    obtain ⟨u, hu, rfl | rfl⟩ := h <;> simp [ih hu]

/-- The strand model of the parity state sum. -/
noncomputable def parityModel : StrandModel ℤ Piece.dom (Piece.cod (S := S)) (Fin 2) where
  ok _ _ := True
  loc := StateSum.locOf pieceValue
  loc_mem p t _ := by
    have key : ∀ q ∈ pieceValue p t, q.2.length = p.cod.length := by
      intro q hq
      rcases p with c | c | v
      · simp only [pieceValue, Piece.shape, Shape.value, List.mem_cons, List.not_mem_nil,
          or_false] at hq
        rcases hq with rfl | rfl <;> rfl
      · simp only [pieceValue, Piece.shape] at hq
        match t, hq with
        | [a, b], hq =>
          simp only [Shape.value] at hq
          split_ifs at hq with hab
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            subst hq
            rfl
          · simp at hq
        | [], hq => simp [Shape.value] at hq
        | [_], hq => simp [Shape.value] at hq
        | _ :: _ :: _ :: _, hq => simp [Shape.value] at hq
      · simp only [pieceValue, Piece.shape, Shape.value, List.mem_map] at hq
        obtain ⟨l, hl, rfl⟩ := hq
        exact length_of_mem_allLists hl
    rw [StateSum.locOf, StateSum.toFinsupp]
    refine list_sum_mem fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    refine Finsupp.single_mem_supported ℤ _ ?_
    exact List.forall₂_iff_get.2 ⟨(key q hq).symm, fun _ _ _ => trivial⟩

/-- The states of a word in the parity model are the lists of its length. -/
theorem mem_states_iff {x : List S.Colour} {s : List (Fin 2)} :
    s ∈ parityModel.states x ↔ s.length = x.length :=
  ⟨fun h => (List.Forall₂.length_eq h).symm,
    fun h => List.forall₂_iff_get.2 ⟨h.symm, fun _ _ _ => trivial⟩⟩

/-- The parity state sum respects the moves of isotopy. -/
theorem parity_vanishes (hS : ∀ v, (S.legs v).length ∈ [1, 2, 3, 4]) {x y : List S.Colour}
    {ρ : S.Diagram ℤ} (hρ : ρ ∈ S.isotopyRelations ℤ x y) (hc : ρ ∈ webSpan ℤ x y)
    {s : List (Fin 2)} (hs : s ∈ parityModel.states x) :
    stateOp parityModel.loc ρ (Finsupp.single s 1) = 0 := by
  obtain ⟨u, w, hm, rfl⟩ := hρ
  have hs' := mem_states_iff.1 hs
  refine StateSum.stateOp_eq_zero_of_evalTerms pieceValue [(1, u), (-1, w)] s
    (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) ?_
  cases hm with
  | exchange a p b p' c =>
    intro o _
    rw [← StateSum.toFinsupp_apply]
    have key : stateOp parityModel.loc
        (layerProd ℤ [(a, p, b ++ p'.dom ++ c), (a ++ p.cod ++ b, p', c)] -
          layerProd ℤ [(a ++ p.dom ++ b, p', c), (a, p, b ++ p'.cod ++ c)])
        (Finsupp.single s 1) = 0 := by
      refine parityModel.stateOp_exch (act := fun _ _ => ()) (reg := fun _ => ()) (a := ())
        (y := a ++ p.cod ++ b ++ p'.cod ++ c)
        ⟨a, p, b, p', c, ⟨rfl, rfl, by simp [List.append_assoc], rfl, rfl,
          by simp [List.append_assoc], by simp [isDiag_nil_iff]⟩, ⟨rfl, rfl,
          by simp [List.append_assoc], rfl, rfl, by simp [List.append_assoc],
          by simp [isDiag_nil_iff]⟩, ?_⟩ hs
      simp [layerProd]
    simp only [layerProd, map_sub, LinearMap.sub_apply, parityModel,
      StateSum.stateOp_prod] at key
    simp only [StateSum.evalTerms, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      StateSum.toFinsupp_append, StateSum.toFinsupp_map_mul]
    rw [one_smul, neg_smul, one_smul, ← sub_eq_add_neg, key]
    rfl
  | zigzagLeft c =>
    simp only [StateSum.evalTerms, List.flatMap_cons, List.flatMap_nil, evalLayers_shape,
      List.map_cons, List.map_nil, shapeLayer,
      Piece.shape]
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hs'
    fin_cases i <;> decide
  | zigzagRight c =>
    simp only [StateSum.evalTerms, List.flatMap_cons, List.flatMap_nil, evalLayers_shape,
      List.map_cons, List.map_nil, shapeLayer,
      Piece.shape]
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hs'
    fin_cases i <;> decide
  | turn v c t h =>
    obtain rfl := List.length_eq_zero_iff.1 hs'
    have e : (S.legs (S.turn v)).length = (S.legs v).length := by
      rw [S.legs_turn, List.length_rotate]
    have ht : ((t ++ [c]).map fun _ => ()) = List.replicate (S.legs v).length () := by
      rw [h, List.map_const']
      simp
    simp only [StateSum.evalTerms, List.flatMap_cons, List.flatMap_nil, evalLayers_shape,
      List.map_cons, List.map_nil, shapeLayer,
      Piece.shape, e, ht]
    have := hS v
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h1 | h1 | h1 | h1 <;> rw [h1] <;> decide

/-- The parity state sum of a web on a state of its lower end. -/
noncomputable def parityValue (d : List S.Layer) (s : List (Fin 2)) : List (Fin 2) →₀ ℤ :=
  stateOp parityModel.loc (layerProd ℤ d) (Finsupp.single s 1)

/-- The parity state sum by evaluation. -/
theorem parityValue_apply (d : List S.Layer) (s o : List (Fin 2)) :
    parityValue d s o =
      StateSum.coeffOf (StateSum.evalLayers Shape.value (d.map shapeLayer) s) o := by
  rw [← evalLayers_shape, ← StateSum.toFinsupp_apply, ← StateSum.stateOp_prod]
  rfl

/-- Isotopic webs have the same parity state sum. -/
theorem Isotopic.parityValue_eq (hS : ∀ v, (S.legs v).length ∈ [1, 2, 3, 4]) {s t : List S.Colour}
    {d d' : S.Web s t} (h : Isotopic d d') {σ : List (Fin 2)} (hσ : σ.length = s.length) :
    parityValue d.1 σ = parityValue d'.1 σ := by
  refine PlanarWebCategory.stateOp_eq_of_homMk_eq (rel := fun _ _ => (∅ : Set (S.Diagram ℤ)))
    parityModel (fun x y ρ hρ hc τ hτ => ?_)
    (PlanarWebCategory.homMk_eq_of_isotopic (K := ℤ)
      (s := (⟨s⟩ : PlanarWebCategory S fun _ _ => (∅ : Set (S.Diagram ℤ)))) (t := ⟨t⟩) h)
    (mem_states_iff.2 hσ)
  rcases hρ with hρ | hρ
  · exact parity_vanishes hS hρ hc hτ
  · exact hρ.elim

/-- A web with an odd coefficient in its parity state sum contains no picture all of whose
coefficients are even. -/
theorem not_contains_of_even (hS : ∀ v, (S.legs v).length ∈ [1, 2, 3, 4])
    {s t s' t' : List S.Colour} {d : S.Web s t} {w : S.Web s' t'} {σ o : List (Fin 2)}
    (hσ : σ.length = s.length) (hd : Odd (parityValue d.1 σ o))
    (hw : ∀ τ o', τ.length = s'.length → Even (parityValue w.1 τ o')) : ¬ Contains d w := by
  rintro ⟨l, r, below, above, d', hb, -, e, hi⟩
  have hsup : stateOp parityModel.loc (layerProd ℤ below) (Finsupp.single σ 1) ∈
      Finsupp.supported ℤ ℤ (parityModel.states (l ++ s' ++ r)) :=
    parityModel.stateOp_mem (prod_mem_cells hb)
      (Finsupp.single_mem_supported ℤ 1 (mem_states_iff.2 hσ))
  have h2 : ∀ τ ∈ parityModel.states (l ++ s' ++ r), ∃ z,
      stateOp parityModel.loc (layerProd ℤ (whiskLayers l r w.1)) (Finsupp.single τ 1) =
        (2 : ℤ) • z := by
    intro τ hτ
    obtain ⟨pre, mid, post, rfl, h₁, h₂, h₃⟩ := parityModel.exists_context hτ
    have hw' : layerProd ℤ (whiskLayers l r w.1) = whisk ℤ l r (layerProd ℤ w.1) :=
      (whisk_prod l r w.1).symm
    have := LinearMap.congr_fun (stateOp_whisk_comp_embed parityModel.loc l r
      (mem_states_iff.1 h₁) (mem_states_iff.1 h₃) (layerProd ℤ w.1)) (Finsupp.single mid 1)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, embed_single, ← hw'] at this
    obtain ⟨z, hz⟩ : ∃ z, parityValue w.1 mid = (2 : ℤ) • z :=
      ⟨(parityValue w.1 mid).mapRange (· / 2) (by simp), Finsupp.ext fun o' => by
        have := (hw mid o' (mem_states_iff.1 h₂)).two_dvd
        simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
        omega⟩
    exact ⟨embed ℤ pre post z, by rw [this, ← map_smul, ← hz]; rfl⟩
  have heven : ∃ z, parityValue d'.1 σ = (2 : ℤ) • z := by
    have hmid : stateOp parityModel.loc (layerProd ℤ (whiskLayers l r w.1))
        (stateOp parityModel.loc (layerProd ℤ below) (Finsupp.single σ 1)) ∈
        LinearMap.range ((2 : ℤ) • LinearMap.id (R := ℤ) (M := List (Fin 2) →₀ ℤ)) :=
      map_mem_of_forall_single _ (fun τ hτ => by
        obtain ⟨z, hz⟩ := h2 τ hτ
        exact ⟨z, hz.symm⟩) hsup
    obtain ⟨z, hz⟩ := hmid
    refine ⟨stateOp parityModel.loc (layerProd ℤ above) z, ?_⟩
    rw [parityValue, e, layerProd, List.map_append, List.map_append, List.prod_append,
      List.prod_append, stateOp_mul, stateOp_mul, LinearMap.comp_apply, LinearMap.comp_apply,
      ← map_smul]
    exact congrArg _ hz.symm
  obtain ⟨z, hz⟩ := heven
  rw [hi.parityValue_eq hS hσ, hz, Finsupp.smul_apply, smul_eq_mul] at hd
  exact (Int.not_odd_iff_even.2 (even_two_mul _)) hd

end Skein.PlanarWebSignature
