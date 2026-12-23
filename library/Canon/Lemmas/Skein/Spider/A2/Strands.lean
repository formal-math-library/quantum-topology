/-
The strand model of the A2 spider.
-/
import Canon.Lemmas.Bicategory.PresentedStrandModel
import Canon.Lemmas.Skein.Spider.A2.Bridge
import Canon.Lemmas.Skein.Spider.A2.QWeights

/-!
# The strand model of the A2 spider

The quantum state sum of positioned pieces, read on the layers of the spider, is a strand model
in which isotopy and the three relations of the spider vanish.

## Main definitions

* `Skein.A2Layers.strands`: the strand model.

## Main results

* `Skein.A2Layers.stateOp_layerProd`: the operator of a web is the state sum of its pieces.
* `Skein.A2Layers.stateOp_eq_zero_of_relation`: the relations vanish.
-/

noncomputable section

namespace Skein.A2Layers

open Finsupp PresentedBicategory PlanarWebSignature

/-- States with the letters of a word are states of this word. -/
theorem forall₂_upOf_iff {x : List A2.signature.Colour} {σ : List End} :
    List.Forall₂ (fun c e => e.1 = upOf c) x σ ↔ letters σ = ups x := by
  induction x generalizing σ with
  | nil => cases σ <;> simp
  | cons c x ih =>
    cases σ with
    | nil => simp
    | cons e σ => simp [ih]

variable {K : Type*} [CommRing K] (q : Kˣ)

/-- The strand model of the quantum weights. -/
def strands : StrandModel K (Piece.dom (S := A2.signature)) Piece.cod End where
  ok c e := e.1 = upOf c
  loc p t := loc (qWeights q) (stripPiece p) t
  loc_mem p t _ := by
    rw [mem_supported]
    intro τ hτ
    refine forall₂_upOf_iff.2 ?_
    rw [(letters_of_mem_support_loc (qWeights q) (Finset.mem_coe.1 hτ)).2.1, cod_stripPiece]

/-- A state of a word has its letters. -/
theorem mem_states {x : List A2.signature.Colour} {σ : List End} :
    σ ∈ (strands q).states x ↔ letters σ = ups x :=
  forall₂_upOf_iff

/-- The operator of a web is the state sum of its pieces. -/
theorem stateOp_layerProd {s t : List A2.signature.Colour} {d : List A2.signature.Layer}
    (h : A2.signature.IsWeb s t d) {σ : List End} (hσ : σ ∈ (strands q).states s) :
    stateOp (strands q).loc (layerProd K d) (single σ 1) =
      amp (qWeights q) (strip d) (single σ 1) := by
  induction d generalizing s σ with
  | nil => simp [layerProd, strip]
  | cons x d ih =>
    obtain ⟨l, p, r⟩ := x
    obtain ⟨-, -, rfl, h₄⟩ := isDiag_cons_iff.1 h
    obtain ⟨pre, m, post, rfl, hpre, hm, hpost⟩ := (strands q).exists_context hσ
    have hlen : m.length = (stripPiece p).dom.length := by
      rw [(strands q).length_eq hm, dom_stripPiece, List.length_map]
    have hprod : layerProd K ((l, p, r) :: d) = FreeAlgebra.ι K (l, p, r) * layerProd K d := by
      simp [layerProd]
    have hstep : stepAt (qWeights q) (l.length, stripPiece p) (pre ++ m ++ post) =
        embed K pre post ((strands q).loc p m) := by
      rw [← (strands q).length_eq hpre, stepAt_append _ _ _ hlen]
      rfl
    rw [hprod, stateOp_mul, LinearMap.comp_apply, stateOp_ι,
      (strands q).labelOp_apply p hpre hpost, show strip ((l, p, r) :: d) =
        (l.length, stripPiece p) :: strip d from rfl, amp_cons_single, one_smul, hstep]
    refine map_eq_of_forall_single _ _ (fun τ hτ => ih h₄ hτ)
      ((strands q).embed_mem hpre hpost ((strands q).loc_mem p m hm))

/-- The square with its legs on top is the sum of the two pairings. -/
theorem amp_squareTop (x : Bool) :
    amp (qWeights q) (squareTop x) (single [] 1) =
      amp (qWeights q) [(0, .cup x), (2, .cup x)] (single [] 1) +
        amp (qWeights q) [(0, .cup x), (1, .cup (!x))] (single [] 1) := by
  set W := qWeights q
  have h₁ : Iso [] [(0, .cup x), (0, .cup x)] [(0, .cup x), (2, .cup x)] := by
    simpa [Kind.cod, Kind.dom] using (Move.exchange [] [] [] (.cup x) (.cup x)).iso.symm
  have h₂ : Iso [] ([(0, .cup x), (0, .cup x)] ++ shift 1 [(0, .cap (!x)), (0, .cup (!x))])
      [(0, .cup x), (1, .cup (!x))] := by
    simpa [shift] using Iso.move [(0, .cup x)] [(1, .cup (!x))] rfl
      (Move.zigRight [] [!x] x)
  rw [(squareTop_iso x).amp_eq W rfl, ← h₁.amp_eq W rfl, ← h₂.amp_eq W rfl, amp_append,
    amp_append]
  generalize hf : amp W [(0, Kind.cup x), (0, Kind.cup x)] (single [] 1) = f
  have hs : ∀ σ ∈ f.support, letters σ = [x, !x, x, !x] := by
    subst hf
    intro σ hσ
    exact (Option.some.inj ((letters_of_mem_support W hσ).symm.trans (by simp [exec, act, Kind.dom,
      Kind.cod])))
  conv_rhs => rw [amp_eq_sum W (shift 1 _), ← Finsupp.sum_single f]
  rw [amp_eq_sum W (shift 1 _)]
  simp only [Finsupp.sum_single]
  conv_rhs => lhs; rw [← Finsupp.sum_single f]
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun σ hσ => ?_
  obtain ⟨a, b, c, rfl, ha, hb, hc⟩ :=
    exists_of_letters_eq (u := [x]) (m := [!x, x]) (v := [!x]) (hs σ hσ)
  obtain ⟨⟨y, i⟩, ⟨z, j⟩, rfl⟩ : ∃ e e', b = [e, e'] :=
    List.length_eq_two.1 (by simpa using congrArg List.length hb)
  obtain ⟨rfl, rfl⟩ : y = (!x) ∧ x = z := by simpa [eq_comm] using hb
  have hlen : (1 : ℕ) = a.length := by simpa using (congrArg List.length ha).symm
  rw [hlen, amp_shift W (t := [!x, x]) (by cases x <;> rfl) a c,
    amp_shift W (t := [!x, x]) (by cases x <;> rfl) a c, amp_square_q, mapDomain_add,
    mapDomain_single, smul_add, smul_single, smul_eq_mul, mul_one]

/-- The relations of the spider and isotopy vanish in the strand model. -/
theorem stateOp_eq_zero_of_relation {x y : List A2.signature.Colour}
    {ρ : A2.signature.Diagram K}
    (h : ρ ∈ A2.signature.isotopyRelations K x y ∪ A2.relations q x y)
    (hρ : ρ ∈ webSpan K x y) {σ : List End} (hσ : σ ∈ (strands q).states x) :
    stateOp (strands q).loc ρ (single σ 1) = 0 := by
  rcases h with ⟨a, b, hm, rfl⟩ | h
  · obtain ⟨ha, hb⟩ : A2.signature.IsWeb x y a ∧ A2.signature.IsWeb x y b := by
      cases hm with
      | exchange a p b p' c =>
        refine ⟨isDiag_cons_iff.2 ⟨rfl, rfl, by simp, isDiag_cons_iff.2
            ⟨rfl, rfl, by simp, isDiag_nil_iff.2 (by simp)⟩⟩,
          isDiag_cons_iff.2 ⟨rfl, rfl, by simp, isDiag_cons_iff.2
            ⟨rfl, rfl, by simp, isDiag_nil_iff.2 (by simp)⟩⟩⟩
      | zigzagLeft c =>
        exact ⟨isDiag_cons_iff.2 ⟨rfl, rfl, rfl, isDiag_cons_iff.2 ⟨rfl, rfl,
          by simp [Piece.dom, Piece.cod], isDiag_nil_iff.2 rfl⟩⟩, isDiag_nil_iff.2 rfl⟩
      | zigzagRight c =>
        exact ⟨isDiag_cons_iff.2 ⟨rfl, rfl, rfl, isDiag_cons_iff.2 ⟨rfl, rfl,
          by simp [Piece.dom, Piece.cod], isDiag_nil_iff.2 rfl⟩⟩, isDiag_nil_iff.2 rfl⟩
      | turn v c t ht =>
        obtain ⟨rfl, rfl⟩ : c = v ∧ t = [v, v] := by simpa [eq_comm] using ht
        exact ⟨isDiag_cons_iff.2 ⟨rfl, rfl, rfl, isDiag_cons_iff.2 ⟨rfl, rfl,
          by simp [Piece.dom, Piece.cod], isDiag_cons_iff.2 ⟨rfl, rfl,
            by simp [Piece.dom, Piece.cod], isDiag_nil_iff.2 (by simp [Piece.cod])⟩⟩⟩,
          isDiag_cons_iff.2 ⟨rfl, rfl, rfl, isDiag_nil_iff.2 (by simp [Piece.cod])⟩⟩
    rw [map_sub, LinearMap.sub_apply, stateOp_layerProd q ha hσ, stateOp_layerProd q hb hσ,
      (iso_of_isotopyMove hm).amp_eq _ ((mem_states q).1 hσ), sub_self]
  · have hσ' := (mem_states q).1 hσ
    cases h with
    | loop e =>
      obtain rfl : σ = [] := by simpa using hσ'
      rw [map_sub, LinearMap.sub_apply, stateOp_layerProd q (A2.loopLayers_isWeb e) hσ,
        map_smul, stateOp_one, LinearMap.smul_apply, LinearMap.id_apply, strip_loopLayers,
        ← loopVal_qWeights q (upOf e), sub_eq_zero]
      simpa [loopWeb] using amp_loop (qWeights q) (upOf e) [] []
    | bigon e =>
      obtain ⟨⟨z, j⟩, rfl⟩ : ∃ u, σ = [u] :=
        List.length_eq_one_iff.1 (by simpa using congrArg List.length hσ')
      obtain rfl : z = upOf e := by simpa using hσ'
      rw [map_add, LinearMap.add_apply, stateOp_layerProd q (A2.bigonLayers_isWeb e) hσ,
        map_smul, stateOp_one, LinearMap.smul_apply, LinearMap.id_apply, strip_bigonLayers,
        ← (bigonTop_iso (!upOf e)).amp_eq _ (by simp)]
      have h := amp_bigon_q q (!upOf e) j
      simp only [Bool.not_not] at h ⊢
      rw [h, neg_smul, neg_add_cancel]
    | square e =>
      obtain rfl : σ = [] := by simpa using hσ'
      have p₁ : layer K [] (.cup e) [] * layer K [e, -e] (.cup e) [] =
          layerProd (S := A2.signature) K [([], .cup e, []), ([e, -e], .cup e, [])] := by
        simp [layerProd, layer]
      have p₂ : layer K [] (.cup e) [] * layer K [e] (.cup (-e)) [-e] =
          layerProd (S := A2.signature) K [([], .cup e, []), ([e], .cup (-e), [-e])] := by
        simp [layerProd, layer]
      have w₁ : A2.signature.IsWeb [] [e, -e, e, -e]
          [([], .cup e, []), ([e, -e], .cup e, [])] :=
        isDiag_cons_iff.2 ⟨rfl, rfl, rfl, isDiag_cons_iff.2 ⟨rfl, rfl,
          by simp [Piece.dom, Piece.cod], isDiag_nil_iff.2 (by simp [Piece.cod])⟩⟩
      have w₂ : A2.signature.IsWeb [] [e, -e, e, -e]
          [([], .cup e, []), ([e], .cup (-e), [-e])] :=
        isDiag_cons_iff.2 ⟨rfl, rfl, rfl, isDiag_cons_iff.2 ⟨rfl, rfl,
          by simp [Piece.dom, Piece.cod], isDiag_nil_iff.2 (by simp [Piece.cod])⟩⟩
      rw [p₁, p₂, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
        stateOp_layerProd q (A2.squareLayers_isWeb e) hσ, stateOp_layerProd q w₁ hσ,
        stateOp_layerProd q w₂ hσ, strip_squareLayers, amp_squareTop]
      simp [strip, stripPiece]

end Skein.A2Layers
