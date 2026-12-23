/-
A three-dimensional model of the relations of the G2 spider.
-/
import Canon.Lemmas.Skein.Spider.G2.SingleRelations
import Canon.Lemmas.WebCategory.Invariants
import Mathlib.Data.ZMod.Basic

/-!
# A three-dimensional model of the G2 relations

Over `ℤ/13` at a square root `5` of `-1` the relations of the G2 spider on single strands hold
for invariant tensors of dimension three.

## Main statements

* `Skein.G2.ThreeModel.three_vanishes`: isotopy and the relations vanish in the model.
-/

namespace Skein.G2.ThreeModel

open CategoryTheory PresentedBicategory PlanarWebSignature

variable {K : Type} [CommRing K]

/-- A square root of `-1` in `ℤ/13`. -/
def rootNegOne : (ZMod 13)ˣ :=
  ⟨5, 8, by decide, by decide⟩

/-- A three-dimensional model: an invariant form and tensor of weights `1, 0, -1`, with signs. -/
def threeValue : singleSignature.Piece → List (Fin 3) → List (ZMod 13 × List (Fin 3))
  | .cup _, [] => [(1, [0, 2]), (1, [1, 1]), (-1, [2, 0])]
  | .cap _, [a, b] => if (a, b) = (2, 0) ∨ (a, b) = (1, 1) then [(1, [])] else
      if (a, b) = (0, 2) then [(-1, [])] else []
  | .vertex _, [] => [(1, [0, 1, 2]), (-1, [1, 2, 0]), (-1, [2, 0, 1]), (1, [0, 2, 1]),
      (-1, [2, 1, 0]), (1, [1, 0, 2]), (2, [1, 1, 1])]
  | _, _ => []

/-- The strand model of dimension three. -/
noncomputable def threeModel :
    StrandModel (ZMod 13) Piece.dom (Piece.cod (S := singleSignature)) (Fin 3) where
  ok _ _ := True
  loc := StateSum.locOf threeValue
  loc_mem p t ht := by
    have key : ∀ q ∈ threeValue p t, q.2.length = p.cod.length := by
      intro q hq
      have hl := List.Forall₂.length_eq ht
      rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
      · obtain rfl := List.length_eq_zero_iff.1 (by simpa [Piece.dom] using hl.symm)
        revert q; decide
      · match t, hl, hq with
        | [a, b], _, hq =>
          simp only [threeValue] at hq
          split_ifs at hq <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq <;> subst hq <;> rfl
      · obtain rfl := List.length_eq_zero_iff.1 (by simpa [Piece.dom] using hl.symm)
        revert q; decide
    rw [StateSum.locOf, StateSum.toFinsupp]
    refine list_sum_mem fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    exact Finsupp.single_mem_supported (ZMod 13) _
      (List.forall₂_iff_get.2 ⟨(key q hq).symm, fun _ _ _ => trivial⟩)

/-- The layers of a combination on `k` legs turned once. -/
def turnedLayers (k : ℕ) (d : List singleSignature.Layer) : List singleSignature.Layer :=
  between 0 (.cup ()) 0 :: whiskLayers (strands 1) (strands 1) d ++ [between 0 (.cap ()) k]

/-- Turning a list of layers. -/
theorem rotated_layerProd (k : ℕ) (d : List singleSignature.Layer) :
    rotated k (layerProd K d) = layerProd K (turnedLayers k d) := by
  have h : whisk K (strands 1) (strands 1) (layerProd K d) =
      layerProd K (whiskLayers (strands 1) (strands 1) d) := by
    simp [layerProd, whiskLayers, map_list_prod, List.map_map, Function.comp_def, whisk_ι]
  rw [rotated, h]
  simp [turnedLayers, layerProd, layer, mul_assoc, between]

/-- Turning is linear. -/
theorem rotated_sub (k : ℕ) (a b : singleSignature.Diagram K) :
    rotated k (a - b) = rotated k a - rotated k b := by
  simp [rotated, map_sub, mul_sub, sub_mul]

/-- The effect of one turn on weighted states: the first label goes last, with a sign unless it
is the middle one. -/
def turnList (l : List (ZMod 13 × List (Fin 3))) : List (ZMod 13 × List (Fin 3)) :=
  l.map fun p =>
    match p.2 with
    | [] => p
    | b :: t => (if b = 1 then p.1 else -p.1, t ++ [b])

/-- The state sum of a turned combination. -/
theorem stateOp_rotated {k : ℕ} (hk : 0 < k) {m : singleSignature.Diagram (ZMod 13)}
    {l : List (ZMod 13 × List (Fin 3))} (hl : ∀ p ∈ l, p.2.length = k)
    (hm : stateOp threeModel.loc m (Finsupp.single [] 1) = StateSum.toFinsupp l) :
    stateOp threeModel.loc (rotated k m) (Finsupp.single [] 1) =
      StateSum.toFinsupp (turnList l) := by
  have hmid : ∀ x y : Fin 3,
      stateOp threeModel.loc (whisk (ZMod 13) (strands 1) (strands 1) m)
        (Finsupp.single [x, y] 1) = embed (ZMod 13) [x] [y] (StateSum.toFinsupp l) := fun x y => by
    have h := LinearMap.congr_fun (stateOp_whisk_comp_embed threeModel.loc (strands 1) (strands 1)
      (pre := [x]) (post := [y]) rfl rfl m) (Finsupp.single [] 1)
    rwa [LinearMap.comp_apply, LinearMap.comp_apply, embed_single, hm] at h
  have hcup : stateOp threeModel.loc (layer (S := singleSignature) (ZMod 13) [] (.cup ()) [])
      (Finsupp.single [] 1) =
        Finsupp.single [0, 2] 1 + Finsupp.single [1, 1] 1 + Finsupp.single [2, 0] (-1) := by
    rw [layer, stateOp_ι, labelOp_single, if_pos (by simp)]
    simp [threeModel, StateSum.locOf, threeValue, StateSum.toFinsupp, embed_single, add_assoc]
  rw [rotated, stateOp_mul, stateOp_mul, LinearMap.comp_apply, LinearMap.comp_apply, hcup,
    ← Finsupp.smul_single_one _ (-1 : ZMod 13)]
  simp only [map_add, map_smul, hmid]
  clear hm hmid hcup
  induction l with
  | nil => simp [turnList, StateSum.toFinsupp]
  | cons a l ih =>
    obtain ⟨c, _ | ⟨b, t⟩⟩ := a
    · exact absurd (hl _ List.mem_cons_self) (by simp; omega)
    have ht : t.length + 1 = k := hl _ List.mem_cons_self
    have hcap : ∀ x y : Fin 3,
        stateOp threeModel.loc (layer (S := singleSignature) (ZMod 13) [] (.cap ()) (strands k))
          (Finsupp.single (x :: b :: (t ++ [y])) c) =
        c • embed (ZMod 13) [] (t ++ [y]) (threeModel.loc (.cap ()) [x, b]) := fun x y => by
      rw [← Finsupp.smul_single_one _ c, map_smul, layer, stateOp_ι,
        show x :: b :: (t ++ [y]) = [] ++ [x, b] ++ (t ++ [y]) from rfl,
        labelOp_single_context _ _ (by simp) (by simp [ht])]
    have hcons : StateSum.toFinsupp ((c, b :: t) :: l) =
        Finsupp.single (b :: t) c + StateSum.toFinsupp l := by simp [StateSum.toFinsupp]
    simp only [hcons, map_add, smul_add, embed_single, List.cons_append, List.nil_append,
      hcap] at ih ⊢
    have ih' := ih fun p hp => hl p (List.mem_cons_of_mem _ hp)
    rw [show turnList ((c, b :: t) :: l) =
      ((if b = 1 then c else -c), t ++ [b]) :: turnList l from rfl]
    simp only [StateSum.toFinsupp, List.map_cons, List.sum_cons] at ih' ⊢
    rw [← ih']
    fin_cases b <;>
      simp [threeModel, StateSum.locOf, threeValue, StateSum.toFinsupp, embed_single] <;> abel

/-- The state sum of a repeatedly turned combination. -/
theorem stateOp_rotated_iterate {k : ℕ} (hk : 0 < k) {m : singleSignature.Diagram (ZMod 13)}
    {l : List (ZMod 13 × List (Fin 3))} (hl : ∀ p ∈ l, p.2.length = k)
    (hm : stateOp threeModel.loc m (Finsupp.single [] 1) = StateSum.toFinsupp l) :
    ∀ i, (∀ p ∈ turnList^[i] l, p.2.length = k) ∧
      stateOp threeModel.loc ((rotated k)^[i] m) (Finsupp.single [] 1) =
        StateSum.toFinsupp (turnList^[i] l)
  | 0 => ⟨hl, hm⟩
  | i + 1 => by
    obtain ⟨h₁, h₂⟩ := stateOp_rotated_iterate hk hl hm i
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨fun p hp => ?_, stateOp_rotated hk h₁ h₂⟩
    obtain ⟨⟨c, u⟩, hu, rfl⟩ := List.mem_map.1 hp
    have := h₁ _ hu
    rcases u with _ | ⟨b, u⟩ <;> simp_all

/-- The weighted states of the five-sided face less those of the turned trees and strands. -/
def pentagonStates : List (ZMod 13 × List (Fin 3)) :=
  StateSum.evalLayers threeValue (polygonLayers 3) [] ++ (List.range 5).flatMap fun i =>
    ((turnList^[i] (StateSum.evalLayers threeValue fiveTreeLayers [])).map
      fun r => ((-1 : ZMod 13) * r.1, r.2)) ++
      turnList^[i] (StateSum.evalLayers threeValue strandVertexLayers [])

/-- A weighted state added to a list without repeated states. -/
def addTerm (a : ZMod 13 × List (Fin 3)) :
    List (ZMod 13 × List (Fin 3)) → List (ZMod 13 × List (Fin 3))
  | [] => [a]
  | b :: l => if a.2 = b.2 then (a.1 + b.1, b.2) :: l else b :: addTerm a l

/-- Adding a weighted state adds it to the combination. -/
theorem toFinsupp_addTerm (a : ZMod 13 × List (Fin 3)) :
    ∀ l, StateSum.toFinsupp (addTerm a l) = Finsupp.single a.2 a.1 + StateSum.toFinsupp l
  | [] => by simp [addTerm, StateSum.toFinsupp]
  | b :: l => by
    rw [addTerm]
    split_ifs with h
    · simp [StateSum.toFinsupp, h, add_assoc]
    · simp only [StateSum.toFinsupp, List.map_cons, List.sum_cons]
      have ih := toFinsupp_addTerm a l
      simp only [StateSum.toFinsupp] at ih
      rw [ih]
      abel

/-- The coefficients vanish when they do after collecting the states. -/
theorem coeffOf_eq_zero_of_collect (l : List (ZMod 13 × List (Fin 3)))
    (h : (l.foldr addTerm []).all (fun p => decide (p.1 = 0)) = true) (o : List (Fin 3)) :
    StateSum.coeffOf l o = 0 := by
  have e : StateSum.toFinsupp (l.foldr addTerm []) = StateSum.toFinsupp l := by
    clear h
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.foldr_cons, toFinsupp_addTerm, ih]
      simp [StateSum.toFinsupp]
  have z : StateSum.toFinsupp (l.foldr addTerm []) = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    rw [of_decide_eq_true (List.all_eq_true.1 h p hp), Finsupp.single_zero]
  rw [← StateSum.toFinsupp_apply, ← e, z]
  rfl

/-- Turning a difference. -/
theorem rotated_iterate_sub : ∀ (i : ℕ) (a b : singleSignature.Diagram K),
    (rotated 5)^[i] (a - b) = (rotated 5)^[i] a - (rotated 5)^[i] b
  | 0, _, _ => rfl
  | i + 1, a, b => by
    rw [Function.iterate_succ_apply', rotated_iterate_sub i, rotated_sub,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

/-- Isotopy and all six relations hold in the three-dimensional model at a square root of `-1`. -/
theorem three_vanishes {x y : List singleSignature.Colour} {ρ : singleSignature.Diagram (ZMod 13)}
    (hρ : ρ ∈ singleSignature.isotopyRelations (ZMod 13) x y ∪ singleRelations rootNegOne x y)
    {s : List (Fin 3)} (hs : s ∈ threeModel.states x) :
    stateOp threeModel.loc ρ (Finsupp.single s 1) = 0 := by
  have hs' := (List.Forall₂.length_eq hs).symm
  rcases hρ with ⟨u, w, hm, rfl⟩ | hρ
  · cases hm with
    | exchange a p b p' c =>
      refine threeModel.stateOp_exch (act := fun _ _ => ()) (reg := fun _ => ()) (a := ())
        (y := a ++ p.cod ++ b ++ p'.cod ++ c)
        ⟨a, p, b, p', c, ⟨rfl, rfl, by simp [List.append_assoc], rfl, rfl,
          by simp [List.append_assoc], by simp [isDiag_nil_iff]⟩, ⟨rfl, rfl,
          by simp [List.append_assoc], rfl, rfl, by simp [List.append_assoc],
          by simp [isDiag_nil_iff]⟩, ?_⟩ hs
      simp [layerProd]
    | zigzagLeft c =>
      refine StateSum.stateOp_eq_zero_of_evalTerms threeValue
        [(1, [([], .cup c, [c]), ([c], .cap c, [])]), (-1, [])] s
        (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) ?_
      obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hs'
      cases c
      fin_cases i <;> decide
    | zigzagRight c =>
      refine StateSum.stateOp_eq_zero_of_evalTerms threeValue
        [(1, [([c], .cup c, []), ([], .cap c, [c])]), (-1, [])] s
        (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) ?_
      obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hs'
      cases c
      fin_cases i <;> decide
    | turn e c t h =>
      obtain rfl := List.length_eq_zero_iff.1 hs'
      obtain ⟨rfl, rfl⟩ := List.cons.inj h.symm
      refine StateSum.stateOp_eq_zero_of_evalTerms threeValue
        [(1, [([], .cup (), []), ([()], .vertex e, [()]), ([], .cap (), [(), (), ()])]),
          (-1, [([], .vertex e, [])])] []
        (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) ?_
      cases e
      decide
  · clear hs'
    revert s
    refine singleRelations_induction (P := fun x _ m => ∀ {s : List (Fin 3)},
      s ∈ threeModel.states x → stateOp threeModel.loc m (Finsupp.single s 1) = 0) hρ ?zero ?loop
      ?monogon ?bigon ?triangle ?square ?pentagon
    case zero => simp
    case loop =>
      intro s hs
      have hs' := (List.Forall₂.length_eq hs).symm
      have e : power rootNegOne 10 + power rootNegOne 8 + power rootNegOne 2 + 1 +
          power rootNegOne (-2) + power rootNegOne (-8) + power rootNegOne (-10) =
            (-1 : ZMod 13) := by decide
      refine StateSum.stateOp_eq_zero_of_evalTerms threeValue [(1, loopLayers), (1, [])] s
        (by rw [e]; simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) ?_
      obtain rfl := List.length_eq_zero_iff.1 hs'
      decide
    case monogon =>
      intro s hs
      have hs' := (List.Forall₂.length_eq hs).symm
      refine StateSum.stateOp_eq_zero_of_evalTerms threeValue [(1, monogonLayers)] s
        (by simp [layerProd]) ?_
      obtain rfl := List.length_eq_zero_iff.1 hs'
      decide
    case bigon =>
      intro s hs
      have hs' := (List.Forall₂.length_eq hs).symm
      have e : power rootNegOne 6 + power rootNegOne 4 + power rootNegOne 2 +
          power rootNegOne (-2) + power rootNegOne (-4) + power rootNegOne (-6) =
            (-2 : ZMod 13) := by decide
      refine StateSum.stateOp_eq_zero_of_evalTerms threeValue [(1, bigonLayers), (-2, [])] s
        (by rw [e]; simp [layerProd]) ?_
      obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hs'
      fin_cases i <;> decide
    case triangle =>
      intro s hs
      have hs' := (List.Forall₂.length_eq hs).symm
      have e : power rootNegOne 4 + 1 + power rootNegOne (-4) = (3 : ZMod 13) := by decide
      refine StateSum.stateOp_eq_zero_of_evalTerms threeValue
        [(1, polygonLayers 1), (-3, [between 0 (.vertex ()) 0])] s
        (by rw [e]; simp [layerProd, sub_eq_add_neg]) ?_
      obtain rfl := List.length_eq_zero_iff.1 hs'
      decide +kernel
    case square =>
      intro s hs
      have hs' := (List.Forall₂.length_eq hs).symm
      have e₁ : power rootNegOne 2 + power rootNegOne (-2) = (-2 : ZMod 13) := by decide
      have e₂ : power rootNegOne 2 + 1 + power rootNegOne (-2) = (-1 : ZMod 13) := by decide
      refine StateSum.stateOp_eq_zero_of_evalTerms threeValue
        [(1, polygonLayers 2), (-2, treeLayers), (-2, turnedLayers 4 treeLayers),
          (1, [between 0 (.cup ()) 0, between 2 (.cup ()) 0]),
          (1, [between 0 (.cup ()) 0, between 1 (.cup ()) 1])] s
        (by rw [e₁, e₂, rotated_layerProd]; simp [layerProd, sub_eq_add_neg, smul_add]; abel) ?_
      obtain rfl := List.length_eq_zero_iff.1 hs'
      decide +kernel
    case pentagon =>
      intro s hs
      have hs' := (List.Forall₂.length_eq hs).symm
      obtain rfl := List.length_eq_zero_iff.1 hs'
      have h₁ := stateOp_rotated_iterate (k := 5) (by omega)
        (l := StateSum.evalLayers threeValue fiveTreeLayers []) (by decide +kernel)
        (StateSum.stateOp_prod threeValue fiveTreeLayers [])
      have h₂ := stateOp_rotated_iterate (k := 5) (by omega)
        (l := StateSum.evalLayers threeValue strandVertexLayers []) (by decide +kernel)
        (StateSum.stateOp_prod threeValue strandVertexLayers [])
      have hz : StateSum.toFinsupp pentagonStates = 0 := Finsupp.ext fun o => by
        rw [StateSum.toFinsupp_apply,
          coeffOf_eq_zero_of_collect _ (by decide +kernel) o, Finsupp.zero_apply]
      refine Eq.trans ?_ hz
      simp only [pentagonStates, List.range_succ, List.range_zero, List.nil_append,
        List.cons_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        StateSum.toFinsupp_append, StateSum.toFinsupp_map_mul, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add, map_sub, map_add, LinearMap.sub_apply,
        LinearMap.add_apply, rotated_iterate_sub, (h₁ _).2, (h₂ _).2, layerProd,
        ← StateSum.stateOp_prod]
      simp only [show threeModel.loc = StateSum.locOf threeValue from rfl, neg_smul, one_smul]
      abel

end Skein.G2.ThreeModel
