/-
The pieces of G2 webs as morphisms of representations, and paths of weights.
-/
import Canon.Lemmas.Skein.Spider.G2.Model
import Canon.Lemmas.WebCategory.InvariantPaths

/-!
# The realization of the state model

Cup, cap and vertex commute with the generators of `U_q(g_2)`.  The weights of the seven labels,
the label of weight zero moving at the short node, give the lists of labels at which invariants
are detected.

* `Skein.G2.realization`: the coordinates of the model.
* `Skein.G2.exists_realizes_piece`: every piece is a morphism.
* `Skein.G2.pathData`, `Skein.G2.mem_pathList`: the paths, listed.
-/

open CategoryTheory MonoidalCategory QuantumGroup PresentedBicategory

namespace Skein.G2

open PlanarWebSignature

/-- The formal test that a piece commutes with a generator on a state. -/
def commutesAt (p : singleSignature.Piece) (g : Gen) (s : List Label) : Bool :=
  vanishes (((pieceList p s).flatMap fun r => (g.act r.2).map fun o => (r.1 * o.1, o.2)) ++
    ((g.act s).flatMap fun r => (pieceList p r.2).map fun o =>
      (⟨-1, 0, 0⟩ * (r.1 * o.1), o.2)))

/-- The weight of a list of labels. -/
def stateWeight (s : List Label) (i : Fin 2) : ℤ :=
  (s.map fun l => G2Fundamental.weight l i).sum

/-- The lists of `n` labels whose final segments have antidominant weights, the label of weight
zero being followed by a negative short coordinate. -/
def finalSegments : ℕ → List (List Label)
  | 0 => [[]]
  | n + 1 => (finalSegments n).flatMap fun s => ((List.finRange 7).filter fun l =>
      decide (stateWeight (l :: s) 0 ≤ 0 ∧ stateWeight (l :: s) 1 ≤ 0 ∧
        (l = 3 → stateWeight s 0 < 0))).map (· :: s)

/-- The paths of weight zero with `n` steps. -/
def pathList (n : ℕ) : List (List Label) :=
  (finalSegments n).filter fun s => decide (stateWeight s 0 = 0 ∧ stateWeight s 1 = 0)

noncomputable section

variable {K : Type} [Field K] (q : Kˣ) [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The coordinates of the model. -/
abbrev realization : StrandRealization (model q) (Uq K q (RootDatum.rootLattice CartanDatum.typeG2)) :=
  strandModelRealization q (model q) fun _ _ => trivial

/-- The combination of a list pushed through lists. -/
theorem vec_flatMap (f : List Label → List (B2.Mono × List Label))
    (l : List (B2.Mono × List Label)) :
    B2.Mono.vec q (l.flatMap fun r => (f r.2).map fun o => (r.1 * o.1, o.2)) =
      Finsupp.linearCombination K (fun s => B2.Mono.vec q (f s)) (B2.Mono.vec q l) := by
  induction l with
  | nil => simp
  | cons r l ih =>
    obtain ⟨n, t⟩ := r
    rw [List.flatMap_cons, B2.Mono.vec_append, ih, B2.Mono.vec_cons, map_add,
      Finsupp.linearCombination_single, B2.Mono.vec_map_mul q (qInt_two_ne_zero q)]

/-- The operator of a layer of one piece. -/
theorem stateOp_piece (p : singleSignature.Piece) (t : List Label) :
    stateOp (model q).loc (layer K [] p []) (Finsupp.single t 1) =
      B2.Mono.vec q (pieceList p t) := by
  rw [show (layer K [] p [] : singleSignature.Diagram K) = layerProd K [([], p, [])] by
    simp [layer, layerProd], stateOp_layerProd]
  refine congrArg (B2.Mono.vec q) ?_
  have e : ∀ m : B2.Mono, m * 1 = m := fun m => by
    change B2.Mono.mk (m.c * 1) (m.a + 0) (m.b + 0) = m
    simp
  simp [evalWith, e]

/-- Every piece is a morphism of tensor words. -/
theorem exists_realizes_piece (p : singleSignature.Piece) :
    ∃ φ : tensorWord (realization q).obj p.dom ⟶ tensorWord (realization q).obj p.cod,
      (realization q).Realizes (layer K [] p []) φ := by
  have hcheck : ∀ p ∈ allPieces, ∀ g ∈ Gen.all,
      ∀ s ∈ allStates (Piece.dom (S := singleSignature) p).length, commutesAt p g s = true := by
    decide +kernel
  refine exists_hom_of_commutes q (fun _ _ => trivial) (stateOp (model q).loc (layer K [] p []))
    (fun w hw => (model q).stateOp_mem
      (show layer K [] p [] ∈ webSpan K p.dom p.cod from
        ι_mem_cells ⟨rfl, rfl, by simp, by simp [isDiag_nil_iff]⟩) hw)
    (fun g s hs => ?_)
  have h := B2.Mono.vec_eq_zero q (qInt_two_ne_zero q)
    (hcheck p (mem_allPieces p) g (Gen.mem_all g) s ((mem_states_iff q).1 hs ▸ mem_allStates s))
  have hv : ∀ (l : List (B2.Mono × List Label)), B2.Mono.vec q (l.flatMap fun r =>
      (pieceList p r.2).map fun o => ((⟨-1, 0, 0⟩ : B2.Mono) * (r.1 * o.1), o.2)) =
        -B2.Mono.vec q (l.flatMap fun r =>
          (pieceList p r.2).map fun o => (r.1 * o.1, o.2)) := by
    intro l
    rw [show (l.flatMap fun r => (pieceList p r.2).map fun o =>
        ((⟨-1, 0, 0⟩ : B2.Mono) * (r.1 * o.1), o.2)) =
        (l.flatMap fun r => (pieceList p r.2).map fun o => (r.1 * o.1, o.2)).map
          fun o => ((⟨-1, 0, 0⟩ : B2.Mono) * o.1, o.2) by
        simp [List.map_flatMap, Function.comp_def],
      B2.Mono.vec_map_mul q (qInt_two_ne_zero q)]
    simp [B2.Mono.eval_mk]
  rw [B2.Mono.vec_append, hv, vec_flatMap, vec_flatMap, ← sub_eq_add_neg, sub_eq_zero] at h
  rw [actOp_single, stateOp_piece]
  refine h.trans ?_
  induction B2.Mono.vec (K := K) q (g.act s) using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' => rw [map_add, map_add, hf, hf']
  | single t c => rw [← Finsupp.smul_single_one, map_smul, map_smul, stateOp_piece]; simp

/-- The weights of the labels, ranked by their number; the label of weight zero moves at the
short node. -/
def pathData : (realization q).PathData where
  wt _ l := G2Fundamental.weight l
  rank _ l := l.val
  Flat _ l i := l = 3 ∧ i = 0
  coord_K c i x l := by
    have h := Finsupp.ext_iff.1 (strandCoord_rho q (.torus i) c x) l
    simp only [Gen.elt] at h
    refine h.trans ?_
    change _ = _ * strandCoord q c x l
    generalize strandCoord q c x = v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, Finsupp.add_apply, mul_add]
    | single a r =>
      by_cases ha : a = l
      · subst ha
        have e : (q ^ CartanDatum.typeG2.d i) ^ G2Fundamental.weight a i =
            q ^ torusExponent i a := by
          rw [← zpow_natCast, ← zpow_mul]
          fin_cases i <;> rfl
        rw [e]
        simp [labelOpOf, mul_comm]
      · simp [labelOpOf, ha]
  coord_F c i x l' hx := by
    refine (strandCoord_apply q c _ l').trans ?_
    refine (congrFun (fundamental_rho q (.lowering i) x) l').trans ?_
    obtain ⟨y, rfl⟩ : ∃ y : Fin 7 → K, y = x := ⟨x, rfl⟩
    change Matrix.mulVec (G2Fundamental.f q i) y l' = 0
    rw [Matrix.mulVec_eq_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : a.val < l'.val
    · simp [show y a = 0 from hx a ha]
    · have h0 : G2Fundamental.f q i l' a = 0 := by
        revert ha
        fin_cases i <;> fin_cases a <;> fin_cases l' <;> simp [G2Fundamental.f]
      simp [h0]
  flat_wt c l i h := by
    obtain ⟨rfl, rfl⟩ := h
    rfl
  flat_move c l i h := by
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨4, qInt q 2, qInt_two_ne_zero q, fun x _ => ?_⟩
    refine (strandCoord_apply q c _ 4).trans ?_
    refine (congrFun (fundamental_rho q (.lowering 0) x) 4).trans ?_
    obtain ⟨y, rfl⟩ : ∃ y : Fin 7 → K, y = x := ⟨x, rfl⟩
    change Matrix.mulVec (G2Fundamental.f q 0) y 4 = qInt q 2 * y 3
    simp [Matrix.mulVec, dotProduct, G2Fundamental.f, Fin.sum_univ_succ]

/-- The weight of a list of labels in the path data. -/
theorem total_eq_stateWeight : ∀ {x : List singleSignature.Colour} {s : List Label},
    x.length = s.length → ∀ i, (pathData q).total x s i = stateWeight s i
  | [], [], _, _ => by simp [StrandRealization.PathData.total, stateWeight]
  | _ :: _, _ :: _, h, i => by
    rw [StrandRealization.PathData.total, total_eq_stateWeight (Nat.succ.inj h)]
    simp [stateWeight, pathData]

/-- A path is among the final segments. -/
theorem mem_finalSegments : ∀ {x : List singleSignature.Colour} {s : List Label},
    (pathData q).IsPath x s → x.length = s.length ∧ s ∈ finalSegments s.length
  | [], [], _ => ⟨rfl, List.mem_singleton.2 rfl⟩
  | c :: x, l :: s, h => by
    obtain ⟨hl, hs⟩ := mem_finalSegments h.1
    refine ⟨congrArg Nat.succ hl, List.mem_flatMap.2 ⟨s, hs, List.mem_map.2 ⟨l, ?_, rfl⟩⟩⟩
    refine List.mem_filter.2 ⟨List.mem_finRange l, decide_eq_true ⟨?_, ?_, fun e => ?_⟩⟩
    · have h' := h.2.1 0
      rw [total_eq_stateWeight q hl] at h'
      simpa [stateWeight, pathData] using h'
    · have h' := h.2.1 1
      rw [total_eq_stateWeight q hl] at h'
      simpa [stateWeight, pathData] using h'
    · simpa [total_eq_stateWeight q hl] using h.2.2 0 ⟨e, rfl⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- The paths of weight zero are listed. -/
theorem mem_pathList {x : List singleSignature.Colour} {s : List Label}
    (h : (pathData q).IsPath x s) (h0 : ∀ i, (pathData q).total x s i = 0) :
    s ∈ pathList x.length := by
  obtain ⟨hl, hs⟩ := mem_finalSegments q h
  refine List.mem_filter.2 ⟨hl ▸ hs, decide_eq_true ⟨?_, ?_⟩⟩
  · rw [← total_eq_stateWeight q hl]; exact h0 0
  · rw [← total_eq_stateWeight q hl]; exact h0 1

end

end Skein.G2
