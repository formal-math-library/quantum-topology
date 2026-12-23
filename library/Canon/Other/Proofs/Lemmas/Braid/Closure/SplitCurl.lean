import Canon.Other.Proofs.Braid.Markov
import Canon.Other.Proofs.Lemmas.Braid.Word.InclusionPure
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Closure
import Canon.Other.Proofs.Lemmas.Knot.BlackboardDiagram
import Canon.Other.Proofs.Lemmas.Knot.BlowUpDiagram
import Canon.Other.Proofs.Lemmas.Knot.DiagramIndices
import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanBraid.Edges
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SplitKirby
import Canon.Other.Proofs.Manifold.Surgery.Presentation

/-!
# A blow-up as a closed braid

Two more strands with one crossing on the right of a braid word close to a curl beside the closed
word. So a blow-up of a closed braid closes the braid beside a curl.

## Main result

* `Canon.SpatialFramedLink.IsUnitCircleAdded.exists_isLabelledClosure`
-/

noncomputable section

namespace Canon

namespace BraidWord

open BraidGroup

variable {n : ℕ}

/-- The word with two more strands on the right and one crossing of them at the bottom. -/
def withCurl (w : BraidWord n) (o : Bool) : BraidWord (n + 1 + 1) :=
  w.map (fun l => (Fin.castLE (by omega) l.1, l.2)) ++ [(Fin.last n, o)]

theorem ofWord_withCurl (w : BraidWord n) (o : Bool) :
    ofWord (w.withCurl o) = stabilization n.succ_pos (inclusion n.le_succ (ofWord w)) o := by
  rw [withCurl, ofWord_append, ofWord_map_inclusion (show n ≤ n + 1 + 1 by omega) w _ fun _ => rfl,
    stabilization, inclusion_inclusion]
  cases o <;> simp <;> rfl

/-- The closed word beside a curl. -/
theorem isIso_closureDiagram_withCurl (w : BraidWord n) (o : Bool) {C : LinkDiagram}
    (hC : C.IsIso (closureDiagram ([(0, o)] : BraidWord 2))) :
    (w.closureDiagram.disjointUnion C).IsIso (w.withCurl o).closureDiagram := by
  set v : BraidWord 2 := [(0, o)]
  set W := w.withCurl o with hW
  have hlen : w.length + v.length = W.length := by simp [hW, withCurl, v]
  obtain ⟨hfree, e₂, hpos, hedge⟩ := hC
  let ι₁ : Fin w.length → Fin W.length := fun c => finCongr hlen (Fin.castAdd _ c)
  let ι₂ : Fin v.length → Fin W.length := fun c => finCongr hlen (Fin.natAdd _ c)
  let P₁ : Fin n → Fin (n + 1 + 1) := Fin.castLE (by omega)
  let P₂ : Fin 2 → Fin (n + 1 + 1) := fun j => ⟨n + j, by omega⟩
  have get₁ : ∀ c, W.get (ι₁ c) = (Fin.castLE (by omega) (w.get c).1, (w.get c).2) := fun c => by
    simp [hW, withCurl, ι₁, List.getElem_append_left]
  have get₂ : ∀ c, W.get (ι₂ c) = (Fin.last n, o) := fun c => by
    obtain rfl : c = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by
      have h : (c : ℕ) < ([(0, o)] : BraidWord 2).length := c.isLt
      show (c : ℕ) = 0
      simp only [List.length_singleton] at h
      omega)
    simp [hW, withCurl, ι₂, List.getElem_append_right]
  have cover : ∀ j, (∃ c, ι₁ c = j) ∨ ∃ c, ι₂ c = j := fun j => by
    obtain ⟨j, rfl⟩ := (finCongr hlen).surjective j
    refine Fin.addCases (fun c => .inl ⟨c, rfl⟩) (fun c => .inr ⟨c, rfl⟩) j
  have lt₁ : ∀ c d, ι₁ c < ι₁ d ↔ c < d := fun c d => Iff.rfl
  have touch₁ : ∀ c p, W.Touches (ι₁ c) (P₁ p) ↔ w.Touches c p := fun c p => by
    unfold Touches
    rw [get₁]
    simp [P₁, left, right, Fin.ext_iff]
  have untouch₂ : ∀ c p, ¬ W.Touches (ι₂ c) (P₁ p) := fun c p => by
    unfold Touches
    rw [get₂]
    simp [P₁, left, right, Fin.ext_iff]
    omega
  have touch₂ : ∀ c j, W.Touches (ι₂ c) (P₂ j) := fun c j => by
    unfold Touches
    rw [get₂]
    simp only [P₂, left, right, Fin.ext_iff, Fin.val_last]
    omega
  have untouch₁ : ∀ c j, ¬ W.Touches (ι₁ c) (P₂ j) := fun c j => by
    unfold Touches
    rw [get₁]
    simp [P₂, left, right, Fin.ext_iff]
    omega
  have next₁ : ∀ c p, w.Touches c p → W.nextCrossing (P₁ p) (ι₁ c) = ι₁ (w.nextCrossing p c) :=
    fun c p hc => by
    refine nextCrossing_eq ((touch₁ c p).2 hc) ((touch₁ _ p).2 (w.touches_nextCrossing hc)) ?_
    rcases nextCrossing_spec hc with ⟨h, hb⟩ | ⟨ha, hb⟩
    · refine .inl ⟨(lt₁ _ _).2 h, fun j h₁ h₂ hj => ?_⟩
      rcases cover j with ⟨j, rfl⟩ | ⟨j, rfl⟩
      exacts [hb j ((lt₁ _ _).1 h₁) ((lt₁ _ _).1 h₂) ((touch₁ j p).1 hj), untouch₂ _ _ hj]
    · refine .inr ⟨fun j h₁ hj => ?_, fun j h₂ hj => ?_⟩ <;>
        rcases cover j with ⟨j, rfl⟩ | ⟨j, rfl⟩
      exacts [ha j ((lt₁ _ _).1 h₁) ((touch₁ j p).1 hj), untouch₂ _ _ hj,
        hb j ((lt₁ _ _).1 h₂) ((touch₁ j p).1 hj), untouch₂ _ _ hj]
  have next₂ : ∀ c j, v.Touches c j → W.nextCrossing (P₂ j) (ι₂ c) = ι₂ (v.nextCrossing j c) :=
    fun c j _ => by
    have hsub : Subsingleton (Fin v.length) := by
      simp only [v, List.length_singleton]; infer_instance
    rw [Subsingleton.elim (v.nextCrossing j c) c]
    refine nextCrossing_eq (touch₂ c j) (touch₂ c j) (.inr ⟨fun i h hi => ?_, fun i h hi => ?_⟩) <;>
      rcases cover i with ⟨i, rfl⟩ | ⟨i, rfl⟩
    exacts [untouch₁ _ _ hi, h.ne (by rw [Subsingleton.elim i c]), untouch₁ _ _ hi,
      h.ne (by rw [Subsingleton.elim i c])]
  let E := (finSumFinEquiv.symm.trans
    (((Equiv.refl (Fin w.closureDiagram.numCrossings)).sumCongr e₂).trans finSumFinEquiv)).trans
      (finCongr hlen)
  have hE₁ : ∀ c, E (Fin.castAdd _ c) = ι₁ c := fun c =>
    congrArg (fun z => finCongr hlen (finSumFinEquiv (((Equiv.refl _).sumCongr e₂) z)))
      (finSumFinEquiv_symm_apply_castAdd c)
  have hE₂ : ∀ c, E (Fin.natAdd _ c) = ι₂ (e₂ c) := fun c =>
    congrArg (fun z => finCongr hlen (finSumFinEquiv (((Equiv.refl _).sumCongr e₂) z)))
      (finSumFinEquiv_symm_apply_natAdd c)
  refine ⟨?_, E, fun c => ?_, fun x => ?_⟩
  · -- no new position is free
    show (Finset.univ.filter fun p => ∀ c, ¬ w.Touches c p).card + C.numFreeCircles =
      (Finset.univ.filter fun p => ∀ c, ¬ W.Touches c p).card
    have h0 : C.numFreeCircles = 0 := hfree.trans (by cases o <;> decide)
    rw [h0, add_zero]
    refine Finset.card_bij (fun p _ => P₁ p) (fun p hp => ?_)
      (fun _ _ _ _ h => Fin.castLE_injective _ h) (fun p hp => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      intro c hc
      rcases cover c with ⟨c, rfl⟩ | ⟨c, rfl⟩
      exacts [hp c ((touch₁ c p).1 hc), untouch₂ _ _ hc]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rcases lt_or_ge (p : ℕ) n with h | h
      · exact ⟨⟨p, h⟩, fun c hc => hp _ ((touch₁ c _).2 hc), Fin.ext rfl⟩
      · refine absurd ?_ (hp (ι₂ ⟨0, Nat.zero_lt_one⟩))
        rw [show p = P₂ ⟨p - n, by omega⟩ from Fin.ext (by simp [P₂]; omega)]
        exact touch₂ _ _
  · show (W.get (E c)).2 = Sum.elim w.closureDiagram.isPositive C.isPositive _
    refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · rw [hE₁, finSumFinEquiv_symm_apply_castAdd]
      exact congrArg Prod.snd (get₁ c)
    · rw [hE₂, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr, ← hpos c]
      refine (congrArg Prod.snd (get₂ (e₂ c))).trans ?_
      obtain hc : e₂ c = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 (e₂ c).isLt)
      rw [hc]
      rfl
  · obtain ⟨y, rfl⟩ := (w.closureDiagram.sumSlots C.toUnorientedDiagram).surjective x
    set σ := w.closureDiagram.sumSlots C.toUnorientedDiagram
    rw [show (w.closureDiagram.disjointUnion C).edge (σ y) =
      σ (w.closureDiagram.edge.sumCongr C.edge y) from
        congrArg (fun z => σ (w.closureDiagram.edge.sumCongr C.edge z)) (σ.symm_apply_apply y)]
    rcases y with y | y
    · have h := edge_map_of_next (w' := W) (e := ι₁) (P := P₁) (Fin.castLE_injective _)
        (fun c => by rw [get₁]; exact Fin.ext rfl) (fun c => by rw [get₁]; exact Fin.ext rfl)
        (fun c => congrArg Prod.snd (get₁ c)) next₁ y
      have k : ∀ z, Prod.map E id (σ (Sum.inl z)) = Prod.map ι₁ id z := fun z =>
        Prod.ext (hE₁ _) rfl
      show Prod.map E id (σ (Sum.inl _)) = W.closureDiagram.edge (Prod.map E id (σ (Sum.inl y)))
      exact (k _).trans (h.trans (congrArg _ (k y)).symm)
    · have h := edge_map_of_next (w' := W) (e := ι₂) (P := P₂)
        (fun a b h => Fin.ext (by simpa [P₂] using congrArg Fin.val h))
        (fun c => by rw [get₂]; exact Fin.ext (by simp [P₂, right, v]))
        (fun c => by rw [get₂]; exact Fin.ext (by simp [P₂, left, v]))
        (fun c => by rw [get₂]; simp [v]) next₂ (Prod.map e₂ id y)
      erw [← hedge y] at h
      have k : ∀ z, Prod.map E id (σ (Sum.inr z)) = Prod.map ι₂ id (Prod.map e₂ id z) := fun z =>
        Prod.ext (hE₂ _) rfl
      show Prod.map E id (σ (Sum.inr _)) = W.closureDiagram.edge (Prod.map E id (σ (Sum.inr y)))
      exact (k _).trans (h.trans (congrArg _ (k y)).symm)

end BraidWord

namespace SpatialFramedLink

open BraidGroup

/-- A blow-up of the closure of a braid closes the braid beside a curl, up to isotopy without
directions, and the sign of the curl adds to the indices of inertia. -/
theorem IsUnitCircleAdded.exists_isLabelledClosure {A B : SpatialFramedLink}
    (h : A.IsUnitCircleAdded B) {n : ℕ} {β : BraidGroup n} {f : Fin n → Fin A.numComponents}
    (hA : β.IsLabelledClosure A f) :
    ∃ (o : Bool) (B' : SpatialFramedLink) (f' : Fin (n + 1 + 1) → Fin B'.numComponents),
      B.IsIsotopicUnoriented B' ∧
      (stabilization n.succ_pos (inclusion n.le_succ β) o).IsLabelledClosure B' f' ∧
      B'.numComponents = A.numComponents + 1 ∧
      B.sigmaPos = A.sigmaPos + cond o 1 0 ∧ B.sigmaNeg = A.sigmaNeg + cond o 0 1 := by
  obtain ⟨w, hw, hD⟩ := hA.isFramedClosure
  obtain ⟨C, B', hC, hB, hU⟩ := h.exists_split_of_representsFramed hD
  obtain ⟨o, hi, hCp, hCn⟩ : ∃ o, C.IsIso (BraidWord.closureDiagram ([(0, o)] : BraidWord 2)) ∧
      C.positiveIndex = cond o 1 0 ∧ C.negativeIndex = cond o 0 1 := by
    rcases hC with rfl | rfl
    exacts [⟨true, ⟨by decide, Equiv.refl _, by decide, by decide⟩, LinkDiagram.indices_curl⟩,
      ⟨false, ⟨by decide, Equiv.refl _, by decide, by decide⟩, LinkDiagram.indices_curl_mirror⟩]
  obtain ⟨f', hf'⟩ := isFramedClosure_iff_exists_isLabelledClosure.1
    (show (stabilization n.succ_pos (inclusion n.le_succ β) o).IsFramedClosure B' from
      ⟨w.withCurl o, by rw [BraidWord.ofWord_withCurl, hw],
        hU.of_isIso (w.isIso_closureDiagram_withCurl o hi)⟩)
  obtain ⟨hUp, hUn⟩ := hU.indices_eq_inertia
  obtain ⟨hDp, hDn⟩ := hD.indices_eq_inertia
  obtain ⟨hp, hn⟩ := hB.inertia_eq
  obtain ⟨κ, hl, hr⟩ :=
    (LinkDiagram.Split.disjointUnion w.closureDiagram C).exists_componentEquiv
  obtain ⟨hsp, hsn⟩ := (LinkDiagram.Split.disjointUnion w.closureDiagram C).index_eq hl hr
  obtain ⟨e, -⟩ := id h
  obtain ⟨r, e', -⟩ := id hB
  refine ⟨o, B', f', hB, hf', ?_, ?_, ?_⟩
  · have h₂ : B.numComponents = B'.numComponents := Fin.equiv_iff_eq.1 ⟨e'⟩
    have h₁ := Fintype.card_congr e
    simp only [Fintype.card_option, Fintype.card_fin] at h₁
    omega
  · rw [sigmaPos, sigmaPos, ← hp, ← hUp, ← hDp, hsp, hCp]
  · rw [sigmaNeg, sigmaNeg, ← hn, ← hUn, ← hDn, hsn, hCn]

end SpatialFramedLink

end Canon

end
