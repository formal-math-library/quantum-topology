import Canon.Other.Proofs.Lemmas.FiniteType.ConnectSum.At
import Canon.Other.Proofs.Lemmas.FiniteType.Strand.Deframing
import Canon.Other.Proofs.FiniteType.Kontsevich.FramedLink

/-!
# Deframing of a connected sum at a component

Self chords of a diagram spliced into a component stay self chords, so the deframing on the
components is multiplicative for the connected sum at a component, and on one circle it is the
deframing of the circle.

## Main results

* `Canon.FiniteType.ChordSpace.deframeOnComponents_connectSumAt`
* `Canon.FiniteType.ChordSpace.deframeOnComponents_circle`
* `Canon.FiniteType.UnframedCircleSeries.deframeOnComponents_connectSumAt`
* `Canon.FiniteType.UnframedCircleSeries.deframeOnComponents_foldr`
-/

noncomputable section

namespace Canon.FiniteType

variable {X : Skeleton} {R : Type*} [CommRing R] {i j n : ℕ} {α β : Type*} [DecidableEq α]
  [DecidableEq β] [Fintype α] [Fintype β]

attribute [local instance 2000] instBEqOfDecidableEq

open ChordWord

namespace FramedChordSpace

/-- The connected sum of the classes of words. -/
lemma connectSumAt_classOf (c : X.Component) (h : i + j = n) {w : X.Component → List α}
    (hi : Fintype.card α = i) (hw : ∀ x, ∑ d, (w d).count x = 2)
    {v : Skeleton.circle.Component → List β} (hj : Fintype.card β = j)
    (hv : ∀ y, ∑ d, (v d).count y = 2) :
    connectSumAt c h (classOf R i w) (classOf R j v) =
      classOf R n (spliceWord c w (v (.inl 0))) := by
  rw [show classOf R i w = ofDiagram R ((⟨w, hw⟩ : ChordWord _ α).diagram hi) from
      classOf_word ⟨w, hw⟩ hi,
    show classOf R j v = ofDiagram R ((⟨v, hv⟩ : ChordWord _ β).diagram hj) from
      classOf_word ⟨v, hv⟩ hj, ChordWord.diagram, ChordWord.diagram, connectSumAt_mk]
  refine (classOf_congr ((Fintype.equivFinOfCardEq hi).sumCongr (Fintype.equivFinOfCardEq hj))
    fun d => .of_eq ?_).symm
  by_cases hd : d = c <;> simp [spliceWord, hd, ChordWord.relabel, Function.comp_def]

end FramedChordSpace

namespace ChordSpace

/-- A term of the deframing of spliced words is the connected sum of terms. -/
lemma shrinkTerm_spliceWord (c : X.Component) (h : i + j = n) {w : X.Component → List α}
    (hi : Fintype.card α = i) (hw : ∀ x, ∑ d, (w d).count x = 2)
    {v : Skeleton.circle.Component → List β} (hj : Fintype.card β = j)
    (hv : ∀ y, ∑ d, (v d).count y = 2) (J₁ : Finset α) (J₂ : Finset β) :
    shrinkTerm R n (J₁.disjSum J₂) (spliceWord c w (v (.inl 0))) =
      FramedChordSpace.connectSumAt c h (shrinkTerm R i J₁ w) (shrinkTerm R j J₂ v) := by
  have hcard : Fintype.card (α ⊕ β) = n := by simp [hi, hj, h]
  have hv0 : ∀ y, (v (.inl 0)).count y = 2 := fun y => by simpa using hv y
  have hcountl : ∀ d x, (spliceWord c w (v (.inl 0)) d).count (Sum.inl x) = (w d).count x :=
    fun d x => (count_append_left Sum.inl_injective (fun _ _ => Sum.inr_ne_inl) _ _ _).1
  have hl : ∀ x : α, Sum.inl x ∈ selfChords (spliceWord c w (v (.inl 0))) ↔ x ∈ selfChords w :=
    fun x => by simp only [selfChords, Finset.mem_filter, Finset.mem_univ, true_and, hcountl]
  have hr : ∀ y : β, Sum.inr y ∈ selfChords (spliceWord c w (v (.inl 0))) := fun y =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, c, by
      rw [spliceWord, if_pos rfl,
        (count_append_left Sum.inr_injective (fun _ _ => Sum.inl_ne_inr) _ _ _).2, hv0]⟩
  have h₂ : J₂ ⊆ selfChords v := fun y _ =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, .inl 0, hv0 y⟩
  have hsub : J₁.disjSum J₂ ⊆ selfChords (spliceWord c w (v (.inl 0))) ↔
      J₁ ⊆ selfChords w := by
    simp only [Finset.subset_iff, Sum.forall, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, hl,
      hr, implies_true, and_true]
  unfold shrinkTerm
  by_cases h₁ : J₁ ⊆ selfChords w
  swap
  · rw [if_neg fun h' => h₁ (hsub.1 h'), if_neg h₁, map_zero, LinearMap.zero_apply]
  rw [if_pos (hsub.2 h₁), if_pos h₁, if_pos h₂, map_smul, map_smul, LinearMap.smul_apply,
    smul_smul, Finset.card_disjSum, pow_add, FramedChordSpace.connectSumAt_classOf c h hi
      (fun x => (count_shrink h₁ (fun b _ => hw b) x).trans (hw x)) hj
      (fun y => (count_shrink h₂ (fun b _ => hv b) y).trans (hv y)), mul_comm]
  refine congrArg _ ?_
  let A : X.Component → List (α ⊕ β) := fun d => ((w d).filter (· ∉ J₁)).map .inl
  let K₁ : X.Component → List α := fun d => (J₁.filter (· ∈ w d)).toList
  let B : List (α ⊕ β) := ((v (.inl 0)).filter (· ∉ J₂)).map .inr
  let K₂ : List β := (J₂.filter (· ∈ v (.inl 0))).toList
  let u : X.Component → List (α ⊕ β) := fun d => A d ++ (if d = c then B else [])
  let k : X.Component → List (α ⊕ β) := fun d =>
    (K₁ d).map .inl ++ if d = c then K₂.map .inr else []
  have hu : ∀ d, (spliceWord c w (v (.inl 0)) d).filter (· ∉ J₁.disjSum J₂) = u d := fun d => by
    by_cases hd : d = c <;>
      simp [u, A, B, spliceWord, hd, List.filter_map, Function.comp_def]
  have hperm : ∀ d,
      ((J₁.disjSum J₂).filter (· ∈ spliceWord c w (v (.inl 0)) d)).toList.Perm (k d) := by
    intro d
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ?_).2 fun z => ?_
    · refine List.nodup_append.2 ⟨(Finset.nodup_toList _).map Sum.inl_injective, ?_, ?_⟩
      · split_ifs
        exacts [(Finset.nodup_toList _).map Sum.inr_injective, List.nodup_nil]
      · intro a ha b hb
        obtain ⟨a', -, rfl⟩ := List.mem_map.1 ha
        split_ifs at hb
        · obtain ⟨b', -, rfl⟩ := List.mem_map.1 hb
          exact Sum.inl_ne_inr
        · simp at hb
    · by_cases hd : d = c <;> rcases z with x | y <;> simp [k, K₁, K₂, spliceWord, hd]
  have hcount : ∀ z, ∑ d, (shrink (J₁.disjSum J₂) (spliceWord c w (v (.inl 0))) d).count z = 2 :=
    fun z => by
      have hz : ∀ z, ∑ d, (spliceWord c w (v (.inl 0)) d).count z = 2 := by
        rintro (x | y)
        · rw [count_spliceWord_inl, hw]
        · rw [count_spliceWord_inr, hv0]
      exact (count_shrink (hsub.2 h₁) (fun z _ => hz z) z).trans (hz z)
  refine (classOf_kinks_congr hcard (u' := u) (k' := k) (fun d => .of_eq (hu d)) hperm hcount).trans
    ?_
  set W : X.Component → List (α ⊕ β) := spliceWord c (shrink J₁ w) (shrink J₂ v (.inl 0))
  set P : List (α ⊕ β) := A c
  have hWc : W = Function.update W c
      (P ++ kinks ((K₁ c).map .inl) ++ (B ++ kinks (K₂.map .inr))) := by
    rw [eq_comm, Function.update_eq_self_iff]
    simp [W, P, A, B, K₁, K₂, spliceWord, shrink, map_kinks]
  have hUc : (fun d => u d ++ kinks (k d)) = Function.update W c
      (P ++ B ++ kinks ((K₁ c).map .inl) ++ kinks (K₂.map .inr)) := by
    funext d
    by_cases hd : d = c
    · subst hd
      simp [u, k, P, kinks, List.flatMap_append]
    · simp [u, k, W, A, K₁, hd, spliceWord, shrink, map_kinks]
  rw [hUc]
  conv_rhs => rw [hWc]
  have hWcount : ∀ z, ∑ d, (Function.update W c
      (P ++ kinks ((K₁ c).map .inl) ++ (B ++ kinks (K₂.map .inr))) d).count z = 2 := by
    rw [← hWc]
    rintro (x | y)
    · rw [count_spliceWord_inl, count_shrink h₁ (fun b _ => hw b), hw]
    · rw [count_spliceWord_inr]
      simpa using (count_shrink h₂ (fun b _ => hv b) y).trans (hv y)
  have hB : ∀ z ∈ kinks ((K₁ c).map (Sum.inl : α → α ⊕ β)),
      (kinks ((K₁ c).map (Sum.inl : α → α ⊕ β))).count z = 2 := fun z hz => by
    rw [count_kinks, List.count_eq_one_of_mem ((Finset.nodup_toList _).map Sum.inl_injective)
      (mem_kinks.1 hz)]
  set K : List (α ⊕ β) := kinks ((K₁ c).map .inl)
  set Q : List (α ⊕ β) := kinks (K₂.map .inr)
  refine (classOf_block_to_end (R := R) W c (P ++ B) K Q hcard hB (fun z hz hz' => ?_)
    (count_update_perm ?_ hWcount)).trans ?_
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 (mem_kinks.1 hz)
    simpa using mem_kinks.1 hz'
  · simp only [List.append_assoc]
    exact List.Perm.append_left P (List.perm_append_comm_assoc _ _ _)
  · rw [classOf_block_to_end (R := R) W c P K (B ++ Q) hcard hB (fun z hz hz' => ?_) hWcount]
    · simp only [List.append_assoc]
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 (mem_kinks.1 hz')
      rcases List.mem_append.1 hz with h' | h'
      · simp [B] at h'
      · obtain ⟨y, -, hy⟩ := List.mem_map.1 (mem_kinks.1 h')
        exact Sum.inr_ne_inl hy

/-- On one circle the deframing on the components is the deframing. -/
theorem deframeOnComponents_circle (x : ChordSpace R Skeleton.circle n) :
    deframeOnComponents x = deframe x := by
  suffices key : deframeOnComponents = deframe (R := R) (n := n) from LinearMap.congr_fun key x
  refine linearMap_ext fun D => ?_
  obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
  have hw : ChordDiagram.mk w = (ChordDiagram.mk w.cutOpen).closeUp := by
    rw [ChordDiagram.closeUp_mk]
    exact congrArg _ (ChordWord.ext (funext fun c => by
      rcases c with c | c
      · rw [Subsingleton.elim c 0]; rfl
      · exact c.elim0))
  conv_rhs => rw [hw, ← closeUpEquiv_deframeOnComponents]
  rw [deframeOnComponents_ofDiagram, deframeOnComponents_ofDiagram]
  show ∑ J : Finset (Fin n), shrinkTerm R n J w.word =
    FramedChordSpace.closeUpEquiv (∑ J : Finset (Fin n), shrinkTerm R n J w.cutOpen.word)
  rw [map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  have hJ : ∀ b, (w.word (.inl 0)).count b = 2 := fun b => by simpa using w.count_eq_two b
  have h₁ : J ⊆ selfChords w.word := fun b _ =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, .inl 0, hJ b⟩
  have h₂ : J ⊆ selfChords w.cutOpen.word := fun b _ =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, .inr 0, hJ b⟩
  let U : ChordWord Skeleton.interval (Fin n) :=
    ⟨shrink J w.cutOpen.word, fun b =>
      (count_shrink h₂ (fun b _ => w.cutOpen.count_eq_two b) b).trans (w.cutOpen.count_eq_two b)⟩
  rw [shrinkTerm, if_pos h₁, shrinkTerm, if_pos h₂, map_smul,
    show shrink J w.cutOpen.word = U.word from rfl, classOf_word_fin,
    FramedChordSpace.closeUpEquiv_ofDiagram, ChordDiagram.closeUp_mk, ← classOf_word_fin]
  refine congrArg _ (classOf_congr_order fun c => .of_eq ?_)
  rcases c with c | c
  · rw [Subsingleton.elim c 0]; rfl
  · exact c.elim0

/-- The deframing on the components is multiplicative for the connected sum at a component. -/
theorem deframeOnComponents_connectSumAt (c : X.Component) (h : i + j = n)
    (x : ChordSpace R X i) (y : ChordSpace R Skeleton.circle j) :
    deframeOnComponents (connectSumAt c h x y) =
      FramedChordSpace.connectSumAt c h (deframeOnComponents x) (deframe y) := by
  rw [← deframeOnComponents_circle]
  suffices key : (connectSumAt c h).compr₂ deframeOnComponents =
      (FramedChordSpace.connectSumAt (R := R) c h).compl₁₂ deframeOnComponents
        deframeOnComponents from
    LinearMap.congr_fun (LinearMap.congr_fun key x) y
  refine linearMap_ext fun D => linearMap_ext fun E => ?_
  obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
  obtain ⟨v, rfl⟩ := ChordDiagram.mk_surjective E
  let U : ChordWord X (Fin i ⊕ Fin j) :=
    ⟨spliceWord c w.word (v.word (.inl 0)), ChordDiagram.count_splice c w v.cutOpen⟩
  have hcard : Fintype.card (Fin i ⊕ Fin j) = n := by simpa using h
  rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, ← ofFramed_ofDiagram R (.mk w),
    ← ofFramed_ofDiagram R (.mk v), connectSumAt_ofFramed, FramedChordSpace.connectSumAt_mk,
    show classOf R n (spliceWord c w.word (v.word (.inl 0))) =
      FramedChordSpace.ofDiagram R (U.diagram hcard) from classOf_word U hcard,
    ofFramed_ofDiagram, ofFramed_ofDiagram, ofFramed_ofDiagram, deframeOnComponents_ofDiagram,
    deframeOnComponents_ofDiagram, deframeOnComponents_ofDiagram]
  show ChordDiagram.deframeWord R (U.relabel (Fintype.equivFinOfCardEq hcard)) =
    FramedChordSpace.connectSumAt c h (ChordDiagram.deframeWord R w)
      (ChordDiagram.deframeWord R v)
  simp only [ChordDiagram.deframeWord, map_sum, LinearMap.sum_apply]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (Fintype.sum_prod_type (fun p : Finset (Fin i) × Finset (Fin j) =>
    FramedChordSpace.connectSumAt c h (shrinkTerm R i p.1 w.word) (shrinkTerm R j p.2 v.word)))
  simp only [← shrinkTerm_spliceWord c h (Fintype.card_fin i) w.count_eq_two (Fintype.card_fin j)
    v.count_eq_two]
  refine (Fintype.sum_equiv (Finset.sumEquiv.symm.toEquiv.trans
    (Fintype.equivFinOfCardEq hcard).finsetCongr) _ _ fun p => ?_).symm
  rw [shrinkTerm_map (Fintype.equivFinOfCardEq hcard) hcard _ U.count_eq_two]
  rfl

end ChordSpace

/-- The deframing of a series acted on at a component is the deframed series acted on by the
deframed factor. -/
theorem UnframedCircleSeries.deframeOnComponents_connectSumAt (c : X.Component)
    (z : UnframedCircleSeries R) (Y : ∀ m, ChordSpace R X m) (m : ℕ) :
    ChordSpace.deframeOnComponents (UnframedCircleSeries.connectSumAt c z Y m) =
      CircleChordSeries.connectSumAt c z.deframe
        (fun k => ChordSpace.deframeOnComponents (Y k)) m := by
  simp only [UnframedCircleSeries.connectSumAt, CircleChordSeries.connectSumAt, map_sum,
    ChordSpace.deframeOnComponents_connectSumAt, UnframedCircleSeries.deframe,
    CircleChordSeries.component_mk]

/-- Deframing carries actions at components to the actions of the deframed series. -/
theorem UnframedCircleSeries.deframeOnComponents_foldr {R : Type*} [CommRing R] {X : Skeleton}
    {ι : Type*} (g : ι → X.Component) (z : ι → UnframedCircleSeries R) (l : List ι)
    (Y : ∀ m, ChordSpace R X m) :
    (fun m => ChordSpace.deframeOnComponents
        (l.foldr (fun i => UnframedCircleSeries.connectSumAt (g i) (z i)) Y m)) =
      l.foldr (fun i => CircleChordSeries.connectSumAt (g i) (z i).deframe)
        fun m => ChordSpace.deframeOnComponents (Y m) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext m
    rw [List.foldr_cons, List.foldr_cons,
      UnframedCircleSeries.deframeOnComponents_connectSumAt, ih]

end Canon.FiniteType
