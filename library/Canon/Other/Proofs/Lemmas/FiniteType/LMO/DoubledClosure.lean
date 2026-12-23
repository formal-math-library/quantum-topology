import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.CupSlide
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.LiftSplit
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.SlideDiagram

/-!
# A glued series with one circle doubled and its copy spliced into another

Glue a series on strands into circles. Double every strand of the first circle, and glue again so
that one copy closes as before and the other one is run through before the second circle. The two
values of `ι_n` agree above no degree up to `n`: in a handle slide this is what `ι_n` sees of the
series of the link slid.

## Main results

* `Canon.FiniteType.LMO.iotaChord_glue_pullStrands_sub_mem`.
* `Canon.FiniteType.LMO.iotaSeries_glue_pullStrands`: the same for series.
-/

noncomputable section

namespace Canon.FiniteType

/-- The increasing numbering of a set lists it in the order of all numbers. -/
theorem ofFn_orderEmbOfFin {m : ℕ} (S : Finset (Fin m)) :
    List.ofFn (S.orderEmbOfFin rfl) = (List.finRange m).filter (· ∈ S) := by
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·))
    (List.pairwise_ofFn.2 fun i j h => (S.orderEmbOfFin rfl).monotone h.le)
    (((List.pairwise_lt_finRange m).filter _).imp le_of_lt) ?_
  refine (List.perm_ext_iff_of_nodup (List.nodup_ofFn.2 (S.orderEmbOfFin rfl).injective)
    ((List.nodup_finRange m).filter _)).2 fun x => ?_
  simp only [List.mem_ofFn, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  exact Set.ext_iff.1 (Finset.range_orderEmbOfFin S rfl) x

namespace ChordWord

variable {k d : ℕ} (w : ChordWord (Skeleton.circles (k + 2)) (Fin d))

/-- The chord at a place of the first two circles, counted through. -/
def twoName (z : Fin ((w.word (.inl 0)).length + (w.word (.inl 1)).length)) : Fin d :=
  Sum.elim (w.word (.inl 0)).get (w.word (.inl 1)).get (finSumFinEquiv.symm z)

variable (S : Finset (Fin ((w.word (.inl 0)).length + (w.word (.inl 1)).length)))

/-- The first circle of a shared word. -/
theorem share_word_zero :
    (w.share S).word (.inl 0) = ((List.finRange _).filter (· ∈ S)).map w.twoName := by
  rw [← ofFn_orderEmbOfFin S, List.map_ofFn]
  refine congrArg List.ofFn (funext fun j => ?_)
  change (w.word (.inl (w.sharePlaces S ⟨0, j⟩).1)).get (w.sharePlaces S ⟨0, j⟩).2 =
    w.twoName (S.orderEmbOfFin rfl j)
  unfold twoName
  rw [show w.sharePlaces S ⟨0, j⟩ = LeggedGraph.sigmaFinTwo _
    (.inl (finSumFinEquiv.symm (S.orderEmbOfFin rfl j))) from rfl]
  rcases finSumFinEquiv.symm (S.orderEmbOfFin rfl j) with i | i <;> rfl

/-- The second circle of a shared word. -/
theorem share_word_one :
    (w.share S).word (.inl 1) = ((List.finRange _).filter (· ∈ Sᶜ)).map w.twoName := by
  rw [← ofFn_orderEmbOfFin Sᶜ, List.map_ofFn]
  refine congrArg List.ofFn (funext fun j => ?_)
  change (w.word (.inl (w.sharePlaces S ⟨1, j⟩).1)).get (w.sharePlaces S ⟨1, j⟩).2 =
    w.twoName (Sᶜ.orderEmbOfFin rfl j)
  unfold twoName
  rw [show w.sharePlaces S ⟨1, j⟩ = LeggedGraph.sigmaFinTwo _
    (.inl (finSumFinEquiv.symm (Sᶜ.orderEmbOfFin rfl j))) from rfl]
  rcases finSumFinEquiv.symm (Sᶜ.orderEmbOfFin rfl j) with i | i <;> rfl

/-- The other circles of a shared word. -/
theorem share_word_other (i : Fin k) :
    (w.share S).word (.inl i.succ.succ) = w.word (.inl i.succ.succ) :=
  List.ofFn_get _

/-- The shared word whose set lies among the points of the first circle, by the choices there. -/
theorem share_word_low (b : Fin (w.word (.inl 0)).length → Bool) :
    (w.share ((Finset.univ.filter fun i => b i = true).map (Fin.castAddEmb _))).word =
      Sum.elim (Fin.cases (((List.finRange _).filter fun i => b i).map (w.word (.inl 0)).get)
        (Fin.cases (((List.finRange _).filter fun i => !b i).map (w.word (.inl 0)).get ++
          w.word (.inl 1)) fun i => w.word (.inl i.succ.succ))) fun e => e.elim0 := by
  funext c
  rcases c with i | e
  swap
  · exact e.elim0
  set S := (Finset.univ.filter fun i => b i = true).map
    (Fin.castAddEmb (w.word (.inl 1)).length)
  have hl : ∀ j, Fin.castAdd _ j ∈ S ↔ b j = true := fun j => by simp [S]
  have hr : ∀ j, Fin.natAdd (w.word (.inl 0)).length j ∉ S := fun j h => by
    simp only [S, Finset.mem_map, Fin.castAddEmb_apply] at h
    obtain ⟨a, -, ha⟩ := h
    have := congrArg Fin.val ha
    simp at this
    omega
  have hcat : List.finRange ((w.word (.inl 0)).length + (w.word (.inl 1)).length) =
      (List.finRange _).map (Fin.castAdd _) ++ (List.finRange _).map (Fin.natAdd _) := by
    rw [← List.ofFn_id, List.ofFn_add, List.ofFn_eq_map, List.ofFn_eq_map]
    rfl
  have htl : w.twoName ∘ Fin.castAdd _ = (w.word (.inl 0)).get := funext fun j => by
    simp [twoName, finSumFinEquiv_symm_apply_castAdd]
  have htr : w.twoName ∘ Fin.natAdd _ = (w.word (.inl 1)).get := funext fun j => by
    simp [twoName, finSumFinEquiv_symm_apply_natAdd]
  induction i using Fin.cases with
  | zero =>
    rw [share_word_zero, hcat, List.filter_append, List.filter_map, List.filter_map]
    simp [Function.comp_def, hl, hr, ← htl]
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      rw [Fin.succ_zero_eq_one, share_word_one, hcat, List.filter_append, List.filter_map,
        List.filter_map, List.map_append, List.map_map, List.map_map, htl, htr]
      refine congrArg₂ _ (congrArg _ (List.filter_congr fun j _ => by simp [hl])) ?_
      simp [Function.comp_def, hr, ← List.ofFn_eq_map]
    | succ i => rw [share_word_other]; rfl

end ChordWord

namespace LMO

open Gluing FramedChordSpace

variable {R : Type} [CommRing R] [Algebra ℚ R] {n k d m m' : ℕ}

/-- If the strands of the first circle are doubled and one parallel of it is run through before the
second circle, the values of `ι_n` of the glued classes agree above no degree up to `n`. -/
theorem iotaChord_glue_pullStrands_sub_mem {p : Fin (k + 2) → List (Fin m × Bool)}
    {p' : Fin (k + 2) → List (Fin m' × Bool)} (hp : IsGluing p) (hp' : IsGluing p')
    {f : Fin m' → Fin m} {κ μ : Fin m → Fin m'}
    (hdouble : ∀ z ∈ p 0, κ z.1 ≠ μ z.1 ∧ ∀ x, f x = z.1 ↔ x = κ z.1 ∨ x = μ z.1)
    (hsingle : ∀ s, s ∉ (p 0).map Prod.fst → ∀ x, f x = s ↔ x = κ s)
    (h0 : p' 0 = (p 0).map (Prod.map κ id))
    (h1 : p' 1 = (p 0).map (Prod.map μ id) ++ (p 1).map (Prod.map κ id))
    (h2 : ∀ i : Fin k, p' i.succ.succ = (p i.succ.succ).map (Prod.map κ id))
    (x : FramedChordSpace R (Skeleton.strands m) d) :
    iotaChord R n (k + 2) d (glue hp' (pullStrands f x)) - iotaChord R n (k + 2) d (glue hp x) ∈
      degreeGTIdeal R n := by
  induction x using FramedChordSpace.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, add_sub_add_comm]
    exact add_mem hx hy
  | smul r x hx =>
    simp only [map_smul, ← smul_sub]
    exact Submodule.smul_of_tower_mem _ r hx
  | diagram D =>
    obtain ⟨u, rfl⟩ := ChordDiagram.mk_surjective D
    let gw : ChordWord (Skeleton.circles (k + 2)) (Fin d) :=
      ⟨glueWord p u.word, fun a => (count_glueWord hp u.word a).trans (u.count_eq_two a)⟩
    let W : List (Fin d) × List (Fin d) → (Skeleton.circles (k + 2)).Component → List (Fin d) :=
      fun x => Sum.elim (Fin.cases x.1 (Fin.cases (x.2 ++ gw.word (.inl 1))
        fun i => gw.word (.inl i.succ.succ))) fun e => e.elim0
    have hnd := hp.nodup 0
    have hout : ∀ c : Fin (k + 1), ∀ z ∈ p c.succ, z.1 ∉ (p 0).map Prod.fst := fun c z hz h => by
      have h1 := List.count_pos_iff.2 (List.mem_map_of_mem (f := Prod.fst) hz)
      have h2 := List.count_pos_iff.2 h
      have h3 := Finset.sum_le_sum_of_subset (f := fun e => ((p e).map Prod.fst).count z.1)
        (Finset.subset_univ {0, c.succ})
      rw [Finset.sum_pair (Fin.succ_ne_zero c).symm, hp] at h3
      omega
    have hlift : ∀ v ∈ liftEnds f (ChordWord.ends u.word),
        glueClass R d p' (Sum.elim (fun c => c.elim0) v) = glueSign p u.word •
          ChordWord.classOf R d (W (readLift (p 0) κ v, readLift (p 0) μ v)) := by
      intro v hv
      have hkeep : ∀ s, s ∉ (p 0).map Prod.fst → v (κ s) = u.word (.inr s) := fun s hs => by
        have hfs : f (κ s) = s := (hsingle s hs _).2 rfl
        rw [eq_of_mem_liftEnds hv fun i hi => ((hsingle s hs i).1 (hi.trans hfs)), hfs,
          filter_ends, List.map_map]
        exact List.map_id _
      have hpiece : ∀ c : Fin (k + 1), ∀ z ∈ p c.succ,
          piece (Sum.elim (fun c => c.elim0) v) (κ z.1, z.2) = piece u.word z := fun c z hz => by
        simp [piece, hkeep z.1 (hout c z hz)]
      have hlen : ∀ z ∈ p 0, (v (κ z.1)).length + (v (μ z.1)).length =
          (u.word (.inr z.1)).length := fun z hz => by
        have h := sum_length_of_mem_liftEnds hv z.1
        rw [filter_ends, List.length_map] at h
        rw [← h, show (Finset.univ.filter fun j => f j = z.1) = {κ z.1, μ z.1} from
          Finset.ext fun x => by simp [(hdouble z hz).2 x], Finset.sum_pair (hdouble z hz).1]
      have hsign : glueSign p' (Sum.elim (fun c => c.elim0) v) = glueSign p u.word := by
        simp only [glueSign, Fin.prod_univ_succ, Fin.succ_zero_eq_one, h0, h1, h2, List.map_append,
          List.map_map, List.prod_append, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq,
          Sum.elim_inr, ← mul_assoc]
        rw [← List.prod_map_mul]
        refine congrArg₂ _ (congrArg₂ _ (congrArg List.prod (List.map_congr_left fun z hz => ?_))
          (congrArg List.prod (List.map_congr_left fun z hz => ?_)))
          (Finset.prod_congr rfl fun i _ => congrArg List.prod
            (List.map_congr_left fun z hz => ?_))
        · split_ifs
          · rw [one_mul]
          · rw [← pow_add, hlen z hz]
        · rw [hkeep z.1 (hout 0 z hz)]
        · rw [hkeep z.1 (hout i.succ z hz)]
      refine congrArg₂ (· • ·) hsign (congrArg _ (funext fun c => ?_))
      rcases c with i | e
      swap
      · exact e.elim0
      induction i using Fin.cases with
      | zero => simp [glueWord, W, h0, readLift, List.flatMap_map, Prod.map]
      | succ i =>
        induction i using Fin.cases with
        | zero =>
          simp only [glueWord, Sum.elim_inl, Fin.succ_zero_eq_one, h1, List.flatMap_append,
            List.flatMap_map, W]
          refine congrArg₂ _ rfl (List.flatMap_congr fun z hz => hpiece 0 z hz)
        | succ i =>
          simp only [glueWord, Sum.elim_inl, h2, List.flatMap_map]
          exact List.flatMap_congr fun z hz => hpiece i.succ z hz
    have key : glue hp' (pullStrands f (ofDiagram R (.mk u))) = glueSign p u.word •
        ∑ S : Finset (Fin ((gw.word (.inl 0)).length + (gw.word (.inl 1)).length))
          with ∀ x ∈ S, x.val < (gw.word (.inl 0)).length,
          ofDiagram R (ChordDiagram.mk (gw.share S)) := by
      rw [pullStrands_ofDiagram, ChordDiagram.pullSum_mk, map_multiset_sum, Multiset.map_map,
        ChordWord.lifts, Multiset.map_map]
      simp only [Function.comp_def]
      rw [Multiset.map_congr rfl (fun v hv => ((glue_classOf hp' _ (Fintype.card_fin d) fun a =>
        (ChordWord.count_lifts (Multiset.mem_map_of_mem _ hv) a).trans (u.count_eq_two a)).trans
          (hlift v hv))), Multiset.sum_map_zsmul]
      refine congrArg _ ((congrArg Multiset.sum (Multiset.map_map
        (fun y => ChordWord.classOf R d (W y))
        (fun v => (readLift (p 0) κ v, readLift (p 0) μ v)) _).symm).trans ?_)
      rw [map_liftEnds_ends u.word (p 0) hnd hdouble hsingle,
        show (p 0).flatMap (piece u.word) = gw.word (.inl 0) from rfl, sum_map_twoSplits]
      refine Finset.sum_nbij' (fun b => (Finset.univ.filter fun i => b i = true).map
        (Fin.castAddEmb _)) (fun S i => decide (Fin.castAdd _ i ∈ S)) (fun b _ => ?_)
        (fun _ _ => Finset.mem_univ _) (fun b _ => funext fun i => by simp) (fun S hS => ?_)
        fun b _ => ?_
      · simp
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        ext x
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          decide_eq_true_eq, Fin.castAddEmb_apply]
        exact ⟨fun ⟨i, hi, e⟩ => e ▸ hi, fun hx => ⟨⟨x, hS x hx⟩, hx, rfl⟩⟩
      · rw [← ChordWord.classOf_word_fin, ChordWord.share_word_low]
    rw [key, glue_ofDiagram_mk, glueClass, map_zsmul, map_zsmul, ← smul_sub,
      show glueWord p u.word = gw.word from rfl, ChordWord.classOf_word_fin, map_sum,
      iotaChord_ofDiagram, Finset.sum_congr rfl fun S _ => iotaChord_ofDiagram (gw.share S)]
    exact zsmul_mem (sum_iotaDiagram_share_sub_mem gw) _

/-- The class of `ι_n` of a glued series is not changed by doubling the strands of the first
circle and running through one parallel of it before the second circle. -/
theorem iotaSeries_glue_pullStrands {p : Fin (k + 2) → List (Fin m × Bool)}
    {p' : Fin (k + 2) → List (Fin m' × Bool)} (hp : IsGluing p) (hp' : IsGluing p')
    {f : Fin m' → Fin m} {κ μ : Fin m → Fin m'}
    (hdouble : ∀ z ∈ p 0, κ z.1 ≠ μ z.1 ∧ ∀ x, f x = z.1 ↔ x = κ z.1 ∨ x = μ z.1)
    (hsingle : ∀ s, s ∉ (p 0).map Prod.fst → ∀ x, f x = s ↔ x = κ s)
    (h0 : p' 0 = (p 0).map (Prod.map κ id))
    (h1 : p' 1 = (p 0).map (Prod.map μ id) ++ (p 1).map (Prod.map κ id))
    (h2 : ∀ i : Fin k, p' i.succ.succ = (p i.succ.succ).map (Prod.map κ id))
    (X : ChordSeries R m) :
    iotaSeries n (fun e => glue hp' (ChordSeries.component R m' e (ChordSeries.pullStrands f X))) =
      iotaSeries n fun e => glue hp (ChordSeries.component R m e X) := by
  simp only [iotaSeries, ChordSeries.component_pullStrands]
  refine Ideal.Quotient.eq.2 ?_
  rw [← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun e _ =>
    iotaChord_glue_pullStrands_sub_mem hp hp' hdouble hsingle h0 h1 h2 _

end LMO

end Canon.FiniteType
