import Canon.Other.Proofs.Lemmas.Braid.Word.Invariance
import Canon.Other.Proofs.Lemmas.FiniteType.Series.GroupLikeShift
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.GluedKinks

/-!
# The deframing of the glued series of a braid

At the deframed chords the series that the KZ associator gives to a braid changes only by an
exponential of kinks: the associator is group-like without linear terms, so it does not see
central shifts, and a crossing of two strands of one circle gives half a kink with the opposite
sign. So deframing the glued series of a closed braid takes away the framing factor of the
self-writhe of each circle.

## Main definitions

* `Canon.FiniteType.ChordSeries.IsDeframedBy`: the series at the deframed chords.

## Main results

* `Canon.FiniteType.CupTree.deframeOnComponents_glue_braidValue`
-/

noncomputable section

namespace Canon.FiniteType

open FiniteType.Gluing Finset
open GradedCompletion (degreeGE)

variable {N M k : ℕ} {p : Fin k → List (Fin N × Bool)} {c : Fin N → Fin k} {ε : Fin N → Bool}

namespace ChordSeries

/-- Homomorphisms carry realisations along. -/
theorem Realizes.map {B B' : Type*} [Ring B] [Algebra ℂ B] [Ring B'] [Algebra ℂ B'] {m : ℕ}
    {T : Fin N → Fin N → B} {Y : B} {y : ChordSeries ℂ N} (F : B →ₐ[ℂ] B')
    (h : Realizes m T Y y) : Realizes m (fun a b => F (T a b)) (F Y) y := by
  obtain ⟨u, rfl, hu⟩ := h
  exact ⟨u, (AlgHom.congr_fun (φ₁ := F.comp (familyLift T))
    (FreeAlgebra.hom_ext (funext fun p => by simp [familyLift])) u).symm, hu⟩

/-- A series substituted at arguments shifted by central ones. -/
theorem subst_add_of_commute {Φ : FreeSeries ℂ (Fin 2)} (hΦ : FreeSeries.IsGroupLike Φ)
    (h1 : ∀ x, FreeSeries.coeff [x] Φ = 0) {a d : Fin 2 → ChordSeries ℂ N}
    (ha : ∀ i, GradedCompletion.component 0 (a i) = 0)
    (had : ∀ i, GradedCompletion.component 0 (a i + d i) = 0)
    (hcomm : ∀ i j, Commute (a i) (d j)) (hd : ∀ i j, Commute (d i) (d j)) :
    FreeSeries.subst (fun i => a i + d i) had Φ = FreeSeries.subst a ha Φ := by
  refine GradedCompletion.ext fun n => ?_
  simp only [FreeSeries.subst, GradedCompletion.component_extend]
  refine sum_congr rfl fun j _ => congrArg _ ?_
  exact hΦ.lift_component_add h1 hcomm hd j

/-- Embeddings of strands commute with exponentials of combinations of kinks. -/
theorem extendStrands_exp_kinkSum (ι : Fin M ↪ Fin N) (w : Fin M → ℤ) :
    extendStrands ι (GradedCompletion.exp (kinkSum w) (component_zero_kinkSum w)) =
      GradedCompletion.exp (kinkSum (Function.extend ι w 0)) (component_zero_kinkSum _) := by
  have hk : extendStrands ι (kinkSum w) = kinkSum (Function.extend ι w 0) := by
    simp only [kinkSum, map_sum, map_smul, extendStrands_singleChord_eq]
    refine Eq.trans ?_ (sum_subset (subset_univ (univ.map ι)) fun s _ hs => ?_)
    · rw [sum_map]
      exact sum_congr rfl fun s _ => by rw [ι.injective.extend_apply]
    · rw [Function.extend_apply' _ _ _ (by simpa using hs)]
      simp
  rw [GradedCompletion.exp, GradedCompletion.exp, extendStrands, mapHom,
    GradedCompletion.map_evalSeries]
  exact GradedCompletion.evalSeries_congr hk _ _

/-- At the deframed chords `y` is itself times an exponential of kinks with the totals `A` on
the circles, halved. -/
def IsDeframedBy (c : Fin N → Fin k) (ε : Fin N → Bool) (A : Fin k → ℤ) (y : ChordSeries ℂ N) :
    Prop :=
  ∀ m, ∃ w : Fin N → ℤ, (∀ i, ∑ s with c s = i, w s = A i) ∧
    ∃ Y, Realizes m (deframedChord c ε) Y y ∧
      GradedCompletion.exp (kinkSum w) (component_zero_kinkSum w) * y - Y ∈ degreeGE (m + 1)

namespace IsDeframedBy

variable {A A' : Fin k → ℤ} {y y' : ChordSeries ℂ N}

/-- One stays one. -/
theorem one : IsDeframedBy c ε 0 1 := fun m => by
  refine ⟨0, fun i => by simp, 1, Realizes.one, ?_⟩
  rw [GradedCompletion.exp_congr (y := 0) (by simp [kinkSum]) _, GradedCompletion.exp_zero]
  simp

/-- The totals of products add. -/
theorem mul (h : IsDeframedBy c ε A y) (h' : IsDeframedBy c ε A' y') :
    IsDeframedBy c ε (A + A') (y * y') := fun m => by
  obtain ⟨v, hv, Y, hY, he⟩ := h m
  obtain ⟨w, hw, Y', hY', he'⟩ := h' m
  refine ⟨v + w, fun i => by simp [sum_add_distrib, hv, hw], Y * Y', hY.mul hY', ?_⟩
  rw [exp_kinkSum_add, (commute_exp_kinkSum w y).mul_mul_mul_comm]
  exact GradedCompletion.mul_sub_mul_mem_degreeGE he he'

/-- Series on some of the strands. -/
theorem extend (ι : Fin M ↪ Fin N) {y : ChordSeries ℂ M}
    (h : IsDeframedBy (fun s => c (ι s)) (fun s => ε (ι s)) A y) :
    IsDeframedBy c ε A (ChordSeries.extendStrands ι y) := fun m => by
  obtain ⟨w, hw, Y, hY, he⟩ := h m
  refine ⟨Function.extend ι w 0, fun i => ?_, ChordSeries.extendStrands ι Y,
    Realizes.extendStrands ι ?_, ?_⟩
  · rw [← hw i, sum_filter, sum_filter]
    refine Eq.trans (Eq.symm (sum_subset (subset_univ (univ.map ι)) fun s _ hs => ?_)) ?_
    · rw [Function.extend_apply' _ _ _ (by simpa using hs)]
      simp
    · rw [sum_map]
      exact sum_congr rfl fun s _ => by rw [ι.injective.extend_apply]
  · convert hY.map (ChordSeries.extendStrands ι) using 1
    funext a b
    simp only [deframedChord, map_sub, apply_ite (ChordSeries.extendStrands ι), map_smul, map_zero,
      extendStrands_singleChord_eq]
  · rw [← extendStrands_exp_kinkSum, ← map_mul, ← map_sub]
    exact extendStrands_mem_degreeGE ι he

/-- The associator on clusters takes no kinks. -/
theorem kzAssociator_onClusters (f : Fin N → Fin 4) :
    IsDeframedBy c ε 0 (ChordSeries.onClusters f kzAssociator) := fun m => by
  classical
  refine ⟨0, fun i => by simp, ?_⟩
  rw [GradedCompletion.exp_congr (y := 0) (by simp [kinkSum]) _, GradedCompletion.exp_zero, one_mul]
  set D : Fin N → Fin N → ChordSeries ℂ N := fun a b =>
    -(if c a = c b then (if ε a = ε b then (1 : ℂ) else -1) • singleChord a a else 0) with hD
  have hDc : ∀ a b x, Commute (D a b) x := fun a b x => by
    simp only [hD]
    split_ifs
    · exact ((commute_singleChord_self a x).smul_left _).neg_left
    · exact ((commute_singleChord_self a x).smul_left _).neg_left
    · exact (Commute.zero_left x).neg_left
  set T' : Fin 3 → Fin 3 → ChordSeries ℂ N := fun i j =>
    IsInfinitesimalBraidFamily.merge f (deframedChord c ε) i.castSucc j.castSucc
  set q : Fin 2 → StrandPair 3 := ![⟨(0, 1), by decide⟩, ⟨(1, 2), by decide⟩]
  set u : FreeAlgebra ℂ (StrandPair 3) := ∑ j ∈ range (m + 1), ∑ g : Fin j → Fin 2,
    FreeSeries.coeff (List.ofFn g) kzSeries • (List.ofFn fun i => FreeAlgebra.ι ℂ (q (g i))).prod
  have hu : ∀ (B : Type) [Ring B] [Algebra ℂ B] (T : Fin 3 → Fin 3 → B),
      familyLift T u = ∑ j ∈ range (m + 1), ∑ g : Fin j → Fin 2,
        FreeSeries.coeff (List.ofFn g) kzSeries •
          (List.ofFn fun i => ![T 0 1, T 1 2] (g i)).prod := by
    intro B _ _ T
    simp only [u, map_sum, map_smul, map_list_prod, List.map_ofFn, Function.comp_def, familyLift,
      FreeAlgebra.lift_ι_apply]
    refine sum_congr rfl fun j _ => sum_congr rfl fun g _ => ?_
    congr 3 with i
    rcases Fin.exists_fin_two.1 ⟨g i, rfl⟩ with h | h <;> simp [h, q]
  have hY : Realizes m T' (familyLift T' u) kzAssociator := by
    refine ⟨u, rfl, ?_⟩
    have := hu (ChordSeries ℂ 3) fun i j => singleChord i j
    rw [show chordLift u = familyLift (fun i j => singleChord i j) u from rfl, this,
      FiniteType.kzAssociator]
    exact subst_sub_sum_mem_degreeGE _ _ kzSeries (m + 1)
  refine ⟨_, Realizes.onClusters f hY, ?_⟩
  set a : Fin 2 → ChordSeries ℂ N := fun i =>
    ChordSeries.onClusters f (singleChord (q i).1.1 (q i).1.2)
  set d : Fin 2 → ChordSeries ℂ N := fun i =>
    ∑ x with f x = (q i).1.1.castSucc, ∑ y with f y = (q i).1.2.castSucc, D x y
  have hsum : ![T' 0 1, T' 1 2] = fun i => a i + d i := funext fun i => by
    have hi : ![T' 0 1, T' 1 2] i = T' (q i).1.1 (q i).1.2 := by fin_cases i <;> rfl
    rw [hi]
    simp only [T', a, d, IsInfinitesimalBraidFamily.merge_of_ne f _
      ((Fin.castSucc_injective _).ne (q i).2), onClusters_singleChord f (q i).2,
      ← sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
      rw [deframedChord, hD, sub_eq_add_neg]
  have ha : ∀ i, GradedCompletion.component 0 (a i) = 0 := fun i => by
    simp [a, onClusters_singleChord f (q i).2, component_zero_singleChord]
  have had : ∀ i, GradedCompletion.component 0 (a i + d i) = 0 := fun i => by
    rw [map_add, ha, zero_add]
    simp only [d, map_sum, hD, map_neg]
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
    split_ifs <;> simp [component_zero_singleChord]
  have hdc : ∀ i x, Commute (d i) x := fun i x =>
    Commute.sum_left _ _ _ fun s _ => Commute.sum_left _ _ _ fun t _ => hDc s t x
  have hkz : ChordSeries.onClusters f kzAssociator -
      ∑ j ∈ range (m + 1), ∑ g : Fin j → Fin 2, FreeSeries.coeff (List.ofFn g) kzSeries •
        (List.ofFn fun i => a (g i)).prod ∈ degreeGE (m + 1) := by
    have hz : kzAssociator - familyLift (fun i j => singleChord i j) u ∈ degreeGE (m + 1) := by
      rw [hu, FiniteType.kzAssociator]
      exact subst_sub_sum_mem_degreeGE _ _ kzSeries (m + 1)
    have h2 := map_mem_degreeGE (F := ChordSeries.onClusters f)
      (fun n => (FramedChordSpace.pullStrands f).comp
        (FramedChordSpace.extendStrands Fin.castSuccEmb))
      (fun x n => by
        rw [ChordSeries.onClusters, AlgHom.comp_apply, component_pullStrands,
          component_extendStrands, LinearMap.comp_apply]) hz
    rw [map_sub, hu] at h2
    simp only [map_sum, map_smul, map_list_prod, List.map_ofFn, Function.comp_def] at h2
    have ha2 : a = fun i => ChordSeries.onClusters f
        (![singleChord (R := ℂ) (0 : Fin 3) 1, singleChord 1 2] i) := funext fun i => by
      fin_cases i <;> rfl
    rw [ha2]
    exact h2
  have h1 : ∀ x, FreeSeries.coeff [x] kzSeries = 0 := fun x => by
    rw [kzSeries, FreeSeries.coeff_ofCoeff, ← KZ.phiCoeff_eq_coeff, KZ.phiCoeff_singleton, zero_div]
  have hT := subst_sub_sum_mem_degreeGE (fun i => a i + d i) had kzSeries (m + 1)
  rw [subst_add_of_commute isGroupLike_kzSeries h1 ha had (fun i j => (hdc j _).symm)
    fun i j => hdc i _] at hT
  have hS := subst_sub_sum_mem_degreeGE a ha kzSeries (m + 1)
  rw [hu, hsum]
  have := Submodule.add_mem _ (Submodule.sub_mem _ hkz hS) hT
  convert this using 1
  abel

/-- A crossing of two strands. -/
theorem exp_singleChord {a b : Fin N} (hab : a ≠ b) (hε : ε a = ε b) (σ : ℤ)
    (h0 : GradedCompletion.component 0 (((σ : ℂ) / 2) • singleChord (R := ℂ) a b) = 0) :
    IsDeframedBy c ε (fun i => if c a = i ∧ c b = i then -σ else 0)
      (GradedCompletion.exp (((σ : ℂ) / 2) • singleChord a b) h0) := fun m => by
  classical
  set w : Fin N → ℤ := fun s => if s = a ∧ c a = c b then -σ else 0
  set T : ChordSeries ℂ N := deframedChord c ε a b
  have hT : ((σ : ℂ) / 2) • T = kinkSum w + ((σ : ℂ) / 2) • singleChord a b := by
    rw [kinkSum, sum_eq_single a (fun s _ hs => by simp [w, hs]) (by simp)]
    by_cases h : c a = c b
    · simp only [T, deframedChord, w, h, hε, and_self, if_true, Int.cast_neg, one_smul,
        neg_div, neg_smul, smul_sub]
      abel
    · simp [T, deframedChord, w, h]
  refine ⟨w, fun i => ?_, ∑ j ∈ range (m + 1), ((j.factorial : ℂ)⁻¹ * ((σ : ℂ) / 2) ^ j) • T ^ j,
    ?_, ?_⟩
  · rw [sum_filter, sum_eq_single a (fun s _ hs => by simp [w, hs]) (by simp)]
    by_cases h : c a = i <;> by_cases h' : c b = i <;> simp [w, h, h', eq_comm]
    intro e
    exact absurd e.symm h'
  · refine Realizes.congr (y := ∑ j ∈ range (m + 1),
      ((j.factorial : ℂ)⁻¹ * ((σ : ℂ) / 2) ^ j) • singleChord a b ^ j) ?_ ?_
    · have hp : ∀ j, Realizes m (deframedChord c ε) (T ^ j) (singleChord a b ^ j) := fun j => by
        induction j with
        | zero => simpa using Realizes.one
        | succ j ih => rw [pow_succ, pow_succ]; exact ih.mul (Realizes.chord hab)
      induction m + 1 with
      | zero => exact ⟨0, by simp, by simp⟩
      | succ n ih => rw [sum_range_succ, sum_range_succ]; exact ih.add ((hp n).smul _)
    · exact exp_sub_sum_mem_degreeGE _ _ h0 m
  · have hc0 : GradedCompletion.component 0 (((σ : ℂ) / 2) • T) = 0 := by
      rw [hT, map_add, h0, component_zero_kinkSum, add_zero]
    rw [← GradedCompletion.exp_add_of_commute _ _ (commute_kinkSum w _),
      ← GradedCompletion.exp_congr hT hc0]
    exact exp_sub_sum_mem_degreeGE _ _ hc0 m

/-- The exponential of half a chord between two braided strands, with a sign. -/
theorem crossing {a b : Fin N} (hab : a ≠ b) (hε : ε a = ε b) (o : Bool) :
    IsDeframedBy c ε (fun i => if c a = i ∧ c b = i then -(if o then 1 else -1) else 0)
      (if o then expHalfChord a b else expNegHalfChord a b) := by
  have h0 : ∀ r : ℂ, GradedCompletion.component 0 (r • singleChord (R := ℂ) a b) = 0 := fun r => by
    rw [map_smul, component_zero_singleChord, smul_zero]
  cases o
  · have h := exp_singleChord (c := c) hab hε (-1) (h0 _)
    rw [GradedCompletion.exp_congr (y := algebraMap ℚ ℂ (-(1 / 2)) • singleChord a b)
      (by norm_num) _] at h
    exact h
  · have h := exp_singleChord (c := c) hab hε 1 (h0 _)
    rw [GradedCompletion.exp_congr (y := algebraMap ℚ ℂ (1 / 2) • singleChord a b)
      (by norm_num) _] at h
    exact h

open CupTree in
/-- A letter gives half a kink with the opposite sign to the circle of both of its strands. -/
theorem letterValue : ∀ {n : ℕ} {c : Fin (n + n) → Fin k} {ε : Fin (n + n) → Bool},
    (∀ q, ε (rightStrand q) = true) → ∀ (j : Fin (n - 1)) (o : Bool),
    IsDeframedBy c ε (fun i => if c (rightStrand (BraidGroup.left j)) = i ∧
        c (rightStrand (BraidGroup.right j)) = i then -(if o then 1 else -1) else 0)
      (CupTree.letterValue kzAssociator j o)
  | 0, _, _, _, j, _ => j.elim0
  | 1, _, _, _, j, _ => j.elim0
  | n + 2, c, ε, hε, j, o => by
    induction j using Fin.cases with
    | zero =>
      have hne : rightStrand (0 : Fin (n + 2)) ≠ rightStrand 1 := by
        simp [rightStrand, Fin.ext_iff]
      have hL : BraidGroup.left (n := n + 2) (0 : Fin (n + 1)) = 0 := rfl
      have hR : BraidGroup.right (n := n + 2) (0 : Fin (n + 1)) = 1 := rfl
      have hf := fun f : Fin ((n + 2) + (n + 2)) → Fin 4 =>
        kzAssociator_onClusters (c := c) (ε := ε) f
      have := ((((hf (blockMap 3 2 1 0 1)).mul (hf (blockMap 3 3 1 0 2))).mul
        (crossing hne (by rw [hε, hε]) o)).mul (hf (blockMap 3 3 2 1 0))).mul
          (hf (blockMap 3 0 2 1 1))
      rw [CupTree.letterValue, Fin.cases_zero, CupTree.outerValue, hL, hR]
      simpa using this
    | succ j =>
      have h := (letterValue (n := n + 1) (c := fun s => c (innerEmb (n + 1) s))
        (ε := fun s => ε (innerEmb (n + 1) s))
        (fun q => by rw [innerEmb_rightStrand]; exact hε _) j o).extend (innerEmb (n + 1))
      have hL : BraidGroup.left (n := n + 2) j.succ = (BraidGroup.left (n := n + 1) j).succ := rfl
      have hR : BraidGroup.right (n := n + 2) j.succ = (BraidGroup.right (n := n + 1) j).succ :=
        rfl
      rw [CupTree.letterValue, Fin.cases_succ, hL, hR]
      simpa only [innerEmb_rightStrand] using h

open CupTree in
/-- A word gives each circle half a kink for each of its crossings with itself, with the opposite
sign. -/
theorem braidValue {n : ℕ} : ∀ {c : Fin (n + n) → Fin k} {ε : Fin (n + n) → Bool},
    (∀ q, ε (rightStrand q) = true) → ∀ w : BraidWord n,
    IsDeframedBy c ε (fun i => -BraidWord.crossingLabelSum
        (fun x y => if x = i ∧ y = i then (1 : ℤ) else 0) w fun q => c (rightStrand q))
      (CupTree.braidValue kzAssociator w)
  | c, ε, _, [] => by
    simpa [BraidWord.crossingLabelSum, CupTree.braidValue, Pi.zero_def] using one (c := c) (ε := ε)
  | c, ε, hε, a :: l => by
    set π := Equiv.swap (BraidGroup.left a.1) (BraidGroup.right a.1)
    have h := ((braidValue (c := fun s => c (rightPerm π s)) (ε := fun s => ε (rightPerm π s))
      (fun q => by rw [rightPerm_rightStrand]; exact hε _) l).extend (rightPerm π).toEmbedding).mul
        (letterValue (c := c) hε a.1 a.2)
    rw [CupTree.braidValue, ChordSeries.permuteStrands]
    convert h using 1
    funext i
    have hb : (fun q => c (rightPerm π (rightStrand q))) =
        BraidWord.labelBelow a fun q => c (rightStrand q) := funext fun q => by
      rw [rightPerm_rightStrand]
      rfl
    simp only [BraidWord.crossingLabelSum, Pi.add_apply, hb, smul_ite,
      smul_zero, neg_add_rev]
    split_ifs <;> simp

end IsDeframedBy

end ChordSeries

namespace CupTree

open ChordSeries

/-- Deframing the glued series of a braid gives it the framing factors of minus the crossings of
each circle with itself. -/
theorem deframeOnComponents_glue_braidValue {n : ℕ} {p : Fin k → List (Fin (n + n) × Bool)}
    {c : Fin (n + n) → Fin k} {ε : Fin (n + n) → Bool} (hc : RunsThrough p c ε) (hp : IsGluing p)
    (hε : ∀ q, ε (rightStrand q) = true) (w : BraidWord n) (m : ℕ) :
    ChordSpace.deframeOnComponents (ChordSpace.ofFramed ℂ (FramedChordSpace.glue hp
        (ChordSeries.component ℂ (n + n) m (braidValue kzAssociator w)))) =
      (List.finRange k).foldr (fun i => CircleChordSeries.connectSumAt (.inl i)
        (framingFactor (-BraidWord.crossingLabelSum
          (fun x y => if x = i ∧ y = i then (1 : ℤ) else 0) w fun q => c (rightStrand q))))
        (fun l => FramedChordSpace.glue hp
          (ChordSeries.component ℂ (n + n) l (braidValue kzAssociator w))) m := by
  obtain ⟨v, hv, Y, ⟨u, rfl, hu⟩, he⟩ := IsDeframedBy.braidValue hε w m
  have hy := mem_degreeGE_iff.1 hu m m.lt_succ_self
  have hY := mem_degreeGE_iff.1 he m m.lt_succ_self
  rw [map_sub, sub_eq_zero] at hy hY
  rw [hy, FramedChordSpace.deframeOnComponents_glue_chordLift hc hp, ← hY]
  refine (congrFun (FramedChordSpace.glue_component_exp_kinkSum_mul hc hp v _) m).trans ?_
  simp only [hv]

end CupTree

end Canon.FiniteType
