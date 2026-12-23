/-
A segment with no passage back to its side passes the sides in turn.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.PartPieces
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.SideReturn
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StraightTurn

/-!
# The times of a straight return

Let a continuous segment of the plane run from the side `re = k / 2` to `re = k / 2 + p`, meet the
sides finitely often, change sides where it meets one inside, and come back to no side from
between two neighbouring ones. Then each stretch goes to a neighbouring side and the next one goes
on the same way, so the segment is straight. A return of a circle transverse to the dividing circle
changes sides, as it changes parts.

## Main results

* `Manifold3.SeifertIsotopy.exists_isStraightReturn`
* `Manifold3.SeifertIsotopy.LevelFrame.IsReturn.exists_isStraightReturn`
-/

open Set Function Topology

namespace Manifold3.SeifertIsotopy

/-- A finite set of times with least `a` and greatest `b`, listed in their order. -/
private theorem exists_ordered_times {T : Set ℝ} (hT : T.Finite) {a b : ℝ} (ha : a ∈ T)
    (hb : b ∈ T) (hI : T ⊆ Icc a b) :
    ∃ (N : ℕ) (τ : ℕ → ℝ), τ 0 = a ∧ τ N = b ∧
      (∀ i < N, τ i < τ (i + 1) ∧ τ i ∈ Icc a b ∧ τ (i + 1) ∈ Icc a b) ∧
      (∀ i ≤ N, τ i ∈ T) ∧ ∀ i < N, ∀ t ∈ Ioo (τ i) (τ (i + 1)), t ∉ T := by
  classical
  set S := hT.toFinset
  have hne : 0 < S.card := Finset.card_pos.2 ⟨a, hT.mem_toFinset.2 ha⟩
  set e := S.orderEmbOfFin rfl
  set τ : ℕ → ℝ := fun i => e ⟨min i (S.card - 1), by omega⟩ with hτ
  have hmem : ∀ i, τ i ∈ T := fun i => hT.mem_toFinset.1 (S.orderEmbOfFin_mem rfl _)
  have hrange : ∀ t ∈ T, ∃ l, l ≤ S.card - 1 ∧ τ l = t := fun t ht => by
    have : t ∈ range e := (S.range_orderEmbOfFin rfl).ge (hT.mem_toFinset.2 ht)
    obtain ⟨⟨l, hl⟩, rfl⟩ := this
    exact ⟨l, by omega, congrArg e (Fin.ext (min_eq_left (by omega)))⟩
  have hlt : ∀ i j, i < j → j ≤ S.card - 1 → τ i < τ j := fun i j hij hj =>
    e.lt_iff_lt.2 (Fin.mk_lt_mk.2 (by omega))
  have h0 : τ 0 = a := by
    obtain ⟨l, hl, hla⟩ := hrange a ha
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · exact hla
    · linarith [hlt 0 l hl0 hl, (hI (hmem 0)).1]
  have hN : τ (S.card - 1) = b := by
    obtain ⟨l, hl, hlb⟩ := hrange b hb
    rcases hl.eq_or_lt with rfl | hl1
    · exact hlb
    · linarith [hlt l _ hl1 le_rfl, (hI (hmem (S.card - 1))).2]
  refine ⟨S.card - 1, τ, h0, hN, fun i hi => ⟨hlt i _ (by omega) hi, hI (hmem _), hI (hmem _)⟩,
    fun i _ => hmem i, fun i hi t ht htT => ?_⟩
  obtain ⟨l, hl, rfl⟩ := hrange t htT
  rcases lt_trichotomy l i with h | rfl | h
  · linarith [hlt l i h hi.le, ht.1]
  · exact lt_irrefl _ ht.1
  · rcases (Nat.succ_le_iff.2 h).eq_or_lt with rfl | h'
    · exact lt_irrefl _ ht.2
    · linarith [hlt (i + 1) l h' hl, ht.2]

/-- **The times of a straight segment.** A segment from the side `re = k / 2` to `re = k / 2 + p`
that meets the sides finitely often, changes sides there, and has no stretch between the sides
with both ends on one of them passes them in turn. -/
theorem exists_isStraightReturn {c : ℝ → ℂ} {a b : ℝ} {k p : ℤ} (hp : 0 < p) (hab : a < b)
    (hc : ContinuousOn c (Icc a b)) (ha : (c a).re = (k : ℝ) / 2)
    (hb : (c b).re = (k : ℝ) / 2 + p)
    (hfin : {t ∈ Ioo a b | ∃ m : ℤ, (c t).re = (m : ℝ) / 2}.Finite)
    (hcross : ∀ t ∈ Ioo a b, ∀ m : ℤ, (c t).re = (m : ℝ) / 2 → ∃ κ > 0, ∀ u ∈ Ico (t - κ) t,
      ∀ w ∈ Ioc t (t + κ), ((c u).re - (m : ℝ) / 2) * ((c w).re - (m : ℝ) / 2) < 0)
    (hturn : ∀ u w, a ≤ u → u < w → w ≤ b → ∀ m : ℤ, (c u).re = (m : ℝ) / 2 →
      (∀ t ∈ Ioo u w, ∀ n : ℤ, (c t).re ≠ (n : ℝ) / 2) → (c w).re ≠ (m : ℝ) / 2) :
    ∃ s, IsStraightReturn c a b k p s := by
  set T : Set ℝ := insert a (insert b {t ∈ Ioo a b | ∃ m : ℤ, (c t).re = (m : ℝ) / 2})
  have hI : T ⊆ Icc a b := by
    rintro t (rfl | rfl | h)
    exacts [left_mem_Icc.2 hab.le, right_mem_Icc.2 hab.le, Ioo_subset_Icc_self h.1]
  obtain ⟨N, τ, h0, hN, hlt, hmem, hgap⟩ := exists_ordered_times ((hfin.insert b).insert a)
    (mem_insert a _) (mem_insert_of_mem _ (mem_insert b _)) hI
  have hside : ∀ t ∈ T, ∃ m : ℤ, (c t).re = (m : ℝ) / 2 := by
    rintro t (rfl | rfl | h)
    exacts [⟨k, ha⟩, ⟨k + 2 * p, by rw [hb]; push_cast; ring⟩, h.2]
  choose! m hm using hside
  have hoff : ∀ i < N, ∀ t ∈ Ioo (τ i) (τ (i + 1)), ∀ n : ℤ, (c t).re ≠ (n : ℝ) / 2 :=
    fun i hi t ht n hn => hgap i hi t ht (Or.inr (Or.inr
      ⟨⟨(hlt i hi).2.1.1.trans_lt ht.1, ht.2.trans_le (hlt i hi).2.2.2⟩, n, hn⟩))
  -- one stretch goes to a neighbouring side
  have hstep : ∀ i < N, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ m (τ (i + 1)) = m (τ i) + σ ∧
      ∀ t ∈ Ioo (τ i) (τ (i + 1)), 0 < (σ : ℝ) * ((c t).re - (m (τ i) : ℝ) / 2) ∧
        (σ : ℝ) * ((c t).re - (m (τ (i + 1)) : ℝ) / 2) < 0 := by
    intro i hi
    obtain ⟨hi1, hi2, hi3⟩ := hlt i hi
    obtain ⟨x, hx⟩ := nonempty_Ioo.2 hi1
    set M := ⌊2 * (c x).re⌋
    have hcI : ContinuousOn (fun t => (c t).re) (Icc (τ i) (τ (i + 1))) :=
      Complex.continuous_re.comp_continuousOn (hc.mono (Icc_subset_Icc hi2.1 hi3.2))
    have hM0 : (M : ℝ) ≤ 2 * (c x).re := Int.floor_le _
    have hM1 : 2 * (c x).re < M + 1 := Int.lt_floor_add_one _
    have hconn : IsPreconnected ((fun t => (c t).re) '' Ioo (τ i) (τ (i + 1))) :=
      isPreconnected_Ioo.image _ (hcI.mono Ioo_subset_Icc_self)
    have hin : (fun t => (c t).re) '' Ioo (τ i) (τ (i + 1)) ⊆
        Ioo ((M : ℝ) / 2) ((M + 1) / 2) := by
      rintro _ ⟨t, ht, rfl⟩
      constructor
      · by_contra hle
        obtain ⟨s, hs, he⟩ := hconn.Icc_subset ⟨t, ht, rfl⟩ ⟨x, hx, rfl⟩
          (show (M : ℝ) / 2 ∈ Icc (c t).re (c x).re from ⟨not_lt.1 hle, by linarith⟩)
        exact hoff i hi s hs M he
      · by_contra hle
        obtain ⟨s, hs, he⟩ := hconn.Icc_subset ⟨x, hx, rfl⟩ ⟨t, ht, rfl⟩
          (show ((M : ℝ) + 1) / 2 ∈ Icc (c x).re (c t).re from ⟨by linarith, not_lt.1 hle⟩)
        exact hoff i hi s hs (M + 1) (by push_cast; exact he)
    have hend : ∀ τ' ∈ Icc (τ i) (τ (i + 1)), τ' ∈ T → m τ' = M ∨ m τ' = M + 1 := by
      intro τ' hτ' hτT
      have h := ((hcI τ' hτ').mono Ioo_subset_Icc_self).mem_closure_image
        (by rw [closure_Ioo hi1.ne]; exact hτ')
      have h' := closure_mono hin h
      rw [closure_Ioo (by linarith), mem_Icc, hm τ' hτT] at h'
      have a1 : M ≤ m τ' := by exact_mod_cast (show (M : ℝ) ≤ m τ' by linarith [h'.1])
      have a2 : m τ' ≤ M + 1 := by exact_mod_cast (show (m τ' : ℝ) ≤ M + 1 by linarith [h'.2])
      omega
    have hne : m (τ (i + 1)) ≠ m (τ i) := fun h => hturn _ _ hi2.1 hi1 hi3.2 _
      (hm _ (hmem i hi.le)) (hoff i hi) (by rw [hm _ (hmem _ hi), h])
    refine ⟨m (τ (i + 1)) - m (τ i), ?_, by ring, fun t ht => ?_⟩
    · rcases hend _ (left_mem_Icc.2 hi1.le) (hmem i hi.le) with h | h <;>
        rcases hend _ (right_mem_Icc.2 hi1.le) (hmem _ hi) with h' | h' <;> omega
    · obtain ⟨h1, h2⟩ := hin ⟨t, ht, rfl⟩
      rcases hend _ (left_mem_Icc.2 hi1.le) (hmem i hi.le) with h | h <;>
        rcases hend _ (right_mem_Icc.2 hi1.le) (hmem _ hi) with h' | h' <;>
        first
          | exact absurd (h'.trans h.symm) hne
          | (rw [h, h']; push_cast; constructor <;> nlinarith)
  choose! σ hσ hσm hσre using hstep
  -- the next one goes on the same way
  have hsame : ∀ i, i + 1 < N → σ (i + 1) = σ i := by
    intro i hi
    have h1 := hlt i (by omega)
    have h2 := hlt (i + 1) hi
    have hx : τ (i + 1) ∈ Ioo a b := ⟨h1.2.1.1.trans_lt h1.1, h2.1.trans_le h2.2.2.2⟩
    obtain ⟨κ, hκ, hκ'⟩ := hcross _ hx _ (hm _ (hmem _ (by omega)))
    obtain ⟨u, hu, hu'⟩ : ∃ u, u ∈ Ico (τ (i + 1) - κ) (τ (i + 1)) ∧
        u ∈ Ioo (τ i) (τ (i + 1)) := by
      refine ⟨max (τ (i + 1) - κ) ((τ i + τ (i + 1)) / 2), ⟨le_max_left _ _, ?_⟩, ?_, ?_⟩
      · exact max_lt (by linarith) (by linarith [h1.1])
      · exact lt_max_of_lt_right (by linarith [h1.1])
      · exact max_lt (by linarith) (by linarith [h1.1])
    obtain ⟨w, hw, hw'⟩ : ∃ w, w ∈ Ioc (τ (i + 1)) (τ (i + 1) + κ) ∧
        w ∈ Ioo (τ (i + 1)) (τ (i + 1 + 1)) := by
      refine ⟨min (τ (i + 1) + κ) ((τ (i + 1) + τ (i + 1 + 1)) / 2), ⟨?_, min_le_left _ _⟩, ?_, ?_⟩
      · exact lt_min (by linarith) (by linarith [h2.1])
      · exact lt_min (by linarith) (by linarith [h2.1])
      · exact min_lt_of_right_lt (by linarith [h2.1])
    have hneg := hκ' u hu w hw
    have a1 := (hσre i (by omega) u hu').2
    have a2 := (hσre (i + 1) hi w hw').1
    rcases hσ i (by omega) with e | e <;> rcases hσ (i + 1) hi with e' | e' <;>
      first
        | exact e'.trans e.symm
        | (rw [e] at a1; rw [e'] at a2; push_cast at a1 a2; nlinarith)
  have hσ0 : ∀ i, i < N → σ i = σ 0 := fun i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih => exact fun hi => (hsame i hi).trans (ih (by omega))
  have hval : ∀ i, i ≤ N → m (τ i) = k + σ 0 * i := fun i => by
    induction i with
    | zero =>
      intro _
      have h := hm _ (hmem 0 (Nat.zero_le N))
      rw [h0, ha] at h
      have : (k : ℝ) = m a := by linarith
      rw [h0]
      push_cast
      rw [mul_zero, add_zero]
      exact_mod_cast this.symm
    | succ i ih =>
      intro hi
      rw [hσm i hi, ih (by omega), hσ0 i hi]
      push_cast
      ring
  have htotal : σ 0 * N = 2 * p := by
    have h := hm _ (hmem N le_rfl)
    rw [hN, hb] at h
    have h' : (m b : ℝ) = ((k + 2 * p : ℤ) : ℝ) := by push_cast; linarith
    have := hval N le_rfl
    rw [hN, Int.cast_inj.1 h'] at this
    linarith
  have hN0 : 0 < N := Nat.pos_of_ne_zero fun h => by simp [h] at htotal; omega
  have hone : σ 0 = 1 := (hσ 0 hN0).resolve_right fun h => by
    rw [h] at htotal
    omega
  rw [hone, one_mul] at htotal
  refine ⟨fun j => τ j.toNat, ⟨by simpa using h0, ?_, fun j hj hj' => ?_, fun j hj hj' => ?_,
    fun j hj hj' t ht => ?_⟩⟩
  · show τ (2 * p).toNat = b
    rw [← htotal, Int.toNat_natCast, hN]
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    rw [Int.toNat_natCast, Int.toNat_natCast_add_one]
    exact (hlt i (by omega)).1
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    rw [Int.toNat_natCast, hm _ (hmem i (by omega)), hval i (by omega), hone, one_mul]
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    rw [Int.toNat_natCast, Int.toNat_natCast_add_one] at ht
    obtain ⟨h1, h2⟩ := hσre i (by omega) t ht
    rw [hσ0 i (by omega), hone] at h1 h2
    rw [hval i (by omega), hone] at h1
    rw [hval (i + 1) (by omega), hone] at h2
    push_cast at h1 h2 ⊢
    constructor <;> linarith

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β}

/-- **The times of a straight return.** A return of a circle transverse to the dividing circle
that has no stretch between the sides with both ends on one side passes them in turn. -/
theorem IsReturn.exists_isStraightReturn {E : Set M} {f : ℝ → L} (hf : Continuous f)
    (hE : ∀ t, (f t : M) ∈ E) (hfin : (D' ∩ E ∩ L).Finite)
    (htr : MarkedSurface.Transverse ∅ (Subtype.val ⁻¹' E : Set L) (Subtype.val ⁻¹' D'))
    {a b : ℝ} {c : ℝ → ℂ} (h : F.IsReturn (fun t => (f t : M)) a b c)
    (hinj : InjOn f (Ioo a b)) {k p q : ℤ} (hp : 0 < p) (hk : (c a).re = (k : ℝ) / 2)
    (hv : c b = c a + (p + q * Complex.I))
    (hturn : ∀ u w, a ≤ u → u < w → w ≤ b → ∀ m : ℤ, (c u).re = (m : ℝ) / 2 →
      (∀ t ∈ Ioo u w, ∀ n : ℤ, (c t).re ≠ (n : ℝ) / 2) → (c w).re ≠ (m : ℝ) / 2) :
    ∃ s, IsStraightReturn c a b k p s := by
  set S := {t ∈ Ioo a b | ∃ m : ℤ, (c t).re = (m : ℝ) / 2}
  have hS : S.Finite := by
    refine Set.Finite.of_finite_image (f := fun t => (f t : M)) (hfin.subset ?_) fun x hx y hy e =>
      hinj hx.1 hy.1 (Subtype.ext e)
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨⟨?_, hE t⟩, (f t).2⟩
    show (f t : M) ∈ D'
    rw [← (h.lift t ht.1).2]
    exact (F.chart_mem_dividing _ (h.lift t ht.1).1).2 ht.2
  refine Manifold3.SeifertIsotopy.exists_isStraightReturn hp h.lt h.continuousOn hk
    (by rw [hv]; simp [hk]) hS (fun t ht m hm => ?_) hturn
  have hcre : ContinuousAt (fun x => (c x).re) t := Complex.continuous_re.continuousAt.comp
    (h.continuousOn.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have hev : ∀ᶠ x in 𝓝 t, x ∈ Ioo a b ∧ |(c x).re - m / 2| < 1 / 2 ∧ x ∉ S \ {t} :=
    (Filter.eventually_mem_set.2 (Ioo_mem_nhds ht.1 ht.2)).and
      ((((hcre.sub continuousAt_const).abs).eventually_lt_const (by simp [hm])).and
        ((hS.subset Set.sdiff_subset).isClosed.compl_mem_nhds fun g => g.2 rfl))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hnear : ∀ x, |x - t| ≤ δ / 2 → x ∈ Ioo a b ∧
      (x ≠ t → |(c x).re - m / 2| < 1 / 2 ∧ (c x).re ≠ m / 2 ∧ (f x : M) ∈
        F.part (stripPart (if 0 < (c x).re - m / 2 then m else m - 1))) := by
    intro x hx
    obtain ⟨hI, habs, hnS⟩ := hball (show dist x t < δ by rw [Real.dist_eq]; linarith)
    refine ⟨hI, fun hne => ⟨habs, fun e => hnS ⟨⟨hI, m, e⟩, hne⟩, ?_⟩⟩
    rw [← (h.lift x hI).2]
    refine F.image_strip _ ⟨_, ⟨?_, (h.lift x hI).1⟩, rfl⟩
    show (c x).re ∈ Icc _ _
    obtain ⟨h1, h2⟩ := abs_lt.1 habs
    split_ifs <;> push_cast <;> constructor <;> linarith
  refine ⟨δ / 2, half_pos hδ, fun u hu w hw => lt_of_not_ge fun hge => ?_⟩
  -- the signs do not change on either half
  have hconst : ∀ {I : Set ℝ}, IsPreconnected I → (∀ x ∈ I, |x - t| ≤ δ / 2 ∧ x ≠ t) →
      ∀ x ∈ I, ∀ y ∈ I, 0 < (c x).re - (m : ℝ) / 2 → 0 < (c y).re - (m : ℝ) / 2 := by
    intro I hI hIt x hx y hy hpos
    by_contra hle
    obtain ⟨z, hz, hz'⟩ := (hI.image _ (Complex.continuous_re.comp_continuousOn
      (h.continuousOn.mono fun z hz => Ioo_subset_Icc_self (hnear z (hIt z hz).1).1))).Icc_subset
      ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩ (show (m : ℝ) / 2 ∈ Icc (c y).re (c x).re from
        ⟨by linarith [not_lt.1 hle], by linarith⟩)
    exact ((hnear z (hIt z hz).1).2 (hIt z hz).2).2.1 hz'
  have hL : ∀ x ∈ Ico (t - δ / 2) t, |x - t| ≤ δ / 2 ∧ x ≠ t := fun x hx =>
    ⟨abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩, hx.2.ne⟩
  have hR : ∀ x ∈ Ioc t (t + δ / 2), |x - t| ≤ δ / 2 ∧ x ≠ t := fun x hx =>
    ⟨abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩, hx.1.ne'⟩
  have hne : ∀ x, (|x - t| ≤ δ / 2 ∧ x ≠ t) → (c x).re - (m : ℝ) / 2 ≠ 0 := fun x hx g =>
    ((hnear x hx.1).2 hx.2).2.1 (sub_eq_zero.1 g)
  have hiff : 0 < (c u).re - (m : ℝ) / 2 ↔ 0 < (c w).re - (m : ℝ) / 2 := by
    rcases (hne u (hL u hu)).lt_or_gt with g | g <;>
      rcases (hne w (hR w hw)).lt_or_gt with g' | g' <;> constructor <;> intro <;> nlinarith
  set k' := if 0 < (c u).re - (m : ℝ) / 2 then m else m - 1 with hk'
  have hpart : ∀ x, (|x - t| ≤ δ / 2 ∧ x ≠ t) →
      (0 < (c x).re - (m : ℝ) / 2 ↔ 0 < (c u).re - (m : ℝ) / 2) →
      (f x : M) ∈ F.part (stripPart k') := fun x hx g => by
    have := ((hnear x hx.1).2 hx.2).2.2
    rwa [if_congr g rfl rfl] at this
  have hi : stripPart k' ≠ 0 := by unfold stripPart; split_ifs <;> decide
  refine F.part_ne_of_crossing (a := t) hf (half_pos hδ) (E := E) (hinj.mono fun x hx =>
    (hnear x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)).1) hE
    (by show (f t : M) ∈ D'; rw [← (h.lift t ht).2]; exact (F.chart_mem_dividing _ (h.lift t ht).1).2 ⟨m, hm⟩)
    (htr.1 (f t) ⟨hE t, by
      show (f t : M) ∈ D'
      rw [← (h.lift t ht).2]; exact (F.chart_mem_dividing _ (h.lift t ht).1).2 ⟨m, hm⟩⟩
      (notMem_empty _)) hi hi ?_ ?_ rfl
  · filter_upwards [Ico_mem_nhdsLT (show t - δ / 2 < t by linarith)] with x hx
    exact hpart x (hL x hx) ⟨hconst isPreconnected_Ico hL x hx u hu,
      hconst isPreconnected_Ico hL u hu x hx⟩
  · filter_upwards [Ioc_mem_nhdsGT (show t < t + δ / 2 by linarith)] with x hx
    exact hpart x (hR x hx) ((show _ ↔ _ from ⟨hconst isPreconnected_Ioc hR x hx w hw,
      hconst isPreconnected_Ioc hR w hw x hx⟩).trans hiff.symm)

end LevelFrame

end Manifold3.SeifertIsotopy
