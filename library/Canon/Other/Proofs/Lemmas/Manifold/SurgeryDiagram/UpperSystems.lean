import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.OddFamily
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.Maximal
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.CrossingData
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.SurgeryPlaces

/-!
# The upper cut systems of surgery on a closed braid

Choose for each component one tunnel on it. The circles of the other pieces with the rims at the
chosen tunnels are a maximal cut system, and so are these circles with the components: in the
order of the distance to the chosen tunnels, each piece crosses the meridian of its first tunnel
oddly and that of no earlier one, and a component crosses the chosen rim of its colour once.

## Main definitions

* `Canon.BraidSurgery.pieceRank`: the distance to the chosen tunnels.

## Main results

* `Canon.BraidSurgery.exists_rimSystem`, `Canon.BraidSurgery.exists_upperSystem`: the systems.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

namespace Kuperberg.IsCrossingCode

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  [IsManifold (𝓡 2) ∞ F] {o : ManifoldOrientation (𝓡 2) F} {m m' n : ℕ}
  {a : Fin m → SimpleClosedCurve (𝓡 2) F} {b : Fin m' → SimpleClosedCurve (𝓡 2) F}
  {upper : Fin m' → List (Fin n)} {lower : Fin m → List (Fin n)} {s : Fin n → Bool}
  {tA tB : Fin n → ℝ}

omit [T2Space F] in
/-- Two circles meet at their crossings, each at its own point. -/
theorem inter_range_eq (h : IsCrossingCode o a b upper lower s tA tB) (i : Fin m') (j : Fin m) :
    (b i).range ∩ (a j).range = (fun p => a j (tA p)) '' {p | p ∈ upper i ∧ p ∈ lower j} ∧
      InjOn (fun p => a j (tA p)) {p | p ∈ upper i ∧ p ∈ lower j} := by
  refine ⟨Subset.antisymm ?_ ?_, fun p hp q hq hpq => ?_⟩
  · rintro x ⟨⟨s₀, rfl⟩, t₀, ht₀⟩
    obtain ⟨s₁, hs₁, es⟩ := (b i).periodic.exists_mem_Ico₀ one_pos s₀
    obtain ⟨t₁, ht₁, et⟩ := (a j).periodic.exists_mem_Ico₀ one_pos t₀
    obtain ⟨p, ⟨hp₁, hp₂, -, ep⟩, -⟩ := h.existsUnique_crossing i j s₁ hs₁ t₁ ht₁
      (by rw [← es, ← et, ht₀])
    exact ⟨p, ⟨hp₁, hp₂⟩, by simp only [ep]; rw [← et, ht₀]⟩
  · rintro - ⟨p, ⟨hp₁, hp₂⟩, rfl⟩
    exact ⟨⟨tB p, h.eq_point i j p hp₁ hp₂⟩, tA p, rfl⟩
  · have hA : tA p = tA q := by
      obtain ⟨k, hk⟩ := (a j).injective_mod _ _ hpq
      have h1 := (h.mem_Ico p).1
      have h2 := (h.mem_Ico q).1
      have hk0 : k = 0 := int_eq_zero_of_abs_lt (m := k) (abs_lt.2
        ⟨by linarith [h1.1, h1.2, h2.1, h2.2], by linarith [h1.1, h1.2, h2.1, h2.2]⟩)
      simpa [hk0] using hk.symm
    have hB : tB p = tB q := by
      obtain ⟨k, hk⟩ := (b i).injective_mod (tB p) (tB q) (by
        rw [h.eq_point i j p hp.1 hp.2, h.eq_point i j q hq.1 hq.2, hA])
      have h1 := (h.mem_Ico p).2
      have h2 := (h.mem_Ico q).2
      have hk0 : k = 0 := int_eq_zero_of_abs_lt (m := k) (abs_lt.2
        ⟨by linarith [h1.1, h1.2, h2.1, h2.2], by linarith [h1.1, h1.2, h2.1, h2.2]⟩)
      simpa [hk0] using hk.symm
    obtain ⟨r, -, hr⟩ := h.existsUnique_crossing i j (tB p) (h.mem_Ico p).2 (tA p) (h.mem_Ico p).1
      (h.eq_point i j p hp.1 hp.2)
    exact (hr p ⟨hp.1, hp.2, rfl, rfl⟩).trans (hr q ⟨hq.1, hq.2, hB.symm, hA.symm⟩).symm

end Kuperberg.IsCrossingCode

namespace BraidSurgery

variable {n m : ℕ} {v : BraidWord (n + 1)} {c : Fin (n + 1) → Fin m}
  {σ : Fin m → Fin v.length} (hc : BraidWord.topColours c v = c)
  (hcyc : ∀ x y : Place v, colourAt v c x = colourAt v c y → (flow v).SameCycle x y)
  (hσ : ∀ l, colourAt v c (σ l, overPos v (σ l)) = l)

include hσ in
/-- Different colours have different chosen tunnels. -/
theorem injective_chosenTunnel : Injective σ := fun l l' h => by rw [← hσ l, ← hσ l', h]

include hcyc hσ in
/-- Following the pieces one comes to a chosen tunnel. -/
theorem exists_iterate_stop_mem (t : Fin v.length) : ∃ k, (stop v)^[k] t ∈ range σ := by
  have hto : (flow v).SameCycle (t, overPos v t)
      (σ (colourAt v c (t, overPos v t)), overPos v (σ (colourAt v c (t, overPos v t)))) :=
    hcyc _ _ (hσ _).symm
  obtain ⟨i, hi, -, he⟩ := hto.exists_pow_eq''
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one.2 hi
  generalize hl : σ (colourAt v c (t, overPos v t)) = u at he
  have hu : u ∈ range σ := ⟨_, hl⟩
  clear hto hi hl
  induction i using Nat.strong_induction_on generalizing t with
  | h i ih =>
    have hi' : placeAfter v t i = (u, overPos v u) := by
      rw [placeAfter, Equiv.Perm.iterate_eq_pow, he]
    rcases lt_trichotomy i (pieceLength v t) with hlt | rfl | hgt
    · refine absurd ?_ (not_isTunnel_placeAfter hlt)
      rw [hi']
      exact isTunnel_iff.2 rfl
    · exact ⟨1, by rw [iterate_one, (bridges_eq_and_stop_eq t).2, hi']; exact hu⟩
    · obtain ⟨k, hk⟩ := ih (i - pieceLength v t - 1) (by omega) (t := stop v t) (by
        have hT := isTunnel_iff.1 (isTunnel_placeAfter_pieceLength t)
        rw [← hi', (bridges_eq_and_stop_eq t).2, ← hT, Prod.mk.eta, placeAfter, placeAfter,
          ← Equiv.Perm.iterate_eq_pow, ← iterate_add_apply]
        congr 1
        omega)
      exact ⟨k + 1, by rw [iterate_succ_apply]; exact hk⟩

/-- The distance of a tunnel to the chosen ones along the pieces. -/
def pieceRank (t : Fin v.length) : ℕ := Nat.find (exists_iterate_stop_mem hcyc hσ t)

/-- Off the chosen tunnels the next one is nearer. -/
theorem pieceRank_stop_lt {t : Fin v.length} (ht : t ∉ range σ) :
    pieceRank hcyc hσ (stop v t) < pieceRank hcyc hσ t := by
  have hspec := Nat.find_spec (exists_iterate_stop_mem hcyc hσ t)
  rw [pieceRank, pieceRank]
  generalize hk : Nat.find (exists_iterate_stop_mem hcyc hσ t) = k at hspec ⊢
  cases k with
  | zero => exact absurd hspec ht
  | succ k => exact Nat.lt_succ_of_le (Nat.find_le (by rwa [iterate_succ_apply] at hspec))

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {o : ManifoldOrientation (𝓡 2) F}
  {μ R P : Fin v.length → SimpleClosedCurve (𝓡 2) F} {K : Fin m → SimpleClosedCurve (𝓡 2) F}
  {tA tB : Fin (v.length * 5) → ℝ}

omit [T2Space F] in
include hc hcyc in
/-- The number of crossings of the circle of a piece with a meridian is odd for the first tunnel
of the piece if it is not its last one, and even for tunnels other than both. -/
theorem parity_piece_meridian (hT : EveryStrandOver v)
    (hcode : Kuperberg.IsCrossingCode o μ (Fin.append K P) (code v c).upper (code v c).lower
      (code v c).isPositive tA tB) (i u : Fin v.length) :
    ((P i).range ∩ (μ u).range).Finite ∧
      (i = u → stop v i ≠ i → Odd ((P i).range ∩ (μ u).range).ncard) ∧
      (i ≠ u → stop v i ≠ u → Even ((P i).range ∩ (μ u).range).ncard) := by
  classical
  set L := (([.old, .new, .right, .centre, .left] : List Role).filter
    fun r => circleAt v c u r = Fin.natAdd m i).map (point v u) with hL
  obtain ⟨heq, hinj⟩ := hcode.inter_range_eq (Fin.natAdd m i) u
  rw [Fin.append_right] at heq
  have hQ : {p | p ∈ (code v c).upper (Fin.natAdd m i) ∧ p ∈ (code v c).lower u} =
      (L.toFinset : Set _) := by
    ext p
    obtain ⟨s, r, rfl⟩ := exists_point_eq p
    simp only [mem_ofPred_eq, mem_upper_iff hT hc hcyc, mem_lower_iff, List.coe_toFinset, hL,
      List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨r, ⟨by cases r <;> simp, h⟩, rfl⟩
    · rintro ⟨r', ⟨-, h⟩, e⟩
      obtain ⟨rfl, rfl⟩ := point_inj.1 e
      exact ⟨h, rfl⟩
  rw [hQ] at heq hinj
  have hcard : ((P i).range ∩ (μ u).range).ncard = L.length := by
    rw [heq, hinj.ncard_image, ncard_coe_finset, List.toFinset_card_of_nodup]
    exact ((List.Nodup.filter _ (by decide)).map fun r r' h => (point_inj.1 h).2)
  have hne : ∀ l : Fin m, Fin.castAdd v.length l ≠ Fin.natAdd m i := fun l h => by
    have := congrArg Fin.val h
    simp at this
    omega
  have hold : pieceAt v (u, overPos v u) = i ↔ stop v i = u := (stop_eq_iff hT).symm
  refine ⟨heq ▸ (L.toFinset.finite_toSet.image _), fun hiu hs => ?_, fun hiu hs => ?_⟩ <;>
    rw [hcard, hL, List.length_map]
  · subst hiu
    by_cases hb : pieceAt v (i, underPos v i) = i <;>
      simp [circleAt, hne, hold, hs, hb, show Odd 3 from ⟨1, rfl⟩]
  · by_cases hb : pieceAt v (u, underPos v u) = i <;>
      simp [circleAt, hne, hold, hs, Ne.symm hiu, hb]

variable [ConnectedSpace F] (x : CutVertex v.length F)
  (hT : EveryStrandOver v)
  (hcode : Kuperberg.IsCrossingCode o μ (Fin.append K P) (code v c).upper (code v c).lower
    (code v c).isPositive tA tB)
  (htr : ∀ i j, (μ j).IsTransverse (Fin.append K P i))
  (hP : Pairwise fun i j => Disjoint (P i).range (P j).range)
include hc hcyc hσ x hT hcode htr hP

/-- The circles of the pieces but one a component, with one rim a component, are a maximal cut
system. -/
theorem exists_rimSystem (hR : Pairwise fun i j => Disjoint (R i).range (R j).range)
    (hPR : ∀ i j, Disjoint (P i).range (R j).range)
    (hμR : ∀ i, (μ i).MeetsOnce (R i))
    (hμR' : ∀ i j, i ≠ j → Disjoint (μ i).range (R j).range) :
    ∃ X : CutVertex v.length F, (∀ j ∈ range σ, X.curve j = R j) ∧
      ∀ j, j ∉ range σ → X.curve j = P j := by
  classical
  set X : Fin v.length → SimpleClosedCurve (𝓡 2) F := fun j => if j ∈ range σ then R j else P j
  have hrank : ∀ i ∉ range σ, stop v i ≠ i := fun i hi e =>
    (pieceRank_stop_lt hcyc hσ hi).ne (by rw [e])
  have hcut : IsCutSystem X := by
    refine isCutSystem_of_triangular o (y := μ) ?_ (pieceRank hcyc hσ) (fun i j _ => ?_)
      (fun i j _ => ?_) (fun j => ?_) fun i j hij hd => ?_
    · intro i j hij
      simp only [X]
      split_ifs
      exacts [hR hij, (hPR j i).symm, hPR i j, hP hij]
    · simp only [X]
      split_ifs
      · rcases eq_or_ne j i with rfl | hji
        · exact (hμR j).1.symm
        · exact fun s t e => (disjoint_left.1 (hμR' j i hji) ⟨t, rfl⟩ ⟨s, e⟩).elim
      · simpa using (htr (Fin.natAdd m i) j).symm
    · simp only [X]
      split_ifs
      · rcases eq_or_ne j i with rfl | hji
        · rw [inter_comm]
          exact finite_of_ncard_ne_zero (by rw [(hμR j).2]; exact one_ne_zero)
        · simp [((hμR' j i hji).symm).inter_eq]
      · exact (parity_piece_meridian hc hcyc hT hcode i j).1
    · simp only [X]
      split_ifs with h
      · rw [inter_comm, (hμR j).2]
        exact odd_one
      · exact (parity_piece_meridian hc hcyc hT hcode j j).2.1 rfl (hrank j h)
    · simp only [X]
      split_ifs with h
      · simp [((hμR' j i hij.symm).symm).inter_eq]
      · exact (parity_piece_meridian hc hcyc hT hcode i j).2.2 hij fun e =>
          (pieceRank_stop_lt hcyc hσ h).not_ge (by rwa [e])
  exact ⟨CutVertex.ofCutSystem o x hcut, fun j h => if_pos h, fun j h => if_neg h⟩

/-- The circles of the pieces but one a component, with the components, are a maximal cut
system. -/
theorem exists_upperSystem (hK : Pairwise fun i j => Disjoint (K i).range (K j).range)
    (hKP : ∀ l i, Disjoint (K l).range (P i).range)
    (hPR : ∀ i j, Disjoint (P i).range (R j).range)
    (hKR : ∀ l, (K l).MeetsOnce (R (σ l)))
    (hKR' : ∀ l l', l ≠ l' → Disjoint (K l).range (R (σ l')).range) :
    ∃ (X : CutVertex v.length F) (e : Fin v.length → Fin (m + v.length)),
      (∀ j, Fin.append K P (e j) = X.curve j) ∧ (∀ l, X.curve (σ l) = K l) ∧
      ∀ j, j ∉ range σ → X.curve j = P j := by
  classical
  set e : Fin v.length → Fin (m + v.length) := fun j =>
    if h : ∃ l, σ l = j then Fin.castAdd v.length h.choose else Fin.natAdd m j
  have heσ : ∀ l, e (σ l) = Fin.castAdd v.length l := fun l => by
    have h : ∃ l', σ l' = σ l := ⟨l, rfl⟩
    simp only [e, dif_pos h]
    exact congrArg _ (injective_chosenTunnel hσ h.choose_spec)
  have heP : ∀ j, j ∉ range σ → e j = Fin.natAdd m j := fun j hj => dif_neg hj
  set X : Fin v.length → SimpleClosedCurve (𝓡 2) F := fun j => Fin.append K P (e j)
  have hXσ : ∀ l, X (σ l) = K l := fun l => by simp only [X, heσ, Fin.append_left]
  have hXP : ∀ j, j ∉ range σ → X j = P j := fun j hj => by
    simp only [X, heP j hj, Fin.append_right]
  set N := Finset.univ.sup (pieceRank hcyc hσ) + 1
  set d : Fin v.length → ℕ := fun j => if j ∈ range σ then N else pieceRank hcyc hσ j
  set y : Fin v.length → SimpleClosedCurve (𝓡 2) F := fun j => if j ∈ range σ then R j else μ j
  have hdσ : ∀ l j, d (σ l) ≤ d j → j ∈ range σ := fun l j h => by
    by_contra hj
    have := Finset.le_sup (f := pieceRank hcyc hσ) (Finset.mem_univ j)
    simp only [d, N, mem_range_self, if_true, if_neg hj] at h
    omega
  have hcut : IsCutSystem X := by
    refine isCutSystem_of_triangular o (y := y) ?_ d (fun i j hd => ?_) (fun i j hd => ?_)
      (fun j => ?_) fun i j hij hd => ?_
    · intro i j hij
      by_cases hi : i ∈ range σ <;> by_cases hj : j ∈ range σ
      · obtain ⟨l, rfl⟩ := hi
        obtain ⟨l', rfl⟩ := hj
        rw [hXσ, hXσ]
        exact hK fun e => hij (congrArg σ e)
      · obtain ⟨l, rfl⟩ := hi
        rw [hXσ, hXP j hj]
        exact hKP l j
      · obtain ⟨l, rfl⟩ := hj
        rw [hXσ, hXP i hi]
        exact (hKP l i).symm
      · rw [hXP i hi, hXP j hj]
        exact hP hij
    all_goals by_cases hj : j ∈ range σ
    · simp only [y, if_pos hj]
      obtain ⟨l', rfl⟩ := hj
      by_cases hi : i ∈ range σ
      · obtain ⟨l, rfl⟩ := hi
        rw [hXσ]
        rcases eq_or_ne l l' with rfl | hl
        · exact (hKR l).1
        · exact fun s t e => (disjoint_left.1 (hKR' l l' hl) ⟨s, e⟩ ⟨t, rfl⟩).elim
      · rw [hXP i hi]
        exact fun s t e => (disjoint_left.1 (hPR i _) ⟨s, e⟩ ⟨t, rfl⟩).elim
    · simp only [y, if_neg hj]
      exact (htr (e i) j).symm
    · simp only [y, if_pos hj]
      obtain ⟨l', rfl⟩ := hj
      by_cases hi : i ∈ range σ
      · obtain ⟨l, rfl⟩ := hi
        rw [hXσ]
        rcases eq_or_ne l l' with rfl | hl
        · exact finite_of_ncard_ne_zero (by rw [(hKR l).2]; exact one_ne_zero)
        · simp [(hKR' l l' hl).inter_eq]
      · simp [hXP i hi, (hPR i _).inter_eq]
    · simp only [y, if_neg hj]
      rw [(hcode.inter_range_eq (e i) j).1]
      exact (toFinite _).image _
    · obtain ⟨l, rfl⟩ := hj
      simp only [y, mem_range_self, if_true, hXσ, (hKR l).2]
      exact odd_one
    · simp only [y, if_neg hj, hXP j hj]
      exact (parity_piece_meridian hc hcyc hT hcode j j).2.1 rfl fun h =>
        (pieceRank_stop_lt hcyc hσ hj).ne (by rw [h])
    · simp only [y, if_pos hj]
      obtain ⟨l', rfl⟩ := hj
      by_cases hi : i ∈ range σ
      · obtain ⟨l, rfl⟩ := hi
        simp [hXσ, (hKR' l l' fun e => hij (congrArg σ e)).inter_eq]
      · simp [hXP i hi, (hPR i _).inter_eq]
    · simp only [y, if_neg hj]
      have hi : i ∉ range σ := fun ⟨l, hl⟩ => hj (hdσ l j (hl ▸ hd))
      rw [hXP i hi]
      refine (parity_piece_meridian hc hcyc hT hcode i j).2.2 hij fun h => ?_
      simp only [d, if_neg hi, if_neg hj] at hd
      rw [← h] at hd
      exact (pieceRank_stop_lt hcyc hσ hi).not_ge hd
  exact ⟨CutVertex.ofCutSystem o x hcut, e, fun _ => rfl, hXσ, hXP⟩

end BraidSurgery

end Canon
