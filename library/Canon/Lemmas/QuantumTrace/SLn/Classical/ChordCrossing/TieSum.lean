/-
The corrections of the comparisons at the common ends of pieces add to one at each double point.
-/
import Canon.Lemmas.QuantumTrace.SLn.Classical.ChordCrossing.PushedEnds
import Canon.Lemmas.QuantumTrace.SLn.Classical.ChordCrossing.Tie
import Canon.QuantumTrace.SLn.Monodromy

/-!
# Double points on the edges

At a common point of two ends in one face the comparison of the pushed ends and the sign of the
crossing of the velocities into the triangle differ by a correction.  At a double point on an edge
this correction occurs twice, and its total is `1`: the order is opposite on the two sides and the
sign is the same.

## Main statements

* `Surface.IdealTriangulation.IsLiftedLoop.sum_tieExcess`: the total is the number of cut double
  points.
-/

open scoped Manifold ContDiff
open Set Classical

noncomputable section

namespace Surface

/-- The velocity of a lift into the triangle at an end, for the parameter over the whole piece. -/
def inVelocity (t : ℕ → ℝ) (y : ℕ → ℝ → Fin 3 → ℝ) (x : ℕ × Fin 2) : Fin 3 → ℝ :=
  (if x.2 = 0 then t (x.1 + 1) - t x.1 else t x.1 - t (x.1 + 1)) •
    derivWithin (y x.1) (Icc (t x.1) (t (x.1 + 1))) (pieceTime t x)

/-- The difference, at ends with a common point, of the comparison of the pushed ends and the sign
of the crossing. -/
def tieExcess {F : Type*} (m : ℕ) (t : ℕ → ℝ) (f : ℕ → F) (a b : ℕ → Fin 3)
    (y : ℕ → ℝ → Fin 3 → ℝ) (ε : ℝ) (x x' : ℕ × Fin 2) : ZMod 2 :=
  if rangeEnd f a b (entryPos t a y) x.1 x.2 = rangeEnd f a b (entryPos t a y) x'.1 x'.2 then
    endLT (rangeEnd f a b (pushedPos m (entryPos t a y) ε) x.1 x.2)
        (rangeEnd f a b (pushedPos m (entryPos t a y) ε) x'.1 x'.2) +
      (if sideDet (inVelocity t y x) (inVelocity t y x') < 0 then 1 else 0)
  else 0

/-- The crossing of scaled vectors. -/
theorem sideDet_smul (c c' : ℝ) (p q : Fin 3 → ℝ) :
    sideDet (c • p) (c' • q) = c * c' * sideDet p q := by
  simp [sideDet]
  ring

/-- Reversing the order reverses the crossing. -/
theorem sideDet_swap (p q : Fin 3 → ℝ) : sideDet q p = -sideDet p q := by
  simp [sideDet]
  ring

/-- Vectors with a crossing are independent. -/
theorem linearIndependent_of_sideDet_ne_zero {p q : Fin 3 → ℝ} (h : sideDet p q ≠ 0) :
    LinearIndependent ℝ ![p, q] := by
  refine LinearIndependent.pair_iff.2 fun r s hrs => ?_
  have h1 := congrFun hrs 1
  have h2 := congrFun hrs 2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2
  have hr : r * sideDet p q = 0 := by unfold sideDet; linear_combination q 2 * h1 - q 1 * h2
  have hs : s * sideDet p q = 0 := by unfold sideDet; linear_combination p 1 * h2 - p 2 * h1
  exact ⟨(mul_eq_zero.1 hr).resolve_right h, (mul_eq_zero.1 hs).resolve_right h⟩

/-- A sum over the ordered pairs of a range. -/
theorem sum_fin_lt_eq (m : ℕ) (g : ℕ → ℕ → ZMod 2) :
    (∑ c : Fin m, ∑ d : Fin m, if (c : ℕ) < d then g c d else 0) =
      ∑ d ∈ Finset.range m, ∑ c ∈ Finset.range d, g c d := by
  rw [Finset.sum_comm,
    Fin.sum_univ_eq_sum_range (fun d => ∑ c : Fin m, if (c : ℕ) < d then g c d else 0) m]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Fin.sum_univ_eq_sum_range (fun c => if c < d then g c d else 0) m, ← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun c => ?_) fun _ _ => rfl
  have := Finset.mem_range.1 hd
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- The end `s` at the cut point `c`: the first end of the piece after it or the last end of the
piece before it. -/
def cutEnd {m : ℕ} (x : Fin m × Fin 2) : Fin m × Fin 2 :=
  if x.2 = 0 then x else (⟨(x.1 + m - 1) % m, Nat.mod_lt _ (x.1.pos)⟩, x.2)

/-- An end of a given cut point has its number. -/
theorem cutIndex_cutEnd {m : ℕ} (x : Fin m × Fin 2) :
    cutIndex m (((cutEnd x).1 : ℕ), (cutEnd x).2) = x.1 := by
  obtain ⟨⟨c, hc⟩, s⟩ := x
  unfold cutEnd cutIndex
  split_ifs with h1
  · rfl
  · show ((c + m - 1) % m + 1) % m = c
    rw [Nat.mod_add_mod, show c + m - 1 + 1 = c + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hc]

namespace IdealTriangulation.IsLiftedLoop

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : IdealTriangulation S F E}
  {o : Manifold.Orientation (𝓡∂ 2) S} {γ : ℝ → S} {m : ℕ} {t : ℕ → ℝ} {f : ℕ → F}
  {a b : ℕ → Fin 3} {y : ℕ → ℝ → Fin 3 → ℝ} {ε : ℝ}

/-- Two ends over different cut points with one point have crossing velocities. -/
theorem sideDet_inVelocity_ne_zero (h : lam.IsLiftedLoop γ m t f a b y)
    (hs : lam.IsSmooth (𝓡∂ 2) o) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ)
    (hind : ∀ c d, c < m → d < m → c ≠ d → γ (t c) = γ (t d) → LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (t c) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (t d) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))])
    {x x' : ℕ × Fin 2} (hx : x.1 < m) (hx' : x'.1 < m) (hne : x ≠ x')
    (he : rangeEnd f a b (entryPos t a y) x.1 x.2 = rangeEnd f a b (entryPos t a y) x'.1 x'.2) :
    sideDet (inVelocity t y x) (inVelocity t y x') ≠ 0 := by
  have hf : f x.1 = f x'.1 := by
    rw [← end_face x.1 x.2 (entryPos t a y) (f := f) (a := a) (b := b), he, end_face]
  have hv := h.isLiftVelocity_end hs hγ hx
  have hv' := h.isLiftVelocity_end hs hγ hx'
  rw [← he, ← hf] at hv'
  obtain ⟨hm, h1⟩ := h.exists_faceMap_end hx
  obtain ⟨hm', h2⟩ := h.exists_faceMap_end hx'
  simp only [← he, ← hf] at h2
  have hcm : ∀ z : ℕ × Fin 2, z.1 < m → cutIndex m z < m := fun z hz => by
    unfold cutIndex
    split_ifs
    exacts [hz, Nat.mod_lt _ h.pos]
  have hc : cutIndex m x ≠ cutIndex m x' :=
    fun hc => hne (h.end_eq_of_cutIndex_eq hx hx' hc (congrArg Prod.fst he))
  have hd := hs.sideDet_ne_zero hm (hγ.mdifferentiableAt (by simp))
    (hγ.mdifferentiableAt (by simp)) hv hv'
    (hind _ _ (hcm x hx) (hcm x' hx') hc (h1.symm.trans h2))
  unfold inVelocity
  rw [sideDet_smul]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) hd <;>
    (split_ifs <;> linarith [h.lt x.1, h.lt x'.1])

/-- **The total correction is the number of double cut points.** -/
theorem sum_tieExcess (h : lam.IsLiftedLoop γ m t f a b y) (hs : lam.IsSmooth (𝓡∂ 2) o)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ)
    (hind : ∀ c d, c < m → d < m → c ≠ d → γ (t c) = γ (t d) → LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (t c) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (t d) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))])
    (hε : 0 < ε)
    (hown : ∀ j < m, rangeEnd f a b (entryPos t a y) j 0 ≠ rangeEnd f a b (entryPos t a y) j 1) :
    (∑ j ∈ Finset.range m, ∑ i ∈ Finset.range j, ∑ k, ∑ l,
        tieExcess m t f a b y ε (i, k) (j, l)) =
      ∑ d ∈ Finset.range m, ∑ c ∈ Finset.range d, if γ (t c) = γ (t d) then 1 else 0 := by
  set P : ℕ × Fin 2 → PieceEnd F := fun x => rangeEnd f a b (entryPos t a y) x.1 x.2 with hP
  set G := tieExcess m t f a b y ε with hG
  have hG0 : ∀ x x', P x ≠ P x' → G x x' = 0 := fun x x' hne => if_neg hne
  have hG1 : ∀ x x', x.1 < m → x'.1 < m → P x = P x' → G x x' =
      (if pushWeight m x < pushWeight m x' then 1 else 0) +
        (if sideDet (inVelocity t y x) (inVelocity t y x') < 0 then 1 else 0) := by
    intro x x' hx hx' he
    have he' : P x = P x' := he
    simp only [hP] at he'
    rw [hG, tieExcess, if_pos he', h.rangeEnd_pushedPos ε hx, h.rangeEnd_pushedPos ε hx', he',
      endLT_self_side]
    congr 1
    exact if_congr ⟨fun h1 => lt_of_mul_lt_mul_left (by linarith) hε.le,
      fun h1 => by linarith [mul_lt_mul_of_pos_left h1 hε]⟩ rfl rfl
  let ι : Fin m × Fin 2 → ℕ × Fin 2 := fun x => ((x.1 : ℕ), x.2)
  have hι : Function.Injective ι := fun x x' he =>
    Prod.ext (Fin.ext (congrArg Prod.fst he)) (congrArg (fun z : ℕ × Fin 2 => z.2) he)
  -- the correction is symmetric
  have hsymm : ∀ x x', G (ι x) (ι x') = G (ι x') (ι x) := by
    intro x x'
    by_cases he : P (ι x) = P (ι x')
    · rcases eq_or_ne x x' with rfl | hne
      · rfl
      rw [hG1 _ _ x.1.2 x'.1.2 he, hG1 _ _ x'.1.2 x.1.2 he.symm,
        sideDet_swap (inVelocity t y (ι x))]
      have h1 := h.sideDet_inVelocity_ne_zero hs hγ hind x.1.2 x'.1.2 (hι.ne hne) he
      have h2 : pushWeight m (ι x) ≠ pushWeight m (ι x') := fun e =>
        hι.ne hne (pushWeight_inj x.1.2 x'.1.2 e)
      rcases h2.lt_or_gt with h2 | h2 <;> rcases lt_or_gt_of_ne h1 with h1 | h1 <;>
        simp [h1, h2, h1.not_gt, h2.not_gt] <;> decide
    · rw [hG0 _ _ he, hG0 _ _ (Ne.symm he)]
  -- the pairs ordered by the pieces and by the cut points
  let κ : Fin m × Fin 2 → ℕ := fun x => 2 * (x.1 : ℕ) + (x.2 : ℕ)
  let κ' : Fin m × Fin 2 → ℕ := fun x => 2 * cutIndex m (ι x) + (x.2 : ℕ)
  have hκ : Function.Injective κ := fun x x' he => by
    simp only [κ] at he
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hκ' : Function.Injective κ' := fun x x' he => by
    simp only [κ'] at he
    have h2 : x.2 = x'.2 := Fin.ext (by omega)
    exact hι (cutIndex_inj x.1.2 x'.1.2 (by omega) h2)
  have hleft : (∑ x, ∑ x', if κ x < κ x' then G (ι x) (ι x') else 0) =
      ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range j, ∑ k, ∑ l, G (i, k) (j, l) := by
    rw [← sum_fin_lt_eq m fun i j => ∑ k, ∑ l, G (i, k) (j, l), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : (i : ℕ) < j
    · rw [if_pos hij]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      exact if_pos (by simp only [κ]; omega)
    · rw [if_neg hij]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
      split_ifs with hlt
      · simp only [κ] at hlt
        refine hG0 _ _ ?_
        obtain rfl : i = j := Fin.ext (by omega)
        obtain rfl : k = 0 := by omega
        obtain rfl : l = 1 := by omega
        exact hown i i.2
      · rfl
  have hbij : Function.Bijective (cutEnd (m := m)) := by
    refine Finite.injective_iff_bijective.1 fun x x' he => ?_
    refine Prod.ext (Fin.ext ?_) ?_
    · rw [← cutIndex_cutEnd x, ← cutIndex_cutEnd x', he]
    · have h2 : ∀ z : Fin m × Fin 2, (cutEnd z).2 = z.2 := fun z => by
        unfold cutEnd; split_ifs <;> rfl
      rw [← h2 x, ← h2 x', he]
  have hright : (∑ x, ∑ x', if κ' x < κ' x' then G (ι x) (ι x') else 0) =
      ∑ c : Fin m, ∑ d : Fin m, if (c : ℕ) < d then
        ∑ s, ∑ s', G (ι (cutEnd (c, s))) (ι (cutEnd (d, s'))) else 0 := by
    rw [← hbij.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [← hbij.sum_comp (g := fun x' => if κ' (cutEnd _) < κ' x' then
      G (ι (cutEnd _)) (ι x') else 0), Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hc : ∀ z, cutIndex m (ι (cutEnd z)) = z.1 := cutIndex_cutEnd
    by_cases hcd : (c : ℕ) < d
    · rw [if_pos hcd]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
      exact if_pos (by simp only [κ', hc]; omega)
    · rw [if_neg hcd]
      refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun s' _ => ?_
      split_ifs with hlt
      · refine hG0 _ _ fun he => ?_
        have e : cutIndex m (ι (cutEnd (c, s))) = cutIndex m (ι (cutEnd (d, s'))) := by
          simp only [κ', hc] at hlt ⊢
          omega
        have := hι (h.end_eq_of_cutIndex_eq (cutEnd (c, s)).1.2 (cutEnd (d, s')).1.2 e
          (congrArg Prod.fst he))
        rw [this] at hlt
        exact lt_irrefl _ hlt
      · rfl
  -- one double cut point
  have hpair : ∀ c d : Fin m, (c : ℕ) < d →
      (∑ s, ∑ s', G (ι (cutEnd (c, s))) (ι (cutEnd (d, s')))) =
        if γ (t c) = γ (t d) then 1 else 0 := by
    intro c d hcd
    set X : Fin m → Fin 2 → ℕ × Fin 2 := fun c s => ι (cutEnd (c, s)) with hX
    have hXm : ∀ c s, (X c s).1 < m := fun c s => (cutEnd (c, s)).1.2
    have hXc : ∀ c s, cutIndex m (X c s) = c := fun c s => cutIndex_cutEnd (c, s)
    have hXs : ∀ c s, (X c s).2 = s := fun c s => by
      simp only [hX, ι, cutEnd]; split_ifs <;> rfl
    choose hmem hface using fun c s => h.exists_faceMap_end (hXm c s)
    have hpt : ∀ c d s s', P (X c s) = P (X d s') → γ (t c) = γ (t d) := by
      intro c d s s' he
      have hf : f (X c s).1 = f (X d s').1 := by
        rw [← end_face (f := f) (a := a) (b := b) (X c s).1 (X c s).2 (entryPos t a y),
          show rangeEnd f a b _ (X c s).1 (X c s).2 = _ from he, end_face]
      rw [← hXc c s, ← hXc d s', ← hface c s, ← hface d s']
      simp only [hP] at he
      simp only [he, hf]
    by_cases hcut : γ (t c) = γ (t d)
    swap
    · rw [if_neg hcut]
      exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun s' _ =>
        hG0 _ _ fun he => hcut (hpt c d s s' he)
    rw [if_pos hcut]
    have hne : ∀ c, P (X c 0) ≠ P (X c 1) := fun c he => by
      have := h.end_eq_of_cutIndex_eq (hXm c 0) (hXm c 1) ((hXc c 0).trans (hXc c 1).symm)
        (congrArg Prod.fst he)
      exact absurd ((hXs c 0).symm.trans ((congrArg Prod.snd this).trans (hXs c 1))) (by decide)
    let pt : ∀ c s, (_ : F) × idealTriangle := fun c s => ⟨f (X c s).1, ⟨_, hmem c s⟩⟩
    have hfm : ∀ c s, lam.faceMap (pt c s).1 (pt c s).2 = γ (t c) := fun c s =>
      (hface c s).trans (congrArg (fun z => γ (t z)) (hXc c s))
    have hpt' : ∀ c d s s', pt c s = pt d s' → P (X c s) = P (X d s') := by
      intro c d s s' he
      simp only [pt, Sigma.mk.injEq] at he
      obtain ⟨h1, h2⟩ := he
      obtain ⟨h3, h4⟩ := eq_of_sideAt_eq (h.end_mem _) (congrArg Subtype.val (eq_of_heq h2))
      refine Prod.ext (Prod.ext ?_ h3) h4
      simp only [hP, end_face]
      exact h1
    have htwo : ∀ s', P (X d s') = P (X c 0) ∨ P (X d s') = P (X c 1) := by
      intro s'
      rcases lam.preimage_le_two (p := pt c 0) (q := pt c 1) (r := pt d s')
        ((hfm c 0).trans (hfm c 1).symm)
        ((hfm c 1).trans (hcut.trans (hfm d s').symm)) with he | he | he
      · exact absurd (hpt' _ _ _ _ he) (hne c)
      · exact Or.inr (hpt' _ _ _ _ he).symm
      · exact Or.inl (hpt' _ _ _ _ he).symm
    -- the crossing sign is the same at the two ends of a double point
    set V : Fin m → Fin 2 → Fin 3 → ℝ := fun c s => derivWithin (y (X c s).1)
      (Icc (t (X c s).1) (t ((X c s).1 + 1))) (pieceTime t (X c s)) with hV
    have hsame : ∀ s₀ s₁, P (X c 0) = P (X d s₀) → P (X c 1) = P (X d s₁) →
        (0 < sideDet (V c 0) (V d s₀) ↔ 0 < sideDet (V c 1) (V d s₁)) := by
      intro s₀ s₁ e₀ e₁
      have hv : ∀ s s', P (X c s) = P (X d s') → lam.IsLiftVelocity (f (X c s).1)
          (sideAt (P (X c s)).1.2 (P (X c s)).2) γ (t d) (V d s') := by
        intro s s' he
        have h1 := h.isLiftVelocity_end hs hγ (hXm d s')
        rw [hXc, show rangeEnd f a b _ (X d s').1 (X d s').2 = _ from he.symm] at h1
        have hf : f (X d s').1 = f (X c s).1 := by
          rw [← end_face (f := f) (a := a) (b := b) (X d s').1 (X d s').2 (entryPos t a y),
            show rangeEnd f a b _ (X d s').1 (X d s').2 = _ from he.symm]
          exact end_face _ _ _
        rw [hf] at h1
        exact h1
      have hv' : ∀ s, lam.IsLiftVelocity (f (X c s).1)
          (sideAt (P (X c s)).1.2 (P (X c s)).2) γ (t c) (V c s) := by
        intro s
        have h1 := h.isLiftVelocity_end hs hγ (hXm c s)
        rwa [hXc] at h1
      exact hs.sideDet_pos_iff (hmem c 0) (hmem c 1)
        ((hfm c 0).trans (hfm c 1).symm)
        (hγ.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp)) (hv' 0) (hv 0 s₀ e₀)
        (hv' 1) (hv 1 s₁ e₁)
    have hsign : ∀ c s, (s = 0 → ∃ r : ℝ, 0 < r ∧ inVelocity t y (X c s) = r • V c s) ∧
        (s = 1 → ∃ r : ℝ, r < 0 ∧ inVelocity t y (X c s) = r • V c s) := by
      intro c s
      unfold inVelocity
      rw [hXs]
      refine ⟨fun hs0 => ⟨_, ?_, by rw [if_pos hs0]⟩, fun hs1 => ⟨_, ?_, by rw [if_neg]; simp [hs1]⟩⟩
      · linarith [h.lt (X c s).1]
      · linarith [h.lt (X c s).1]
    have hdet : ∀ s s', P (X c s) = P (X d s') →
        sideDet (inVelocity t y (X c s)) (inVelocity t y (X d s')) ≠ 0 := fun s s' he =>
      h.sideDet_inVelocity_ne_zero hs hγ hind (hXm c s) (hXm d s') (fun e => by
        have := congrArg (cutIndex m) e
        rw [hXc, hXc] at this
        omega) he
    have hw : ∀ c, pushWeight m (X c 0) = (c : ℕ) + 1 ∧ pushWeight m (X c 1) = -((c : ℕ) + 1) :=
      fun c => ⟨by simp [pushWeight, hXs, hXc], by simp [pushWeight, hXs, hXc]⟩
    obtain ⟨r, hr, er⟩ := (hsign c 0).1 rfl
    obtain ⟨r', hr', er'⟩ := (hsign c 1).2 rfl
    obtain ⟨q, hq, eq0⟩ := (hsign d 0).1 rfl
    obtain ⟨q', hq', eq1⟩ := (hsign d 1).2 rfl
    have hcd' : ((c : ℕ) : ℝ) < (d : ℕ) := by exact_mod_cast hcd
    have hnn : (0 : ℝ) ≤ (c : ℕ) ∧ (0 : ℝ) ≤ (d : ℕ) := ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩
    simp only [Fin.sum_univ_two]
    change G (X c 0) (X d 0) + G (X c 0) (X d 1) + (G (X c 1) (X d 0) + G (X c 1) (X d 1)) = 1
    rcases htwo 0 with e0 | e0 <;> rcases htwo 1 with e1 | e1
    · exact absurd (e0.trans e1.symm) (hne d)
    · -- parallel
      rw [hG0 _ _ (fun he => hne d (e0.trans he)), hG0 _ _ (fun he => hne c (e0.symm.trans he.symm)),
        hG1 _ _ (hXm c 0) (hXm d 0) e0.symm, hG1 _ _ (hXm c 1) (hXm d 1) e1.symm,
        (hw c).1, (hw c).2, (hw d).1, (hw d).2,
        if_pos (show ((c : ℕ) : ℝ) + 1 < (d : ℕ) + 1 by linarith),
        if_neg (show ¬ (-(((c : ℕ) : ℝ) + 1) < -((d : ℕ) + 1)) by linarith)]
      have k0 := hdet 0 0 e0.symm
      have k1 := hdet 1 1 e1.symm
      rw [er, eq0, sideDet_smul] at k0 ⊢
      rw [er', eq1, sideDet_smul] at k1 ⊢
      have hs' := hsame 0 1 e0.symm e1.symm
      have p0 : 0 < r * q := mul_pos hr hq
      have p1 : 0 < r' * q' := mul_pos_of_neg_of_neg hr' hq'
      rcases lt_or_gt_of_ne k0 with k0 | k0
      · have k2 : sideDet (V c 0) (V d 0) < 0 := neg_of_mul_neg_right k0 p0.le
        have k3 : r' * q' * sideDet (V c 1) (V d 1) < 0 := (lt_or_gt_of_ne k1).resolve_right
          fun hp => k2.not_gt (hs'.2 ((pos_iff_pos_of_mul_pos hp).1 p1))
        rw [if_pos k0, if_pos k3]
        decide
      · have k2 : 0 < sideDet (V c 0) (V d 0) := (pos_iff_pos_of_mul_pos k0).1 p0
        rw [if_neg k0.not_gt, if_neg (mul_pos p1 (hs'.1 k2)).not_gt]
        decide
    · -- antiparallel
      rw [hG0 _ _ (fun he => hne c (he.trans e0)), hG0 _ _ (fun he => hne c (e1.symm.trans he.symm)),
        hG1 _ _ (hXm c 0) (hXm d 1) e1.symm, hG1 _ _ (hXm c 1) (hXm d 0) e0.symm,
        (hw c).1, (hw c).2, (hw d).1, (hw d).2,
        if_neg (show ¬ (((c : ℕ) : ℝ) + 1 < -((d : ℕ) + 1)) by linarith),
        if_pos (show -(((c : ℕ) : ℝ) + 1) < (d : ℕ) + 1 by linarith)]
      have k0 := hdet 0 1 e1.symm
      have k1 := hdet 1 0 e0.symm
      rw [er, eq1, sideDet_smul] at k0 ⊢
      rw [er', eq0, sideDet_smul] at k1 ⊢
      have hs' := hsame 1 0 e1.symm e0.symm
      have p0 : r * q' < 0 := mul_neg_of_pos_of_neg hr hq'
      have p1 : r' * q < 0 := mul_neg_of_neg_of_pos hr' hq
      rcases lt_or_gt_of_ne k0 with k0 | k0
      · have k2 : 0 < sideDet (V c 0) (V d 1) := pos_of_mul_neg_right k0 p0.le
        rw [if_pos k0, if_pos (mul_neg_of_neg_of_pos p1 (hs'.1 k2))]
        decide
      · have k3 : 0 < r' * q * sideDet (V c 1) (V d 0) := (lt_or_gt_of_ne k1).resolve_left
          fun hp => k0.not_gt (mul_neg_of_neg_of_pos p0 (hs'.2 (pos_of_mul_neg_right hp p1.le)))
        rw [if_neg k0.not_gt, if_neg k3.not_gt]
        decide
    · exact absurd (e0.trans e1.symm) (hne d)
  rw [← hleft, sum_key_lt_eq κ κ' hκ hκ' (fun x x' => G (ι x) (ι x')) hsymm, hright,
    ← sum_fin_lt_eq m fun c d => if γ (t c) = γ (t d) then 1 else 0]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  by_cases hcd : (c : ℕ) < d
  · rw [if_pos hcd, if_pos hcd, hpair c d hcd]
  · rw [if_neg hcd, if_neg hcd]

end IdealTriangulation.IsLiftedLoop

end Surface
