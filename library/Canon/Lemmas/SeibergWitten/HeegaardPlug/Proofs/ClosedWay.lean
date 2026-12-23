/-
The way from one still field to the next, through copies of its fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedNecks
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedSlide
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FlatSlides
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineInPlane
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.TurnedFamily
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SideFactor
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideFrames
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillNecks
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillPlaces
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ThreeWindings
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnWay
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedDirections
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedTime
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedWays
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedZero

/-!
# The closed way

One coordinate of a still field changes by the width of a neck. Two ways lead from the first field
to the second: on the straight way the frame stays, and on the way through copies one handle is
turned once. In two parts of this way a line of the handle slides, and all else is calm.

## Main result

* `SeibergWitten.HeegaardPlug.IsAligning.holds_exists_isCopyWay`
-/

open Complex Filter HeegaardFloer Manifold Matrix Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

namespace AlignedField

variable (N : AlignedField F A H P ν ε δ μ B) {j : Fin g ⊕ Fin g} {η κ : ℝ} {k : ℝ → ℝ × ℝ → ℝ}
  {ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
  {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- A winding in the neck. -/
private theorem isotopy_neck {E : Slide} {x κ₀ : ℝ} {l : ℝ × ℝ → ℝ}
    (h : E.IsWinding H x κ₀ l k ψ) (hκ₀ : κ ≤ κ₀) (hκ : κ ≤ 1)
    (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B)
    (hΘψ : ∀ s, ∀ p ∈ ball 0 B, Θ s (N.handle j p) = N.handle j (ψ s p)) (s : ℝ) (z : ℂ) (t : ℝ)
    (ht : t ∈ Ioo 0 d) (hz : |z.im| ≤ κ) : Θ s.smoothTransition (N.neck j (z, t)) =
      N.neck j (⟨z.re + E.curve (s, t) - E.curve (0, t), k s (z.re, t) * z.im⟩, t) := by
  refine (hΘψ _ _ (mem_ball_zero_iff.2 (hB (z, t) (hz.trans hκ) ⟨ht.1.le, ht.2.le⟩))).trans ?_
  exact congrArg (N.handle j) (h.apply_neckPoint s z t ht.1.le (hz.trans hκ₀))

/-- The isotopy rests off the part of the handle where the line moves. -/
private theorem isotopy_eq_of_notMem {E : Slide} {x : ℝ} {l : ℝ × ℝ → ℝ}
    (h : E.IsWinding H x κ l k ψ)
    (hΘψ : ∀ s, ∀ p ∈ ball 0 B, Θ s (N.handle j p) = N.handle j (ψ s p))
    (hΘ' : ∀ s, ∀ x ∉ (N.handle j).target, Θ s x = x) (s : ℝ) {y : M}
    (hy : y ∉ N.handle j '' E.part H) : Θ s.smoothTransition y = y := by
  by_cases hy' : y ∈ (N.handle j).target
  · have h1 := (N.handle j).right_inv hy'
    rw [← h1, hΘψ _ _ ((N.isScaled j).source_eq.le ((N.handle j).map_target hy')), h.apply_eq]
    by_contra! h2
    exact hy ⟨_, ⟨Ioo_subset_Icc_self h2.1, h2.2.le⟩, h1⟩
  · exact hΘ' _ y hy'

/-- At their ends the first two isotopies rest off a compact part of the handle. -/
private theorem exists_isCompact {l C₀ : ℝ} (hl : 0 < l) (hC₀ : C₀ < B)
    {ψ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
    (hψ : ∀ i, IsWindingPath (H.radius 1) l C₀ (![0, id, 0] i) (ψ i))
    (hψd : ∀ p, H.radius (d - 1) < √(p 0 ^ 2 + p 1 ^ 2) → ψ 0 1 p = p ∧ ψ 1 1 p = p)
    {Θ : Fin 3 → ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hΘψ : ∀ i s, ∀ p ∈ ball 0 B, Θ i s (N.handle j p) = N.handle j (ψ i s p))
    (hΘ' : ∀ i s, ∀ x ∉ (N.handle j).target, Θ i s x = x) :
    ∃ C ⊆ ball 0 B, IsCompact C ∧ (∀ p ∈ C,
      √(p 0 ^ 2 + p 1 ^ 2) ≤ H.radius (d - 1) ∧ (p 2 = 0 → H.radius 1 ≤ ‖p‖)) ∧
        ∀ y ∉ N.handle j '' C, Θ 0 1 y = y ∧ Θ 1 1 y = y := by
  let r (p : EuclideanSpace ℝ (Fin 3)) : ℝ := √(p 0 ^ 2 + p 1 ^ 2)
  refine ⟨closedBall 0 C₀ ∩ ({p | r p ≤ H.radius (d - 1)} ∩
    ({p | H.radius 1 ≤ r p} ∪ {p | 2 * l ≤ |p 2|})),
    inter_subset_left.trans (closedBall_subset_ball hC₀), ?_, fun p hp => ⟨hp.2.1, fun h => ?_⟩,
    fun y hy => ?_⟩
  · exact (isCompact_closedBall 0 C₀).inter_right ((isClosed_le (by fun_prop) (by fun_prop)).inter
      ((isClosed_le (by fun_prop) (by fun_prop)).union (isClosed_le (by fun_prop) (by fun_prop))))
  · obtain h1 | h1 := hp.2.2
    · refine le_trans h1 ((Real.sqrt_le_left (norm_nonneg p)).2 ?_)
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [mem_ofPred_eq, h, abs_zero] at h1
      linarith
  · by_cases hy' : y ∈ (N.handle j).target
    · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ ball 0 B, N.handle j p = y :=
        ⟨_, (N.isScaled j).source_eq.le ((N.handle j).map_target hy'), (N.handle j).right_inv hy'⟩
      have h1 : ψ 0 1 p = p ∧ ψ 1 1 p = p := by
        by_contra h1
        refine hy ⟨p, ⟨?_, ?_, ?_⟩, rfl⟩
        · by_contra h2
          rw [mem_closedBall_zero_iff, not_le] at h2
          exact h1 ⟨(hψ 0).apply_of_le 1 p h2.le, (hψ 1).apply_of_le 1 p h2.le⟩
        · by_contra h2
          exact h1 (hψd p (not_le.1 h2))
        · by_contra h2
          obtain ⟨h2, h3⟩ := not_or.1 h2
          rw [mem_ofPred_eq, not_le] at h2 h3
          refine h1 ⟨((hψ 0).apply_eq 1 p h2.le h3.le).trans ?_,
            ((hψ 1).apply_eq 1 p h2.le h3.le).trans ?_⟩ <;> ext i <;> fin_cases i <;> simp
      rw [hΘψ 0 1 p hp, h1.1, hΘψ 1 1 p hp, h1.2]
      exact ⟨rfl, rfl⟩
    · exact ⟨hΘ' 0 1 y hy', hΘ' 1 1 y hy'⟩

/-- **The full turn.** -/
private theorem isFullTurn {E : Slide} {x κ₀ : ℝ} {l : ℝ × ℝ → ℝ} (h : E.IsWinding H x κ₀ l k ψ)
    (hE : 0 ≤ E.first) (hw : w ≠ 0) (hκ : κ ∈ Ioc 0 1) (hr : H.radius 0 ≤ B)
    (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B)
    {φ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
    (hφ : ∀ s p, √(p 0 ^ 2 + p 1 ^ 2) ≤ H.radius 0 → |p 2| ≤ H.radius 0 → φ s p = !₂[
      Real.cos (2 * π * s) * p 0 - Real.sin (2 * π * s) * p 1,
      Real.sin (2 * π * s) * p 0 + Real.cos (2 * π * s) * p 1, p 2])
    (hφκ : ∀ (z : ℂ) (t : ℝ), 0 ≤ t → |z.im| ≤ κ → φ 1 (neckPoint w H.radius (z, t)) =
      neckPoint w H.radius (z + (w * (1 - neckStep d t) : ℝ), t))
    {W : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hW0 : W 0 = .refl _ _ _)
    (hW : ∀ s, ∀ p ∈ ball 0 B, W s (N.handle j p) = N.handle j (φ s p))
    (hW' : ∀ s, ∀ x ∉ (N.handle j).target, W s x = x)
    (hWC : ∃ C ⊆ ball 0 B, IsCompact C ∧ (∀ p ∈ C,
      √(p 0 ^ 2 + p 1 ^ 2) ≤ H.radius (d - 1) ∧ (p 2 = 0 → H.radius 1 ≤ ‖p‖)) ∧
        ∀ y ∉ N.handle j '' C, W 1 y = y)
    (hΘψ : ∀ s, ∀ p ∈ ball 0 B, Θ s (N.handle j p) = N.handle j (ψ s p))
    (hΘ' : ∀ s, ∀ x ∉ (N.handle j).target, Θ s x = x) :
    N.IsFullTurn j (fun s => (W 1).symm.trans (W (1 - s).smoothTransition))
      fun s => Θ s.smoothTransition := by
  have hr' {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 (H.radius 0)) :
      √(p 0 ^ 2 + p 1 ^ 2) ≤ H.radius 0 := by
    refine ((Real.sqrt_le_left (norm_nonneg p)).2 ?_).trans (mem_ball_zero_iff.1 hp).le
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hφ' (s) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 (H.radius 0)) :=
    hφ s p (hr' hp) ((PiLp.norm_apply_le p 2).trans (mem_ball_zero_iff.1 hp).le)
  have hsymm {x y : M} (hx : W 1 x = y) : (W 1).symm y = x := by
    rw [← hx, (W 1).symm_apply_apply]
  have h0 (x : M) : W (1 - 1 : ℝ).smoothTransition x = x := by
    rw [sub_self, Real.smoothTransition.zero, hW0]
    rfl
  obtain ⟨C, hC, hC', hCr, hCW⟩ := hWC
  refine ⟨fun s p hp => ?_, ⟨κ, hκ.1, fun z t ht hz => ?_⟩, ⟨C, hC, hC', hCr, fun y hy => ?_⟩,
    fun p hp => ?_, fun x hx => ⟨fun s => ?_, hΘ' _ x hx⟩⟩
  · have h1 : W 1 (N.handle j p) = N.handle j p := by
      rw [hW 1 p (ball_subset_ball hr hp), hφ' 1 hp, mul_one, Real.cos_two_pi, Real.sin_two_pi]
      congr 1
      ext i
      fin_cases i <;> simp
    change W (1 - s).smoothTransition ((W 1).symm (N.handle j p)) = _
    rw [hsymm h1, hW _ p (ball_subset_ball hr hp), hφ' _ hp]
  · change W (1 - 1 : ℝ).smoothTransition ((W 1).symm (N.handle j _)) = N.handle j _
    have hz' : |(z + (w * neckStep d t : ℝ)).im| ≤ κ := by simpa using hz
    rw [h0]
    refine hsymm ((hW 1 _ (mem_ball_zero_iff.2 (hB (_, t) (hz'.trans hκ.2)
      ⟨ht.1.le, ht.2.le⟩))).trans (congrArg (N.handle j) ?_))
    rw [hφκ _ t ht.1.le hz', ← neckPoint_add_period hw H.radius 1 (z, t)]
    congr 2
    · push_cast
      ring
    · simp
  · change W (1 - 1 : ℝ).smoothTransition ((W 1).symm y) = y
    rw [h0, hsymm (hCW y hy)]
  · rw [hΘψ _ p (ball_subset_ball hr hp), h.apply_eq]
    exact .inl fun h1 => h1.1.not_ge ((hr' hp).trans (H.strictMono_radius.monotone hE))
  · change W (1 - s).smoothTransition ((W 1).symm x) = _
    rw [hsymm (hW' 1 x hx), hW' _ x hx]

/-- **The first slide.** -/
private theorem isSlide_out (hw : 0 < w) (hμ : 0 < μ) (hη : η ∈ Ioc 0 1)
    (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B)
    (hN : ∀ j, ∀ p ∈ N.strip η j, p ∈ lineDomain δ μ (-δ) (N.delay j)) {x : Fin g ⊕ Fin g → ℝ}
    {G : ExactField o} (hG : N.IsStill η x G) {y κ₀ : ℝ} (hy : x j = y)
    (hE : (outSlide w d y).IsFlat w d) (hψ : (outSlide w d y).IsWinding H y κ₀ 1 k ψ)
    (hκ₀ : κ ≤ κ₀) (hκ : κ ∈ Ioc 0 1)
    (hΘψ : ∀ s, ∀ p ∈ ball 0 B, Θ s (N.handle j p) = N.handle j (ψ s p))
    (hΘ' : ∀ s, ∀ x ∉ (N.handle j).target, Θ s x = x) {L : Set M} {Φ Θ' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    {K : ℝ × ℝ → ExactField o} (hK : IsCopyWay G L Φ (fun s => Θ s.smoothTransition) Θ' K)
    (hKE : N.HasNeckMetric j (outSlide w d y) κ (K (1, 0)))
    (hKN : ∀ p ∉ N.handle j '' (outSlide w d y).part H, ∀ k, (K (1, 0)).frame k p = N.frame k p) :
    N.IsSlide j (outSlide w d y) (fun s => Θ s.smoothTransition)
      fun s => K (1 + projIcc 0 1 zero_le_one s, 0) := by
  subst hy
  have hu (s : ℝ) : 1 + (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) ∈ Icc (1 : ℝ) 2 := by
    have h1 := (projIcc (0 : ℝ) 1 zero_le_one s).2
    constructor <;> linarith [h1.1, h1.2]
  have h0 : 1 + (projIcc (0 : ℝ) 1 zero_le_one 0 : ℝ) = 1 := by simp
  have h1 := hK.form_first 1 le_rfl
  refine AlignedField.IsStill.isSlide N hμ hη hB hN hG hE hκ.1 (m := 1 / 2) (by norm_num)
    (ρ := w / 6) (by positivity) (Φ := .refl _ _ _) (hK.isIsotopy _ (.inr (.inl rfl)))
    (k := k) (l := 1) (fun s => ?_) ?_ ?_ (fun s => ?_) hψ.contDiff contDiff_const ?_ ?_
    (fun z t ht hz => ?_) (N.isotopy_neck hψ hκ₀ hκ.2 hB hΘψ)
    (fun s y t _ h => hψ.mul_density s y t h) fun y hy => ⟨fun s => ?_, ?_⟩
  · rw [hK.frame_slide _ (hu s), hK.frame_slide _ (hu 0)]
  · rwa [h0]
  · obtain ⟨h2, h3⟩ := hK.start 0
    refine ⟨K (0, 0), h2, h3, ?_⟩
    rw [h0, ← h1]
    exact pullback_id _
  · have h2 : Θ s.smoothTransition =
        Θ (1 + projIcc 0 1 zero_le_one s - 1 : ℝ).smoothTransition := by
      rw [add_sub_cancel_left, Real.smoothTransition.projIcc]
    rw [h0, h2]
    exact hK.form_slide _ (hu s)
  · rw [show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num]
    exact hψ.mem_Icc
  · norm_num
  · simp [outSlide]
  · exact N.isotopy_eq_of_notMem hψ hΘψ hΘ' s hy
  · rw [h0]
    exact hKN y hy

/-- **The second slide.** -/
private theorem isSlide_back (hw : 0 < w) (hμ : 0 < μ) (hη : η ∈ Ioc 0 1)
    (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B)
    (hN : ∀ j, ∀ p ∈ N.strip η j, p ∈ lineDomain δ μ (-δ) (N.delay j)) {x : Fin g ⊕ Fin g → ℝ}
    {G : ExactField o} (hG : N.IsStill η x G) {y κ₀ : ℝ} (hy : x j = y)
    (hE : (backSlide w d y).IsFlat w d) {l : ℝ × ℝ → ℝ} (hl : ContDiff ℝ ∞ l)
    (hl' : ∀ p, l p ∈ Icc (1 / 2) 2)
    (hψ : (backSlide w d y).IsWinding H y κ₀ l k ψ) (hκ₀ : κ ≤ κ₀) (hκ : κ ∈ Ioc 0 1)
    (hΘψ : ∀ s, ∀ p ∈ ball 0 B, Θ s (N.handle j p) = N.handle j (ψ s p))
    (hΘ' : ∀ s, ∀ x ∉ (N.handle j).target, Θ s x = x) {Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hΦ : ∀ (z : ℂ) (t : ℝ), t ∈ Ioo 0 d → |z.im| ≤ κ → Φ (N.neck j (z, t)) = N.neck j
      (⟨z.re + (backSlide w d y).curve (0, t) - neckCurve d y t, l (z.re, t) * z.im⟩, t))
    {L : Set M} {Φ' Θ' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K : ℝ × ℝ → ExactField o}
    (hK : IsCopyWay G L Φ' Θ' (fun s => Θ s.smoothTransition) K)
    (hΦK : pullback (𝓡 3) (𝓡 3) Φ (K (4, 0)).form = (K (0, 0)).form) :
    N.IsSlide j (backSlide w d y) (fun s => Θ s.smoothTransition)
      fun s => K (4 + projIcc 0 1 zero_le_one s, 0) := by
  subst hy
  have hu (s : ℝ) : 4 + (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) ∈ Icc (4 : ℝ) 5 := by
    have h1 := (projIcc (0 : ℝ) 1 zero_le_one s).2
    constructor <;> linarith [h1.1, h1.2]
  have h0 : 4 + (projIcc (0 : ℝ) 1 zero_le_one 0 : ℝ) = 4 := by simp
  have hf (s : ℝ) : (K (4 + projIcc 0 1 zero_le_one s, 0)).frame = N.frame :=
    (hK.frame_slide' _ (hu s).1).trans hG.frame_eq
  refine AlignedField.IsStill.isSlide N hμ hη hB hN hG hE hκ.1 (m := 1 / 2) (by norm_num)
    (ρ := w / 6) (by positivity) (Φ := Φ) (hK.isIsotopy _ (.inr (.inr rfl)))
    (k := k) (l := l) (fun s => (hf s).trans (hf 0).symm) (fun z t ht hz q u hu => ?_)
    ⟨K (0, 0), (hK.start 0).1, (hK.start 0).2, by rw [h0, hΦK]⟩ (fun s => ?_) hψ.contDiff hl ?_ ?_
    hΦ (N.isotopy_neck hψ hκ₀ hκ.2 hB hΘψ) (fun s y t _ h => hψ.mul_density s y t h)
    fun y hy => ⟨fun s => ?_, fun k => by rw [hf]⟩
  · have hz' := hz.le.trans hκ.2
    have h1 := N.dotProduct_self_eq_of_mfderiv_neck hz' ⟨ht.1, ht.2.le⟩
      (hB (z, t) hz' ⟨ht.1.le, ht.2.le⟩) (j := j) (q := q) (u := u)
      (hu.trans (by rw [ExactField.vector, ExactField.vector, hf]))
    rw [h1]
    simp [backSlide]
  · have h2 : Θ s.smoothTransition =
        Θ (4 + projIcc 0 1 zero_le_one s - 4 : ℝ).smoothTransition := by
      rw [add_sub_cancel_left, Real.smoothTransition.projIcc]
    rw [h0, h2]
    exact hK.form_slide' _ (hu s)
  · rw [show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num]
    exact hψ.mem_Icc
  · rw [show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num]
    exact hl'
  · exact N.isotopy_eq_of_notMem hψ hΘψ hΘ' s hy

/-- The first slide begins with the still field. -/
private theorem leadsToSlide_out {x : ℝ} {G K : ExactField o}
    (hK : extDeriv (𝓡 3) K.form = extDeriv (𝓡 3) G.form) :
    N.LeadsToSlide j (outSlide w d x) x G K fun _ => .refl _ _ _ where
  isIsotopy := ⟨contMDiff_snd, rfl, ∅, isCompact_empty, fun _ _ _ => rfl⟩
  extDeriv_pullback := by rwa [Diffeomorph.coe_refl, pullback_id]
  exists_isCompact := ⟨∅, empty_subset _, isCompact_empty, by simp, fun _ _ => rfl⟩
  exists_neck_eq := ⟨1, one_pos, 1, one_pos, 1, by simp, fun z t _ _ => by simp [outSlide]⟩

/-- The second slide begins with a copy of the still field. -/
private theorem leadsToSlide_back {x : ℝ}
    {Θ : Fin 3 → ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hΘ : ∀ i, IsCompactlySupportedIsotopy (𝓡 3) (Θ i))
    (hΘC : ∃ C ⊆ ball 0 B, IsCompact C ∧ (∀ p ∈ C,
      √(p 0 ^ 2 + p 1 ^ 2) ≤ H.radius (d - 1) ∧ (p 2 = 0 → H.radius 1 ≤ ‖p‖)) ∧
        ∀ y ∉ N.handle j '' C, Θ 0 1 y = y ∧ Θ 1 1 y = y) {G K : ExactField o}
    (hG : extDeriv (𝓡 3) (pullback (𝓡 3) (𝓡 3) ((Θ 0 1).trans (Θ 1 1)) K.form) =
      extDeriv (𝓡 3) G.form) (hκ : 0 < κ) {m : ℝ × ℝ → ℝ} (hm : ∀ p, m p ∈ Icc (1 / 2) 2)
    (hΘκ : ∀ (z : ℂ) (t : ℝ), t ∈ Ioo 0 d → |z.im| ≤ κ →
      (Θ 0 1).trans (Θ 1 1) (N.neck j (z, t)) = N.neck j
        (⟨z.re + (backSlide w d x).curve (0, t) - neckCurve d x t, m (z.re, t) * z.im⟩, t)) :
    N.LeadsToSlide j (backSlide w d x) x G K fun s => (Θ 0 s).trans (Θ 1 s) where
  isIsotopy := (hΘ 0).trans (hΘ 1) contDiff_id contDiff_id rfl rfl
  extDeriv_pullback := hG
  exists_isCompact := by
    obtain ⟨C, hC, hC', hCr, hCΘ⟩ := hΘC
    refine ⟨C, hC, hC', hCr, fun y hy => ?_⟩
    change Θ 1 1 (Θ 0 1 y) = y
    rw [(hCΘ y hy).1, (hCΘ y hy).2]
  exists_neck_eq := ⟨κ, hκ, 1 / 2, by norm_num, m, fun p => by simpa using hm p, hΘκ⟩

/-- The two squares, over isotopies `Θ i` of one handle. -/
private theorem exists_squares [T2Space M] [CompactSpace M] (ha : ∀ i, c.symm 0 ∉ range (a i))
    (hμ : 0 < μ) {C₀ l E μ' : ℝ} (hC₀ : C₀ < B) (hC₀' : 0 < C₀) (hl : 0 < l) {α : Fin 3 → ℝ → ℝ}
    {ψ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
    (hψ : ∀ i, IsWindingPath (H.radius 1) l C₀ (α i) (ψ i))
    {Θ : Fin 3 → ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hΘ : ∀ i, IsCompactlySupportedIsotopy (𝓡 3) (Θ i))
    (hΘψ : ∀ i s, ∀ p ∈ ball 0 B, Θ i s (N.handle j p) = N.handle j (ψ i s p))
    (hΘ1 : ∀ i s, ∀ x ∉ (N.handle j).target, Θ i s x = x) {K₀ : ℝ → ExactField o} {G : ExactField o}
    (hK₀ : F.IsVariantFamily A E μ' K₀) (hG : ∀ m, (K₀ m).frame = G.frame)
    (hGN : G.frame = N.frame) (hG0 : (K₀ 0).field = G.field) {θ : M → ℝ}
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ θ) (hθ1 : ∀ x, θ x ∈ Icc (0 : ℝ) 1) {L : Set M}
    (hL : ∀ x ∈ L, ∀ᶠ y in 𝓝 x, θ y = 0 ∨ ∀ᶠ z in 𝓝 y, Θ 1 1 z = z)
    (hL' : ∀ x ∈ L, ∀ᶠ y in 𝓝 (Θ 0 1 x), θ y = 1 ∨ ∀ᶠ z in 𝓝 y, Θ 1 1 z = z) :
    let q := Real.smoothTransition
    ∃ K, F.IsVariantFamily A E μ' K ∧ IsCopyWay G L (fun s => (Θ 1 1).symm.trans (Θ 1 (q (1 - s))))
      (fun s => Θ 0 (q s)) (fun s => Θ 2 (q s)) K ∧ (∀ p : ℝ × ℝ, pullback (𝓡 3) (𝓡 3)
        (Θ 2 (q (p.1 - 4)) ∘ Θ 1 (q (p.1 - 3)) ∘ Θ 0 (q (p.1 - 1))) (K p).form =
          (K₀ (q p.2 * (q p.1 - q (p.1 - 5)))).form) ∧
      ∀ f : Fin 3 → (y : M) → TangentSpace (𝓡 3) y,
        (∀ y k, mfderiv (𝓡 3) (𝓡 3) (Θ 1 1) y (f k y) = N.frame k (Θ 1 1 y)) →
        ∃ Q : M → Matrix (Fin 3) (Fin 3) ℝ, ∀ y,
          (∀ i, (K (1, 0)).frame i y = ∑ k, Q y i k • N.frame k y) ∧ (Q y).PosDef ∧
            Q y * Q y =
              1 + θ y • ((frameMatrix N.isFrame f y)ᵀ * frameMatrix N.isFrame f y - 1) := by
  have hs : (N.handle j).source = ball 0 B := (N.isScaled j).source_eq
  have hsub : closedBall 0 C₀ ⊆ (N.handle j).source :=
    (closedBall_subset_ball hC₀).trans hs.ge
  have hC (i s) (x : M) (hx : x ∉ N.handle j '' closedBall 0 C₀) : Θ i s x = x := by
    by_cases h : x ∈ (N.handle j).target
    · have h1 : C₀ ≤ ‖(N.handle j).symm x‖ := by
        by_contra! h1
        exact hx ⟨_, mem_closedBall_zero_iff.2 h1.le, (N.handle j).right_inv h⟩
      rw [← (N.handle j).right_inv h, hΘψ i s _ (hs ▸ (N.handle j).map_target h),
        (hψ i).apply_of_le s _ h1]
    · exact hΘ1 i s x h
  have hz (m x) (hx : (K₀ m).field x = 0) (k s) : Θ k s x = x ∧
      ∃ R : Matrix (Fin 3) (Fin 3) ℝ, R * Rᵀ = 1 ∧ ∀ᶠ y in 𝓝 x, ∀ i,
        mfderiv (𝓡 3) (𝓡 3) (Θ k s) y (G.frame i y) = ∑ l, R l i • G.frame l (Θ k s y) := by
    obtain ⟨i, rfl⟩ : ∃ i, N.handle i 0 = x := by
      obtain ⟨i, rfl | rfl⟩ := (hK₀.isVariant m).eq_of_field_eq_zero x hx
      exacts [⟨.inl i, N.handle_zero _⟩, ⟨.inr i, N.handle_zero _⟩]
    have h1 : ∀ᶠ p : EuclideanSpace ℝ (Fin 3) in 𝓝 0,
        √(p 0 ^ 2 + p 1 ^ 2) < H.radius 1 ∧ |p 2| < 2 * l :=
      ((Continuous.tendsto' (by fun_prop) _ 0 (by simp)).eventually_lt_const
        (H.radius_pos zero_le_one)).and
          ((Continuous.tendsto' (by fun_prop) _ 0 (by simp)).eventually_lt_const (by positivity))
    rw [hGN]
    exact N.exists_mfderiv_frame_eq hμ.ne' (hC₀'.trans hC₀) (α := 2 * π * α k s)
      (h1.mono fun p hp => (hψ k).apply_eq s p hp.1.le hp.2.le) (hΘψ k s) (hΘ1 k s) i
  obtain ⟨K, hK, h1, h2, h3⟩ := hK₀.exists_isCopyWay ha hG hG0
    (Θ' := Θ 2) (C := N.handle j '' closedBall 0 C₀) (by rintro _ (rfl | rfl | rfl) <;> exact hΘ _)
    ((isCompact_closedBall 0 C₀).image_of_continuousOn
      ((N.handle j).continuousOn.mono hsub)).isClosed
    (by rintro _ ⟨p, hp, rfl⟩; exact N.handle_subset j ((N.handle j).map_source (hsub hp)))
    (by rintro _ (rfl | rfl | rfl) <;> exact hC _)
    (by rintro m x hx _ (rfl | rfl | rfl) s <;> exact hz m x hx _ s) hθ hθ1 hL hL'
  refine ⟨K, hK, h1, h2, fun f hf => ?_⟩
  obtain ⟨Q, hQ⟩ := h3 f (hGN ▸ hf)
  refine ⟨Q, fun y => ?_⟩
  have h4 (e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (h : e = N.frame) :
      frameMatrix he f y = frameMatrix N.isFrame f y := by
    subst h
    rfl
  simpa only [hGN, h4 _ G.isFrame hGN] using hQ y

end AlignedField

variable [T2Space M] [CompactSpace M] [RiemannSurface S] [CompactSpace S] [Nonempty S]

/-- **The closed way exists** for all fine fields. In two of its parts a line slides in a neck. -/
theorem IsAligning.holds_exists_isCopyWay {thin : ℕ → Set (S × ℝ)}
    {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
    (hA : IsAligning F w A P ν ε δ δ₀) (hF : IsThinning F) (hD : IsPlugDiagram a b c T)
    (ht : (F 0).HasTime)
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) (hw : 0 < w)
    {y : SymmetricProductSpace S g}
    (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    {x : Fin g ⊕ Fin g → ℝ} (hx : ∀ j, P j (x j) ∈ points y) (j : Fin g ⊕ Fin g) {μ : ℝ}
    (hμ : 0 < μ) : HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N =>
      ∀ G G₀ G₁ : ExactField o, G.frame = N.frame → G.form = (F n).form → N.IsStill η x G₀ →
        N.IsStill η (Function.update x j (x j + w)) G₁ →
          ∃ Θ K K', N.IsTurnWay y x j μ G G₀ G₁ Θ K K' := by
  have hx₁ (i : Fin g ⊕ Fin g) : P i (Function.update x j (x j + w) i : ℝ) ∈ points y := by
    obtain rfl | hij := eq_or_ne i j
    · rw [Function.update_self, ((hA.isCollar i).eq_iff _ (x i) (by simp [hA.pos])
        (by simp [hA.pos])).2 ⟨-1, by push_cast; ring⟩]
      exact hx i
    · rw [Function.update_of_ne hij]
      exact hx i
  have hP' (i : Fin g ⊕ Fin g) := And.intro (hA.isCollar i) (hA.isSqueeze i)
  have hpos (x : M) : (F 0).field x ≠ 0 → 0 < (F 0).density x := by
    obtain ⟨n, hn⟩ := hv.exists
    exact ExactField.density_pos_of_form_eq (hF.form_eq n).symm hn.hasMildZeros.density_pos
  obtain ⟨d₀, hd₀⟩ := exists_isStill (o := o) (ι := ι) (c := c) (T := T) (L := L) hD hy hw hA.pos
    hP' hx one_pos one_pos
  obtain ⟨d₁, hd₁⟩ := exists_isStill (o := o) (ι := ι) (c := c) (T := T) (L := L) hD hy hw hA.pos
    hP' hx₁ one_pos one_pos
  obtain ⟨d₂, hd₂⟩ := eventually_atTop.1 (eventually_isFlat hw (x j + w))
  obtain ⟨r₀, hr₀, hP⟩ := hA.exists_hasCollar
  refine ((hA.holds_apply_two_eq_zero hF hw hr₀ hr₀ hP).and (.of_isFlat
    (Q := fun {n d H μ B} η N => (∀ p ∈ ball 0 B, ∀ r : ℝ, ∀ t ∈ Ico 0 (N.delay j),
      N.line j (r, t) = N.handle j p → p 2 = 0) → _)
    ⟨0, max (max d₀ d₁) d₂, 1, one_pos, fun l d H a₀ a₁ b₁ _ hd _ _ _ => ?_⟩)).mono
    fun η N _ h => h.2 (h.1 j)
  obtain ⟨K, hK⟩ := hd₀ d ((le_max_left _ _).trans (le_of_max_le_left hd)) H
  obtain ⟨K', hK'⟩ := hd₁ d ((le_max_right _ _).trans (le_of_max_le_left hd)) H
  obtain ⟨hE, hE'⟩ := hd₂ d (le_of_max_le_right hd)
  have hd5 : 5 ≤ d := by
    have h1 : 1 ≤ d / 5 := hE.one_le
    linarith
  filter_upwards [hA.eventually_le, hF.exists_isVariantFamily hD ht hv hA.toIsShrinking,
    hA.eventually_isProductAt, hA.tendsto.eventually_lt_const one_half_pos] with n hδn hn hFn hεn
  refine .of_forall fun α H' hH' _ => ?_
  -- the windings
  have hc := H'.core_pos
  have hc' : H'.core ≤ H'.radius 0 := H'.le_radius 0 le_rfl
  have hw' : 0 < w / (π * H'.core ^ 2) := by positivity
  obtain ⟨l, hl, hl'⟩ : ∃ l, H'.radius 0 + w / (π * H'.core ^ 2) + 1 = l ∧ 0 < l :=
    ⟨_, rfl, by linarith⟩
  obtain ⟨κ, hκ, k, k', ψ, hψ₀, hψ₂, hψ, hr, ho, hψκ⟩ :=
    H'.exists_windings hw (l := l) (by linarith) hE hE'
  obtain ⟨C, hC⟩ := AlignedField.exists_turnedWays (o := o) (ι := ι) (a := a) (b := b) (c := c)
    (T := T) (L := L) H' hw (by linarith) (by linarith) hψ
  obtain ⟨B₀, hB₀⟩ := hn H' l C (by linarith)
  filter_upwards [eventually_ge_atTop B₀, eventually_ge_atTop (H.radius (d + 1) + 1),
    eventually_gt_atTop (H'.radius d + w * 1 / (π * H'.core ^ 2)), eventually_gt_atTop C,
    eventually_gt_atTop (H'.radius d + 4 * l)] with B hB hB1 hB2 hBC hBl
  obtain ⟨η₁, hη₁, h1⟩ := hK H' hH'.stretch_eq hH'.radius_eq (thin n) (F n) (A n) (ε n) (δ n) B
    ⟨hA.pos_right n, hδn⟩ hB1
  obtain ⟨η₂, hη₂, h2⟩ := hK' H' hH'.stretch_eq hH'.radius_eq (thin n) (F n) (A n) (ε n) (δ n) B
    ⟨hA.pos_right n, hδn⟩ hB1
  filter_upwards [Ioc_mem_nhdsGT hη₁, Ioc_mem_nhdsGT hη₂, Ioc_mem_nhdsGT one_pos] with η hη hη' hη1
  filter_upwards [h1 η hη, h2 η hη', hB₀ B hB μ hμ, self_mem_nhdsWithin,
    hF.exists_rising_of_hasTurnedHandles hD ht hpos H' (l := l) (by linarith)
      (by linarith [H'.le_radius d (by linarith)]) hBC] with m h1 h2 hm hm0 hτ N hN hline G G₀ G₁ hG
    hGF hG₀ hG₁
  set x₁ := Function.update x j (x j + w)
  obtain ⟨τ, hτ, hτG⟩ := hτ n (A n) P ν (ε n) (δ n) N hN
  have hb (p : ℂ × ℝ) (hp : |p.1.im| ≤ 1) (hp' : p.2 ∈ Icc 0 d) : ‖neckPoint w H'.radius p‖ < B :=
    (H'.norm_neckPoint_le hw.le hp' hp).trans_lt hB2
  have hFn' (x : S × ℝ) (hx : x ∈ (F n).page.source) (hx' : x.2 ∈ Ioo (1 + ε n) (2 - ε n)) :
      (F n).page x ∉ A n := by
    rw [hF.page_eq] at hx ⊢
    exact (hFn x hx hx').1
  have hb₀ : N.HasBentNecks G₀ := by
    obtain ⟨ξ, V, hξ, hV, -⟩ := (h1 N).2 G₀ hG₀
    exact hG₀.hasBentNecks hξ hV hm0 hη1.2 (by linarith) hw hb
  obtain ⟨ξ, V, hξ, hV, -⟩ := (h2 N).2 G₁ hG₁
  have hb₁ := hG₁.hasBentNecks hξ hV hm0 hη1.2 (by linarith) hw hb
  have hs (j) (p) (hp : p ∈ N.strip η j) : p ∈ lineDomain (δ n) m (-δ n) (N.delay j) :=
    hξ.mem_lineDomain j p hp.1 hp.2.le
  have hN' : N.HasVariants l C L μ := by
    obtain ⟨u, u', -, -, h⟩ := hm P ν (ε n) (δ n) N hN
    refine fun t K₀ ht hK₀ hT => ?_
    obtain ⟨K, hK, h3⟩ := h t K₀ ht hK₀ hT
    exact ⟨K, hK, fun p => ⟨(h3 p).1, (h3 p).2.2⟩⟩
  -- the isotopies of the manifold
  choose Θ hΘ hΘψ hΘ' using fun i => N.exists_isotopy j (hψ i).isIsotopy hBl (hψ i).apply_of_le
  obtain ⟨Ξ, hΞ, hΞ1, hΞ5, ⟨F', hF', hFs, hFΞ⟩, hT⟩ :=
    hC N (hF.form_eq n) hN hm0 hBC j Θ hΘ hΘψ hΘ'
  set q := Real.smoothTransition
  have hq0 {t : ℝ} (h : t ≤ 0) : q t = 0 := Real.smoothTransition.zero_of_nonpos h
  have hq1 {t : ℝ} (h : 1 ≤ t) : q t = 1 := Real.smoothTransition.one_of_one_le h
  have hx₁j : x₁ j = x j + w := Function.update_self ..
  have T₁ := (hT G₁ hb₁).1
  obtain ⟨G', hG', hGG⟩ := (hT G₁ hb₁).2 5 1 (by
    change 0 + q (5 - 3) + 0 = ((1 : ℤ) : ℝ)
    norm_num [hq1])
  obtain ⟨K₀, hK₀, hK₀N, hK₀0, hdK₀⟩ := hN'.exists_isVariantFamily T₁ (hF' 0) (by
    have h3 := hFΞ 0
    rwa [hΞ1 0 zero_le_one, pullback_id] at h3)
  -- the first square
  obtain ⟨θ, hθ, hθ1, hθ0, ⟨κ₀, hκ₀, hθκ⟩, hL⟩ := N.exists_sideFactor hw hm0 (hA.pos_right n)
    ⟨hA.pos_left n, hεn⟩ hFn' hline (by linarith) (by linarith) hBl (hx₁j ▸ hE) hκ.le
    (hx₁j ▸ hψ₀) hr ho hΘψ hΘ' y
  obtain ⟨K, hK, hKG, hKΞ, hKQ⟩ := N.exists_squares
    (fun i hi => disjoint_left.1 (hD.disjoint_lower i) hi ⟨0, by simp, rfl⟩) hm0 hBl
    (add_pos (H'.radius_pos (by linarith)) (by linarith)) (by linarith) hψ hΘ hΘψ hΘ' hK₀ hK₀N
    hG₁.frame_eq hK₀0 hθ hθ1 (fun x hx => (hL x hx).1) fun x hx => (hL x hx).2
  -- the second square
  have hL := AlignedField.IsStill.eventually_field_eq N hw hm0 (by linarith) hη1 (by linarith) hb
    hBl (hA.pos_right n) ⟨hA.pos_left n, hεn⟩ hFn' hs hline (y := y) hG₀ hG₁ hG'.frame_eq hψ
    (by simp) hκ (fun z t ht hz => by simpa only [add_sub_cancel_right] using (hψκ z t ht hz).2.2)
    hΘψ hΘ' (Ξ := Ξ 5) ((hΞ 5).trans (by norm_num [hq1])) hGG
  obtain ⟨K', hK', hKK'⟩ := hN'.exists_isStraightWay_of_pullback hG hGF (hT G₀ hb₀).1 T₁ hG' hΞ1 hΞ5
    hGG hF' hFs hFΞ (K := K) hKG.frame_middle (fun u => by
      intro q m
      rw [hΞ u]
      exact (congrArg (Manifold.extDeriv (𝓡 3)) (hKΞ (u, 1))).trans ((hdK₀ _).trans (by
        simp [m, q]))) hL
  -- the metric of the first slide
  choose f hf using fun k y =>
    ((Θ 1 1).mfderivToContinuousLinearEquiv (by simp) y).surjective (N.frame k (Θ 1 1 y))
  obtain ⟨Q, hQ⟩ := hKQ f fun y k => hf k y
  obtain ⟨κ₁, hκ₁, hκ1, hκ2⟩ : ∃ κ₁ ∈ Ioc (0 : ℝ) 1, κ₁ ≤ κ ∧ κ₁ ≤ κ₀ :=
    ⟨min 1 (min κ κ₀), ⟨by positivity, min_le_left _ _⟩, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hturn (p : EuclideanSpace ℝ (Fin 3)) (hp : √(p 0 ^ 2 + p 1 ^ 2) ≤ H'.radius (2 * d / 5))
      (hp' : |p 2| ≤ 2 * l) : ψ 1 1 p = p := by
    rw [hr 1 p hp hp', mul_one, Real.cos_two_pi, Real.sin_two_pi]
    ext i
    fin_cases i <;> simp
  obtain ⟨hKE, hKN⟩ := N.hasNeckMetric_outSlide (x := x j + w) (K := K (1, 0)) hm0 hw
    (by linarith) (l := l) (by linarith) (by linarith) hκ₁ hb hBl hturn
    (fun p hp => hp.elim (fun h => ho 1 p (.inl h)) ((hψ 1).apply_of_le 1 p)) (fun z t ht hz => by
      simpa using (hψκ z t ht (hz.trans hκ1)).1 1 ⟨zero_le_one, le_rfl⟩) (hΘψ 1 1) (hΘ' 1 1)
    (f := f) (fun y k => hf k y) hθ0 (fun z t ht hz => hx₁j ▸ hθκ z t
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ (hz.trans hκ2)) (Q := Q) hQ
  -- the fields of the first square are carried to the first one
  have hK0 (u : ℝ) : pullback (𝓡 3) (𝓡 3) (Ξ u) (K (u, 0)).form = (K₀ 0).form := by
    rw [hΞ u]
    exact (hKΞ (u, 0)).trans (by simp)
  have hKT (u : ℝ) (k : ℤ) (hk : q (u - 3) = k) : ∃ G' : ExactField o,
      N.HasTurnedHandles l C 1 G' ∧ extDeriv (𝓡 3) G'.form = extDeriv (𝓡 3) (K (u, 0)).form := by
    obtain ⟨G', hG', h⟩ := (hT G₁ hb₁).2 u k (by simpa using hk)
    refine ⟨G', hG', ?_⟩
    rw [← pullback_symm_pullback (Ξ u) (extDeriv (𝓡 3) G'.form), h,
      ← pullback_symm_pullback (Ξ u) (extDeriv (𝓡 3) (K (u, 0)).form),
      ← extDeriv_pullback_diffeomorph (Ξ u), hK0 u, hdK₀ 0]
    simp
  have hdK : extDeriv (𝓡 3) (K (0, 0)).form = extDeriv (𝓡 3) G₁.form :=
    (ExactField.field_eq_iff (hKG.start 0).1).1 (hKG.start 0).2
  have hΦK : pullback (𝓡 3) (𝓡 3) ((Θ 0 1).trans (Θ 1 1)) (K (4, 0)).form = (K (0, 0)).form := by
    have h3 : ⇑(Ξ 4) = (Θ 0 1).trans (Θ 1 1) := by
      have h4 : Θ 2 0 = .refl _ _ _ := (hΘ 2).2.1
      rw [hΞ 4, show q (4 - 4) = 0 from hq0 (by norm_num),
        show q (4 - 3) = 1 from hq1 (by norm_num), show q (4 - 1) = 1 from hq1 (by norm_num), h4]
      rfl
    rw [← h3, hK0 4, ← hK0 0, hΞ1 0 zero_le_one, pullback_id]
  have hΦ (z : ℂ) (t : ℝ) (ht : t ∈ Ioo 0 d) (hz : |z.im| ≤ κ₁) :
      (Θ 0 1).trans (Θ 1 1) (N.neck j (z, t)) = N.neck j
        (⟨z.re + (backSlide w d (x j + w)).curve (0, t) - neckCurve d (x j + w) t,
          k 1 (z.re, t) * z.im⟩, t) := by
    have hp := mem_ball_zero_iff.2 (hb (z, t) (hz.trans hκ₁.2) ⟨ht.1.le, ht.2.le⟩)
    change Θ 1 1 (Θ 0 1 (N.handle j _)) = N.handle j _
    rw [hΘψ 0 1 _ hp, hΘψ 1 1 _ ((hψ 0).apply_mem_ball hBl.le 1 hp)]
    exact congrArg (N.handle j) (hψκ z t ht.1.le (hz.trans hκ1)).2.1
  obtain ⟨C₁, hC₁, hC₁', hCr, hCΘ⟩ := N.exists_isCompact hl' hBl hψ (fun p hp =>
    ⟨hψ₀.apply_eq 1 p (.inl fun h => hp.not_gt (h.2.trans_le
      (H'.strictMono_radius.monotone (by simp only [outSlide]; linarith)))),
      ho 1 p (.inl ((H'.strictMono_radius.monotone (by linarith)).trans hp.le))⟩) hΘψ hΘ'
  have hu (s : ℝ) := (projIcc (0 : ℝ) 1 zero_le_one s).2
  refine ⟨![_, _, _], K, K', hKG, hKK', hK, hK', ?_, ?_, hKG.isStillAt_out hG₁.frame_eq hx₁j,
    ⟨_, N.leadsToSlide_out (by simpa [partOfWay, hKG.form_first 1 le_rfl] using hdK)⟩, ?_,
    hKG.isStillAt_back hG₁.frame_eq hKK' hK' hw.ne',
    ⟨_, N.leadsToSlide_back hΘ ⟨C₁, hC₁, hC₁', hCr, hCΘ⟩
      (by simpa [partOfWay, -Diffeomorph.coe_trans, hΦK] using hdK) hκ₁.1 (hψ₀.mem_Icc 1) hΦ⟩,
    ⟨τ, hτ, ?_⟩, fun u z hz s hs => ?_⟩
  · exact N.isFullTurn hψ₀ (by simp only [outSlide]; positivity) hw.ne' hκ₁
      (by linarith [H'.radius_pos (t := d) (by linarith)]) hb
      (fun s p hp hp' => hr s p (hp.trans (H'.strictMono_radius.monotone (by positivity)))
        (hp'.trans (by linarith))) (fun z t ht hz => by
          simpa using (hψκ z t ht (hz.trans hκ1)).1 1 ⟨zero_le_one, le_rfl⟩) (hΘ 1).2.1 (hΘψ 1)
      (hΘ' 1) ⟨C₁, hC₁, hC₁', hCr, fun y hy => (hCΘ y hy).2⟩ (hΘψ 0) (hΘ' 0)
  · exact N.isSlide_out hw hm0 hη1 hb hs hG₁ hx₁j hE hψ₀ hκ1 hκ₁ (hΘψ 0) (hΘ' 0) hKG hKE hKN
  · exact N.isSlide_back hw hm0 hη1 hb hs hG₁ hx₁j hE' (hψ₀.contDiff 1) (hψ₀.mem_Icc 1) hψ₂
      hκ1 hκ₁ (hΘψ 2) (hΘ' 2) hΦ hKG hΦK
  · rintro s _ (rfl | rfl | rfl | rfl)
    · obtain ⟨E, hE, h⟩ := hKT (1 + projIcc 0 1 zero_le_one s) 0
        (by simpa using hq0 (by linarith [(hu s).2]))
      exact hτG E _ hE h
    · obtain ⟨E, hE, h⟩ := hKT (4 + projIcc 0 1 zero_le_one s) 1
        (by simpa using hq1 (by linarith [(hu s).1]))
      exact hτG E _ hE h
    · exact hτG _ _ (hT _ hb₀).1 rfl
    · exact hτG _ _ (hT _ (N.hasBentNecks hm0 hb)).1 rfl
  · have hΘo (i s) := o.preserves_of_diffeomorph_family (Θ i) (hΘ i).1 (hΘ i).2.1 s
    have hΘd (i s) : MDifferentiable (𝓡 3) (𝓡 3) (Θ i s) := (Θ i s).mdifferentiable (by simp)
    have hψB (i s) {p} (hp : p ∈ ball 0 B) := (hψ i).apply_mem_ball hBl.le s hp
    refine T₁.vector_ne_of_pullback (hF' u) (by linarith) hBC hBl
      (by linarith [H'.radius_pos (t := d) (by linarith)]) (hF.form_eq n) hN (j := j) (Φ := Ξ u)
      ((((hψ 0).isWinding (q (u - 1))).trans ((hψ 1).isWinding (q (u - 3)))).trans
        ((hψ 2).isWinding (q (u - 4)))) (fun p hp => ?_) ?_ (fun p hp => ?_) (fun x hx => ?_) ?_
      (hFΞ u) hz hs
    · change ψ 2 _ (ψ 1 _ (ψ 0 _ p)) = p
      rw [(hψ 0).apply_of_le _ p hp, (hψ 1).apply_of_le _ p hp, (hψ 2).apply_of_le _ p hp]
    · rw [hΞ u]
      exact (hΘo 2 _).comp ((hΘo 1 _).comp (hΘo 0 _) (hΘd 1 _) (hΘd 0 _)) (hΘd 2 _)
        ((hΘd 1 _).comp (hΘd 0 _))
    · rw [hΞ u]
      change Θ 2 _ (Θ 1 _ (Θ 0 _ _)) = N.handle j (ψ 2 _ (ψ 1 _ (ψ 0 _ p)))
      rw [hΘψ 0 _ p hp, hΘψ 1 _ _ (hψB 0 _ hp), hΘψ 2 _ _ (hψB 1 _ (hψB 0 _ hp))]
    · rw [hΞ u]
      change Θ 2 _ (Θ 1 _ (Θ 0 _ _)) = x
      rw [hΘ' 0 _ x hx, hΘ' 1 _ x hx, hΘ' 2 _ x hx]
    · rw [← extDeriv_pullback_diffeomorph, hK0 u, hdK₀ 0]
      simp

end SeibergWitten.HeegaardPlug
