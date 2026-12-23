import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.SmoothFamily
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.Flattening
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.LinkPath
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Evolution

/-!
# Rescaled transport for Kähler potentials

In a tame family with a proper Kähler potential whose critical points on the members over a path are
bounded, every compact set has a rescaled transport.  It carries compact submanifolds that are exact
for the potential to such submanifolds, and paths of them to paths if the family and the potential
depend on a parameter.

## Main results

* `KahlerPotential.exists_isRescaledTransport`
* `KahlerPotential.exists_isPotentialPath_rescaled`, `KahlerPotential.isPotentialPath_rescaled`
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function Set SeidelSmith SeidelSmith.Transport
open scoped ContDiff

noncomputable section

namespace KahlerPotential

variable {B W : Type*} {E Q : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] {G : B × E → W} {O : Set B}

omit [FiniteDimensional ℂ E] in
theorem IsTransportLine.congr {Φ : E → ℝ} {F : ℝ → Set E} {σ : ℝ} {u u' : ℝ → E} {I : Set ℝ}
    (h : IsTransportLine Φ F σ u I) (hu : EqOn u' u I) : IsTransportLine Φ F σ u' I := by
  intro s hs
  obtain ⟨h1, V, hV, ho⟩ := h s hs
  rw [hu hs]
  exact ⟨h1, V, hV.congr hu (hu hs), ho⟩

/-- The integral curves of the Liouville field of a member are lines of the constant family with the
rescaling `-1`. -/
theorem isLiouvilleLine_iff (h : IsTameFamily G O) {p : B} (hp : p ∈ O) {Φ : E → ℝ} {u : ℝ → E}
    {I : Set ℝ} (hI : UniqueDiffOn ℝ I) :
    IsLiouvilleLine Φ (level G p) u I ↔ IsTransportLine Φ (fun _ => level G p) (-1) u I := by
  refine ⟨fun hu s hs => ?_, fun hu s hs => ?_⟩
  · obtain ⟨h1, V, -, hV, ho⟩ := hu s hs
    exact ⟨h1, V, hV, fun w hw => by rw [ho w hw]; ring⟩
  · obtain ⟨h1, V, hV, ho⟩ := hu s hs
    refine ⟨h1, V, (h.mem_tangent_iff hp h1 V).2 ?_, hV, fun w hw => by linarith [ho w hw]⟩
    rw [← fderiv_inr h.contDiff h.differentiable]
    exact fderiv_velocity h.contDiff (hI s hs) hs (fun t ht => (hu t ht).1)
      (hasDerivWithinAt_const s I p) hV

/-- The paths of a Liouville flow stay where it follows the field. -/
theorem IsEvolution.liouville_le {b : Q → B} {Φ : Q → E → ℝ} {a : ℝ} {S : Set Q} {J : Set ℝ}
    {l : Q → ℝ → ℝ → E → E} (hl : IsEvolution G (fun p => b p.1) Φ (fun _ => -1) a S J l)
    (h : IsTameFamily G O) {q : Q} (hq : q ∈ S) (hb : b q ∈ O) (hΦ : IsKahlerPotential (Φ q))
    {C : ℝ} (hC : ∀ y v, 0 ≤ Φ q y + C ∧ fderiv ℝ (Φ q) y v ^ 2 ≤ (Φ q y + C) * levi (Φ q) y v)
    {r s c : ℝ} (hrs : r < s) (hJ : Icc r s ⊆ J)
    (ha : (c + C + 1) * Real.exp (2 * (s - r)) ≤ a + C) {y : E} (hy : y ∈ level G (b q))
    (hyc : Φ q y ≤ c) {t : ℝ} (ht : t ∈ Icc r s) : Φ q (l q r t y) ≤ a := by
  have hr := hJ (left_mem_Icc.2 hrs.le)
  have hm : ∀ t ∈ Icc r s, l q r t y ∈ level G (b q) := fun t ht => hl.mem q hq r hr t (hJ ht) y hy
  refine apply_le_of_liouville hΦ hC (c := c) (fun z hz v hv => ?_) hm
    (fun t _ => (hl.hasDerivAt q r t y).hasDerivWithinAt)
    (fun t ht h2 => ⟨(h.mem_tangent_iff hb (hm t ht) _).2 ?_, fun w hw => ?_⟩) (by rwa [hl.self]) ha
    ht
  · rw [h.mem_tangent_iff hb hz] at hv ⊢
    rw [map_smul, hv, smul_zero]
  · rw [← fderiv_inr h.contDiff h.differentiable]
    exact fderiv_velocity h.contDiff (uniqueDiffOn_Icc hrs t ht) ht hm
      (hasDerivWithinAt_const t _ (b q)) (hl.hasDerivAt q r t y).hasDerivWithinAt
  · linarith [hl.velocity q hq r hr t (hJ ht) y hy h2 w ((h.mem_tangent_iff hb (hm t ht) w).1 hw)]

variable [FiniteDimensional ℝ B]

section Single

variable {Φ : E → ℝ} {β : ℝ → B} {C : ℝ}

/-- **Rescaled transport exists** at all levels above the critical values where the field points
inwards. -/
theorem exists_isRescaledTransport_of_isInwardAtLevel (h : IsTameFamily G O)
    (hΦ : IsKahlerPotential Φ) (hc : ∀ a, IsCompact {y | Φ y ≤ a})
    (hC : ∀ y v, 0 ≤ Φ y + C ∧ fderiv ℝ Φ y v ^ 2 ≤ (Φ y + C) * levi Φ y v)
    (hβ : ContDiff ℝ ∞ β) (hβO : ∀ s ∈ Icc (0 : ℝ) 1, β s ∈ O) {c σ : ℝ} (hc0 : 0 < c)
    (hcrit : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ level G (β s),
      (∀ w ∈ tangent (level G (β s)) y, fderiv ℝ Φ y w = 0) → Φ y < c) (hσ : 0 < σ)
    (hin : IsInwardAtLevel Φ (fun s => level G (β s)) c σ) :
    ∃ U, IsRescaledTransport Φ (fun s => level G (β s)) c σ U := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h1σ : (1 : ℝ) ∈ Icc 1 (1 + σ) := left_mem_Icc.2 (by linarith)
  have hO1 := hβO 1 h1
  have hcQ : ∀ a, IsCompact {p : ℝ × E | p.1 ∈ ({0} : Set ℝ) ∧ Φ p.2 ≤ a} := fun a =>
    isCompact_singleton.prod (hc a)
  have hΦd := hΦ.contDiff.differentiable (by simp)
  have hΦQ : ContDiff ℝ ∞ (uncurry fun _ : ℝ => Φ) := hΦ.contDiff.comp contDiff_snd
  obtain ⟨φ, hφ⟩ := exists_isEvolution h (b := fun p : ℝ × ℝ => β p.2) (hβ.comp contDiff_snd)
    (σ := fun _ => σ) contDiff_const hΦQ (S := {0}) (fun _ _ => hΦ) isCompact_singleton
    isCompact_Icc ordConnected_Icc (fun _ _ => hβO) (hcQ c)
  obtain ⟨l, hl⟩ := exists_isEvolution h (b := fun _ : ℝ × ℝ => β 1) contDiff_const
    (σ := fun _ => -1) contDiff_const hΦQ (S := {0}) (fun _ _ => hΦ) isCompact_singleton
    (J := Icc 1 (1 + σ)) isCompact_Icc ordConnected_Icc (fun _ _ _ _ => hO1)
    (hcQ ((c + C + 1) * Real.exp (2 * σ) - C))
  -- the paths stay where the evolutions follow the field
  have hφc : ∀ y ∈ level G (β 0), Φ y ≤ c → ∀ s ∈ Icc (0 : ℝ) 1, Φ (φ 0 0 s y) ≤ c :=
    fun y hy hyc s hs => hin.apply_le hΦd (u := fun t => φ 0 0 t y)
      (fun s hs => hφ.mem 0 rfl 0 h0 s hs y hy)
      (fun s _ => (hφ.hasDerivAt 0 0 s y).hasDerivWithinAt) (fun s hs h2 w hw =>
        hφ.velocity 0 rfl 0 h0 s hs y hy h2.le w ((h.mem_tangent_iff (hβO s hs)
          (hφ.mem 0 rfl 0 h0 s hs y hy) w).1 hw)) (by rwa [hφ.self]) hs
  have hlc : ∀ y ∈ level G (β 1), Φ y ≤ c → ∀ s ∈ Icc 1 (1 + σ),
      Φ (l 0 1 s y) ≤ (c + C + 1) * Real.exp (2 * σ) - C := fun y hy hyc s hs =>
    hl.liouville_le (b := fun _ => β 1) h (mem_singleton 0) hO1 hΦ hC (by linarith) Subset.rfl
      (by rw [add_sub_cancel_left, sub_add_cancel]) hy hyc hs
  refine ⟨fun y s => l 0 1 (max s 1) (φ 0 0 (min s 1) y), hΦ,
    fun s hs y hy => h.isSmoothFamilyAt hβ (hβO s hs) hy _, fun a => ?_, hc0, hcrit, hσ, hin,
    fun y _ _ => by simp [hφ.self, hl.self], fun y hy hyc => ?_, fun y hy hyc => ?_⟩
  · exact (isCompact_Icc.prod (hc a)).of_isClosed_subset
      ((isClosed_Icc.preimage continuous_fst).inter ((isClosed_singleton.preimage
        (f := fun p : ℝ × E => G (β p.1, p.2)) (h.contDiff.continuous.comp
          ((hβ.continuous.comp continuous_fst).prodMk continuous_snd))).inter
            (isClosed_le (hΦ.contDiff.continuous.comp continuous_snd) continuous_const)))
      fun p hp => ⟨hp.1, hp.2.2⟩
  · exact (hφ.isTransportLine h rfl hβO h0 hy (hφc y hy hyc)).congr fun s hs => by
      rw [max_eq_right hs.2, min_eq_left hs.2, hl.self]
  · rw [isLiouvilleLine_iff h hO1 (uniqueDiffOn_Icc (by linarith))]
    exact (hl.isTransportLine h rfl (fun _ _ => hO1) h1σ (hφ.mem 0 rfl 0 h0 1 h1 y hy)
      (hlc _ (hφ.mem 0 rfl 0 h0 1 h1 y hy) (hφc y hy hyc 1 h1))).congr fun s hs => by
        rw [max_eq_left hs.1, min_eq_right hs.1]

variable (h : IsTameFamily G O) (hΦ : IsKahlerPotential Φ) (hc : ∀ a, IsCompact {y | Φ y ≤ a})
  (hC : ∀ y v, 0 ≤ Φ y + C ∧ fderiv ℝ Φ y v ^ 2 ≤ (Φ y + C) * levi Φ y v)
  (hβ : ContDiff ℝ ∞ β) (hβO : ∀ s ∈ Icc (0 : ℝ) 1, β s ∈ O)
  (hR : ∃ R : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ level G (β s),
    (∀ v, slope G (β s, y) v = 0 → fderiv ℝ Φ y v = 0) → ‖y‖ ≤ R)
include h hΦ hc hC hβ hβO hR

/-- **Rescaled transport exists** at arbitrarily high levels. -/
theorem exists_isRescaledTransport_ge (a : ℝ) :
    ∃ c σ U, a ≤ c ∧ IsRescaledTransport Φ (fun s => level G (β s)) c σ U := by
  obtain ⟨R, hR⟩ := hR
  obtain ⟨c, σ, hc0, hac, hσ, hin⟩ := exists_isInwardAtLevel h (Φ := fun _ : ℝ => Φ)
    (b := fun p : ℝ × ℝ => β p.2) (S := {0}) (hΦ.contDiff.comp contDiff_snd) (fun _ _ => hΦ)
    isCompact_singleton (fun a => isCompact_singleton.prod (hc a)) (hβ.comp contDiff_snd)
    (fun _ _ => hβO) ⟨R, fun _ _ => hR⟩ a
  obtain ⟨hcrit, hin⟩ := hin 0 rfl
  obtain ⟨U, hU⟩ := exists_isRescaledTransport_of_isInwardAtLevel h hΦ hc hC hβ hβO hc0 hcrit hσ
    (hin σ le_rfl)
  exact ⟨c, σ, U, hac, hU⟩

/-- **Compact sets have rescaled transports.** -/
theorem exists_isRescaledTransport {A : Set E} (hA : IsCompact A) :
    ∃ c σ U, IsRescaledTransport Φ (fun s => level G (β s)) c σ U ∧ ∀ y ∈ A, Φ y ≤ c := by
  obtain ⟨a, ha⟩ := hA.bddAbove_image hΦ.contDiff.continuous.continuousOn
  obtain ⟨c, σ, U, hac, hU⟩ := exists_isRescaledTransport_ge h hΦ hc hC hβ hβO hR a
  exact ⟨c, σ, U, hU, fun y hy => (ha (mem_image_of_mem Φ hy)).trans hac⟩

end Single

omit [FiniteDimensional ℝ B] in
/-- **Rescaled transport is unique**: it is an evolution followed by a Liouville flow. -/
theorem IsEvolution.eq_of_isRescaledTransport {b : Q × ℝ → B} {Φ : Q → E → ℝ} {σ : Q → ℝ}
    {a a' : ℝ} {S : Set Q} {J : Set ℝ} {φ l : Q → ℝ → ℝ → E → E}
    (hφ : IsEvolution G b Φ σ a S (Icc 0 1) φ)
    (hl : IsEvolution G (fun p => b (p.1, 1)) Φ (fun _ => -1) a' S J l) (h : IsTameFamily G O)
    {q : Q} (hq : q ∈ S) (hbO : ∀ s ∈ Icc (0 : ℝ) 1, b (q, s) ∈ O) {C : ℝ}
    (hC : ∀ y v, 0 ≤ Φ q y + C ∧ fderiv ℝ (Φ q) y v ^ 2 ≤ (Φ q y + C) * levi (Φ q) y v) {c : ℝ}
    (hca : c ≤ a) (ha : (a + C + 1) * Real.exp (2 * σ q) ≤ a' + C) (hJ : Icc 1 (1 + σ q) ⊆ J)
    {U : E → ℝ → E} (hU : IsRescaledTransport (Φ q) (fun s => level G (b (q, s))) c (σ q) U) {y : E}
    (hy : y ∈ level G (b (q, 0))) (hyc : Φ q y ≤ c) :
    (∀ t ∈ Icc (0 : ℝ) 1, U y t = φ q 0 t y ∧ Φ q (U y t) ≤ a) ∧
      ∀ t ∈ Icc 1 (1 + σ q), U y t = l q 1 t (φ q 0 1 y) ∧ Φ q (U y t) ≤ a' := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hΦ := hU.isKahlerPotential
  have hσ := hU.rescaling_pos
  have hu := hU.isTransportLine y hy hyc
  have hU0 := hU.start y hy hyc
  choose! V hV ho using fun s hs => (hu s hs).2
  have hle : ∀ t ∈ Icc (0 : ℝ) 1, Φ q (U y t) ≤ c := fun t ht =>
    hU.isInwardAtLevel.apply_le (hΦ.contDiff.differentiable (by simp)) (fun s hs => (hu s hs).1) hV
      (fun s hs _ => ho s hs) (by rwa [hU0]) ht
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, U y t = φ q 0 t y := fun t ht => by
    rw [hφ.unique q hq 0 1 Subset.rfl (U y) hu (fun t ht => (hle t ht).trans hca) t ht, hU0]
  refine ⟨fun t ht => ⟨h2 t ht, (hle t ht).trans hca⟩, ?_⟩
  have hv := hU.isLiouvilleLine y hy hyc
  choose! V' hV't hV' ho' using fun s hs => (hv s hs).2
  have hle' : ∀ t ∈ Icc 1 (1 + σ q), Φ q (U y t) ≤ a' := fun t ht =>
    apply_le_of_liouville hΦ hC (c := a) (fun z hz v hv => by
      rw [h.mem_tangent_iff (hbO 1 h1) hz] at hv ⊢
      rw [map_smul, hv, smul_zero]) (fun s hs => (hv s hs).1) hV'
      (fun s hs _ => ⟨hV't s hs, ho' s hs⟩) ((hle 1 h1).trans hca) (by rwa [add_sub_cancel_left]) ht
  refine fun t ht => ⟨?_, hle' t ht⟩
  rw [← h2 1 h1]
  exact hl.unique q hq 1 (1 + σ q) hJ (U y) ((isLiouvilleLine_iff h (hbO 1 h1)
    (uniqueDiffOn_Icc (by linarith))).1 hv) hle' t ht

/-- **Paths of exact submanifolds** are carried to such paths by rescaled transport, if the family,
the potential and the rescaling depend smoothly on the parameter of the path. -/
theorem exists_isPotentialPath_rescaled (h : IsTameFamily G O) {b : ℝ × ℝ → B}
    (hb : ContDiff ℝ ∞ b) (hbO : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, b (r, s) ∈ O)
    {Φ : ℝ → E → ℝ} (hΦ : ContDiff ℝ ∞ (uncurry Φ))
    (hc : ∀ a, IsCompact {p : ℝ × E | p.1 ∈ Icc (0 : ℝ) 1 ∧ Φ p.1 p.2 ≤ a}) {C : ℝ}
    (hC : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y v,
      0 ≤ Φ r y + C ∧ fderiv ℝ (Φ r) y v ^ 2 ≤ (Φ r y + C) * levi (Φ r) y v)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) {c : ℝ → ℝ} {a : ℝ} (hca : ∀ r ∈ Icc (0 : ℝ) 1, c r ≤ a)
    {U : ℝ → E → ℝ → E} (hU : ∀ r ∈ Icc (0 : ℝ) 1,
      IsRescaledTransport (Φ r) (fun s => level G (b (r, s))) (c r) (σ r) (U r)) {d : ℕ} {L : Set E}
    {f : ℝ → E → E} (hf : IsPotentialPath d (fun r => level G (b (r, 0))) Φ L f)
    (hL : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ L, Φ r (f r y) ≤ c r) :
    ∃ g, IsPotentialPath d (fun r => level G (b (r, 1))) Φ ((fun y => U 0 y (1 + σ 0)) '' L) g ∧
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ L, g r (U 0 y (1 + σ 0)) = U r (f r y) (1 + σ r) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨m, hm⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hσ.continuous.continuousOn
  have hσ0 : ∀ r ∈ Icc (0 : ℝ) 1, 0 < σ r := fun r hr => (hU r hr).rescaling_pos
  have hσm : ∀ r ∈ Icc (0 : ℝ) 1, σ r ≤ m := fun r hr => (le_abs_self _).trans (hm r hr)
  have hpos : ∀ r ∈ Icc (0 : ℝ) 1, IsKahlerPotential (Φ r) := fun r hr =>
    (hU r hr).isKahlerPotential
  have hJ : ∀ r ∈ Icc (0 : ℝ) 1, Icc 1 (1 + σ r) ⊆ Icc 1 (1 + m) := fun r hr =>
    Icc_subset_Icc_right (by linarith [hσm r hr])
  have h1m : (1 : ℝ) ∈ Icc 1 (1 + m) := hJ 0 h0 (left_mem_Icc.2 (by linarith [hσ0 0 h0]))
  have hb1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => b (p.1, 1) := hb.comp (by fun_prop)
  obtain ⟨φ, hφ⟩ := exists_isEvolution h hb hσ hΦ hpos isCompact_Icc isCompact_Icc ordConnected_Icc
    hbO (hc a)
  obtain ⟨l, hl⟩ := exists_isEvolution h hb1 (σ := fun _ => -1) contDiff_const hΦ hpos isCompact_Icc
    (J := Icc 1 (1 + m)) isCompact_Icc ordConnected_Icc (fun r hr _ _ => hbO r hr 1 h1)
    (hc (|a + C + 1| * Real.exp (2 * m) - C))
  have ha : ∀ r ∈ Icc (0 : ℝ) 1, (a + C + 1) * Real.exp (2 * σ r) ≤
      |a + C + 1| * Real.exp (2 * m) - C + C := fun r hr => by
    rw [sub_add_cancel]
    exact mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 (by linarith [hσm r hr]))
      (Real.exp_pos _).le (abs_nonneg _)
  have key := fun r (hr : r ∈ Icc (0 : ℝ) 1) y (hy : y ∈ L) => hφ.eq_of_isRescaledTransport hl h hr
    (hbO r hr) (hC r hr) (hca r hr) (ha r hr) (hJ r hr) (hU r hr) (hf.mapsTo r hr hy) (hL r hr y hy)
  -- the maps of the transport
  let M : ℝ → E → E := fun r y => l r 1 (1 + σ r) (φ r 0 1 y)
  have hφ1 : ContDiff ℝ ∞ (uncurry fun r => φ r 0 1) :=
    hφ.contDiff.comp (f := fun p : ℝ × E => (p.1, 0, 1, p.2)) (by fun_prop)
  have hM : ContDiff ℝ ∞ (uncurry M) := hl.contDiff.comp
    (f := fun p : ℝ × E => (p.1, 1, 1 + σ p.1, φ p.1 0 1 p.2)) (contDiff_fst.prodMk
      (contDiff_const.prodMk ((contDiff_const.add (hσ.comp contDiff_fst)).prodMk hφ1)))
  have hMU : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ L, U r (f r y) (1 + σ r) = M r (f r y) := fun r hr y hy =>
    ((key r hr y hy).2 _ (right_mem_Icc.2 (by linarith [hσ0 r hr]))).1
  let M' : ℝ → E → E := fun r y => φ r 1 0 (l r (1 + σ r) 1 y)
  have hM'M : ∀ r, LeftInverse (M' r) (M r) := fun r y => by
    simp only [M, M', hl.comp, hl.self, hφ.comp, hφ.self]
  have hM' : ∀ r, Differentiable ℝ (M' r) := fun r =>
    ((hφ.contDiff.comp (f := fun y : E => (r, 1, 0, y)) (by fun_prop)).comp
      (hl.contDiff.comp (f := fun y : E => (r, 1 + σ r, 1, y)) (by fun_prop))).differentiable
        (by simp)
  have hMd := differentiable_of_uncurry hM
  have hφd := differentiable_of_uncurry hφ1
  have hfd := differentiable_of_uncurry hf.contDiff
  have hD : ∀ r y v, fderiv ℝ (fun y => M r (f r y)) y v =
      fderiv ℝ (M r) (f r y) (fderiv ℝ (f r) y v) := fun r y v => by
    rw [fderiv_fun_comp y (hMd r _) (hfd r y)]
    rfl
  obtain ⟨k₁, hk₁, hk₁φ⟩ := hφ.exists_primitive h hσ hΦ ordConnected_Icc hbO
  obtain ⟨k₂, hk₂, hk₂l⟩ := hl.exists_primitive h contDiff_const hΦ ordConnected_Icc
    fun r hr _ _ => hbO r hr 1 h1
  obtain ⟨k, hk, hkf⟩ := hf.exact
  have hφf : ContDiff ℝ ∞ fun p : ℝ × E => φ p.1 0 1 (f p.1 p.2) :=
    hφ1.comp (contDiff_fst.prodMk hf.contDiff)
  have hK : ContDiff ℝ ∞ (uncurry fun r y => k₁ r 0 1 (f r y) +
      Real.exp (σ r) * k₂ r 1 (1 + σ r) (φ r 0 1 (f r y)) + k r y) := by
    refine ((hk₁.comp (f := fun p : ℝ × E => (p.1, 0, 1, f p.1 p.2)) ?_).add
      ((Real.contDiff_exp.comp (hσ.comp contDiff_fst)).mul (hk₂.comp (f := fun p : ℝ × E =>
        (p.1, 1, 1 + σ p.1, φ p.1 0 1 (f p.1 p.2))) ?_))).add hk
    · exact contDiff_fst.prodMk (contDiff_const.prodMk (contDiff_const.prodMk hf.contDiff))
    · exact contDiff_fst.prodMk (contDiff_const.prodMk
        ((contDiff_const.add (hσ.comp contDiff_fst)).prodMk hφf))
  have hθ : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ L, ∀ v ∈ tangent L y,
      potentialForm (Φ r) (M r (f r y)) (fderiv ℝ (fun y => M r (f r y)) y v) =
        fderiv ℝ (fun y => k₁ r 0 1 (f r y) +
          Real.exp (σ r) * k₂ r 1 (1 + σ r) (φ r 0 1 (f r y)) + k r y) y v := by
    intro r hr y hy v hv
    have hz := hf.mapsTo r hr hy
    have h1σ := right_mem_Icc.2 (by linarith [hσ0 r hr] : 1 ≤ 1 + σ r)
    have hz' := hφ.mem r hr 0 h0 1 h1 _ hz
    obtain ⟨e1, e2⟩ := key r hr y hy
    have hw := fderiv_mem_tangent (B := level G (b (r, 0))) (hfd r y) (hf.mapsTo r hr) hv
    have hw' := fderiv_mem_tangent (B := level G (b (r, 1))) (hφd r (f r y))
      (hφ.mem r hr 0 h0 1 h1) hw
    rw [h.mem_tangent_iff (hbO r hr 0 h0) hz] at hw
    rw [h.mem_tangent_iff (hbO r hr 1 h1) hz'] at hw'
    have h2 := hk₁φ r hr 0 h0 1 h1 _ hz (fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      rw [← (e1 t ht).1]
      exact (e1 t ht).2) _ hw
    have h3 := hk₂l r hr 1 h1m (1 + σ r) (hJ r hr h1σ) _ hz' (fun t ht => by
      rw [uIcc_of_le h1σ.1] at ht
      rw [← (e2 t ht).1]
      exact (e2 t ht).2) _ hw'
    have d1 : HasFDerivAt (fun y => k₁ r 0 1 (f r y) +
        Real.exp (σ r) * k₂ r 1 (1 + σ r) (φ r 0 1 (f r y)) + k r y) _ y :=
      (((hk₁.comp (f := fun y : E => (r, 0, 1, y)) (by fun_prop)).differentiable (by simp)
        (f r y)).hasFDerivAt.comp y (hfd r y).hasFDerivAt |>.add
        ((((hk₂.comp (f := fun y : E => (r, 1, 1 + σ r, y)) (by fun_prop)).differentiable (by simp)
          (φ r 0 1 (f r y))).hasFDerivAt.comp y ((hφd r (f r y)).hasFDerivAt.comp y
            (hfd r y).hasFDerivAt)).const_mul (Real.exp (σ r)))).add
        (differentiable_of_uncurry hk r y).hasFDerivAt
    have h4 : fderiv ℝ (M r) (f r y) (fderiv ℝ (f r) y v) = fderiv ℝ (l r 1 (1 + σ r))
        (φ r 0 1 (f r y)) (fderiv ℝ (φ r 0 1) (f r y) (fderiv ℝ (f r) y v)) := by
      rw [fderiv_fun_comp (f r y) (hl.differentiable r 1 _ _) (hφ.differentiable r 0 1 _)]
      rfl
    have h5 : liouvilleForm (Φ r) (f r y) (fderiv ℝ (f r) y v) = _ := hkf r hr y hy v hv
    have h6 : Real.exp (σ r) * Real.exp (-1 * (1 + σ r - 1)) = 1 := by
      rw [← Real.exp_add]
      simp
    have h7 : fderiv ℝ (fun y => k₁ r 0 1 (f r y) + Real.exp (σ r) *
        k₂ r 1 (1 + σ r) (φ r 0 1 (f r y)) + k r y) y v =
        fderiv ℝ (k₁ r 0 1) (f r y) (fderiv ℝ (f r) y v) + Real.exp (σ r) *
          fderiv ℝ (k₂ r 1 (1 + σ r)) (φ r 0 1 (f r y)) (fderiv ℝ (φ r 0 1) (f r y)
            (fderiv ℝ (f r) y v)) + fderiv ℝ (k r) y v := by
      rw [d1.fderiv]
      rfl
    change liouvilleForm (Φ r) _ _ = _
    rw [hD, h4, h7, ← h2, ← h3, ← h5, sub_zero, mul_one]
    linear_combination -liouvilleForm (Φ r) (M r (f r y)) (fderiv ℝ (l r 1 (1 + σ r))
        (φ r 0 1 (f r y)) (fderiv ℝ (φ r 0 1) (f r y) (fderiv ℝ (f r) y v))) * h6
  obtain ⟨g, hg, hg'⟩ := exists_isPotentialPath (F := fun r => level G (b (r, 1))) (Φ := Φ)
    (Ξ := fun r y => M r (f r y)) hf.isCompact hf.isSubmanifold
    (hM.comp (contDiff_fst.prodMk hf.contDiff)) (fun r hr y hy => hl.mem r hr 1 h1m _
      (hJ r hr (right_mem_Icc.2 (by linarith [hσ0 r hr]))) _
        (hφ.mem r hr 0 h0 1 h1 _ (hf.mapsTo r hr hy)))
    (fun r hr y hy z hz hyz => hf.injOn r hr hy hz ((hM'M r).injective hyz))
    (fun r hr y hy v hv h2 => by
      rw [hD] at h2
      refine hf.injective_fderiv r hr y hy v hv ?_
      rw [← fderiv_fderiv_of_leftInverse (hM' r) (hMd r) (hM'M r) (f r y) (fderiv ℝ (f r) y v), h2,
        map_zero]) hK hθ
  have hMU0 : ∀ y ∈ L, M 0 (f 0 y) = U 0 y (1 + σ 0) := fun y hy => by
    rw [← hMU 0 h0 y hy, hf.zero y hy]
  rw [image_congr hMU0] at hg
  exact ⟨g, hg, fun r hr y hy => by rw [← hMU0 y hy, hg' r y hy, hMU r hr y hy]⟩

/-- **Exact submanifolds** are carried to exact submanifolds by rescaled transport. -/
theorem isPotentialPath_rescaled (h : IsTameFamily G O) {β : ℝ → B} (hβ : ContDiff ℝ ∞ β)
    (hβO : ∀ s ∈ Icc (0 : ℝ) 1, β s ∈ O) {Φ : E → ℝ} (hc : ∀ a, IsCompact {y | Φ y ≤ a}) {C : ℝ}
    (hC : ∀ y v, 0 ≤ Φ y + C ∧ fderiv ℝ Φ y v ^ 2 ≤ (Φ y + C) * levi Φ y v) {c σ : ℝ}
    {U : E → ℝ → E} (hU : IsRescaledTransport Φ (fun s => level G (β s)) c σ U) {d : ℕ} {L : Set E}
    (hLc : ∀ y ∈ L, Φ y ≤ c)
    (hL : IsPotentialPath d (fun _ => level G (β 0)) (fun _ => Φ) L fun _ => id) :
    IsPotentialPath d (fun _ => level G (β 1)) (fun _ => Φ) ((fun y => U y (1 + σ)) '' L)
      fun _ => id := by
  obtain ⟨g, hg, -⟩ := exists_isPotentialPath_rescaled h (b := fun p => β p.2)
    (hβ.comp contDiff_snd) (fun _ _ => hβO) (Φ := fun _ => Φ)
    (hU.isKahlerPotential.contDiff.comp contDiff_snd) (fun a => isCompact_Icc.prod (hc a))
    (fun _ _ => hC) (σ := fun _ => σ) contDiff_const (c := fun _ => c) (fun _ _ => le_rfl)
    (U := fun _ => U) (fun _ _ => hU) hL fun _ _ => hLc
  have h1 := hg.member (left_mem_Icc.2 zero_le_one)
  rwa [image_congr hg.zero, image_id'] at h1

end KahlerPotential
