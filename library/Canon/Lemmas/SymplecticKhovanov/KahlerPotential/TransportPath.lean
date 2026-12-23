import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Isotopy
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Rescaled

/-!
# Transport of exact submanifolds

In a tame family with a proper Kähler potential the lines of parallel transport, with any rescaling,
are determined by one point.  The lines that start at the points of a compact submanifold, exact for
the potential, move it through such submanifolds.

## Main results

* `KahlerPotential.IsTransportLine.eqOn`
* `KahlerPotential.exists_isPotentialPath_transport`
* `KahlerPotential.IsRescaledTransport.exists_isPotentialPath`
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function Set SeidelSmith SeidelSmith.Transport
open Topology
open scoped ContDiff

noncomputable section

namespace KahlerPotential

variable {B W : Type*} {E : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {G : B × E → W} {O : Set B}
  {Φ : E → ℝ} {β : ℝ → B} {σ r s : ℝ}

section Lines

variable (h : IsTameFamily G O) (hΦ : IsKahlerPotential Φ) (hc : ∀ a, IsCompact {y | Φ y ≤ a})
  (hβ : ContDiff ℝ ∞ β) (hO : ∀ t ∈ Icc r s, β t ∈ O)
include h hΦ hc hβ hO

/-- One potential has evolutions along one path, at all levels. -/
theorem exists_isEvolution_single (σ a : ℝ) : ∃ φ,
    IsEvolution G (fun p : ℝ × ℝ => β p.2) (fun _ => Φ) (fun _ => σ) a {0} (Icc r s) φ :=
  exists_isEvolution h (hβ.comp contDiff_snd) contDiff_const (hΦ.contDiff.comp contDiff_snd)
    (fun _ _ => hΦ) isCompact_singleton isCompact_Icc ordConnected_Icc (fun _ _ => hO)
    (isCompact_singleton.prod (hc a))

/-- **Transport lines are determined by one point.** -/
theorem IsTransportLine.eqOn {u u' : ℝ → E}
    (hu : IsTransportLine Φ (fun t => level G (β t)) σ u (Icc r s))
    (hu' : IsTransportLine Φ (fun t => level G (β t)) σ u' (Icc r s)) {t : ℝ} (ht : t ∈ Icc r s)
    (h0 : u t = u' t) : EqOn u u' (Icc r s) := by
  have hb : ∀ {u : ℝ → E}, IsTransportLine Φ (fun t => level G (β t)) σ u (Icc r s) →
      ∃ a, ∀ t ∈ Icc r s, Φ (u t) ≤ a := fun {u} hu => by
    obtain ⟨a, ha⟩ := isCompact_Icc.bddAbove_image (f := fun t => Φ (u t))
      (hΦ.contDiff.continuous.comp_continuousOn fun t ht => by
        obtain ⟨-, V, hV, -⟩ := hu t ht
        exact hV.continuousWithinAt)
    exact ⟨a, fun t ht => ha (mem_image_of_mem _ ht)⟩
  obtain ⟨a, ha⟩ := hb hu
  obtain ⟨a', ha'⟩ := hb hu'
  obtain ⟨φ, hφ⟩ := exists_isEvolution_single h hΦ hc hβ hO σ (max a a')
  have h1 := hφ.unique 0 rfl r s Subset.rfl u hu fun t ht => (ha t ht).trans (le_max_left _ _)
  have h2 := hφ.unique 0 rfl r s Subset.rfl u' hu' fun t ht => (ha' t ht).trans (le_max_right _ _)
  have h3 : u r = u' r := by
    rw [h1 t ht, h2 t ht] at h0
    have h4 := congrArg (φ 0 t r) h0
    rwa [hφ.comp, hφ.comp, hφ.self, hφ.self] at h4
  exact fun x hx => by rw [h1 x hx, h2 x hx, h3]

end Lines

omit [FiniteDimensional ℂ E] in
/-- Liouville lines, run through in unit time, are lines of rescaled transport in one member. -/
theorem IsLiouvilleLine.isTransportLine (hΦ : ContDiff ℝ ∞ Φ) {Y : Set E} {u : ℝ → E} (hσ : 0 ≤ σ)
    (hu : IsLiouvilleLine Φ Y u (Icc r (r + σ))) :
    IsTransportLine Φ (fun _ => Y) (-σ) (fun s => u (r + σ * s)) (Icc 0 1) := fun s hs => by
  have hm : MapsTo (fun s => r + σ * s) (Icc 0 1) (Icc r (r + σ)) := fun s hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  obtain ⟨h1, V, -, hV, h2⟩ := hu _ (hm hs)
  refine ⟨h1, σ • V, hV.scomp s ?_ hm, fun w hw => ?_⟩
  · simpa using (((hasDerivAt_id s).const_mul σ).const_add r).hasDerivWithinAt
  · rw [kahlerForm_smul_left (contDiff_infty.1 hΦ 2), h2 w hw]
    ring

variable (h : IsTameFamily G O) (hβ : ContDiff ℝ ∞ β) (hO : ∀ s ∈ Icc (0 : ℝ) 1, β s ∈ O)
  (hc : ∀ a, IsCompact {y | Φ y ≤ a}) {d : ℕ} {L : Set E}
  (hL : IsPotentialPath d (fun _ => level G (β 0)) (fun _ => Φ) L fun _ => id)
include h hβ hO hc hL

/-- **Transport of exact submanifolds.**  The lines of parallel transport, with any rescaling, that
start at the points of a compact submanifold which is exact for the potential move it through such
submanifolds. -/
theorem exists_isPotentialPath_transport (hΦ : IsKahlerPotential Φ) {u : E → ℝ → E}
    (hu : ∀ y ∈ L, IsTransportLine Φ (fun s => level G (β s)) σ (u y) (Icc 0 1))
    (hu0 : ∀ y ∈ L, u y 0 = y) :
    ∃ f, IsPotentialPath d (fun r => level G (β r)) (fun _ => Φ) L f ∧
      ∀ y ∈ L, ∀ r ∈ Icc (0 : ℝ) 1, f r y = u y r := by
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hL0 : L ⊆ level G (β 0) := hL.mapsTo 0 hz
  -- the lines stay in a sublevel set
  obtain ⟨a, ha⟩ : ∃ a, ∀ y ∈ L, ∀ s ∈ Icc (0 : ℝ) 1, Φ (u y s) ≤ a := by
    refine hL.isCompact.induction_on
      (p := fun S => ∃ a, ∀ y ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, Φ (u y s) ≤ a)
      ⟨0, by simp⟩ (fun S S' hS ⟨a, ha⟩ => ⟨a, fun y hy => ha y (hS hy)⟩)
      (fun S S' ⟨a, ha⟩ ⟨a', ha'⟩ => ⟨max a a', ?_⟩) fun y hy => ?_
    · rintro y (hy | hy) s hs
      · exact (ha y hy s hs).trans (le_max_left _ _)
      · exact (ha' y hy s hs).trans (le_max_right _ _)
    obtain ⟨a, ha⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
      (f := fun t => Φ (u y t)) (hΦ.contDiff.continuous.comp_continuousOn fun t ht => by
        obtain ⟨-, V, hV, -⟩ := hu y hy t ht
        exact hV.continuousWithinAt)
    obtain ⟨φ, hφ⟩ := exists_isEvolution_single h hΦ hc hβ hO σ (a + 1)
    have h1 := hφ.unique 0 rfl 0 1 Subset.rfl (u y) (hu y hy) fun t ht =>
      (ha (mem_image_of_mem _ ht)).trans (lt_add_one a).le
    rw [hu0 y hy] at h1
    have h2 : ∀ᶠ z in 𝓝 y, ∀ s ∈ Icc (0 : ℝ) 1, Φ (φ 0 0 s z) < a + 1 :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => by
        have h3 : Continuous fun p : E × ℝ => Φ (φ 0 0 p.2 p.1) := hΦ.contDiff.continuous.comp
          (hφ.contDiff.continuous.comp (f := fun p : E × ℝ => (0, 0, p.2, p.1)) (by fun_prop))
        refine h3.continuousAt.eventually_lt continuousAt_const ?_
        rw [← h1 s hs]
        exact (ha (mem_image_of_mem _ hs)).trans_lt (lt_add_one a)
    refine ⟨_, inter_mem_nhdsWithin L h2, a + 1, fun z hz' s hs => ?_⟩
    rw [(hu z hz'.1).eqOn h hΦ hc hβ hO (hφ.isTransportLine h rfl hO hz (hL0 hz'.1)
      fun s hs => (hz'.2 s hs).le) hz (by rw [hu0 z hz'.1, hφ.self]) hs]
    exact (hz'.2 s hs).le
  obtain ⟨φ, hφ⟩ := exists_isEvolution_single h hΦ hc hβ hO σ a
  have hφu : ∀ y ∈ L, ∀ s ∈ Icc (0 : ℝ) 1, φ 0 0 s y = u y s := fun y hy s hs => by
    rw [hφ.unique 0 rfl 0 1 Subset.rfl (u y) (hu y hy) (ha y hy) s hs, hu0 y hy]
  obtain ⟨κ, hκ, hκφ⟩ := hφ.exists_primitive h contDiff_const (hΦ.contDiff.comp contDiff_snd)
    ordConnected_Icc fun _ _ => hO
  obtain ⟨k, hk, hkL⟩ := hL.exact
  have hκ' : ContDiff ℝ ∞ (uncurry fun r => κ 0 0 r) :=
    hκ.comp (f := fun p : ℝ × E => (0, 0, p.1, p.2)) (by fun_prop)
  have hinv : ∀ r, LeftInverse (φ 0 r 0) (φ 0 0 r) := fun r y => by rw [hφ.comp, hφ.self]
  refine ⟨fun r => φ 0 0 r, ⟨hL.isCompact, hL.isSubmanifold,
    hφ.contDiff.comp (f := fun p : ℝ × E => (0, 0, p.1, p.2)) (by fun_prop),
    fun y _ => hφ.self 0 0 y, fun r hr y hy => hφ.mem 0 rfl 0 hz r hr y (hL0 hy),
    fun r _ => (hinv r).injective.injOn, fun r _ y _ v _ hv => ?_,
    fun r y => Real.exp (-(σ * r)) * (κ 0 0 r y + k 0 y),
    ContDiff.mul (by fun_prop) (hκ'.add (hk.comp (contDiff_const.prodMk contDiff_snd))),
    fun r hr y hy v hv => ?_⟩, hφu⟩
  · rw [← fderiv_fderiv_of_leftInverse (hφ.differentiable 0 r 0) (hφ.differentiable 0 0 r) (hinv r)
      y v, hv, map_zero]
  · have h1 := hκφ 0 rfl 0 hz r hr y (hL0 hy) (fun t ht => by
      rw [uIcc_of_le hr.1] at ht
      rw [hφu y hy t ⟨ht.1, ht.2.trans hr.2⟩]
      exact ha y hy t ⟨ht.1, ht.2.trans hr.2⟩) v ((h.mem_tangent_iff (hO 0 hz) (hL0 hy) v).1
        (Submodule.span_mono (tangentConeAt_mono hL0) hv))
    have h2 : liouvilleForm Φ y v = fderiv ℝ (k 0) y v := by
      have h3 := hkL 0 hz y hy v hv
      rwa [fderiv_id] at h3
    have h3 : HasFDerivAt (fun y => Real.exp (-(σ * r)) * (κ 0 0 r y + k 0 y)) _ y :=
      ((differentiable_of_uncurry hκ' r y).hasFDerivAt.add
        (differentiable_of_uncurry hk 0 y).hasFDerivAt).const_mul _
    rw [h3.fderiv, smul_apply, add_apply, ← h1, h2, sub_add_cancel, smul_eq_mul, ← mul_assoc,
      ← Real.exp_add, sub_zero, neg_add_cancel, Real.exp_zero, one_mul]
    rfl

/-- **Rescaled transport of exact submanifolds** moves them first through the members of the family
and then in the last member. -/
theorem IsRescaledTransport.exists_isPotentialPath {c : ℝ} {U : E → ℝ → E}
    (hU : IsRescaledTransport Φ (fun s => level G (β s)) c σ U) (hLc : ∀ y ∈ L, Φ y ≤ c) :
    ∃ f f', IsPotentialPath d (fun r => level G (β r)) (fun _ => Φ) L f ∧
      IsPotentialPath d (fun _ => level G (β 1)) (fun _ => Φ) (f 1 '' L) f' ∧
        ∀ y ∈ L, ∀ r ∈ Icc (0 : ℝ) 1, f r y = U y r ∧ f' r (f 1 y) = U y (1 + σ * r) := by
  have ho : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hL0 : ∀ y ∈ L, y ∈ level G (β 0) := hL.mapsTo 0 (left_mem_Icc.2 zero_le_one)
  have hΦ := hU.isKahlerPotential
  obtain ⟨f, hf, hfU⟩ := exists_isPotentialPath_transport h hβ hO hc hL hΦ
    (fun y hy => hU.isTransportLine y (hL0 y hy) (hLc y hy))
    fun y hy => hU.start y (hL0 y hy) (hLc y hy)
  have hinv : ∀ y ∈ L, invFunOn (f 1) L (f 1 y) = y := fun y hy =>
    (hf.injOn 1 ho).leftInvOn_invFunOn hy
  obtain ⟨f', hf', hfU'⟩ := exists_isPotentialPath_transport (β := fun _ => β 1) (σ := -σ)
    (u := fun z s => U (invFunOn (f 1) L z) (1 + σ * s)) h contDiff_const (fun _ _ => hO 1 ho) hc
    (hf.member ho) hΦ (by
      rintro _ ⟨y, hy, rfl⟩
      simp only [hinv y hy]
      exact (hU.isLiouvilleLine y (hL0 y hy) (hLc y hy)).isTransportLine hΦ.contDiff
        hU.rescaling_pos.le) (by
      rintro _ ⟨y, hy, rfl⟩
      simp only [hinv y hy, mul_zero, add_zero]
      exact (hfU y hy 1 ho).symm)
  exact ⟨f, f', hf, hf', fun y hy r hr =>
    ⟨hfU y hy r hr, by rw [hfU' _ (mem_image_of_mem _ hy) r hr, hinv y hy]⟩⟩

end KahlerPotential
