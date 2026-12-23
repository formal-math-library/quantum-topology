/-
The resolutions of the top pairs of isotopic links differ by full turns of one ball.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Balls.Chain
import Canon.Lemmas.Skein.RogerYang.Quantum.Balls.Chart
import Canon.Lemmas.Skein.RogerYang.Quantum.Balls.Polar
import Canon.Lemmas.Skein.RogerYang.Quantum.Balls.Reparam
import Canon.Lemmas.Skein.RogerYang.Span.StraightenFamily

/-!
# Top pairs along an isotopy

Along an isotopy between two top triples at one puncture the two highest ends are kept straight,
and their directions turn.  So the resolutions of both triples are those of one link in one ball
and in this ball after some full turns of its upper part.

## Main statements

* `Skein.RogerYang.Quantum.IsNormalPair.transfer`: straight top ends in other parameters.
* `Skein.RogerYang.Quantum.exists_twist_of_mk_eq`: isotopic top triples.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Skein.RogerYang.Quantum

open Straighten Merge

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {v : Sbar} {χ : OpenPartialHomeomorph Sbar ℂ} {σ r δ A : ℝ} {n m : ℕ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- Being straight depends only on the end rectangle. -/
theorem isStraightEnd_congr {B B' : ℝ × ℝ → Sbar × ℝ} {ζ : ℂ} {h w : ℝ}
    (hB : IsStraightEnd χ B δ ζ h w) (e : EqOn B' B (endRect δ)) :
    IsStraightEnd χ B' δ ζ h w :=
  ⟨hB.1, hB.2.1, hB.2.2.1, fun p hp => ⟨(hB.2.2.2 p hp).1, (e hp).trans (hB.2.2.2 p hp).2⟩⟩

theorem isAnnulusReparam_id : IsAnnulusReparam (id : ℝ × ℝ → ℝ × ℝ) where
  contDiff := contDiff_id
  map_add_one := ⟨1, fun s t => by simp⟩
  abs_snd_le _ _ ht := ht
  injective_fderiv s t _ := by rw [fderiv_id]; exact fun x y e => e
  eq_of_eq s t s' t' _ _ k e := by
    simp only [id_eq, Prod.mk_add_mk, Prod.mk.injEq, add_zero] at e
    exact ⟨e.2.symm, k, e.1⟩
  exists_eq s t ht := ⟨s, t, ht, 0, by simp⟩

/-- **Transfer of two straight top ends.**  A parametrisation of the same set whose two ends
follow those of a normal pair at the speed `ν` has a normal pair at these ends. -/
theorem IsNormalPair.transfer {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}
    {n' m' : ℕ} {c' : Fin n' → ℝ × ℝ → Sbar × ℝ} {b : Fin m' → ℝ × ℝ → Sbar × ℝ}
    {q₁ q₂ : Fin m × Bool} {r₁ r₂ : Fin m' × Bool} (hχ : IsEndChart V χ v) (hv : v ∈ V)
    (hN : IsNormalPair v χ σ r δ A a q₁ q₂) (hP : IsLinkParam V c a) (hP' : IsLinkParam V c' b)
    (hset : bandSystemSet c' b = bandSystemSet c a) {ν d : ℝ} (hν : ν ∈ Ioc (0 : ℝ) 1)
    (hd : 0 < d)
    (h₁ : ∀ p ∈ bandRect, p.1 ≤ d →
      b r₁.1 (endFlip r₁.2 p) = a q₁.1 (endFlip q₁.2 (ν * p.1, p.2)))
    (h₂ : ∀ p ∈ bandRect, p.1 ≤ d →
      b r₂.1 (endFlip r₂.2 p) = a q₂.1 (endFlip q₂.2 (ν * p.1, p.2))) :
    IsNormalPair v χ σ r (min δ d) (ν * A) b r₁ r₂ := by
  have hδ := hN.upper.1
  have hd' : min δ d ∈ Ioo (0 : ℝ) 1 := ⟨lt_min hδ.1 hd, (min_le_left _ _).trans_lt hδ.2⟩
  have hmove : ∀ (q : Fin m × Bool) (q' : Fin m' × Bool) (z : ℝ) (h w : ℝ),
      (∀ p ∈ bandRect, p.1 ≤ d → b q'.1 (endFlip q'.2 p) = a q.1 (endFlip q.2 (ν * p.1, p.2))) →
      IsStraightEnd χ (a q.1 ∘ endFlip q.2) δ ((z : ℝ) * turnDir σ r 0) h w →
      IsStraightEnd χ (b q'.1 ∘ endFlip q'.2) (min δ d) ((ν * z : ℝ) * turnDir σ r 0) h w := by
    intro q q' z h w hq hS
    refine ⟨hd', ?_, hS.2.2.1, fun p hp => ?_⟩
    · have := hS.2.1
      push_cast
      rw [mul_assoc]
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hν.1.ne') this
    have hp' : ((ν * p.1, p.2) : ℝ × ℝ) ∈ endRect δ :=
      ⟨⟨mul_nonneg hν.1.le hp.1.1,
        (mul_le_of_le_one_left hp.1.1 hν.2).trans (hp.1.2.trans (min_le_left _ _))⟩, hp.2⟩
    obtain ⟨htgt, hval⟩ := hS.2.2.2 _ hp'
    have e : straightFst ((ν * z : ℝ) * turnDir σ r 0) p =
        straightFst ((z : ℝ) * turnDir σ r 0) (ν * p.1, p.2) := by
      simp [straightFst]
      ring
    rw [e]
    refine ⟨htgt, ?_⟩
    rw [comp_apply, hq p ⟨⟨hp.1.1, hp.1.2.trans hd'.2.le⟩, hp.2⟩
      (hp.1.2.trans (min_le_right _ _))]
    exact hval.trans (Prod.ext rfl (by simp [straightSnd]))
  have hu := hmove q₁ r₁ _ _ _ h₁ hN.upper
  have hl := hmove q₂ r₂ _ _ _ h₂ hN.lower
  have hbelow : ∀ k, ∀ p ∈ bandRect, (b k p).1 = v →
      (k = r₁.1 ∧ (endFlip r₁.2 p).1 = 0) ∨ (k = r₂.1 ∧ (endFlip r₂.2 p).1 = 0) ∨
        (b k p).2 < -3 := by
    intro k p hp hpv
    have hmem : b k p ∈ bandSystemSet c a :=
      hset ▸ Or.inr (mem_iUnion.2 ⟨k, p, hp, rfl⟩)
    rcases hmem with hm | hm
    · exact absurd (show (b k p).1 ∈ V by rw [hpv]; exact hv) (hP.2.1 _ hm)
    obtain ⟨k', p', hp', e⟩ := mem_iUnion.1 hm
    have hend : ∀ (q : Fin m × Bool) (q' : Fin m' × Bool),
        (∀ x ∈ bandRect, x.1 ≤ d → b q'.1 (endFlip q'.2 x) = a q.1 (endFlip q.2 (ν * x.1, x.2))) →
        k' = q.1 → (endFlip q.2 p').1 = 0 → k = q'.1 ∧ (endFlip q'.2 p).1 = 0 := by
      rintro q q' hq rfl h0
      set x := endFlip q.2 p'
      have hx : x ∈ bandRect := mapsTo_endFlip _ hp'
      have hx0 : (ν * x.1, x.2) = x := Prod.ext (by rw [h0, mul_zero]) rfl
      have e' : b q'.1 (endFlip q'.2 x) = b k p := by
        rw [hq x hx (h0.trans_le hd.le), hx0, endFlip_endFlip, e]
      obtain ⟨h1, h2⟩ := hP'.2.2.2.2.1 _ _ _ (mapsTo_endFlip _ hx) _ hp e'
      exact ⟨h1.symm, by rw [← h2, endFlip_endFlip, h0]⟩
    rcases hN.below k' p' hp' (by rw [e, hpv]) with ⟨hk, h0⟩ | ⟨hk, h0⟩ | hlt
    · exact Or.inl (hend q₁ r₁ h₁ hk h0)
    · exact Or.inr (Or.inl (hend q₂ r₂ h₂ hk h0))
    · exact Or.inr (Or.inr (e ▸ hlt))
  refine ⟨(min_le_left _ _).trans hN.length_le, mul_pos hν.1 hN.speed_pos,
    by convert hu using 2; push_cast; ring, by convert hl using 2; push_cast; ring,
    ⟨hu.endPoint_eq hχ, hl.endPoint_eq hχ, by rw [hu.endCentre_eq, hl.endCentre_eq]; norm_num,
      fun q hq => ?_⟩, hbelow⟩
  by_cases e1 : q = r₁
  · exact Or.inl e1
  by_cases e2 : q = r₂
  · exact Or.inr (Or.inl e2)
  refine Or.inr (Or.inr ?_)
  have hlow : ∀ s ∈ Icc (-1 : ℝ) 1, (b q.1 (endFlip q.2 (0, s))).2 < -3 := by
    intro s hs
    rcases hbelow q.1 _ (endFlip_zero_mem_bandRect q.2 hs) ((fst_apply_end hP' q hs).trans hq)
      with ⟨ek, h0⟩ | ⟨ek, h0⟩ | h
    · refine absurd (Prod.ext ek ?_) e1
      generalize q.2 = x, r₁.2 = y at h0 ⊢
      cases x <;> cases y <;> simp [endFlip] at h0 ⊢
    · refine absurd (Prod.ext ek ?_) e2
      generalize q.2 = x, r₂.2 = y at h0 ⊢
      cases x <;> cases y <;> simp [endFlip] at h0 ⊢
    · exact h
  rw [hl.endCentre_eq, endCentre]
  linarith [hlow 1 (by norm_num), hlow (-1) (by norm_num)]

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- An end of a band read in other parameters is an end. -/
theorem exists_end_reparam {m' : ℕ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}
    {b : Fin m' → ℝ × ℝ → Sbar × ℝ} {ρ : Fin m → Fin m'} {Ψ : Fin m → ℝ × ℝ → ℝ × ℝ}
    (hΨ : ∀ j, IsRectReparam (Ψ j)) (hba : ∀ j, ∀ p ∈ bandRect, b (ρ j) (Ψ j p) = a j p)
    (q : Fin m × Bool) :
    ∃ (q' : Fin m' × Bool) (Ψ' : ℝ × ℝ → ℝ × ℝ), IsRectReparam Ψ' ∧ (Ψ' (0, 0)).1 = 0 ∧
      ∀ p ∈ bandRect, b q'.1 (endFlip q'.2 (Ψ' p)) = a q.1 (endFlip q.2 p) := by
  set x := Ψ q.1 (endFlip q.2 (0, 0))
  have hx : x.1 = 0 ∨ x.1 = 1 :=
    ((hΨ q.1).end_iff _ (endFlip_zero_mem_bandRect q.2 (by norm_num))).2
      (by cases q.2 <;> simp [endFlip])
  obtain ⟨e, he⟩ : ∃ e : Bool, (endFlip e x).1 = 0 := by
    rcases hx with h | h
    · exact ⟨false, by simpa [endFlip] using h⟩
    · exact ⟨true, by simp [endFlip, h]⟩
  refine ⟨(ρ q.1, e), endFlip e ∘ Ψ q.1 ∘ endFlip q.2,
    isRectReparam_comp (isRectReparam_endFlip e)
      (isRectReparam_comp (hΨ q.1) (isRectReparam_endFlip q.2)), he, fun p hp => ?_⟩
  simp only [comp_apply, endFlip_endFlip]
  exact hba q.1 _ (mapsTo_endFlip q.2 hp)

variable [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {o : Manifold.Orientation (𝓡 2) Sbar}
  {φ₀ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- Speeds of both ends multiplied by one factor only rescale the inverse speed. -/
theorem sideBall_mul_speed (φ₀ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (θ₁ A₁ θ₂ A₂ : ℝ)
    (H : ℝ → ℝ) (ν γ : ℝ) :
    sideBall φ₀ r θ₁ (ν * A₁) θ₂ (ν * A₂) H γ = sideBall φ₀ r θ₁ A₁ θ₂ A₂ H (γ * ν) := by
  simp only [sideBall, mul_assoc]

/-- The classes do not see a factor of the speeds. -/
theorem ResolvesTo.mul_speed {θ₁ A₁ θ₂ A₂ : ℝ} {H : ℝ → ℝ} {S : Set (Sbar × ℝ)} {e : ℝ}
    {K : LinkClass V} (h : ResolvesTo (sideBall φ₀ r θ₁ A₁ θ₂ A₂ H) S e K) {ν : ℝ} (hν : 0 < ν) :
    ResolvesTo (sideBall φ₀ r θ₁ (ν * A₁) θ₂ (ν * A₂) H) S e K := by
  have h0 : Tendsto (fun γ : ℝ => γ * ν) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const ν
  have ht : Tendsto (fun γ => γ * ν) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h0.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun γ hγ => mul_pos (mem_Ioi.1 hγ) hν⟩
  filter_upwards [ht.eventually h] with γ hγ
  simpa only [sideBall_mul_speed] using hγ

omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- A normal pair with its bands narrowed by `l` stays a pair of straight top ends. -/
theorem isTopEnds_narrow {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}
    {q₁ q₂ : Fin m × Bool} (hχ : IsEndChart V χ v) (hN : IsNormalPair v χ σ r δ A a q₁ q₂)
    (hP : IsLinkParam V c a) {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1)
    {b : Fin m → ℝ × ℝ → Sbar × ℝ} (hb : ∀ j, ∀ p ∈ bandRect, b j p = a j (p.1, l * p.2)) :
    IsStraightEnd χ (b q₁.1 ∘ endFlip q₁.2) δ ((-(A / r) : ℝ) * turnDir σ r 0) 1 (1 / 4 * l) ∧
    IsStraightEnd χ (b q₂.1 ∘ endFlip q₂.2) δ ((A / r : ℝ) * turnDir σ r 0) (-1) (1 / 4 * l) ∧
    IsTopEnds v b q₁ q₂ ∧
    ∀ k, ∀ p ∈ bandRect, (b k p).1 = v →
      (k = q₁.1 ∧ (endFlip q₁.2 p).1 = 0) ∨ (k = q₂.1 ∧ (endFlip q₂.2 p).1 = 0) ∨
        (b k p).2 < -3 := by
  have hflip : ∀ (e : Bool) (p : ℝ × ℝ),
      ((endFlip e p).1, l * (endFlip e p).2) = endFlip e (p.1, l * p.2) := fun e p => by
    cases e <;> rfl
  have hmove : ∀ (q : Fin m × Bool) (ζ : ℂ) (h : ℝ),
      IsStraightEnd χ (a q.1 ∘ endFlip q.2) δ ζ h (1 / 4) →
      IsStraightEnd χ (b q.1 ∘ endFlip q.2) δ ζ h (1 / 4 * l) := fun q ζ h hS =>
    isStraightEnd_congr (hS.comp_narrow hl hl1) fun p hp => by
      simp only [comp_apply]
      rw [hb _ _ (mapsTo_endFlip _ ⟨⟨hp.1.1, hp.1.2.trans hS.1.2.le⟩, hp.2⟩), hflip]
  have hu := hmove q₁ _ _ hN.upper
  have hd := hmove q₂ _ _ hN.lower
  have hnar : ∀ {p : ℝ × ℝ}, p ∈ bandRect → ((p.1, l * p.2) : ℝ × ℝ) ∈ bandRect := fun hp =>
    mapsTo_narrow_bandRect hl hl1 hp
  have hbelow : ∀ k, ∀ p ∈ bandRect, (b k p).1 = v →
      (k = q₁.1 ∧ (endFlip q₁.2 p).1 = 0) ∨ (k = q₂.1 ∧ (endFlip q₂.2 p).1 = 0) ∨
        (b k p).2 < -3 := by
    intro k p hp hpv
    rw [hb k p hp] at hpv ⊢
    rcases hN.below k _ (hnar hp) hpv with ⟨hk, h0⟩ | ⟨hk, h0⟩ | h
    · exact Or.inl ⟨hk, by revert h0; cases q₁.2 <;> exact id⟩
    · exact Or.inr (Or.inl ⟨hk, by revert h0; cases q₂.2 <;> exact id⟩)
    · exact Or.inr (Or.inr h)
  have h0 : ∀ q : Fin m × Bool, endPoint (b q.1) q.2 = endPoint (a q.1) q.2 := fun q => by
    change (b q.1 (endFlip q.2 (0, 0))).1 = (a q.1 (endFlip q.2 (0, 0))).1
    rw [hb _ _ (endFlip_zero_mem_bandRect q.2 (by norm_num)), hflip, mul_zero]
  refine ⟨hu, hd, ⟨hu.endPoint_eq hχ, hd.endPoint_eq hχ,
    by rw [hu.endCentre_eq, hd.endCentre_eq]; norm_num, fun q hq => ?_⟩, hbelow⟩
  by_cases e1 : q = q₁
  · exact Or.inl e1
  by_cases e2 : q = q₂
  · exact Or.inr (Or.inl e2)
  refine Or.inr (Or.inr ?_)
  have hlow : ∀ s ∈ Icc (-1 : ℝ) 1, (b q.1 (endFlip q.2 (0, s))).2 < -3 := by
    intro s hs
    have hs' : l * s ∈ Icc (-1 : ℝ) 1 := (hnar (p := ((0 : ℝ), s)) ⟨⟨le_rfl, zero_le_one⟩, hs⟩).2
    have hv : (a q.1 (endFlip q.2 (0, l * s))).1 = v :=
      (fst_apply_end hP q hs').trans ((h0 q).symm.trans hq)
    rw [hb _ _ (endFlip_zero_mem_bandRect q.2 hs), hflip]
    rcases hN.below q.1 _ (endFlip_zero_mem_bandRect q.2 hs') hv with ⟨ek, h⟩ | ⟨ek, h⟩ | h
    · refine absurd (Prod.ext ek ?_) e1
      generalize q.2 = x, q₁.2 = y at h ⊢
      cases x <;> cases y <;> simp [endFlip] at h ⊢
    · refine absurd (Prod.ext ek ?_) e2
      generalize q.2 = x, q₂.2 = y at h ⊢
      cases x <;> cases y <;> simp [endFlip] at h ⊢
    · exact h
  rw [hd.endCentre_eq, endCentre]
  linarith [hlow 1 (by norm_num), hlow (-1) (by norm_num)]

/-- **The classes in the narrowed link.**  Narrowing the bands of a normal pair and changing the
heights keep the classes of the resolutions in the small balls. -/
theorem ResolvesTo.narrow {v : V} {χ : OpenPartialHomeomorph Sbar ℂ}
    (hb : IsBaseBall o χ σ r φ₀) (hχ : IsEndChart V χ v) {c : Fin n → ℝ × ℝ → Sbar × ℝ}
    {a : Fin m → ℝ × ℝ → Sbar × ℝ} {q₁ q₂ : Fin m × Bool}
    (hN : IsNormalPair (v : Sbar) χ σ r δ A a q₁ q₂) (hP : IsLinkParam V c a)
    (hne : q₁.1 ≠ q₂.1 ∨ q₁.2 ≠ q₂.2) {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1)
    {b : Fin m → ℝ × ℝ → Sbar × ℝ} (hb' : ∀ j, ∀ p ∈ bandRect, b j p = a j (p.1, l * p.2))
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hhd : ∀ z, 0 < deriv h z)
    (hup : ∀ s ∈ Icc (-1 : ℝ) 1, h (1 + s / 4) = 1 + 1 / 4 * l * s)
    (hdown : ∀ s ∈ Icc (-1 : ℝ) 1, h (-1 + s / 4) = -1 + 1 / 4 * l * s)
    (h3 : -3 ≤ h (-3))
    {e : ℝ} (he : |e| = 1) {K : LinkClass V}
    (hK : ResolvesTo (sideBall φ₀ r 0 A 0 A id) (bandSystemSet c a) e K) :
    ResolvesTo (sideBall φ₀ r 0 A 0 A h) (bandSystemSet c b) e K := by
  set τ := Real.smoothTransition
  have hτ : ∀ u, τ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  set L : ℝ → ℝ := fun u => 1 - τ u * (1 - l)
  have hL : ∀ u, 0 < L u ∧ L u ≤ 1 := fun u => by
    constructor <;> simp only [L] <;> nlinarith [(hτ u).1, (hτ u).2]
  have hLc : ContDiff ℝ ∞ L :=
    contDiff_const.sub (Real.smoothTransition.contDiff.mul contDiff_const)
  set F : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ := fun u j p => a j (p.1, L u * p.2)
  have hS := fun u => isTopEnds_narrow hχ hN hP (hL u).1 (hL u).2 (b := F u) fun j p _ => rfl
  have hF : IsTopPair V χ σ r δ (fun _ => c) F q₁.1 q₂.1 q₁.2 q₂.2 (fun _ => 0) (fun _ => A)
      (fun _ => 1) (fun u => 1 / 4 * L u) (fun _ => 0) (fun _ => A) (fun _ => -1)
      (fun u => 1 / 4 * L u) := by
    refine ⟨⟨hP.isSmoothBandDeformation_const.1, fun j => ?_⟩, fun u _ => ?_, hne,
      ⟨contDiff_const, contDiff_const⟩, ⟨contDiff_const, contDiff_const⟩,
      fun _ => ⟨hN.speed_pos, hN.speed_pos⟩, fun u _ => (hS u).1, fun u _ => (hS u).2.1⟩
    · exact (hP.2.2.1 j).comp ((contDiff_fst.comp contDiff_snd).prodMk
        ((hLc.comp contDiff_fst).mul (contDiff_snd.comp contDiff_snd))).contMDiff.contMDiffOn
        fun q hq => mapsTo_narrow_bandRect (hL q.1).1 (hL q.1).2 hq.2
    · exact IsLinkParam.comp_narrow hP (hL u).1 (hL u).2
  set H : ℝ → ℝ → ℝ := fun u z => (1 - τ u) * z + τ u * h z
  have hH : IsPairHeights (v : Sbar) F q₁.1 q₂.1 q₁.2 q₂.2 (fun _ => 1)
      (fun u => 1 / 4 * L u) (fun _ => -1) (fun u => 1 / 4 * L u) H := by
    refine ⟨?_, fun u _ z => ?_, fun u _ s hs => ?_, fun u _ s hs => ?_, fun u _ k p hp hpv => ?_⟩
    · exact ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
        contDiff_snd).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
          (hh.comp contDiff_snd))
    · have hd : HasDerivAt (H u) ((1 - τ u) * 1 + τ u * deriv h z) z :=
        ((hasDerivAt_id z).const_mul _).add ((hh.differentiable (by simp) z).hasDerivAt.const_mul _)
      rw [hd.deriv]
      rcases (hτ u).1.eq_or_lt with e0 | e0
      · rw [← e0]; norm_num
      · nlinarith [mul_pos e0 (hhd z), (hτ u).2]
    · simp only [H, L, hup s hs]; ring
    · simp only [H, L, hdown s hs]; ring
    · rcases (hS u).2.2.2 k p hp hpv with e1 | e1 | hlt
      · exact Or.inl e1
      · exact Or.inr (Or.inl e1)
      · exact Or.inr (Or.inr (hlt.trans_le (by simp only [H]; nlinarith [(hτ u).1])))
  obtain ⟨K', hK'⟩ := hF.exists_resolvesTo hH hb hχ v.2 he
  have h0 := hK' 0 (Or.inl rfl)
  have h1 := hK' 1 (Or.inr rfl)
  have e0 : H 0 = id := by funext z; simp [H, τ]
  have e1 : H 1 = h := by funext z; simp [H, τ]
  have s0 : F 0 = a := by funext j p; simp [F, L, τ]
  have s1 : bandSystemSet c (F 1) = bandSystemSet c b := by
    simp only [bandSystemSet, arcBandSet]
    congr 1
    refine iUnion_congr fun j => image_congr fun p hp => ?_
    rw [hb' j p hp]
    simp [F, L, τ]
  rw [e0, s0] at h0
  rw [e1, s1] at h1
  rwa [h0.unique hK] at h1

/-- **Top triples of isotopic links.**  If the links `Lp` and `Lp'` of two top triples at one
puncture are isotopic, the resolutions of both are those of one link in an axis ball and in this
ball after some full turns of its upper part. -/
theorem exists_twist_of_mk_eq (hV : V.Finite) (v : V)
    {φ φ' : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ} {Lp Ll Lr Lp' Ll' Lr' : Link V}
    (hT : IsPunctureBall o V v φ ∧
      Lp.1 ∩ φ '' standardBall = φ '' (punctureStrands ∩ standardBall) ∧
      Ll.1 ∩ φ '' standardBall = φ '' (punctureResolution 1 ∩ standardBall) ∧
      Lr.1 ∩ φ '' standardBall = φ '' (punctureResolution (-1) ∩ standardBall) ∧
      Lp.1 \ φ '' standardBall = Ll.1 \ φ '' standardBall ∧
      Lp.1 \ φ '' standardBall = Lr.1 \ φ '' standardBall)
    (htop : IsTop (v : Sbar) φ Lp)
    (hT' : IsPunctureBall o V v φ' ∧
      Lp'.1 ∩ φ' '' standardBall = φ' '' (punctureStrands ∩ standardBall) ∧
      Ll'.1 ∩ φ' '' standardBall = φ' '' (punctureResolution 1 ∩ standardBall) ∧
      Lr'.1 ∩ φ' '' standardBall = φ' '' (punctureResolution (-1) ∩ standardBall) ∧
      Lp'.1 \ φ' '' standardBall = Ll'.1 \ φ' '' standardBall ∧
      Lp'.1 \ φ' '' standardBall = Lr'.1 \ φ' '' standardBall)
    (htop' : IsTop (v : Sbar) φ' Lp') (h : LinkClass.mk Lp = LinkClass.mk Lp') :
    ∃ (ψ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (k : ℤ) (L₀ X Y X' Y' : Link V),
      IsAxisTriple o (v : Sbar) ψ L₀ X Y ∧ IsAxisTriple o (v : Sbar) (ψ ∘ twist k) L₀ X' Y' ∧
      IsTop (v : Sbar) ψ L₀ ∧ IsTop (v : Sbar) (ψ ∘ twist k) L₀ ∧
      LinkClass.mk L₀ = LinkClass.mk Lp ∧ LinkClass.mk X = LinkClass.mk Ll ∧
      LinkClass.mk Y = LinkClass.mk Lr ∧ LinkClass.mk X' = LinkClass.mk Ll' ∧
      LinkClass.mk Y' = LinkClass.mk Lr' := by
  classical
  obtain ⟨H⟩ := Holes.nonempty hV
  have hχ : IsEndChart V (H.chart v) (v : Sbar) := H.isEndChart v
  obtain ⟨σ, r, hr, hbase⟩ := exists_isBaseBall o hχ v.2
  obtain ⟨φ₀, hb⟩ := hbase r ⟨hr, le_rfl⟩
  obtain ⟨hB, hL, hl, hr₀, hl', hr'⟩ := hT
  obtain ⟨hB', hL', hl₁, hr₁, hl₁', hr₁'⟩ := hT'
  obtain ⟨n, m, c₀, a₀, q₁, q₂, δ₀, A, hP₀, hmk₀, hN₀, hK₀, hK₀'⟩ :=
    exists_isNormalPair H v hb hB hL hl hr₀ hl' hr' htop
  obtain ⟨n', m', c₁, a₁, f₁, f₂, δ₁, A', hP₁, hmk₁, hN₁, hK₁, hK₁'⟩ :=
    exists_isNormalPair H v hb hB' hL' hl₁ hr₁ hl₁' hr₁' htop'
  obtain ⟨cf, af, hF, hF₀, hset₀, hset₁⟩ :=
    exists_isLinkFamily_of_mk_eq (hmk₀.trans (h.trans hmk₁.symm)) hP₀ rfl
  replace hset₀ : bandSystemSet (cf 0) (af 0) = bandSystemSet c₀ a₀ := hset₀
  replace hset₁ : bandSystemSet (cf 1) (af 1) = bandSystemSet c₁ a₁ := hset₁
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the two top ends of the second link in the parameters of the family
  obtain ⟨π, ρ, Φ, Ψ, -, -, -, hΨ, -, hba⟩ := hP₁.exists_reparam (hF.2 1 h1I) hset₁.symm
  obtain ⟨r₁, Ψ₁, hΨ₁, hΨ₁0, hr₁e⟩ := exists_end_reparam hΨ hba f₁
  obtain ⟨r₂, Ψ₂, hΨ₂, hΨ₂0, hr₂e⟩ := exists_end_reparam hΨ hba f₂
  have hrne : r₁.1 ≠ r₂.1 ∨ r₁.2 ≠ r₂.2 := by
    by_contra hh
    rw [not_or, not_not, not_not] at hh
    obtain rfl : r₁ = r₂ := Prod.ext hh.1 hh.2
    have hp : ((0 : ℝ), (1 : ℝ)) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, by norm_num, le_rfl⟩
    have htop1 : ∀ {Ψ' : ℝ × ℝ → ℝ × ℝ}, IsRectReparam Ψ' → (Ψ' (0, 0)).1 = 0 →
        Ψ' ((0 : ℝ), (1 : ℝ)) = ((0 : ℝ), (1 : ℝ)) := fun hΨ' h0 =>
      Prod.ext ((hΨ'.isEndEmbedding h0).fst_zero 1 (by norm_num))
        (hΨ'.snd_apply_side ⟨le_rfl, zero_le_one⟩).2
    have e := hr₁e _ hp
    rw [htop1 hΨ₁ hΨ₁0] at e
    have e' := hr₂e _ hp
    rw [htop1 hΨ₂ hΨ₂0] at e'
    have hu := hN₁.upper.height_zero (s := 1) (by norm_num)
    have hd := hN₁.lower.height_zero (s := 1) (by norm_num)
    simp only [comp_apply] at hu hd
    have := congrArg Prod.snd (e.symm.trans e')
    rw [hu, hd] at this
    norm_num at this
  obtain ⟨R, μ, hμ, hRc, hR, hR0, hR1, hR2⟩ :=
    exists_path_germs hrne hΨ₁ hΨ₁0 hΨ₂ hΨ₂0
  -- the family with both pairs straight at their time
  set G : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ := fun u j => af u j ∘ R u j
  have hG : IsSmoothBandDeformation ((𝓡 2).prod 𝓘(ℝ, ℝ)) cf G :=
    ⟨hF.1.1, fun j => (hF.1.2 j).comp
      (contDiffOn_fst.prodMk (hRc j)).contMDiffOn fun x hx => ⟨trivial, (hR x.1 j).mapsTo hx.2⟩⟩
  have hGP : ∀ u ∈ Icc (0 : ℝ) 1, IsLinkParam V (cf u) (G u) ∧
      bandSystemSet (cf u) (G u) = bandSystemSet (cf u) (af u) := fun u hu => by
    simpa using (hF.2 u hu).comp_reparam bijective_id bijective_id
      (fun _ => isAnnulusReparam_id) (hR u)
  have hG0 : ∀ j, ∀ p ∈ bandRect, G 0 j p = a₀ j p := fun j p hp => by
    simp only [G, comp_apply, hR0]
    exact hF₀ j hp
  have hsG0 : bandSystemSet (cf 0) (G 0) = bandSystemSet c₀ a₀ := (hGP 0 h0I).2.trans hset₀
  have hsG1 : bandSystemSet (cf 1) (G 1) = bandSystemSet c₁ a₁ := (hGP 1 h1I).2.trans hset₁
  have hM₀ : IsNormalPair (v : Sbar) (H.chart v) σ r (min δ₀ 1) A (G 0) q₁ q₂ := by
    simpa using hN₀.transfer (ν := 1) (d := 1) (r₁ := q₁) (r₂ := q₂) hχ v.2 hP₀
      (hGP 0 h0I).1 hsG0 ⟨one_pos, le_rfl⟩ one_pos
      (fun p hp _ => by rw [one_mul]; exact hG0 _ _ (mapsTo_endFlip _ hp))
      fun p hp _ => by rw [one_mul]; exact hG0 _ _ (mapsTo_endFlip _ hp)
  have hspd : ∀ p ∈ bandRect, ((μ * p.1, p.2) : ℝ × ℝ) ∈ bandRect := fun p hp =>
    ⟨⟨mul_nonneg hμ.1.le hp.1.1, (mul_le_of_le_one_left hp.1.1 hμ.2).trans hp.1.2⟩, hp.2⟩
  have hM₁ : IsNormalPair (v : Sbar) (H.chart v) σ r (min δ₁ (1 / 16)) (μ * A') (G 1) r₁ r₂ :=
    hN₁.transfer hχ v.2 hP₁ (hGP 1 h1I).1 hsG1 hμ (by norm_num)
      (fun p hp hd => by simp only [G, comp_apply, hR1 p hp hd]; exact hr₁e _ (hspd p hp))
      fun p hp hd => by simp only [G, comp_apply, hR2 p hp hd]; exact hr₂e _ (hspd p hp)
  obtain ⟨hq₁, hq₂⟩ :=
    (hM₀.isTopEnds.of_family hV hG (fun u hu => (hGP u hu).1) h1I).unique hM₁.isTopEnds
  rw [hq₁, hq₂] at hM₁
  -- straight ends at all times
  let χ' : Sbar → OpenPartialHomeomorph Sbar ℂ := fun x =>
    if hx : x ∈ V then H.chart ⟨x, hx⟩ else H.chart v
  have hχ' : ∀ x ∈ V, IsEndChart V (χ' x) x := fun x hx => by
    simpa only [χ', dif_pos hx] using H.isEndChart ⟨x, hx⟩
  have hχv : χ' v = H.chart v := by simp [χ']
  obtain ⟨a', δ, l, ζ, μf, w, hδ, hl, hd', hlk, -, hsm, hst, hnar, -⟩ :=
    exists_straightFamily_on {q₁, q₂} hG (fun u hu => (hGP u hu).1) hχ'
      (fun τ hτ j e => endPoint_eq_of_finite hV hG (fun u hu => (hGP u hu).1) hτ j e)
      (ε := 1) one_pos
  have hhas : ∀ {u d B : ℝ}, IsNormalPair (v : Sbar) (H.chart v) σ r d B (G u) q₁ q₂ →
      ∀ q ∈ ({q₁, q₂} : Finset (Fin m × Bool)), HasStraightEnd χ' (G u) q.1 q.2 := by
    intro u d B hN q hq
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact ⟨d, _, _, _, hN.length_le, by rw [hN.isTopEnds.endPoint_upper, hχv]; exact hN.upper⟩
    · obtain rfl := Finset.mem_singleton.1 hq
      exact ⟨d, _, _, _, hN.length_le, by rw [hN.isTopEnds.endPoint_lower, hχv]; exact hN.lower⟩
  have hn₀ := hnar 0 (Or.inl rfl) (hhas hM₀)
  have hn₁ := hnar 1 (Or.inr rfl) (hhas hM₁)
  obtain ⟨hu₀, hd₀, ht₀, -⟩ := isTopEnds_narrow hχ hM₀ (hGP 0 h0I).1 hl.1 hl.2 hn₀
  obtain ⟨hu₁, hd₁, -, -⟩ := isTopEnds_narrow hχ hM₁ (hGP 1 h1I).1 hl.1 hl.2 hn₁
  have hst₁ : ∀ u, IsStraightEnd (H.chart v) (a' u q₁.1 ∘ endFlip q₁.2) δ (ζ u q₁.1 q₁.2)
      (μf u q₁.1 q₁.2) (w u q₁.1 q₁.2) := fun u => by
    simpa only [hM₀.isTopEnds.endPoint_upper, hχv] using hst u q₁ (by simp)
  have hst₂ : ∀ u, IsStraightEnd (H.chart v) (a' u q₂.1 ∘ endFlip q₂.2) δ (ζ u q₂.1 q₂.2)
      (μf u q₂.1 q₂.2) (w u q₂.1 q₂.2) := fun u => by
    simpa only [hM₀.isTopEnds.endPoint_lower, hχv] using hst u q₂ (by simp)
  obtain ⟨hz₁, hm₁, hw₁⟩ := (hst₁ 0).data_unique hu₀
  obtain ⟨hz₂, hm₂, hw₂⟩ := (hst₂ 0).data_unique hd₀
  obtain ⟨hz₁', hm₁', hw₁'⟩ := (hst₁ 1).data_unique hu₁
  obtain ⟨hz₂', hm₂', hw₂'⟩ := (hst₂ 1).data_unique hd₁
  have hA : 0 < A := hM₀.speed_pos
  have hA' : 0 < μ * A' := hM₁.speed_pos
  obtain ⟨θ₁, A₁, k₁, hθ₁, hA₁, hA₁p, hθ₁0, hθ₁1, hA₁0, hA₁1, hζ₁⟩ :=
    exists_polar hb.abs_sign hb.radius_pos (s := -1) (by simp) (hsm q₁.1 q₁.2).1
      (fun u => (hst₁ u).2.1) hA hA' (by rw [hz₁]; push_cast; ring)
      (by rw [hz₁']; push_cast; ring)
  obtain ⟨θ₂, A₂, k₂, hθ₂, hA₂, hA₂p, hθ₂0, hθ₂1, hA₂0, hA₂1, hζ₂⟩ :=
    exists_polar hb.abs_sign hb.radius_pos (s := 1) (by simp) (hsm q₂.1 q₂.2).1
      (fun u => (hst₂ u).2.1) hA hA' (by rw [hz₂]; push_cast; ring)
      (by rw [hz₂']; push_cast; ring)
  have hne : q₁.1 ≠ q₂.1 ∨ q₁.2 ≠ q₂.2 := by
    by_contra hh
    rw [not_or, not_not, not_not] at hh
    exact ht₀.lt.ne (by rw [hh.1, hh.2])
  have hlink : ∀ u, IsLinkParam V (cf (Real.smoothTransition u)) (a' u) := fun u => (hlk u).choose
  have hP : IsTopPair V (H.chart v) σ r δ (fun u => cf (Real.smoothTransition u)) a' q₁.1 q₂.1
      q₁.2 q₂.2 θ₁ A₁ (fun u => μf u q₁.1 q₁.2) (fun u => w u q₁.1 q₁.2) θ₂ A₂
      (fun u => μf u q₂.1 q₂.2) (fun u => w u q₂.1 q₂.2) := by
    refine ⟨hd', fun u _ => hlink u, hne, ⟨hθ₁, hA₁⟩, ⟨hθ₂, hA₂⟩, fun u => ⟨hA₁p u, hA₂p u⟩,
      fun u _ => ?_, fun u _ => ?_⟩
    · have := hst₁ u
      rw [hζ₁] at this
      convert this using 2
      push_cast
      ring
    · have := hst₂ u
      rw [hζ₂, one_mul] at this
      exact this
  obtain ⟨Hh, hH, hbot⟩ := exists_isPairHeights hV v.2 hd' (fun u _ => hlink u)
    (fun u hu => ht₀.of_family hV hd' (fun u _ => hlink u) hu) (hsm q₁.1 q₁.2).2.1
    (hsm q₁.1 q₁.2).2.2 (hsm q₂.1 q₂.2).2.1 (hsm q₂.1 q₂.2).2.2
    (fun u _ => ⟨(hst₁ u).2.2.1, fun s hs => (hst₁ u).height_zero hs⟩)
    fun u _ => ⟨(hst₂ u).2.2.1, fun s hs => (hst₂ u).height_zero hs⟩
  have hHc : ∀ u, ContDiff ℝ ∞ (Hh u) := fun u =>
    hH.contDiff.comp (contDiff_const.prodMk contDiff_id)
  -- the classes at the first and at the last time
  have hclass : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → Real.smoothTransition u = u →
      ∀ {d B : ℝ}, IsNormalPair (v : Sbar) (H.chart v) σ r d B (G u) q₁ q₂ →
      (∀ j, ∀ p ∈ bandRect, a' u j p = G u j (p.1, l * p.2)) →
      μf u q₁.1 q₁.2 = 1 → w u q₁.1 q₁.2 = 1 / 4 * l →
      μf u q₂.1 q₂.2 = -1 → w u q₂.1 q₂.2 = 1 / 4 * l →
      ∀ {e : ℝ} {K : LinkClass V}, |e| = 1 →
      ResolvesTo (sideBall φ₀ r 0 B 0 B id) (bandSystemSet (cf u) (G u)) e K →
      ResolvesTo (sideBall φ₀ r 0 B 0 B (Hh u))
        (bandSystemSet (cf (Real.smoothTransition u)) (a' u)) e K := by
    intro u hu hτ d B hN hn e₁ e₂ e₃ e₄ e K he hK
    rw [hτ]
    refine ResolvesTo.narrow hb hχ hN (hGP u hu).1 hne hl.1 hl.2 hn (hHc u) (hH.deriv_pos u hu)
      (fun s hs => ?_) (fun s hs => ?_) ?_ he hK
    · simpa only [e₁, e₂] using hH.upper_eq u hu s hs
    · simpa only [e₃, e₄] using hH.lower_eq u hu s hs
    · have := hbot u hu
      rw [e₃, e₄] at this
      linarith [hl.2]
  have hs₀ : Real.smoothTransition 0 = 0 := Real.smoothTransition.zero
  have hs₁ : Real.smoothTransition 1 = 1 := Real.smoothTransition.one
  have hl0 := hclass h0I hs₀ hM₀ hn₀ hm₁ hw₁ hm₂ hw₂ (e := 1) (by norm_num) (hsG0 ▸ hK₀)
  have hr0 := hclass h0I hs₀ hM₀ hn₀ hm₁ hw₁ hm₂ hw₂ (e := -1) (by norm_num) (hsG0 ▸ hK₀')
  have hl1 := hclass h1I hs₁ hM₁ hn₁ hm₁' hw₁' hm₂' hw₂' (e := 1) (by norm_num)
    (hsG1 ▸ hK₁.mul_speed hμ.1)
  have hr1 := hclass h1I hs₁ hM₁ hn₁ hm₁' hw₁' hm₂' hw₂' (e := -1) (by norm_num)
    (hsG1 ▸ hK₁'.mul_speed hμ.1)
  -- in turned coordinates the last angles vanish
  have hP' := hP.add_turns (-k₁) (-k₂)
  have hback : ∀ (e : ℝ) (K : LinkClass V), |e| = 1 →
      ResolvesTo (sideBall φ₀ r 0 (μ * A') 0 (μ * A') (Hh 1))
        (bandSystemSet (cf (Real.smoothTransition 1)) (a' 1)) e K →
      ResolvesTo (sideBall φ₀ r (θ₁ 0 + ((-k₁ : ℤ) : ℝ) * (2 * Real.pi)) (A₁ 0)
        (θ₂ 0 + ((-k₂ : ℤ) : ℝ) * (2 * Real.pi)) (A₂ 0) (Hh 0))
        (bandSystemSet (cf (Real.smoothTransition 0)) (a' 0)) e K := by
    intro e K he hK
    obtain ⟨K', hK'⟩ := hP'.exists_resolvesTo hH hb hχ v.2 he
    have h1 := hK' 1 (Or.inr rfl)
    simp only [hθ₁1, hθ₂1, hA₁1, hA₂1, Int.cast_neg, neg_mul, add_neg_cancel] at h1
    exact hK.unique h1 ▸ hK' 0 (Or.inl rfl)
  set L₀ : Link V := linkOf (hlink 0)
  have hmkL : LinkClass.mk L₀ = LinkClass.mk Lp := by
    obtain ⟨h', e⟩ := hlk 0
    refine (e.trans (congrArg LinkClass.mk (Subtype.ext ?_))).trans hmk₀
    change bandSystemSet (cf (Real.smoothTransition 0)) (G (Real.smoothTransition 0)) = _
    rw [hs₀]
    exact hsG0
  have hfwd : ∀ (e : ℝ) (K : LinkClass V), ResolvesTo (sideBall φ₀ r 0 A 0 A (Hh 0)) L₀.1 e K →
      ResolvesTo (sideBall φ₀ r (θ₁ 0) (A₁ 0) (θ₂ 0) (A₂ 0) (Hh 0)) L₀.1 e K := fun e K hK => by
    rwa [hθ₁0, hθ₂0, hA₁0, hA₂0]
  obtain ⟨γ, ⟨X, Y, hX, hXtop, hXe, hYe⟩, X', Y', hX', hXtop', hXe', hYe'⟩ :=
    ((hP.eventually_exists_isAxisTriple hH hb hχ v.2 L₀ rfl (hfwd 1 _ hl0) (hfwd (-1) _ hr0)).and
      (hP'.eventually_exists_isAxisTriple hH hb hχ v.2 L₀ rfl (hback 1 _ (by norm_num) hl1)
        (hback (-1) _ (by norm_num) hr1))).exists
  have hball : sideBall φ₀ r (θ₁ 0 + ((-k₁ : ℤ) : ℝ) * (2 * Real.pi)) (A₁ 0)
      (θ₂ 0 + ((-k₂ : ℤ) : ℝ) * (2 * Real.pi)) (A₂ 0) (Hh 0) γ =
      sideBall φ₀ r (θ₁ 0) (A₁ 0) (θ₂ 0) (A₂ 0) (Hh 0) γ ∘ twist (k₂ - k₁) := by
    rw [sideBall_comp_twist, ← sideBall_add_turns φ₀ (θ₁ 0 + _) _ _ _ _ _ k₂]
    congr 1 <;> push_cast <;> ring
  rw [hball] at hX' hXtop'
  exact ⟨_, k₂ - k₁, L₀, X, Y, X', Y', hX, hX', hXtop, hXtop', hmkL, hXe, hYe, hXe', hYe'⟩

end Skein.RogerYang.Quantum
