/-
Every function with compact support on a symplectic submanifold has one Hamiltonian isotopy.
-/
import Canon.Lemmas.Bordism.Higher.TangentField
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.AmbientHamiltonian
import Canon.Lemmas.Symplectic.HamiltonianIsotopy

/-!
# Existence of Hamiltonian isotopies

The Hamiltonian vector field of a function with compact support on a symplectic submanifold is
tangent to the submanifold and vanishes outside a compact subset, so its flow keeps the submanifold.
The submanifold need not be closed in the vector space.

## Main results

* `EmbeddedKahler.mem_of_hasDerivAt`: solutions stay in the submanifold.
* `EmbeddedKahler.exists_isHamiltonianFlow_iff`: existence and uniqueness.
-/

open Filter Function Set Topology
open scoped ContDiff

namespace EmbeddedKahler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Y : Set E}

/-- A local equation of a submanifold is constant along its tangent vectors. -/
theorem fderiv_eq_zero_of_mem_tangent {y v : E} {c : ℕ} {F : E → Fin c → ℝ} (hy : y ∈ Y)
    (hF : HigherBord.IsLocalEquation Y y F) (hv : v ∈ tangent Y y) : fderiv ℝ F y v = 0 := by
  have h : tangent Y y ≤ LinearMap.ker (fderiv ℝ F y).toLinearMap := by
    refine Submodule.span_le.2 fun w hw => ?_
    obtain ⟨hs, -, U, hU, hyU, hYU⟩ := id hF
    have h0 : ∀ z ∈ Y, z ∈ U → F z = 0 := fun z hz hzU =>
      ((Set.ext_iff.1 hYU z).1 ⟨hz, hzU⟩).1
    refine (hs.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt.unique_on
      ((hasFDerivWithinAt_const (0 : Fin c → ℝ) y Y).congr_of_eventuallyEq ?_ (h0 y hy hyU)) hw
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hyU)] using h0
  exact h hv

section Solution

variable [FiniteDimensional ℝ E] {d : ℕ} (hY : HigherBord.IsSubmanifold d Y) {Z : ℝ × E → E}
  {γ : ℝ → E} {t₀ : ℝ}
include hY

/-- A solution of a tangent field that meets the submanifold stays in it for a short time. -/
private theorem eventually_mem_right (hZ : ContDiff ℝ ∞ Z)
    (ht : ∀ s, ∀ y ∈ Y, Z (s, y) ∈ tangent Y y)
    (hγ : ∀ t, HasDerivAt γ (Z (t, γ t)) t) (h0 : γ t₀ ∈ Y) : ∀ᶠ t in 𝓝[≥] t₀, γ t ∈ Y := by
  -- the field `(1, Z)` is tangent to the product of the submanifold with the line
  have key : ∀ p ∈ (univ ×ˢ Y : Set (ℝ × E)), ∃ (c : ℕ) (F : ℝ × E → Fin c → ℝ),
      HigherBord.IsLocalEquation (univ ×ˢ Y) p F ∧ fderiv ℝ F p (1, Z p) = 0 := by
    rintro ⟨s, y⟩ ⟨-, hy⟩
    obtain ⟨c, F, -, hF⟩ := hY y hy
    have hd : ∀ v, fderiv ℝ (fun p : ℝ × E => F p.2) (s, y) v = fderiv ℝ F y v.2 := fun v =>
      congrArg (fun f => f v) (((hF.1.differentiable (by simp) y).hasFDerivAt.comp (s, y)
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (s, y)))).fderiv)
    refine ⟨c, fun p => F p.2, ⟨hF.1.comp contDiff_snd, fun a => ?_, ?_⟩, ?_⟩
    · obtain ⟨v, hv⟩ := hF.2.1 a
      exact ⟨(0, v), (hd _).trans hv⟩
    · obtain ⟨U, hU, hyU, hYU⟩ := hF.2.2
      refine ⟨univ ×ˢ U, isOpen_univ.prod hU, ⟨trivial, hyU⟩, Set.ext fun p => ?_⟩
      have h := Set.ext_iff.1 hYU p.2
      simpa using h
    · rw [hd]
      exact fderiv_eq_zero_of_mem_tangent hy hF (ht s y hy)
  obtain ⟨c, F, hF, -⟩ := key (t₀, γ t₀) ⟨trivial, h0⟩
  have h := HigherBord.IsLocalEquation.eventually_mem_of_hasDerivAt (γ := fun t => (t, γ t))
    (X := fun p => (1, Z p)) hF ⟨trivial, h0⟩
    (contDiffAt_const.prodMk (hZ.of_le (by simp)).contDiffAt) (.of_forall fun p hp => by
      obtain ⟨c, F, hF, h⟩ := key p hp
      exact hF.isTangent hp h) (.of_forall fun t => (hasDerivAt_id t).prodMk (hγ t))
  exact h.mono fun t ht => ht.2

/-- A solution of a tangent field that meets the submanifold stays in it for a short time, in both
directions. -/
private theorem eventually_mem_both (hZ : ContDiff ℝ ∞ Z)
    (ht : ∀ s, ∀ y ∈ Y, Z (s, y) ∈ tangent Y y)
    (hγ : ∀ t, HasDerivAt γ (Z (t, γ t)) t) (h0 : γ t₀ ∈ Y) : ∀ᶠ t in 𝓝 t₀, γ t ∈ Y := by
  rw [← nhdsLE_sup_nhdsGE, eventually_sup]
  refine ⟨?_, eventually_mem_right hY hZ ht hγ h0⟩
  have h := eventually_mem_right hY (Z := fun p => -Z (-p.1, p.2)) (γ := fun t => γ (-t))
    (t₀ := -t₀) (hZ.comp (contDiff_fst.neg.prodMk contDiff_snd)).neg
    (fun s y hy => neg_mem (ht _ y hy)) (fun t => by
      simpa [Function.comp_def] using (hγ (-t)).scomp t (hasDerivAt_neg t)) (by simpa using h0)
  have h1 : Tendsto (fun t : ℝ => -t) (𝓝[≤] t₀) (𝓝[≥] (-t₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto t₀).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun t ht => mem_Ici.2 (neg_le_neg ht)⟩
  simpa using h1.eventually h

/-- **Solutions stay in the submanifold** if the field is tangent to it and vanishes on it outside a
compact subset. -/
theorem mem_of_hasDerivAt (hZ : ContDiff ℝ ∞ Z) (ht : ∀ s, ∀ y ∈ Y, Z (s, y) ∈ tangent Y y)
    {K : Set E} (hK : IsCompact K) (hKY : K ⊆ Y)
    (hZK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Y, y ∉ K → Z (s, y) = 0)
    (hγ : ∀ t, HasDerivAt γ (Z (t, γ t)) t) (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (h0 : γ t₀ ∈ Y) :
    ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Y := by
  by_cases h : ∃ t₁ ∈ Icc (0 : ℝ) 1, γ t₁ ∈ Y ∧ γ t₁ ∉ K
  · -- a solution that leaves the compact subset is constant
    obtain ⟨t₁, ht₁, h1, h1K⟩ := h
    intro t ht'
    rw [eqOn_of_isSolution_of_eq isOpen_univ hZ.contDiffOn (f := γ) (g := fun _ => γ t₁)
      (fun s _ => ⟨trivial, (hγ s).hasDerivWithinAt⟩) (fun s hs => ⟨trivial, by
        rw [hZK s hs _ h1 h1K]
        exact hasDerivWithinAt_const ..⟩) ht₁ rfl ht']
    exact h1
  · push Not at h
    have hc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
    have h1 : IsClopen {t : Icc (0 : ℝ) 1 | γ t ∈ Y} := by
      refine ⟨?_, isOpen_iff_mem_nhds.2 fun t h => ?_⟩
      · have h2 : {t : Icc (0 : ℝ) 1 | γ t ∈ Y} = {t : Icc (0 : ℝ) 1 | γ t ∈ K} :=
          Set.ext fun t => ⟨fun h' => h t t.2 h', fun h' => hKY h'⟩
        rw [h2]
        exact hK.isClosed.preimage (hc.comp continuous_subtype_val)
      · exact continuous_subtype_val.continuousAt.eventually (eventually_mem_both hY hZ ht hγ h)
    exact fun t ht' => Set.eq_univ_iff_forall.1 (h1.eq_univ ⟨⟨t₀, ht₀⟩, h0⟩) ⟨t, ht'⟩

end Solution

/-- **Existence and uniqueness of Hamiltonian isotopies.**  A smooth time-dependent function `H`
with compact support on a symplectic submanifold `Y` has a Hamiltonian isotopy `Φ`, and the others
are the families that agree with `Φ` on `Y` for the times in `[0, 1]`. -/
theorem exists_isHamiltonianFlow_iff (hY : IsSymplecticSubmanifold Y) {H : ℝ → E → ℝ}
    (hH : ContDiffOn ℝ ∞ (uncurry H) (univ ×ˢ Y)) (hc : HasCompactlySupportedPath Y H) :
    ∃ Φ : ℝ → E → E, ∀ Φ' : ℝ → E → E,
      IsHamiltonianFlow Y H Φ' ↔ ∀ s ∈ Icc (0 : ℝ) 1, EqOn (Φ' s) (Φ s) Y := by
  have := hY.finiteDimensional
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  obtain ⟨d, hd⟩ := hY.exists_isSubmanifold
  obtain ⟨K, hKY, hK, hHK⟩ := id hc
  obtain ⟨W, X, hW, hYW, hX, hXH⟩ := exists_hamiltonianField hY hH
  obtain ⟨χ, hχ, hχc, hχW, hχ1⟩ := SeidelSmith.exists_cutoff hW hK (hKY.trans hYW)
  have hZ := contDiff_smul_snd hW hχ hχW hX
  have hX0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Y, y ∉ K → X (s, y) = 0 := fun s hs y hy hyK => by
    refine hY.nondegenerate y hy _ (hXH s y hy).1 fun w hw => ?_
    rw [(hXH s y hy).2 w hw, fderivWithin_eq_of_mem_tangent
      ((hasFDerivWithinAt_const (0 : ℝ) y Y).congr_of_eventuallyEq ?_ (hHK s hs y hy hyK)) hw]
    · rfl
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hyK)] using hHK s hs
  have hXZ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Y, χ y • X (s, y) = X (s, y) := fun s hs y hy => by
    by_cases hyK : y ∈ K
    · rw [hχ1.self_of_nhdsSet y hyK, one_smul]
    · rw [hX0 s hs y hy hyK, smul_zero]
  obtain ⟨Θ, -, hΘ0, hΘd, hΘt⟩ := SeidelSmith.exists_evolution hZ hχc.isCompact fun s y hy => by
    simp [image_eq_zero_of_notMem_tsupport hy]
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Y, ∀ t ∈ Icc (0 : ℝ) 1, Θ s t y ∈ Y := fun s hs y hy =>
    mem_of_hasDerivAt hd hZ (fun s y hy => Submodule.smul_mem _ _ (hXH s y hy).1) hK hKY
      (fun s hs y hy hyK => by simp [hX0 s hs y hy hyK]) (hΘd s · y) hs (by rwa [hΘ0])
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hd' : ∀ y ∈ Y, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r => Θ 0 r y) (X (s, Θ 0 s y)) (Icc 0 1) s := fun y hy s hs => by
    have h := (hΘd 0 s y).hasDerivWithinAt (s := Icc 0 1)
    rwa [hXZ s hs _ (hm 0 h01 y hy s hs)] at h
  refine ⟨Θ 0, fun Φ => ⟨fun h s hs y hy => ?_, fun h => ?_⟩⟩
  · refine eqOn_of_isSolution_of_eq hW hX (f := fun r => Φ r y) (g := fun r => Θ 0 r y)
      (fun r hr => ?_) (fun r hr => ⟨hYW (hm 0 h01 y hy r hr), hd' y hy r hr⟩) h01
      ((h.map_zero y hy).trans (hΘ0 0 y).symm) hs
    obtain ⟨V, hV, hVd, hVw⟩ := h.exists_velocity y hy r hr
    have hr' := (h.bijOn r hr).mapsTo hy
    have hVX : V = X (r, Φ r y) := by
      refine sub_eq_zero.1 (hY.nondegenerate _ hr' _ (sub_mem hV (hXH r _ hr').1) fun w hw => ?_)
      have h1 := (hVw w hw).trans ((hXH r _ hr').2 w hw).symm
      simpa [symplecticForm, inner_sub_left, sub_eq_zero] using h1
    exact ⟨hYW hr', hVX ▸ hVd⟩
  · refine ⟨⟨hY, hH, fun y hy => (h 0 h01 hy).trans (hΘ0 0 y), fun s hs => (h s hs).bijOn_iff.2
      (InvOn.bijOn (f' := Θ s 0) ⟨fun y _ => (hΘt 0 s 0 y).trans (hΘ0 0 y), fun y _ =>
        (hΘt s 0 s y).trans (hΘ0 s y)⟩ (fun y hy => hm 0 h01 y hy s hs) fun y hy =>
          hm s hs y hy 0 h01), fun y hy s hs => ?_⟩, hc⟩
    rw [h s hs hy]
    exact ⟨X (s, Θ 0 s y), (hXH s _ (hm 0 h01 y hy s hs)).1,
      (hd' y hy s hs).congr (fun r hr => h r hr hy) (h s hs hy),
      (hXH s _ (hm 0 h01 y hy s hs)).2⟩

end EmbeddedKahler
