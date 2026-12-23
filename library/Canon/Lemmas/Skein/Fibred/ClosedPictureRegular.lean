/-
Regular shadows of a core system and general position of a closed picture of the shadows.
-/
import Canon.Lemmas.Skein.Fibred.ChartChange
import Canon.Lemmas.Skein.Fibred.Crossings
import Canon.Lemmas.Skein.Fibred.GeneralPosition
import Canon.Lemmas.Skein.Fibred.LocalFamily
import Canon.Lemmas.Reidemeister.GenericOpen
import Canon.Lemmas.Diagram.PlaneDet

/-!
# Regular shadows and closed pictures

Let `(e, ψ)` be a fibre chart of `p : M → F` and `c` a system of curves of `M`.  A *closed
picture* of the shadows of `c` over a part `U` of the plane of the chart is a system `σ` of plane
curves of period `2π` with `σ i (2π s) = e (p (c i s))` at all parameters whose shadow lies over
`U`.  This file translates between the regularity of the shadows
(`Skein.Fibred.IsRegularOver`) and the general position of the closed picture
(`Reidemeister.IsGenericOn`), so that the lemmas on closed plane curves apply to shadows in a
fibre chart.

## Main results

* `Skein.Fibred.isRegularOver_of_isGenericOn`: if the closed picture is in general position at
  the parameters with values in the open set `U`, the shadows are regular over `U`.
* `Skein.Fibred.isGenericOn_of_isRegularOver`: if the shadows are regular over `Q`, and the
  closed picture agrees outside a smaller set `V` with a picture in general position, the closed
  picture is in general position at the parameters with shadow in `Q`.
* `Skein.Fibred.IsRegularOver.congr_of_eventuallyEq`, `Skein.Fibred.IsRegularOver.union`:
  regularity depends only on the germs of the curves, and holds over unions.
* `Skein.Fibred.IsLocalCoreFamily.eventuallyEq_closedPicture`,
  `Skein.Fibred.IsLocalCoreFamily.isGenericOn_closedPicture`: the closed picture of a family of
  core systems which moves only over a disc of the chart is static away from the disc, and in
  general position where the shadows are regular.
-/

open scoped Manifold ContDiff Topology

open Set Filter

noncomputable section

namespace Skein.Fibred

open Diagram (planeDet)

/-- Two parameter points of closed curves of period `2π`, written as `2π s` and `2π s'`, are
the same point exactly if the parameters `s` and `s'` differ by an integer. -/
theorem sameParam_two_pi_mul_iff {ι : Type*} {i j : ι} {s s' : ℝ} :
    Reidemeister.SameParam (2 * Real.pi) i j (2 * Real.pi * s) (2 * Real.pi * s') ↔
      i = j ∧ ∃ k : ℤ, s' = s + k := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨rfl, k, hk⟩
    refine ⟨rfl, -k, ?_⟩
    have h1 : (s - s' - k) * (2 * Real.pi) = 0 := by linarith
    have h2 : s - s' - k = 0 := (mul_eq_zero.1 h1).resolve_right hpi
    push_cast
    linarith
  · rintro ⟨rfl, k, rfl⟩
    exact ⟨rfl, -k, by push_cast; ring⟩

/-- If a plane curve `σ`, with its parameter rescaled by `2π`, agrees near `s` with the plane
curve `f`, the velocity of `f` at `s` is `2π` times the velocity of `σ`. -/
theorem deriv_shadow_eq_of_eventually_eq {f σ : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (h : ∀ᶠ s' in 𝓝 s, σ (2 * Real.pi * s') = f s') :
    deriv f s = (2 * Real.pi) • deriv σ (2 * Real.pi * s) := by
  have h1 : f =ᶠ[𝓝 s] fun s' => σ (2 * Real.pi * s') := by
    filter_upwards [h] with s' hs' using hs'.symm
  rw [h1.deriv_eq]
  exact deriv_comp_mul_left (2 * Real.pi) σ s

/-- The determinant of two plane vectors multiplied by the same number. -/
theorem planeDet_smul_smul_self (a : ℝ) (v w : EuclideanSpace ℝ (Fin 2)) :
    planeDet (a • v) (a • w) = a * a * planeDet v w := by
  simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ}

/-- The image of an open set of the plane under the inverse of the base chart of a fibre chart
is open. -/
theorem IsFibreChart.isOpen_symm_image (h : IsFibreChart o p e ψ)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) : IsOpen (e.symm '' U) := by
  have h1 : e.symm '' U = e.source ∩ e ⁻¹' U := by
    ext y
    rw [h.mem_symm_image_iff]
    rfl
  rw [h1]
  exact e.isOpen_inter_preimage hU

/-- **General position of a closed picture gives regular shadows.**  Let `σ` be a system of
plane curves with `σ i (2π s) = e (p (c i s))` at all parameters of the core system `c` whose
shadow lies over the open set `U` of the plane of a fibre chart.  If `σ` is in general position
at the parameters with values in `U`, the shadows of `c` are regular over `U`. -/
theorem isRegularOver_of_isGenericOn (hp : IsFibred o p) (hψ : IsFibreChart o p e ψ)
    {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) {σ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hσ : ∀ i s, p (c i s) ∈ e.symm '' U → σ i (2 * Real.pi * s) = e (p (c i s)))
    (hgen : Reidemeister.IsGenericOn (2 * Real.pi) σ fun i => {τ | σ i τ ∈ U}) :
    IsRegularOver o p c (e.symm '' U) := by
  have hopen := hψ.isOpen_symm_image hU
  have hcont : ∀ i, Continuous fun s => p (c i s) := fun i => hp.continuous_comp_core hc i
  have hnear : ∀ i s, p (c i s) ∈ e.symm '' U →
      ∀ᶠ s' in 𝓝 s, σ i (2 * Real.pi * s') = e (p (c i s')) := by
    intro i s hs
    filter_upwards [(hcont i).continuousAt.preimage_mem_nhds (hopen.mem_nhds hs)] with s' hs'
    exact hσ i s' hs'
  have hmem : ∀ i s, p (c i s) ∈ e.symm '' U → σ i (2 * Real.pi * s) ∈ U := by
    intro i s hs
    rw [hσ i s hs]
    exact (hψ.mem_symm_image_iff.1 hs).2
  have hsrc : ∀ i s, p (c i s) ∈ e.symm '' U → p (c i s) ∈ e.source := fun i s hs =>
    (hψ.mem_symm_image_iff.1 hs).1
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  refine isRegularOver_of_exists_isFibreChart hc (fun i s hs => ⟨e, ψ, hψ, hsrc i s hs, ?_⟩)
    (fun i j s s' hs hij hne => ⟨e, ψ, hψ, hsrc i s hs, ?_⟩) (fun i j k s s' s'' hs hij hjk => ?_)
  · rw [deriv_shadow_eq_of_eventually_eq (f := fun s => e (p (c i s))) (hnear i s hs)]
    exact smul_ne_zero hpi (hgen.deriv_ne_zero i _ (hmem i s hs))
  · have hs' : p (c j s') ∈ e.symm '' U := hij ▸ hs
    rw [deriv_shadow_eq_of_eventually_eq (f := fun s => e (p (c i s))) (hnear i s hs),
      deriv_shadow_eq_of_eventually_eq (f := fun s => e (p (c j s))) (hnear j s' hs')]
    apply Diagram.linearIndependent_of_planeDet_ne_zero
    rw [planeDet_smul_smul_self]
    refine mul_ne_zero (mul_ne_zero hpi hpi) (hgen.transversal i j _ (hmem i s hs) _
      (hmem j s' hs') ?_ fun h => hne (sameParam_two_pi_mul_iff.1 h))
    rw [hσ i s hs, hσ j s' hs', hij]
  · have hs' : p (c j s') ∈ e.symm '' U := hij ▸ hs
    have hs'' : p (c k s'') ∈ e.symm '' U := hjk ▸ hs'
    have h1 : σ i (2 * Real.pi * s) = σ j (2 * Real.pi * s') := by
      rw [hσ i s hs, hσ j s' hs', hij]
    have h2 : σ j (2 * Real.pi * s') = σ k (2 * Real.pi * s'') := by
      rw [hσ j s' hs', hσ k s'' hs'', hjk]
    rcases hgen.no_triple i j k _ (hmem i s hs) _ (hmem j s' hs') _ (hmem k s'' hs'') h1 h2
      with h | h | h
    · exact Or.inl (sameParam_two_pi_mul_iff.1 h)
    · exact Or.inr (Or.inl (sameParam_two_pi_mul_iff.1 h))
    · exact Or.inr (Or.inr (sameParam_two_pi_mul_iff.1 h))

/-- **Regular shadows give general position of a closed picture.**  Let `σ` be a system of plane
curves with `σ i (2π s) = e (p (c i s))` at all parameters of the curves `c` whose shadow lies
over the open set `U` of the plane of a fibre chart, and with values outside the subset `V` of
`U` at all other parameters.  Let `σ` agree, near every parameter whose shadow does not lie over
`V`, with a system `σ₀` which is in general position on sets `R₀ i` containing these parameters.
If the shadows of `c` are regular over `Q`, then `σ` is in general position at the parameters
`τ` with the shadow of `c i (τ / 2π)` in `Q`. -/
theorem isGenericOn_of_isRegularOver (hψ : IsFibreChart o p e ψ) {c : Fin n → ℝ → M}
    (hcont : ∀ i, Continuous fun s => p (c i s))
    {σ σ₀ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {U V : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hVU : V ⊆ U)
    (hσ : ∀ i s, p (c i s) ∈ e.symm '' U → σ i (2 * Real.pi * s) = e (p (c i s)))
    (hout : ∀ i s, p (c i s) ∉ e.symm '' U → σ i (2 * Real.pi * s) ∉ V) {R₀ : Fin n → Set ℝ}
    (hσ₀ : ∀ i s, p (c i s) ∉ e.symm '' V →
      σ i =ᶠ[𝓝 (2 * Real.pi * s)] σ₀ i ∧ 2 * Real.pi * s ∈ R₀ i)
    (hgen₀ : Reidemeister.IsGenericOn (2 * Real.pi) σ₀ R₀) {Q : Set F}
    (hreg : IsRegularOver o p c Q) :
    Reidemeister.IsGenericOn (2 * Real.pi) σ
      fun i => {τ | p (c i (τ / (2 * Real.pi))) ∈ Q} := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hmul : ∀ τ : ℝ, 2 * Real.pi * (τ / (2 * Real.pi)) = τ := fun τ => mul_div_cancel₀ τ hpi
  have hopen := hψ.isOpen_symm_image hU
  -- the two kinds of parameters
  have hval : ∀ i τ, p (c i (τ / (2 * Real.pi))) ∈ e.symm '' U →
      σ i τ = e (p (c i (τ / (2 * Real.pi)))) := by
    intro i τ h
    have h1 := hσ i _ h
    rwa [hmul] at h1
  have hder : ∀ i τ, p (c i (τ / (2 * Real.pi))) ∈ e.symm '' U →
      deriv (fun s => e (p (c i s))) (τ / (2 * Real.pi)) = (2 * Real.pi) • deriv (σ i) τ := by
    intro i τ h
    have h1 : ∀ᶠ s' in 𝓝 (τ / (2 * Real.pi)), σ i (2 * Real.pi * s') = e (p (c i s')) := by
      filter_upwards [(hcont i).continuousAt.preimage_mem_nhds (hopen.mem_nhds h)] with s' hs'
      exact hσ i s' hs'
    have h2 := deriv_shadow_eq_of_eventually_eq (f := fun s => e (p (c i s))) h1
    rwa [hmul] at h2
  have hOut : ∀ i τ, p (c i (τ / (2 * Real.pi))) ∉ e.symm '' V →
      σ i =ᶠ[𝓝 τ] σ₀ i ∧ τ ∈ R₀ i := by
    intro i τ h
    have h1 := hσ₀ i _ h
    rwa [hmul] at h1
  have hnotV : ∀ i τ, p (c i (τ / (2 * Real.pi))) ∉ e.symm '' U → σ i τ ∉ V := by
    intro i τ h
    have h1 := hout i _ h
    rwa [hmul] at h1
  have hInV : ∀ i τ, σ i τ ∉ V → p (c i (τ / (2 * Real.pi))) ∉ e.symm '' V := by
    intro i τ h hV
    rw [hval i τ (image_mono hVU hV)] at h
    exact h (hψ.mem_symm_image_iff.1 hV).2
  -- a point with the same value as a point not over `U` is not over `V`
  have hpair : ∀ i j τ τ', σ i τ = σ j τ' → p (c i (τ / (2 * Real.pi))) ∉ e.symm '' U →
      p (c i (τ / (2 * Real.pi))) ∉ e.symm '' V ∧ p (c j (τ' / (2 * Real.pi))) ∉ e.symm '' V := by
    intro i j τ τ' heq h
    have h1 := hnotV i τ h
    exact ⟨hInV i τ h1, hInV j τ' (heq ▸ h1)⟩
  have hsrc : ∀ i τ, p (c i (τ / (2 * Real.pi))) ∈ e.symm '' U →
      p (c i (τ / (2 * Real.pi))) ∈ e.source := fun i τ h => (hψ.mem_symm_image_iff.1 h).1
  have hproj : ∀ i j τ τ', σ i τ = σ j τ' → p (c i (τ / (2 * Real.pi))) ∈ e.symm '' U →
      p (c j (τ' / (2 * Real.pi))) ∈ e.symm '' U →
      p (c i (τ / (2 * Real.pi))) = p (c j (τ' / (2 * Real.pi))) := by
    intro i j τ τ' heq h h'
    rw [hval i τ h, hval j τ' h'] at heq
    exact e.injOn (hsrc i τ h) (hsrc j τ' h') heq
  have hns : ∀ (i j : Fin n) (τ τ' : ℝ), ¬ Reidemeister.SameParam (2 * Real.pi) i j τ τ' →
      ¬ (i = j ∧ ∃ k : ℤ, τ' / (2 * Real.pi) = τ / (2 * Real.pi) + k) := by
    intro i j τ τ' h h'
    apply h
    have h1 := sameParam_two_pi_mul_iff.2 h'
    rwa [hmul, hmul] at h1
  refine ⟨fun i τ hτ => ?_, fun i j τ hτ τ' hτ' heq hsp => ?_,
    fun i j k τ hτ τ' hτ' τ'' hτ'' heq heq' => ?_⟩
  · by_cases hin : p (c i (τ / (2 * Real.pi))) ∈ e.symm '' U
    · have h1 := hreg.1 e ψ hψ i _ hτ (hsrc i τ hin)
      rw [hder i τ hin] at h1
      exact (smul_ne_zero_iff.1 h1).2
    · obtain ⟨h1, h2⟩ := hOut i τ fun h => hin (image_mono hVU h)
      rw [h1.deriv_eq]
      exact hgen₀.deriv_ne_zero i τ h2
  · by_cases hin : p (c i (τ / (2 * Real.pi))) ∈ e.symm '' U ∧
        p (c j (τ' / (2 * Real.pi))) ∈ e.symm '' U
    · obtain ⟨hi, hj⟩ := hin
      have h1 := Diagram.planeDet_ne_zero_of_linearIndependent
        (hreg.2.1 e ψ hψ i j _ _ hτ (hsrc i τ hi) (hproj i j τ τ' heq hi hj) (hns i j τ τ' hsp))
      rw [hder i τ hi, hder j τ' hj, planeDet_smul_smul_self] at h1
      exact right_ne_zero_of_mul h1
    · have h2 : p (c i (τ / (2 * Real.pi))) ∉ e.symm '' V ∧
          p (c j (τ' / (2 * Real.pi))) ∉ e.symm '' V := by
        by_cases hi : p (c i (τ / (2 * Real.pi))) ∈ e.symm '' U
        · exact (hpair j i τ' τ heq.symm fun hj => hin ⟨hi, hj⟩).symm
        · exact hpair i j τ τ' heq hi
      obtain ⟨h3, h4⟩ := hOut i τ h2.1
      obtain ⟨h5, h6⟩ := hOut j τ' h2.2
      rw [h3.deriv_eq, h5.deriv_eq]
      refine hgen₀.transversal i j τ h4 τ' h6 ?_ hsp
      rw [← h3.self_of_nhds, ← h5.self_of_nhds, heq]
  · by_cases hin : p (c i (τ / (2 * Real.pi))) ∈ e.symm '' U ∧
        p (c j (τ' / (2 * Real.pi))) ∈ e.symm '' U ∧ p (c k (τ'' / (2 * Real.pi))) ∈ e.symm '' U
    · obtain ⟨hi, hj, hk⟩ := hin
      have h1 := hreg.2.2 i j k _ _ _ hτ (hproj i j τ τ' heq hi hj) (hproj j k τ' τ'' heq' hj hk)
      have hconv : ∀ (i j : Fin n) (τ τ' : ℝ),
          (i = j ∧ ∃ m : ℤ, τ' / (2 * Real.pi) = τ / (2 * Real.pi) + m) →
          Reidemeister.SameParam (2 * Real.pi) i j τ τ' := by
        intro i j τ τ' h
        have h2 := sameParam_two_pi_mul_iff.2 h
        rwa [hmul, hmul] at h2
      rcases h1 with h | h | h
      · exact Or.inl (hconv _ _ _ _ h)
      · exact Or.inr (Or.inl (hconv _ _ _ _ h))
      · exact Or.inr (Or.inr (hconv _ _ _ _ h))
    · have h2 : p (c i (τ / (2 * Real.pi))) ∉ e.symm '' V ∧
          p (c j (τ' / (2 * Real.pi))) ∉ e.symm '' V ∧
          p (c k (τ'' / (2 * Real.pi))) ∉ e.symm '' V := by
        by_cases hi : p (c i (τ / (2 * Real.pi))) ∈ e.symm '' U
        · by_cases hj : p (c j (τ' / (2 * Real.pi))) ∈ e.symm '' U
          · have hk : p (c k (τ'' / (2 * Real.pi))) ∉ e.symm '' U := fun hk => hin ⟨hi, hj, hk⟩
            exact ⟨(hpair k i τ'' τ (heq.trans heq').symm hk).2,
              (hpair k j τ'' τ' heq'.symm hk).2, (hpair k j τ'' τ' heq'.symm hk).1⟩
          · exact ⟨(hpair j i τ' τ heq.symm hj).2, (hpair j i τ' τ heq.symm hj).1,
              (hpair j k τ' τ'' heq' hj).2⟩
        · exact ⟨(hpair i j τ τ' heq hi).1, (hpair i j τ τ' heq hi).2,
            (hpair i k τ τ'' (heq.trans heq') hi).2⟩
      obtain ⟨h3, h4⟩ := hOut i τ h2.1
      obtain ⟨h5, h6⟩ := hOut j τ' h2.2.1
      obtain ⟨h7, h8⟩ := hOut k τ'' h2.2.2
      refine hgen₀.no_triple i j k τ h4 τ' h6 τ'' h8 ?_ ?_
      · rw [← h3.self_of_nhds, ← h5.self_of_nhds, heq]
      · rw [← h5.self_of_nhds, ← h7.self_of_nhds, heq']

/-- Regularity of the shadows over a set depends only on the germs of the curves at the
parameters whose shadow lies in the set. -/
theorem IsRegularOver.congr_of_eventuallyEq {c c' : Fin n → ℝ → M} {Q : Set F}
    (h : IsRegularOver o p c' Q) (hcc : ∀ i s, p (c i s) ∈ Q → c i =ᶠ[𝓝 s] c' i) :
    IsRegularOver o p c Q := by
  have hv : ∀ i s, p (c i s) ∈ Q → c i s = c' i s := fun i s hs => (hcc i s hs).self_of_nhds
  have hd : ∀ (e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) i s, p (c i s) ∈ Q →
      deriv (fun s => e' (p (c i s))) s = deriv (fun s => e' (p (c' i s))) s := by
    intro e' i s hs
    have h1 : (fun s => e' (p (c i s))) =ᶠ[𝓝 s] fun s => e' (p (c' i s)) := by
      filter_upwards [hcc i s hs] with s' hs'
      rw [hs']
    exact h1.deriv_eq
  refine ⟨fun e' ψ' h' i s hQ hs => ?_, fun e' ψ' h' i j s s' hQ hs hij hne => ?_,
    fun i j k s s' s'' hQ hij hjk => ?_⟩
  · have hi := hv i s hQ
    rw [hd e' i s hQ]
    rw [hi] at hQ hs
    exact h.1 e' ψ' h' i s hQ hs
  · have hQ' : p (c j s') ∈ Q := hij ▸ hQ
    have hi := hv i s hQ
    have hj := hv j s' hQ'
    rw [hd e' i s hQ, hd e' j s' hQ']
    rw [hi, hj] at hij
    rw [hi] at hQ hs
    exact h.2.1 e' ψ' h' i j s s' hQ hs hij hne
  · have hQ' : p (c j s') ∈ Q := hij ▸ hQ
    have hQ'' : p (c k s'') ∈ Q := hjk ▸ hQ'
    have hi := hv i s hQ
    have hj := hv j s' hQ'
    have hk := hv k s'' hQ''
    rw [hi, hj] at hij
    rw [hj, hk] at hjk
    rw [hi] at hQ
    exact h.2.2 i j k s s' s'' hQ hij hjk

/-- Shadows which are regular over two sets are regular over their union. -/
theorem IsRegularOver.union {c : Fin n → ℝ → M} {Q Q' : Set F} (h : IsRegularOver o p c Q)
    (h' : IsRegularOver o p c Q') : IsRegularOver o p c (Q ∪ Q') :=
  ⟨fun e' ψ' hψ' i s hs => hs.elim (h.1 e' ψ' hψ' i s) (h'.1 e' ψ' hψ' i s),
    fun e' ψ' hψ' i j s s' hs => hs.elim (h.2.1 e' ψ' hψ' i j s s') (h'.2.1 e' ψ' hψ' i j s s'),
    fun i j k s s' s'' hs => hs.elim (h.2.2 i j k s s' s'') (h'.2.2 i j k s s' s'')⟩

/-! ### Closed pictures of a family which moves only over a disc -/

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- For a family of core systems which moves only over the disc of radius `r` of the chart, a
parameter whose shadow at some time does not lie over this disc is stationary. -/
theorem IsLocalCoreFamily.eq_zero_of_notMem {r : ℝ} {C : ℝ → Fin n → ℝ → M}
    (hloc : IsLocalCoreFamily p e r C) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {i : Fin n} {s : ℝ}
    (hs : p (C u i s) ∉ e.symm '' Metric.closedBall 0 r) :
    ∀ v ∈ Icc (0 : ℝ) 1, C v i s = C 0 i s := by
  rcases hloc i s with h | h
  · exact h
  · exact absurd (h u hu) hs

/-- **The closed picture is static away from the disc.**  Let the family `C` of core systems
move only over the disc of radius `r` of the chart, and let `K u` be closed pictures of the
shadows over the disc of a larger radius `ρ`, with values outside this disc at the other
parameters, which do not depend on `u` at the stationary parameters.  Near a parameter whose
shadow at the time `u` does not lie over the disc of radius `r`, the picture `K u` is the
picture `K 0`, and its value there lies outside the disc of radius `r`. -/
theorem IsLocalCoreFamily.eventuallyEq_closedPicture [T2Space F] (hp : IsFibred o p)
    (hψ : IsFibreChart o p e ψ) {r ρ : ℝ} {C : ℝ → Fin n → ℝ → M} (hC : IsCoreFamily I C)
    (hloc : IsLocalCoreFamily p e r C) (hρ : r < ρ)
    {K : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hK₁ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, p (C u i s) ∈ e.symm '' Metric.closedBall 0 ρ →
      K u i (2 * Real.pi * s) = e (p (C u i s)))
    (hK₂ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, p (C u i s) ∉ e.symm '' Metric.closedBall 0 ρ →
      ρ < ‖K u i (2 * Real.pi * s)‖)
    (hK₃ : ∀ i s, (∀ v ∈ Icc (0 : ℝ) 1, C v i s = C 0 i s) → ∀ u ∈ Icc (0 : ℝ) 1,
      K u i (2 * Real.pi * s) = K 0 i (2 * Real.pi * s))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {i : Fin n} {s : ℝ}
    (hs : p (C u i s) ∉ e.symm '' Metric.closedBall 0 r) :
    K u i =ᶠ[𝓝 (2 * Real.pi * s)] K 0 i ∧ r < ‖K 0 i (2 * Real.pi * s)‖ := by
  have hclosed : IsClosed (e.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) :=
    (hψ.isCompact_symm_image (isCompact_closedBall 0 r)).isClosed
  have hcont : Continuous fun s => p (C u i s) := hp.continuous_comp_core (hC.2 u hu) i
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  constructor
  · have hcont' : Continuous fun τ : ℝ => p (C u i (τ / (2 * Real.pi))) :=
      hcont.comp (continuous_id.div_const _)
    have hmem : {τ : ℝ | p (C u i (τ / (2 * Real.pi))) ∉ e.symm '' Metric.closedBall 0 r} ∈
        𝓝 (2 * Real.pi * s) := by
      refine (hclosed.isOpen_compl.preimage hcont').mem_nhds ?_
      show p (C u i (2 * Real.pi * s / (2 * Real.pi))) ∉ _
      rwa [mul_div_cancel_left₀ s hpi]
    filter_upwards [hmem] with τ hτ
    have h1 := hK₃ i (τ / (2 * Real.pi)) (hloc.eq_zero_of_notMem hu hτ) u hu
    rwa [mul_div_cancel₀ τ hpi] at h1
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hs0 : p (C 0 i s) ∉ e.symm '' Metric.closedBall 0 r := by
      rw [← hloc.eq_zero_of_notMem hu hs u hu]
      exact hs
    by_cases hin : p (C 0 i s) ∈ e.symm '' Metric.closedBall 0 ρ
    · rw [hK₁ 0 h0 i s hin]
      by_contra hle
      exact hs0 (hψ.mem_symm_image_iff.2 ⟨(hψ.mem_symm_image_iff.1 hin).1,
        mem_closedBall_zero_iff.2 (not_lt.1 hle)⟩)
    · exact hρ.trans (hK₂ 0 h0 i s hin)

/-- **Regular shadows of a local family give general position of its closed picture.**  Let the
family `C` of core systems move only over the disc of radius `r` of the chart, and let `K u` be
closed pictures of the shadows over the disc of a larger radius `ρ`, with values outside this
disc at the other parameters, independent of `u` at the stationary parameters, and with `K 0`
in general position at the parameters with values outside the disc of radius `r`.  If the
shadows at the time `u` are regular over `Q`, then `K u` is in general position at the
parameters `τ` with the shadow of `C u i (τ / 2π)` in `Q`. -/
theorem IsLocalCoreFamily.isGenericOn_closedPicture [T2Space F] (hp : IsFibred o p)
    (hψ : IsFibreChart o p e ψ) {r ρ : ℝ} {C : ℝ → Fin n → ℝ → M} (hC : IsCoreFamily I C)
    (hloc : IsLocalCoreFamily p e r C) (hρ : r < ρ)
    {K : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hK₁ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, p (C u i s) ∈ e.symm '' Metric.closedBall 0 ρ →
      K u i (2 * Real.pi * s) = e (p (C u i s)))
    (hK₂ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, p (C u i s) ∉ e.symm '' Metric.closedBall 0 ρ →
      ρ < ‖K u i (2 * Real.pi * s)‖)
    (hK₃ : ∀ i s, (∀ v ∈ Icc (0 : ℝ) 1, C v i s = C 0 i s) → ∀ u ∈ Icc (0 : ℝ) 1,
      K u i (2 * Real.pi * s) = K 0 i (2 * Real.pi * s))
    (hK₄ : Reidemeister.IsGenericOn (2 * Real.pi) (K 0) fun i => {t | r < ‖K 0 i t‖})
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {Q : Set F} (hreg : IsRegularOver o p (C u) Q) :
    Reidemeister.IsGenericOn (2 * Real.pi) (K u)
      fun i => {τ | p (C u i (τ / (2 * Real.pi))) ∈ Q} := by
  refine isGenericOn_of_isRegularOver hψ (fun i => hp.continuous_comp_core (hC.2 u hu) i)
    (U := Metric.ball 0 ρ) (V := Metric.closedBall 0 r) Metric.isOpen_ball
    (Metric.closedBall_subset_ball hρ) (fun i s hs => ?_) (fun i s hs hV => ?_)
    (fun i s hs => ?_) hK₄ hreg
  · exact hK₁ u hu i s (image_mono Metric.ball_subset_closedBall hs)
  · by_cases hin : p (C u i s) ∈ e.symm '' Metric.closedBall 0 ρ
    · rw [hK₁ u hu i s hin] at hV
      exact hs (hψ.mem_symm_image_iff.2 ⟨(hψ.mem_symm_image_iff.1 hin).1,
        Metric.closedBall_subset_ball hρ hV⟩)
    · have h1 := hK₂ u hu i s hin
      rw [mem_closedBall_zero_iff] at hV
      linarith
  · exact hloc.eventuallyEq_closedPicture hp hψ hC hρ hK₁ hK₂ hK₃ hu hs

end Skein.Fibred
