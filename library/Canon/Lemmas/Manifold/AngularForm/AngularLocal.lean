/-
The angular form in coordinates.
-/
import Canon.Lemmas.Manifold.AngularForm.Radial
import Canon.Lemmas.Manifold.AngularForm.ThomClosed

/-!
# The angular form in coordinates

Away from the normal space the Thom form of fields `A`, `σ` vanishes far out on the rays, so it can
be integrated along them.  The integrals from `r` on depend smoothly on everything, for every real
`r`, and the exterior derivative of the integral from `1` on is minus the Thom form.

## Main results

* `AngularForm.contDiffOn_polarLocal`: smoothness.
* `AngularForm.extDerivWithin_angularLocal`: the exterior derivative.
-/

open MeasureTheory Module Set Function Filter
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace AngularForm

variable {n N : ℕ}

/-- The time after which the Thom form vanishes on a ray. -/
def rayBound (ε : ℝ) {d : ℕ} (p : Jet d N × EuclideanSpace ℝ (Fin N)) : ℝ :=
  (ε + ‖rangeProj p.1.1 p.1.2.2.1‖) / ‖rangeProj p.1.1 p.2‖

/-- The data and the rays off the normal space. -/
def angularDomain (d N : ℕ) : Set (Jet d N × EuclideanSpace ℝ (Fin N)) :=
  thomDomain d N ∩ {p | rangeProj p.1.1 p.2 ≠ 0}

theorem continuousOn_rangeProj_apply {d : ℕ} :
    ContinuousOn (fun p : Jet d N × (EuclideanSpace ℝ (Fin N)) => rangeProj p.1.1 p.2)
        (thomDomain d N) := by
  have h1 : ContinuousOn (fun p : Jet d N × (EuclideanSpace ℝ (Fin N)) => p.1.1) (thomDomain d N) :=
      by fun_prop
  exact (contDiffOn_rangeProj.continuousOn.comp h1 fun _ hp => hp).clm_apply continuousOn_snd

theorem isOpen_angularDomain {d : ℕ} : IsOpen (angularDomain d N) :=
  continuousOn_rangeProj_apply.isOpen_inter_preimage isOpen_thomDomain isOpen_ne

theorem continuousOn_rayBound (ε : ℝ) {d : ℕ} :
    ContinuousOn (rayBound (N := N) (d := d) ε) (angularDomain d N) := by
  have h1 : ContinuousOn (fun p : Jet d N × (EuclideanSpace ℝ (Fin N)) => rangeProj p.1.1 p.1.2.2.1)
      (thomDomain d N) := by
    have h0 : ContinuousOn (fun p : Jet d N × (EuclideanSpace ℝ (Fin N)) => p.1.1) (thomDomain d N)
        := by fun_prop
    exact (contDiffOn_rangeProj.continuousOn.comp h0 fun _ hp => hp).clm_apply (by fun_prop)
  exact (continuousOn_const.add (h1.mono inter_subset_left).norm).div
    (continuousOn_rangeProj_apply.mono inter_subset_left).norm fun p hp => norm_ne_zero_iff.2 hp.2

/-- Far out on a ray off the normal space the Thom form vanishes. -/
theorem thomValue_smul_eq_zero {g : EuclideanSpace ℝ (Fin N) → ℝ} {ε : ℝ}
    (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε) {d : ℕ}
    {δ : Jet d N} {u : EuclideanSpace ℝ (Fin N)} (hp : (δ, u) ∈ angularDomain d N) {ρ : ℝ}
    (hρ : rayBound ε (δ, u) < |ρ|) : thomValue g δ (ρ • u) = 0 := by
  by_contra h
  have h1 := thomValue_ne_zero hε hp.1 h
  have hu : 0 < ‖rangeProj δ.1 u‖ := norm_pos_iff.2 hp.2
  rw [rayBound, div_lt_iff₀ hu] at hρ
  rw [map_smul] at h1
  have h2 := norm_le_insert' (ρ • rangeProj δ.1 u) (rangeProj δ.1 δ.2.2.1)
  rw [norm_smul, Real.norm_eq_abs] at h2
  simp only at hρ
  linarith

variable {g : EuclideanSpace ℝ (Fin N) → ℝ} {ε : ℝ} {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
  {A : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin N)} {σ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N)}

/-- The integral from `p.1` on along the rays, in coordinates. -/
def polarLocal (g : EuclideanSpace ℝ (Fin N) → ℝ) (S : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (A : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
    EuclideanSpace ℝ (Fin N))
    (σ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N))
        (p : ℝ × (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N))) :
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)) [⋀^Fin n]→L[ℝ] ℝ :=
  radialValue (thomValue g (jetField S A σ p.2.1)) p.1 p.2.2

/-- The domain of the angular form in coordinates. -/
def localDomain (S : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (A : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
    EuclideanSpace ℝ (Fin N)) :
    Set (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)) :=
  (S ×ˢ univ) ∩ {q | rangeProj (A q.1) q.2 ≠ 0}

/-- **Smoothness**, for every lower limit. -/
theorem contDiffOn_polarLocal (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε)
    (hu : UniqueDiffOn ℝ S) (hA : ContDiffOn ℝ ∞ A S) (hAi : ∀ z ∈ S, A z ∈ immersive)
    (hσ : ContDiffOn ℝ ∞ σ S) :
    ContDiffOn ℝ ∞ (polarLocal g S A σ) ((univ : Set ℝ) ×ˢ localDomain S A) := by
  have h := contDiffOn_radialValue (Y := Jet (n + 1) N) (E := (EuclideanSpace ℝ (Fin (n + 1))))
      (V := (EuclideanSpace ℝ (Fin N))) (n := n)
    (Φ := fun p => thomValue g p.1 p.2) (contDiffOn_thomValue hg hε) isOpen_angularDomain
    (fun p hp ρ => hp.1) (continuousOn_rayBound ε)
    (fun p hp ρ hρ => thomValue_smul_eq_zero hε hp (hρ.trans_le (le_abs_self ρ)))
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N))
      => jetField S A σ p.2.1)
      ((univ : Set ℝ) ×ˢ localDomain S A) :=
    ContDiffOn.comp (f := fun p : ℝ × (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)) =>
        p.2.1)
      (contDiffOn_jetField hu hA hAi hσ) (contDiff_fst.comp contDiff_snd).contDiffOn
      fun p hp => hp.2.1.1
  have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N))
      =>
      ((p.1, (jetField S A σ p.2.1, p.2.2)) : ℝ × (Jet (n + 1) N × EuclideanSpace ℝ (Fin N))))
      ((univ : Set ℝ) ×ˢ localDomain S A) :=
    contDiff_fst.contDiffOn.prodMk (h1.prodMk (contDiff_snd.comp contDiff_snd).contDiffOn)
  have h3 := ContDiffOn.comp (f := fun p : ℝ × (EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin N)) =>
      ((p.1, (jetField S A σ p.2.1, p.2.2)) : ℝ × (Jet (n + 1) N × EuclideanSpace ℝ (Fin N)))) h h2
    fun p hp => ⟨mem_univ _, hAi p.2.1 hp.2.1.1, hp.2.2⟩
  simp only [Function.comp_def] at h3
  exact h3

/-- The angular form in coordinates. -/
def angularLocal (g : EuclideanSpace ℝ (Fin N) → ℝ) (S : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (A : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
    EuclideanSpace ℝ (Fin N))
    (σ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N))
        (q : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)) :
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)) [⋀^Fin n]→L[ℝ] ℝ :=
  polarLocal g S A σ (1, q)

theorem contDiffOn_angularLocal (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε)
    (hu : UniqueDiffOn ℝ S) (hA : ContDiffOn ℝ ∞ A S) (hAi : ∀ z ∈ S, A z ∈ immersive)
    (hσ : ContDiffOn ℝ ∞ σ S) : ContDiffOn ℝ ∞ (angularLocal g S A σ) (localDomain S A) :=
  (contDiffOn_polarLocal hg hε hu hA hAi hσ).comp
    (f := fun q : EuclideanSpace ℝ (Fin (n + 1)) × (EuclideanSpace ℝ (Fin N)) => ((1 : ℝ), q))
        (contDiff_const.prodMk contDiff_id).contDiffOn
    fun _ hq => ⟨mem_univ _, hq⟩

/-- The domain is open in `S ×ˢ univ`. -/
theorem exists_isOpen_localDomain (hA : ContinuousOn A S) (hAi : ∀ z ∈ S, A z ∈ immersive) :
    ∃ V : Set (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)), IsOpen V ∧ localDomain S
        A = (S ×ˢ univ) ∩ V := by
  have h : ContinuousOn (fun q : EuclideanSpace ℝ (Fin (n + 1)) × (EuclideanSpace ℝ (Fin N)) =>
      rangeProj (A q.1) q.2) (S ×ˢ univ) :=
    ((contDiffOn_rangeProj.continuousOn.comp hA hAi).comp continuousOn_fst
      fun _ hq => hq.1).clm_apply continuousOn_snd
  obtain ⟨V, hV, hV'⟩ := continuousOn_iff'.1 h _ (isOpen_ne (x := (0 : EuclideanSpace ℝ (Fin N))))
  exact ⟨V, hV, by rw [localDomain, inter_comm, inter_comm _ V]; exact hV'⟩

/-- **The exterior derivative, up to the boundary.** -/
theorem extDerivWithin_angularLocal (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε)
    (hu : UniqueDiffOn ℝ S) (hS : S ⊆ closure (interior S)) (hA : ContDiffOn ℝ ∞ A S)
    (hAi : ∀ z ∈ S, A z ∈ immersive) (hσ : ContDiffOn ℝ ∞ σ S)
        {q : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)}
    (hq : q ∈ localDomain S A) :
    extDerivWithin (angularLocal g S A σ) (localDomain S A) q = -thomLocal g S A σ q := by
  obtain ⟨V, hV, hK⟩ := exists_isOpen_localDomain hA.continuousOn hAi
  set K := localDomain S A with hKdef
  have hKu : UniqueDiffOn ℝ K := by
    rw [hK]
    exact (hu.prod uniqueDiffOn_univ).inter hV
  have hc1 : ContinuousOn (extDerivWithin (angularLocal g S A σ) K) K :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ
        (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)) ℝ).continuous
      |>.comp_continuousOn ((contDiffOn_angularLocal hg hε hu hA hAi hσ).continuousOn_fderivWithin
        hKu (by simp))
  have hc2 : ContinuousOn (thomLocal g S A σ) K :=
    (contDiffOn_thomLocal hg hε hu hA hAi hσ).continuousOn.mono inter_subset_left
  set W := interior S
  set O : Set (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)) := (W ×ˢ univ) ∩ V
  have hOo : IsOpen O := (isOpen_interior.prod isOpen_univ).inter hV
  have hOK : O ⊆ K := hK ▸ inter_subset_inter_left _ (prod_mono interior_subset subset_rfl)
  have hzero : ∀ p ∈ O,
      extDerivWithin (angularLocal g S A σ) K p + thomLocal g S A σ p = 0 := fun p hp => by
    have hKn : K ∈ 𝓝 p := mem_of_superset (hOo.mem_nhds hp) hOK
    have hjet : ∀ z ∈ W, jetField S A σ z = jetField W A σ z := fun z hz => by
      simp only [jetField, fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hz),
        fderivWithin_of_mem_nhds (show W ∈ 𝓝 z from isOpen_interior.mem_nhds hz)]
    have heq : angularLocal g S A σ =ᶠ[𝓝 p]
        fun p => radialValue (fun u => thomLocal g W A σ (p.1, u)) 1 p.2 := by
      filter_upwards [hOo.mem_nhds hp] with p' hp'
      rw [angularLocal, polarLocal, hjet _ hp'.1.1]
      rfl
    have hmem : ∀ p' ∈ O, (jetField W A σ p'.1, p'.2) ∈ angularDomain (n + 1) N := fun p' hp' =>
      ⟨hAi _ (hOK hp').1.1, (hOK hp').2⟩
    have hB : ContinuousOn (fun p' => rayBound ε (jetField W A σ p'.1, p'.2)) O :=
      (continuousOn_rayBound ε).comp
        (((contDiffOn_jetField isOpen_interior.uniqueDiffOn (hA.mono interior_subset)
          (fun z hz => hAi z (interior_subset hz)) (hσ.mono interior_subset)).continuousOn.comp
            continuousOn_fst fun _ h => h.1.1).prodMk continuousOn_snd) hmem
    have h := extDeriv_radialValue (Θ := thomLocal g W A σ) (U := O) (U' := W ×ˢ univ)
      (contDiffOn_thomLocal hg hε isOpen_interior.uniqueDiffOn (hA.mono interior_subset)
        (fun z hz => hAi z (interior_subset hz)) (hσ.mono interior_subset))
      hOo (isOpen_interior.prod isOpen_univ) (fun p' hp' ρ => ⟨hp'.1.1, mem_univ _⟩)
      (fun p' hp' => extDeriv_thomLocal_of_isOpen isOpen_interior (hA.mono interior_subset)
        (fun z hz => hAi z (interior_subset hz)) (hσ.mono interior_subset) hg hε hp'.1)
      hB (fun p' hp' ρ hρ => thomValue_smul_eq_zero hε (hmem p' hp')
        (hρ.trans_le (le_abs_self ρ))) hp
    rw [extDerivWithin, fderivWithin_of_mem_nhds hKn, ← extDeriv, heq.extDeriv_eq, h, thomLocal,
      thomLocal, hjet _ hp.1.1, neg_add_cancel]
  have hcl : q ∈ closure O := by
    have h1 : q ∈ V ∩ closure (W ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N)))) := by
      refine ⟨(hK ▸ hq : q ∈ (S ×ˢ univ) ∩ V).2, ?_⟩
      rw [closure_prod_eq, closure_univ]
      exact ⟨hS hq.1.1, mem_univ _⟩
    have h2 := hV.inter_closure h1
    rwa [inter_comm] at h2
  exact eq_neg_of_add_eq_zero_left
    (((hc1.add hc2) q hq |>.mono hOK).eq_const_of_mem_closure hcl hzero)

end AngularForm
