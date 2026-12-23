/-
Hamiltonian flows for a potential move submanifolds through exact ones.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.PotentialTaming
import Canon.Lemmas.Symplectic.HamiltonianIsotopy
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Basic

/-!
# Hamiltonian flows for a potential

On a compact subset of a symplectic submanifold a Hamiltonian flow for the form of a potential is
the restriction of a smooth flow of the whole space.  It moves a compact submanifold that is exact
for the potential through such submanifolds.

## Main results

* `KahlerPotential.IsSymplecticSubmanifold.exists_hamiltonianField`: the field of a function.
* `KahlerPotential.IsExactHamiltonianIsotopy.exists_field`: the velocity.
* `KahlerPotential.IsExactHamiltonianIsotopy.exists_eqOn_flow`: the flow of the whole space.
* `KahlerPotential.IsExactHamiltonianIsotopy.exists_isPotentialPath`: the path of submanifolds.
-/

open EmbeddedKahler Function Set SeidelSmith Topology
open scoped ContDiff

noncomputable section

namespace KahlerPotential

/-- **The Hamiltonian field.**  A smooth time-dependent function on a symplectic submanifold has a
Hamiltonian vector field for the form of the potential, which extends to a neighbourhood. -/
theorem IsSymplecticSubmanifold.exists_hamiltonianField {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {Φ : E → ℝ} {Y : Set E}
    (hY : KahlerPotential.IsSymplecticSubmanifold Φ Y) {H : ℝ → E → ℝ}
    (hH : ContDiffOn ℝ ∞ (uncurry H) (univ ×ˢ Y)) :
    ∃ (W : Set E) (X : ℝ × E → E), IsOpen W ∧ Y ⊆ W ∧ ContDiffOn ℝ ∞ X (univ ×ˢ W) ∧
      ∀ s, ∀ y ∈ Y, X (s, y) ∈ tangent Y y ∧
        ∀ w ∈ tangent Y y, kahlerForm Φ y (X (s, y)) w = fderivWithin ℝ (H s) Y y w := by
  have := hY.finiteDimensional
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  obtain ⟨d, hd⟩ := hY.exists_isSubmanifold
  have hD := (contDiff_potentialOneForm hY.contDiff).fderiv_right (m := ∞) (by simp)
  let Ω : E → E →L[ℝ] E →L[ℝ] ℝ := fun y =>
    fderiv ℝ (potentialOneForm Φ) y - (fderiv ℝ (potentialOneForm Φ) y).flip
  have hΩ : ContDiff ℝ ∞ Ω := contDiff_clm_apply_iff.2 fun v => contDiff_clm_apply_iff.2 fun w =>
    ((hD.clm_apply contDiff_const).clm_apply contDiff_const).sub
      ((hD.clm_apply contDiff_const).clm_apply contDiff_const)
  have hω : ∀ y v w, Ω y v w = kahlerForm Φ y v w := fun y v w =>
    (curl_potentialOneForm hY.contDiff).trans (kahlerForm_eq (contDiff_infty.1 hY.contDiff 2)).symm
  simpa only [hω] using exists_hamiltonianField_of_form hd hΩ (fun y hy v hv h0 =>
    hY.nondegenerate y hy v hv fun w hw => hω y v w ▸ h0 w hw) hH

namespace IsExactHamiltonianIsotopy

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Φ : E → ℝ} {Y L : Set E}
  {H : ℝ → E → ℝ} {Θ : ℝ → E → E} (h : IsExactHamiltonianIsotopy Φ Y H Θ)
include h

/-- **The velocity.**  The field of the function, which extends to a neighbourhood, is the velocity
of the flow. -/
theorem exists_field :
    ∃ (W : Set E) (X : ℝ × E → E), IsOpen W ∧ Y ⊆ W ∧ ContDiffOn ℝ ∞ X (univ ×ˢ W) ∧
      (∀ s, ∀ y ∈ Y, X (s, y) ∈ tangent Y y ∧
        ∀ w ∈ tangent Y y, kahlerForm Φ y (X (s, y)) w = fderivWithin ℝ (H s) Y y w) ∧
      ∀ y ∈ Y, ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun r => Θ r y) (X (s, Θ s y)) (Icc 0 1) s := by
  obtain ⟨W, X, hW, hYW, hX, hXH⟩ := h.isSymplecticSubmanifold.exists_hamiltonianField h.contDiffOn
  refine ⟨W, X, hW, hYW, hX, hXH, fun y hy s hs => ?_⟩
  obtain ⟨V, hV, hd, hw⟩ := h.exists_velocity y hy s hs
  have hy' := (h.bijOn s hs).mapsTo hy
  obtain ⟨h1, h2⟩ := hXH s _ hy'
  have h3 : V = X (s, Θ s y) := by
    refine sub_eq_zero.1 (h.isSymplecticSubmanifold.nondegenerate _ hy' _ (sub_mem hV h1)
      fun w hw' => ?_)
    have h4 : kahlerForm Φ (Θ s y) (V - X (s, Θ s y)) w =
        kahlerForm Φ (Θ s y) V w - kahlerForm Φ (Θ s y) (X (s, Θ s y)) w := by
      simp only [kahlerForm_eq (contDiff_infty.1 h.isSymplecticSubmanifold.contDiff 2), smul_sub,
        map_sub, sub_apply]
      ring
    rw [h4, h2 w hw', hw w hw', sub_self]
  rwa [← h3]

variable (hL : IsCompact L) (hLY : L ⊆ Y)
include hL hLY

/-- **The flow of the whole space.**  On a compact subset of the submanifold a Hamiltonian flow is
the restriction of a smooth evolution of the whole space. -/
theorem exists_eqOn_flow :
    ∃ Θ' : ℝ → ℝ → E → E, ContDiff ℝ ∞ (fun p : ℝ × ℝ × E => Θ' p.1 p.2.1 p.2.2) ∧
      (∀ s y, Θ' s s y = y) ∧ (∀ r s t y, Θ' s t (Θ' r s y) = Θ' r t y) ∧
      ∀ y ∈ L, ∀ s ∈ Icc (0 : ℝ) 1, Θ s y = Θ' 0 s y := by
  have := h.isSymplecticSubmanifold.finiteDimensional
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  obtain ⟨W, X, hW, hYW, hX, -, hd⟩ := h.exists_field
  exact exists_evolution_eqOn hW hYW hX h.map_zero h.bijOn hd hL hLY

/-- **The path of a Hamiltonian flow.**  A Hamiltonian flow moves a compact submanifold that is
exact for the potential through such submanifolds. -/
theorem exists_isPotentialPath {d : ℕ} (hd : HigherBord.IsSubmanifold d L) (he : IsExactFor Φ L) :
    ∃ f, IsPotentialPath d (fun _ => Y) (fun _ => Φ) L f ∧
      ∀ y ∈ L, ∀ s ∈ Icc (0 : ℝ) 1, f s y = Θ s y := by
  have := h.isSymplecticSubmanifold.finiteDimensional
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have hΦ := h.isSymplecticSubmanifold.contDiff
  obtain ⟨Θ', hΘ, hΘ0, hΘt, hΘ'⟩ := h.exists_eqOn_flow hL hLY
  have hs : ∀ s t, ContDiff ℝ ∞ (Θ' s t) := fun s t =>
    hΘ.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hinv : ∀ s t, LeftInverse (Θ' t s) (Θ' s t) := fun s t y => by rw [hΘt, hΘ0]
  have hB : ContDiff ℝ ∞ (uncurry (Θ' 0)) := hΘ.comp (contDiff_prodMk_right 0)
  refine ⟨Θ' 0, ⟨hL, hd, hB, fun y _ => hΘ0 0 y, fun r hr y hy => hΘ' y hy r hr ▸
    (h.bijOn r hr).mapsTo (hLY hy), fun r _ => (hinv 0 r).injective.injOn, fun r _ y _ v _ hv => ?_,
    ?_⟩, fun y hy s hs => (hΘ' y hy s hs).symm⟩
  · have h1 := fderiv_fderiv_of_leftInverse ((hs r 0).differentiable (by simp))
      ((hs 0 r).differentiable (by simp)) (hinv 0 r) y v
    exact h1.symm.trans ((congrArg _ hv).trans (_root_.map_zero _))
  obtain ⟨k₀, hk₀, hLk⟩ := he
  obtain ⟨e, hY⟩ := h.isSymplecticSubmanifold.exists_isSubmanifold
  obtain ⟨K, hK, hKH⟩ := exists_contDiff_eventuallyEq hY h.contDiffOn
    (K := uncurry (Θ' 0) '' Icc 0 1 ×ˢ L) ((isCompact_Icc.prod hL).image hB.continuous)
    (image_subset_iff.2 fun q hq => by
      rw [mem_preimage, uncurry, ← hΘ' q.2 hq.2 q.1 hq.1]
      exact (h.bijOn q.1 hq.1).mapsTo (hLY hq.2))
  have hα := contDiff_potentialOneForm hΦ
  have hBd := hB.differentiable (by simp)
  -- the velocity, and the function whose integral is the change of the primitive
  let X : ℝ × E → E := fun z => fderiv ℝ (uncurry (Θ' 0)) z (1, 0)
  have hX : ContDiff ℝ ∞ X := (hB.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  let g : ℝ × E → ℝ := fun z => potentialOneForm Φ (Θ' 0 z.1 z.2) (X z) + K z.1 (Θ' 0 z.1 z.2)
  have hg : ContDiff ℝ ∞ g := ((hα.comp hB).clm_apply hX).add (hK.comp (contDiff_fst.prodMk hB))
  have hI : ContDiff ℝ ∞ fun p : ℝ × E => ∫ t in (0 : ℝ)..1, p.1 * g (p.1 * t, p.2) :=
    contDiff_iff_contDiffAt.2 fun p => FurtherTheory.Faithful.contDiffAt_integral
      (f := fun z : (ℝ × E) × ℝ => z.1.1 * g (z.1.1 * z.2, z.1.2)) fun t _ =>
        ContDiff.contDiffAt (by fun_prop)
  refine ⟨fun r y => k₀ y + ∫ t in (0 : ℝ)..1, r * g (r * t, y), (hk₀.comp contDiff_snd).add hI,
    fun r hr y hy v hv => ?_⟩
  have hXd : ∀ s z, HasDerivAt (fun s => Θ' 0 s z) (X (s, z)) s := fun s z => by
    have hpath : HasDerivAt (fun r : ℝ => (r, z)) ((1 : ℝ), (0 : E)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s z)
    exact (hBd (s, z)).hasFDerivAt.comp_hasDerivAt s hpath
  have hDd : ∀ s, HasFDerivAt (Θ' 0 s) (fderiv ℝ (Θ' 0 s) y) y := fun s =>
    ((hs 0 s).differentiable (by simp) y).hasFDerivAt
  have hC : ∀ s ∈ Icc (0 : ℝ) 1,
      fderiv ℝ (potentialOneForm Φ) (Θ' 0 s y) (X (s, y)) (fderiv ℝ (Θ' 0 s) y v) =
        fderiv ℝ (potentialOneForm Φ) (Θ' 0 s y) (fderiv ℝ (Θ' 0 s) y v) (X (s, y)) +
          fderiv ℝ (K s) (Θ' 0 s y) (fderiv ℝ (Θ' 0 s) y v) := fun s hs' => by
    obtain ⟨V, -, hV, hw⟩ := h.exists_velocity y (hLY hy) s hs'
    have hVX : V = X (s, y) := (uniqueDiffOn_Icc zero_lt_one s hs').eq_deriv _ hV
      ((hXd s y).hasDerivWithinAt.congr (fun r hr => hΘ' y hy r hr) (hΘ' y hy s hs'))
    have h1 : fderiv ℝ (Θ' 0 s) y v ∈ tangent Y (Θ' 0 s y) :=
      FurtherTheory.SymplecticKhovanov.fderiv_mem_tangent (hDd s).differentiableAt
        (fun z hz => hΘ' z hz s hs' ▸ (h.bijOn s hs').mapsTo (hLY hz)) hv
    have h2 : ∀ᶠ z in 𝓝[Y] (Θ' 0 s y), H s z = K s z := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (hKH.filter_mono (nhds_le_nhdsSet (mem_image_of_mem (uncurry (Θ' 0))
          (mk_mem_prod hs' hy))))] with z hz hz'
      exact (hz' hz s).symm
    have h3 := fderivWithin_eq_of_mem_tangent ((((hK.comp (contDiff_prodMk_right s)).differentiable
      (by simp) (Θ' 0 s y)).hasFDerivAt.hasFDerivWithinAt (s := Y)).congr_of_eventuallyEq h2
        (h2.self_of_nhdsWithin (hΘ' y hy s hs' ▸ (h.bijOn s hs').mapsTo (hLY hy)))) h1
    rw [hΘ' y hy s hs', hVX] at hw
    have h4 := (curl_potentialOneForm hΦ).trans ((kahlerForm_eq (contDiff_infty.1 hΦ 2)).symm.trans
      ((hw _ h1).trans h3))
    exact sub_eq_iff_eq_add'.1 h4
  let u : E × ℝ → E × ℝ := fun q => (Θ' 0 (r * q.2) q.1, q.2)
  let η : E × ℝ → E × ℝ →L[ℝ] ℝ := fun q =>
    (potentialOneForm Φ (u q).1).comp (ContinuousLinearMap.fst ℝ E ℝ) +
      (r * K (r * q.2) (u q).1) • ContinuousLinearMap.snd ℝ E ℝ
  have hu₁ : ContDiff ℝ ∞ fun q : E × ℝ => Θ' 0 (r * q.2) q.1 :=
    hB.comp (by fun_prop : ContDiff ℝ ∞ fun q : E × ℝ => (r * q.2, q.1))
  have hu : ContDiff ℝ ∞ u := hu₁.prodMk contDiff_snd
  have hud := hu.differentiable (by simp)
  have hk : ContDiff ℝ ∞ fun q : E × ℝ => r * K (r * q.2) (u q).1 :=
    contDiff_const.mul (hK.comp ((contDiff_const.mul contDiff_snd).prodMk hu₁))
  have hη : ContDiff ℝ ∞ η := ((hα.comp hu₁).clm_comp contDiff_const).add (hk.smul contDiff_const)
  have hut : ∀ q t, fderiv ℝ u (q, t) (0, 1) = (r • X (r * t, q), 1) := fun q t => by
    have hpath : HasDerivAt (fun s : ℝ => (q, s)) ((0 : E), (1 : ℝ)) t :=
      (hasDerivAt_const t q).prodMk (hasDerivAt_id t)
    refine ((hud (q, t)).hasFDerivAt.comp_hasDerivAt t hpath).unique ?_
    have h1 := (hXd (r * t) q).scomp t ((hasDerivAt_id t).const_mul r)
    rw [mul_one] at h1
    exact h1.prodMk (hasDerivAt_id t)
  have huv : ∀ t, fderiv ℝ u (y, t) (v, 0) = (fderiv ℝ (Θ' 0 (r * t)) y v, 0) := fun t => by
    rw [FurtherTheory.Faithful.fderiv_left (hud _),
      ((hDd (r * t)).prodMk (hasFDerivAt_const t y)).fderiv]
    rfl
  have hηd : ∀ z a b τ, fderiv ℝ η z a (b, τ) =
      fderiv ℝ (potentialOneForm Φ) (u z).1 (fderiv ℝ u z a).1 b +
        fderiv ℝ (fun q : E × ℝ => r * K (r * q.2) (u q).1) z a * τ := fun z a b τ => by
    have h1 := (hη.differentiable (by simp) z).hasFDerivAt.clm_apply (hasFDerivAt_const (b, τ) z)
    have h2 : HasFDerivAt (fun q => η q (b, τ)) _ z :=
      (((hα.differentiable (by simp) _).hasFDerivAt.comp z (hud z).hasFDerivAt.fst).clm_apply
        (hasFDerivAt_const b z)).add ((hk.differentiable (by simp) z).hasFDerivAt.mul_const τ)
    have h3 := congrArg (fun T : E × ℝ →L[ℝ] ℝ => T a) (h1.unique h2)
    simpa [mul_comm τ] using h3
  have h1 := oneForm_sub_eq_fderiv_integral (p := y) (w := v)
    (fun _ _ => hη.contDiffAt) (fun _ _ => hu.contDiffAt) fun t ht => by
      have h2 : HasFDerivAt (fun q => r * K (r * t) (Θ' 0 (r * t) q)) _ y :=
        (((hK.comp (contDiff_prodMk_right (r * t))).differentiable (by simp) _).hasFDerivAt.comp y
          (hDd (r * t))).const_mul r
      have h3 := hC (r * t) ⟨mul_nonneg hr.1 ht.1, mul_le_one₀ hr.2 ht.1 ht.2⟩
      rw [huv, hut, hηd, hηd, huv, hut,
        FurtherTheory.Faithful.fderiv_left (hk.differentiable (by simp) (y, t)), h2.fderiv]
      simp only [map_smul, smul_apply, smul_eq_mul, mul_zero, add_zero, mul_one]
      exact (congrArg (r * ·) h3).trans (mul_add _ _ _)
  rw [huv, huv] at h1
  have h2 : (fun q => ∫ t in (0 : ℝ)..1, η (q, t) (fderiv ℝ u (q, t) (0, 1))) =
      fun q => ∫ t in (0 : ℝ)..1, r * g (r * t, q) := by
    ext q
    congr 1
    ext t
    rw [hut]
    simp [η, g, u]
    ring
  rw [h2] at h1
  have h3 : Differentiable ℝ fun q => ∫ t in (0 : ℝ)..1, r * g (r * t, q) :=
    (hI.comp (contDiff_prodMk_right r)).differentiable (by simp)
  rw [fderiv_fun_add (hk₀.differentiable (by simp) y) (h3 y), add_apply, ← hLk y hy v hv, ← h1]
  have h4 : ∀ t w, η (y, t) (w, 0) = potentialForm Φ (Θ' 0 (r * t) y) w := fun t w => by
    simp [η, u, potentialOneForm, potentialForm]
  rw [h4, h4, mul_one, mul_zero, show Θ' 0 0 = id from funext (hΘ0 0), fderiv_id]
  exact (add_sub_cancel _ _).symm

end IsExactHamiltonianIsotopy

end KahlerPotential
