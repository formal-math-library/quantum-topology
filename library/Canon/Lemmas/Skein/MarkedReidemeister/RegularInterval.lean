/-
Regular shadows of a family of core systems move by isotopies of the surface: marked shadows.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.ShadowMarks
import Canon.Lemmas.Skein.Fibred.ShadowReparam
import Canon.Lemmas.Skein.Fibred.ShadowExtension
import Canon.Lemmas.Skein.Fibred.LocalFamily
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.SmoothAmbientIsotopic
import Canon.Lemmas.PlaneIsotopy.Bijective
import Canon.Lemmas.PlaneIsotopy.Linearize
import Canon.Lemmas.Manifold.ChartImplant

/-!
# Marked shadows along an interval of regular shadows

Let `p : M → F` be a fibred map with a smooth section from an oriented three-manifold to a
surface, and `C u` a smooth family of core systems of `M` which moves only over a disc of the
base chart of a fibre chart.  If the shadows of the cores are regular at all times of an
interval `[a, b]`, every marked shadow of `C a` is carried by isotopies of the surface to a
marked shadow of `C b` (`Skein.Fibred.shadowStep_of_forall_isRegularOver`).

The proof is local in the time, as for the link diagrams of the shadows.  Near a time `u₀` the
cores are reparametrised so that the double points of the shadows stay at the same parameters
(`Skein.Fibred.exists_reparam_freezing`); the reparametrised shadows of the time `u`, as
functions on the shadows of the time `u₀`, extend to a smooth map of the plane of the chart
(`Skein.Fibred.exists_contDiff_extension_shadow`); cut off outside a larger disc, this map is
for `u` near `u₀` the end of an isotopy of the plane, which the chart implants in the surface
(`Skein.Fibred.exists_isotopy_of_extension`); and the marks of a marked shadow of the time `u₀`,
carried by the isotopy, are the marks of a marked shadow of the time `u`
(`Diagram.MarkedDiagram.IsMarkedShadow.of_family`).  The set of the times reached from the time
`a` by isotopies is therefore open and closed.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open Diagram

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}
  {o : Manifold.Orientation I M} {p : M → F} {s : F → M}

variable {C : ℝ → Fin n → ℝ → M} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- **A family of maps of the plane of a chart which moves the shadows gives isotopies of the
surface.**  Let `c` be curves of `M`, `c' u` a family of such curves, and `G` a smooth map of the
time and the plane of the base chart `e` of a fibre chart such that for the times `u` within `δ`
of `u₀` and the parameters whose shadow under `c` lies over the closed disc of radius `ρ + 1`:
the shadow of `c' u` lies in the domain of `e` and `G (u, e (p (c i s)))` is this shadow read in
`e`; at the time `u₀` it is the shadow of `c`; and at the parameters whose shadow under `c` lies
outside the closed disc of radius `ρ` the curves `c' u` agree with `c`.  Then for all times `u`
near `u₀` there is a smooth family of diffeomorphisms of the surface, starting at the identity,
whose member at the time `1` maps the shadow of each point of `c` to the shadow of the
corresponding point of `c' u`. -/
theorem exists_isotopy_of_extension [T2Space F] (hps : IsSectioned I J p s)
    (hψ : IsFibreChart o p e ψ) {c : Fin n → ℝ → M} {c' : ℝ → Fin n → ℝ → M} {ρ u₀ δ : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) {G : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hG : ContDiff ℝ ∞ G)
    (hsrc : ∀ u, |u - u₀| < δ → ∀ i s, p (c i s) ∈ e.symm '' Metric.closedBall 0 (ρ + 1) →
      p (c' u i s) ∈ e.source)
    (hGc : ∀ u, |u - u₀| < δ → ∀ i s, p (c i s) ∈ e.symm '' Metric.closedBall 0 (ρ + 1) →
      G (u, e (p (c i s))) = e (p (c' u i s)))
    (h0 : ∀ i s, c' u₀ i s = c i s)
    (hstat : ∀ u, |u - u₀| < δ → ∀ i s, p (c i s) ∉ e.symm '' Metric.closedBall 0 ρ →
      c' u i s = c i s) :
    ∃ δ' > 0, ∀ u, |u - u₀| < δ' → ∃ Ψ : ℝ → F ≃ₘ⟮J, J⟯ F,
      ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ (fun q : ℝ × F => Ψ q.1 q.2) ∧
      Ψ 0 = Diffeomorph.refl J F ∞ ∧ ∀ i s, Ψ 1 (p (c i s)) = p (c' u i s) := by
  -- a cut-off function equal to one on the disc of radius `ρ`, supported in that of radius `ρ + 1`
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨ρ, ρ + 1, hρ, by linarith⟩
  -- the displacement from the time `u₀` to the time `u`, cut off
  let Hd : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun q => χ q.2 • (G q - G (u₀, q.2))
  have hH : ContDiff ℝ ∞ Hd :=
    (χ.contDiff.comp contDiff_snd).smul (hG.sub (hG.comp (contDiff_const.prodMk contDiff_snd)))
  have hH0 : ∀ x, Hd (u₀, x) = 0 := fun x => by simp [Hd]
  have hHK : ∀ u x, x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (ρ + 1) →
      Hd (u, x) = 0 := by
    intro u x hx
    have h1 : χ x = 0 :=
      χ.zero_of_le_dist (le_of_lt (not_le.mp fun h => hx (Metric.mem_closedBall.mpr h)))
    simp [Hd, h1]
  obtain ⟨δ₁, hδ₁, hLip⟩ := SmoothPerturbation.exists_forall_lipschitzWith hH
    (isCompact_closedBall 0 (ρ + 1)) hHK hH0 (c := 1 / 2) (by norm_num)
  have hc : (1 / 2 : NNReal) < 1 := by norm_num
  refine ⟨min δ δ₁, lt_min hδ hδ₁, fun u hu => ?_⟩
  have huδ : |u - u₀| < δ := hu.trans_le (min_le_left _ _)
  have huδ₁ : |u - u₀| < δ₁ := hu.trans_le (min_le_right _ _)
  -- a smooth change of time from `u₀` to `u`
  let τ : ℝ → ℝ := fun t => u₀ + (u - u₀) * Real.smoothTransition t
  have hτ : ∀ t, |τ t - u₀| < δ₁ := by
    intro t
    have h1 : τ t - u₀ = (u - u₀) * Real.smoothTransition t := by simp [τ]
    rw [h1, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one t)).trans_lt huδ₁
  have hτsm : ContDiff ℝ ∞ τ :=
    contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
  have hτ0 : τ 0 = u₀ := by simp [τ, Real.smoothTransition.zero]
  have hτ1 : τ 1 = u := by simp [τ, Real.smoothTransition.one]
  have hdiff : ∀ t, Differentiable ℝ fun x => Hd (τ t, x) := fun t =>
    (hH.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  -- the isotopy `x ↦ x + Hd (τ t, x)` of the plane, implanted in the chart
  let h : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun q => q.2 + Hd (τ q.1, q.2)
  have hh : ContDiff ℝ ∞ h :=
    contDiff_snd.add (hH.comp ((hτsm.comp contDiff_fst).prodMk contDiff_snd))
  have hbij : ∀ t, Function.Bijective fun x => h (t, x) := fun t =>
    PlaneIsotopy.bijective_id_add_of_lipschitzWith hc (hLip (τ t) (hτ t))
  have hder : ∀ t x, ∃ f' : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun x => h (t, x))
        (f' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) x := fun t x =>
    PlaneIsotopy.exists_equiv_hasFDerivAt_id_add hc (hLip (τ t) (hτ t)) (hdiff t) x
  have hhs : ∀ t, ContDiff ℝ ∞ fun x => h (t, x) := fun t =>
    hh.comp (contDiff_const.prodMk contDiff_id)
  have htarget : ∀ x, x ∈ e.target := fun x => hψ.target_eq ▸ mem_univ x
  have hg : ∀ q, e (e.symm q) = q := fun q => e.right_inv (htarget q)
  have hrange : range e.symm = e.source := by
    rw [← image_univ, ← hψ.target_eq]
    exact e.symm_image_target_eq_source
  obtain ⟨Ψ, hΨsm, hΨ⟩ := Manifold.exists_diffeomorph_implant (I := J) (ψ := e.symm) (g := e)
    (hψ.contMDiff_symm hps.contMDiff_proj) (by rw [hrange]; exact e.open_source) hg
    (fun x hx => (hψ.contMDiffOn_chart hps).contMDiffAt
      (e.open_source.mem_nhds (hrange ▸ hx)))
    (isCompact_closedBall 0 (ρ + 1)) hh (fun t x hx => by
      show x + Hd (τ t, x) = x
      rw [hHK _ x hx, add_zero])
    (fun t => ⟨(Equiv.ofBijective _ (hbij t)).symm,
      PlaneIsotopy.contDiff_symm_of_bijective (hhs t) (hbij t) (hder t),
      (Equiv.ofBijective _ (hbij t)).symm_apply_apply,
      (Equiv.ofBijective _ (hbij t)).apply_symm_apply⟩)
  -- the diffeomorphisms read in the chart
  have hΨe : ∀ t, ∀ q ∈ e.source, Ψ t q ∈ e.source ∧ e (Ψ t q) = e q + Hd (τ t, e q) := by
    intro t q hq
    rw [hΨ, Manifold.implant_of_mem _ (hrange ▸ hq)]
    exact ⟨e.map_target (htarget _), hg _⟩
  have hΨout : ∀ t, ∀ q ∉ e.source, Ψ t q = q := fun t q hq => by
    rw [hΨ, Manifold.implant_of_notMem _ (hrange ▸ hq)]
  have hfix : ∀ t, ∀ q ∈ e.source, Hd (τ t, e q) = 0 → Ψ t q = q := by
    intro t q hq hq0
    obtain ⟨h1, h2⟩ := hΨe t q hq
    rw [hq0, add_zero] at h2
    exact e.injOn h1 hq h2
  refine ⟨Ψ, hΨsm, ?_, fun i s => ?_⟩
  · ext q
    show Ψ 0 q = q
    by_cases hq : q ∈ e.source
    · exact hfix 0 q hq (by rw [hτ0, hH0])
    · exact hΨout 0 q hq
  -- the values of `G` at the time `u₀`
  have hGu₀ : ∀ i s, p (c i s) ∈ e.symm '' Metric.closedBall 0 (ρ + 1) →
      G (u₀, e (p (c i s))) = e (p (c i s)) := by
    intro i s hs
    rw [hGc u₀ (by rw [sub_self, abs_zero]; exact hδ) i s hs, h0]
  by_cases hs : p (c i s) ∈ e.symm '' Metric.closedBall 0 ρ
  · -- over the disc of radius `ρ` the displacement is that of the shadows
    obtain ⟨x, hx, hxq⟩ := hs
    have hq : p (c i s) ∈ e.source := by rw [← hxq]; exact e.map_target (htarget x)
    have hex : e (p (c i s)) = x := by rw [← hxq]; exact e.right_inv (htarget x)
    have hs' : p (c i s) ∈ e.symm '' Metric.closedBall 0 (ρ + 1) :=
      ⟨x, Metric.closedBall_subset_closedBall (by linarith) hx, hxq⟩
    obtain ⟨h1, h2⟩ := hΨe 1 _ hq
    have hχ : χ (e (p (c i s))) = 1 := by rw [hex]; exact χ.one_of_mem_closedBall hx
    have h3 : Hd (τ 1, e (p (c i s))) = e (p (c' u i s)) - e (p (c i s)) := by
      rw [hτ1]
      show χ (e (p (c i s))) • (G (u, e (p (c i s))) - G (u₀, e (p (c i s)))) = _
      rw [hχ, one_smul, hGc u huδ i s hs', hGu₀ i s hs']
    rw [h3, add_sub_cancel] at h2
    exact e.injOn h1 (hsrc u huδ i s hs') h2
  · -- elsewhere the curves do not move and the diffeomorphism fixes their shadows
    rw [hstat u huδ i s hs]
    by_cases hq : p (c i s) ∈ e.source
    · refine hfix 1 _ hq ?_
      rw [hτ1]
      by_cases hx : e (p (c i s)) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (ρ + 1)
      · have hs' : p (c i s) ∈ e.symm '' Metric.closedBall 0 (ρ + 1) := ⟨_, hx, e.left_inv hq⟩
        have h1 : G (u, e (p (c i s))) = e (p (c i s)) := by
          rw [hGc u huδ i s hs', hstat u huδ i s hs]
        show χ (e (p (c i s))) • (G (u, e (p (c i s))) - G (u₀, e (p (c i s)))) = 0
        rw [h1, hGu₀ i s hs', sub_self, smul_zero]
      · exact hHK u _ hx
    · exact hΨout 1 _ hq

/-- The change of parameter of the circle of period `2π` given by a change of parameter of
period `1`. -/
theorem isCircleReparam_two_pi_mul {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hper : ∀ s, ρ (s + 1) = ρ s + 1) (hd : ∀ s, 0 < deriv ρ s) :
    IsCircleReparam fun t => 2 * Real.pi * ρ (t / (2 * Real.pi)) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  refine ⟨contDiff_const.mul (hρ.comp (contDiff_id.div_const _)), fun t => ?_, fun t => ?_⟩
  · show 2 * Real.pi * ρ ((t + 2 * Real.pi) / (2 * Real.pi)) =
      2 * Real.pi * ρ (t / (2 * Real.pi)) + 2 * Real.pi
    rw [add_div, div_self hpi.ne', hper]
    ring
  · have h1 : HasDerivAt (fun t : ℝ => t / (2 * Real.pi)) (1 / (2 * Real.pi)) t :=
      (hasDerivAt_id t).div_const _
    have h2 : HasDerivAt ρ (deriv ρ (t / (2 * Real.pi))) (t / (2 * Real.pi)) :=
      (hρ.differentiable (by simp) _).hasDerivAt
    have h3 := (h2.comp t h1).const_mul (2 * Real.pi)
    have h5 : deriv (fun t => 2 * Real.pi * ρ (t / (2 * Real.pi))) t =
        2 * Real.pi * (deriv ρ (t / (2 * Real.pi)) * (1 / (2 * Real.pi))) := h3.deriv
    have h4 : 2 * Real.pi * (deriv ρ (t / (2 * Real.pi)) * (1 / (2 * Real.pi))) =
        deriv ρ (t / (2 * Real.pi)) := by
      field_simp
    rw [h5, h4]
    exact hd _

/-- **Regular shadows move by isotopies, locally in time.**  Let the shadows of a smooth family
`C u` of core systems be regular at all times, and let the family move only over a disc of the
base chart of a fibre chart.  Then every time `u₀` has a neighbourhood of times `u` such that
every marked shadow of `C u₀` is carried by isotopies of the surface to a marked shadow of `C u`,
and every marked shadow of `C u` to a marked shadow of `C u₀`. -/
theorem exists_pos_forall_shadowStep [T2Space M] [T2Space F] [IsManifold J ∞ F] (hp : IsFibred o p)
    (hps : IsSectioned I J p s) (hψ : IsFibreChart o p e ψ)
    (hCsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => C q.1 i q.2)
    (hcore : ∀ u, IsCoreSystem I (C u)) (hreg : ∀ u, IsRegularOver o p (C u) univ) {r : ℝ}
    (hr : 0 ≤ r) (hloc : ∀ i s, (∀ u, C u i s = C 0 i s) ∨
      ∀ u, p (C u i s) ∈ e.symm '' Metric.closedBall 0 r) (u₀ : ℝ) :
    ∃ δ > 0, ∀ u, |u - u₀| < δ →
      ShadowStep o p J (C u₀) (C u) ∧ ShadowStep o p J (C u) (C u₀) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  obtain ⟨δA, hδA, ρ, hρsm, hρ0, hρper, hρd, hρdp, hρloc, hρchart⟩ :=
    exists_reparam_freezing hp hψ hCsm hcore hreg hloc u₀
  -- the reparametrised family
  set C' : ℝ → Fin n → ℝ → M := fun u i s => C u i (ρ u i s) with hC'
  have hρu : ∀ u i, ContDiff ℝ ∞ (ρ u i) := fun u i =>
    (hρsm i).comp (contDiff_const.prodMk contDiff_id)
  have hC'sm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => C' q.1 i q.2 := fun i =>
    (hCsm i).comp (contDiff_fst.prodMk (hρsm i)).contMDiff
  have hC'core : ∀ u, |u - u₀| < δA → IsCoreSystem I (C' u) := fun u hu =>
    (hcore u).comp_reparam (hρu u) (hρper u) (hρd u hu)
  have hC'reg : ∀ u, |u - u₀| < δA → IsRegularOver o p (C' u) univ := fun u hu =>
    (hreg u).comp_reparam (hcore u) (hρu u) (hρper u) (hρd u hu)
  have hC'0 : C' u₀ = C u₀ := by
    funext i s
    simp only [hC', hρ0]
  -- the reparametrised shadows over the disc of radius `r + 2` stay in the chart
  obtain ⟨δS, hδS, hsrc⟩ :=
    exists_pos_forall_mem_source hp hψ hCsm hcore hρsm hρ0 hρper (r + 3)
  set δ₁ : ℝ := min δA δS with hδ₁
  have hδ₁pos : 0 < δ₁ := lt_min hδA hδS
  -- the extension to the plane of the chart
  obtain ⟨G, hG, hGc⟩ := exists_contDiff_extension_shadow hp hψ (hcore u₀) (hreg u₀)
    (ρ := r + 2) (u₀ := u₀) hδ₁pos (Φ := fun u i s => e (p (C' u i s)))
    (fun i u s hu hs => hψ.contDiffAt_shadow_family (C := C') (hC'sm i)
      ((hcore u).2.2.2.2 i _) (hsrc u (hu.trans_le (min_le_right _ _)) i s
        (by rwa [show r + 3 = r + 2 + 1 by ring])))
    (fun u i s => by
      show e (p (C u i (ρ u i (s + 1)))) = e (p (C u i (ρ u i s)))
      rw [hρper, (hcore u).2.1])
    (fun u hu i j s t hst => by
      show e (p (C u i (ρ u i s))) = e (p (C u j (ρ u j t)))
      rw [(hρdp u (hu.trans_le (min_le_left _ _)) i j s t).2 hst])
  -- the isotopies of the surface
  have hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ⊆
      Metric.closedBall 0 (r + 1) := Metric.closedBall_subset_closedBall (by linarith)
  have hball₂ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r + 1 + 1) ⊆
      Metric.closedBall 0 (r + 3) := Metric.closedBall_subset_closedBall (by linarith)
  obtain ⟨δC, hδC, hΨ⟩ := exists_isotopy_of_extension hps hψ (c := C u₀) (c' := C')
    (ρ := r + 1) (u₀ := u₀) (by linarith) (half_pos hδ₁pos) hG
    (fun u hu i s hs => hsrc u ((hu.trans (half_lt_self hδ₁pos)).trans_le (min_le_right _ _)) i s
      (image_mono hball₂ hs))
    (fun u hu i s hs => hGc u hu.le i s (by rwa [show r + 2 = r + 1 + 1 by ring]))
    (fun i s => by rw [hC'0])
    (fun u hu i s hs => by
      have huA : |u - u₀| < δA := (hu.trans (half_lt_self hδ₁pos)).trans_le (min_le_left _ _)
      have h1 : ρ u i s = s := by
        by_contra hne
        exact hs (hρloc u huA i s hne)
      show C u i (ρ u i s) = C u₀ i s
      rw [h1]
      rcases hloc i s with h | h
      · rw [h u, h u₀]
      · exact absurd (image_mono hball (h u₀)) hs)
  refine ⟨min δC (δ₁ / 2), lt_min hδC (half_pos hδ₁pos), fun u hu => ?_⟩
  have huA : |u - u₀| < δA :=
    ((hu.trans_le (min_le_right _ _)).trans (half_lt_self hδ₁pos)).trans_le (min_le_left _ _)
  obtain ⟨Ψ, hΨsm, hΨ0, hΨc⟩ := hΨ u (hu.trans_le (min_le_left _ _))
  have hbetween : ∀ v ∈ uIcc u₀ u, |v - u₀| < δA := fun v hv =>
    (Set.abs_sub_left_of_mem_uIcc hv).trans_lt huA
  have hbetween' : ∀ v ∈ uIcc u u₀, |v - u₀| < δA := fun v hv =>
    hbetween v (uIcc_comm u u₀ ▸ hv)
  -- the changes of parameter of the circles of period `2π`
  set θ : Fin n → ℝ → ℝ := fun i t => 2 * Real.pi * ρ u i (t / (2 * Real.pi)) with hθdef
  have hθ : ∀ i, IsCircleReparam (θ i) := fun i =>
    isCircleReparam_two_pi_mul (hρu u i) (hρper u i) (hρd u huA i)
  have hθdiv : ∀ i t, θ i t / (2 * Real.pi) = ρ u i (t / (2 * Real.pi)) := fun i t => by
    rw [hθdef]
    exact mul_div_cancel_left₀ _ hpi.ne'
  have hrefl : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞
      (fun q : ℝ × F => (fun _ : ℝ => Diffeomorph.refl J F ∞) q.1 q.2) := contMDiff_snd
  have hid : ∀ i : Fin n, IsCircleReparam (fun t : ℝ => t) := fun _ =>
    MarkedDiagram.isCircleReparam_id
  have hconst : ∀ v, |v - u₀| < δA → ∀ i j s t,
      p (C' v i s) = p (C' v j t) ↔ p (C u₀ i s) = p (C u₀ j t) := fun v hv i j s t =>
    hρdp v hv i j s t
  constructor
  · -- from the time `u₀` to the time `u`
    refine fun D₀ hD₀ => ?_
    obtain ⟨D₂, hD₂, hA₂⟩ := D₀.exists_transport (Ψ 1) hid
    have hD₂' : ∀ i t, D₂ i t = p (C' u i (t / (2 * Real.pi))) := fun i t => by
      rw [hD₂, ← hD₀.1, slowCurves_apply, hΨc]
    have hsh₂ : D₂.IsMarkedShadow o p (slowCurves (C' u)) :=
      MarkedDiagram.IsMarkedShadow.of_family hC'sm (u₁ := u₀) (u₂ := u)
        (fun v hv => hC'core v (hbetween v hv)) (fun v hv => hC'reg v (hbetween v hv))
        (fun v hv i j s t => by
          rw [hC'0]
          exact hconst v (hbetween v hv) i j s t)
        (fun i j s t hdp => by
          rw [hC'0] at hdp
          obtain ⟨e₁, ψ₁, h₁, hmem⟩ := hρchart i j s t hdp
          exact ⟨e₁, ψ₁, h₁, fun v hv => hmem v (hbetween v hv)⟩)
        (by rw [hC'0]; exact hD₀) hD₂' hA₂
    have hφ : ∀ i, IsCircleReparam (Function.invFun (θ i)) := fun i => (hθ i).invFun
    obtain ⟨D₃, hD₃, hA₃⟩ := D₂.exists_transport (Diffeomorph.refl J F ∞) hφ
    have hsh₃ := hsh₂.comp_reparam hps hφ hD₃ hA₃
    have hfun : (fun i t => slowCurves (C' u) i (Function.invFun (θ i) t)) = slowCurves (C u) := by
      funext i t
      rw [slowCurves_apply, slowCurves_apply]
      show C u i (ρ u i (Function.invFun (θ i) t / (2 * Real.pi))) = C u i (t / (2 * Real.pi))
      rw [← hθdiv, (hθ i).apply_invFun]
    rw [hfun] at hsh₃
    exact ⟨D₃, hsh₃, ((MarkedDiagram.MoveChain.refl D₀).isotopy
      (MarkedDiagram.orientedIsotopic_of_transport hΨsm hΨ0 hid hD₂ hA₂)).isotopy
      (MarkedDiagram.orientedIsotopic_of_transport (Ψ := fun _ => Diffeomorph.refl J F ∞) hrefl rfl hφ
        hD₃ hA₃)⟩
  · -- from the time `u` to the time `u₀`
    refine fun D hD => ?_
    obtain ⟨Da, hDa, hAa⟩ := D.exists_transport (Diffeomorph.refl J F ∞) hθ
    have hsha := hD.comp_reparam hps hθ hDa hAa
    have hfun : (fun i t => slowCurves (C u) i (θ i t)) = slowCurves (C' u) := by
      funext i t
      rw [slowCurves_apply, slowCurves_apply, hθdiv]
    rw [hfun] at hsha
    obtain ⟨Db, hDb, hAb⟩ := Da.exists_transport (Ψ 1).symm hid
    have hDb' : ∀ i t, Db i t = p (C' u₀ i (t / (2 * Real.pi))) := fun i t => by
      rw [hDb, ← hsha.1, slowCurves_apply, hC'0, ← hΨc, Diffeomorph.symm_apply_apply]
    have hshb : Db.IsMarkedShadow o p (slowCurves (C' u₀)) :=
      MarkedDiagram.IsMarkedShadow.of_family hC'sm (u₁ := u) (u₂ := u₀)
        (fun v hv => hC'core v (hbetween' v hv)) (fun v hv => hC'reg v (hbetween' v hv))
        (fun v hv i j s t =>
          (hconst v (hbetween' v hv) i j s t).trans (hconst u huA i j s t).symm)
        (fun i j s t hdp => by
          obtain ⟨e₁, ψ₁, h₁, hmem⟩ := hρchart i j s t ⟨(hconst u huA i j s t).1 hdp.1, hdp.2⟩
          exact ⟨e₁, ψ₁, h₁, fun v hv => hmem v (hbetween' v hv)⟩)
        hsha hDb' hAb
    rw [hC'0] at hshb
    have hiso : Knot.SmoothAmbientIsotopic J (fun x : Fin n × ℝ => Db x.1 x.2)
        (fun x : Fin n × ℝ => Da x.1 x.2) :=
      ⟨inferInstance, inferInstance, Ψ, hΨsm, hΨ0, funext fun x => by
        show Ψ 1 (Db x.1 x.2) = Da x.1 x.2
        rw [hDb, Diffeomorph.apply_symm_apply]⟩
    exact ⟨Db, hshb, ((MarkedDiagram.MoveChain.refl D).isotopy
      (MarkedDiagram.orientedIsotopic_of_transport (Ψ := fun _ => Diffeomorph.refl J F ∞) hrefl rfl hθ
        hDa hAa)).isotopy
      ⟨fun _ t => t, hid, hiso.symm, hAb⟩⟩

/-- **Regular shadows move by isotopies of the surface.**  Let a smooth family of core systems
move only over a disc of the base chart of a fibre chart, with regular shadows at all times of
`[a, b]`.  Then every marked shadow of the cores at the time `a` is carried by isotopies of the
surface to a marked shadow of the cores at the time `b`. -/
theorem shadowStep_of_forall_isRegularOver [T2Space M] [T2Space F] [IsManifold J ∞ F]
    (hp : IsFibred o p)
    (hps : IsSectioned I J p s) (hψ : IsFibreChart o p e ψ) {r : ℝ} (hC : IsCoreFamily I C)
    (hloc : IsLocalCoreFamily p e r C) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hreg : ∀ u ∈ Set.Icc a b, IsRegularOver o p (C u) Set.univ) :
    ShadowStep o p J (C a) (C b) := by
  -- run through the times of `[a, b]` by a smooth function
  set τ : ℝ → ℝ := fun v => a + (b - a) * Real.smoothTransition v with hτdef
  have hτ : ∀ v, τ v ∈ Icc a b := by
    intro v
    have h0 := Real.smoothTransition.nonneg v
    have h1 := Real.smoothTransition.le_one v
    have h2 := mul_nonneg (sub_nonneg.mpr hab) h0
    have h3 := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr h1)
    constructor <;> simp only [hτdef] <;> nlinarith
  have hτ01 : ∀ v, τ v ∈ Icc (0 : ℝ) 1 := fun v => ⟨ha.trans (hτ v).1, (hτ v).2.trans hb⟩
  have hτ0 : τ 0 = a := by simp [hτdef, Real.smoothTransition.zero]
  have hτ1 : τ 1 = b := by simp [hτdef, Real.smoothTransition.one]
  have hτsm : ContDiff ℝ ∞ τ :=
    contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
  set C' : ℝ → Fin n → ℝ → M := fun v => C (τ v) with hC'
  have hC'sm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => C' q.1 i q.2 := fun i =>
    (hC.1 i).comp ((hτsm.comp contDiff_fst).prodMk contDiff_snd).contMDiff
  have hC'core : ∀ v, IsCoreSystem I (C' v) := fun v => hC.2 _ (hτ01 v)
  have hC'reg : ∀ v, IsRegularOver o p (C' v) univ := fun v => hreg _ (hτ v)
  have hC'loc : ∀ i s, (∀ v, C' v i s = C' 0 i s) ∨
      ∀ v, p (C' v i s) ∈ e.symm '' Metric.closedBall 0 (max r 0) := by
    intro i s
    rcases hloc i s with h | h
    · exact Or.inl fun v => by
        show C (τ v) i s = C (τ 0) i s
        rw [h _ (hτ01 v), h _ (hτ01 0)]
    · exact Or.inr fun v =>
        image_mono (Metric.closedBall_subset_closedBall (le_max_left _ _)) (h _ (hτ01 v))
  -- the set of the times reached from the time `0`
  set S : Set ℝ := {v | ShadowStep o p J (C' 0) (C' v)} with hS
  have hnear := exists_pos_forall_shadowStep (J := J) hp hps hψ hC'sm hC'core hC'reg
    (le_max_right r 0) hC'loc
  have hclopen : IsClopen S := by
    constructor
    · rw [← closure_subset_iff_isClosed]
      intro v hv
      obtain ⟨δ, hδ, hstep⟩ := hnear v
      obtain ⟨w, hw, hwv⟩ := Metric.mem_closure_iff.mp hv δ hδ
      exact ShadowStep.trans hw (hstep w (by rw [← Real.dist_eq, dist_comm]; exact hwv)).2
    · rw [Metric.isOpen_iff]
      intro v hv
      obtain ⟨δ, hδ, hstep⟩ := hnear v
      exact ⟨δ, hδ, fun w hw => ShadowStep.trans hv
        (hstep w (by rw [← Real.dist_eq]; exact hw)).1⟩
  have h0S : (0 : ℝ) ∈ S := ShadowStep.refl o p _
  have huniv : S = univ := hclopen.eq_univ ⟨0, h0S⟩
  have h1S : (1 : ℝ) ∈ S := huniv ▸ mem_univ 1
  have h1S' : ShadowStep o p J (C (τ 0)) (C (τ 1)) := h1S
  rwa [hτ0, hτ1] at h1S'

end Skein.Fibred
