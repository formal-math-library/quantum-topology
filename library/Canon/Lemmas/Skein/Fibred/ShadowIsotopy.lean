/-
Regular shadows of a family of core systems move by isotopies of the surface.
-/
import Canon.Lemmas.Skein.Fibred.ShadowReparam
import Canon.Lemmas.Skein.Fibred.ShadowExtension
import Canon.Lemmas.Skein.Fibred.ShadowImage
import Canon.Lemmas.Skein.Fibred.LocalFamily
import Canon.Lemmas.SurfaceDiagram.ChartIsotopy
import Canon.Lemmas.SurfaceDiagram.LocalEq
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.PlaneIsotopy.Bijective
import Canon.Lemmas.PlaneIsotopy.Linearize

/-!
# Regular shadows move by isotopies of the surface

Let `p : M → F` be a smoothly fibred map from an oriented three-manifold to a surface and `C u`
a smooth family of core systems of `M` which moves only over a disc of the base chart of a fibre
chart.  If the shadows of the cores on `F` are regular at all times of an interval, then the
shadow diagrams at the two ends of the interval are isotopic by an isotopy supported in the
domain of the chart.  So they have the same class, and so have any two diagrams with ends on the
boundary which look like the two shadow diagrams over this domain and agree outside it: the two
shadow diagrams are locally equal there (`Skein.Fibred.localEq_of_forall_isRegularOver`).

The proof is local in the time.  Near a time `u₀` the cores are reparametrised so that the
double points of the shadows stay at the same parameters (`Skein.Fibred.exists_reparam_freezing`);
the reparametrised shadows of the time `u`, as functions on the shadows of the time `u₀`, extend
to a smooth map of the plane of the chart (`Skein.Fibred.exists_contDiff_extension_shadow`);
cut off outside a larger disc, this map is for `u` near `u₀` the time-one map of an isotopy of
the plane, which the chart implants in the surface
(`Skein.Fibred.exists_diffeomorph_of_extension`); and the resulting diffeomorphism carries the
shadow diagram of the time `u₀` to that of the time `u`
(`Skein.Fibred.IsShadowDiagram.isImage_of_family`).  The set of the times whose shadow diagrams
have a given class is therefore open and closed.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F} {n : ℕ}

variable {C : ℝ → Fin n → ℝ → M} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → M}

variable [ChartedSpace (EuclideanHalfSpace 2) F]

/-- **A family of maps of the plane of a chart which moves the shadows gives isotopies of
the surface.**  Let `c` be curves of `M`, `c' u` a family of such curves, and `G` a smooth map of
the time and the plane of the base chart `e` of a fibre chart such that for the times `u`
within `δ` of `u₀` and the parameters whose shadow under `c` lies over the closed disc of radius
`ρ + 1`: the shadow of `c' u` lies in the domain of `e` and `G (u, e (p (c i s)))` is this
shadow read in `e`; at the time `u₀` it is the shadow of `c`; and at the parameters whose shadow
under `c` lies outside the closed disc of radius `ρ` the curves `c' u` agree with `c`.  Then for
all times `u` near `u₀` there is a diffeomorphism of the surface, carrying every link diagram
to an isotopic one, which maps the shadow of each point of `c` to the shadow of the
corresponding point of `c' u`.  The diffeomorphism is the identity outside the closed disc of
radius `ρ + 1` of the chart, and it carries the link diagrams of every marked surface `(F, B)` to
isotopic ones. -/
theorem exists_diffeomorph_of_extension [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space F] (hp : IsSmoothlyFibred o p) {B : Set F} (hB : B ⊆ (𝓡∂ 2).boundary F)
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
    ∃ δ' > 0, ∀ u, |u - u₀| < δ' → ∃ φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F,
      (∀ b ∈ B, φ b = b) ∧
      (∀ D D' : SurfaceDiagram B, IsImage φ D D' → D.IsotopicB D') ∧
      (∀ q ∉ e.symm '' Metric.closedBall 0 (ρ + 1), φ q = q) ∧
      ∀ i s, φ (p (c i s)) = p (c' u i s) := by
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
  obtain ⟨Gt, hGt⟩ := PlaneIsotopy.exists_isotopy_of_bijective (E' := EuclideanSpace ℝ (Fin 2))
    (h := fun t x => x + Hd (τ t, x))
    (contDiff_snd.add (hH.comp ((hτsm.comp contDiff_fst).prodMk contDiff_snd)))
    (fun t => PlaneIsotopy.bijective_id_add_of_lipschitzWith hc (hLip (τ t) (hτ t)))
    (fun t x => PlaneIsotopy.exists_equiv_hasFDerivAt_id_add hc (hLip (τ t) (hτ t)) (hdiff t) x)
  obtain ⟨φ, hφB, hφiso, hφout, hφin, -⟩ := SurfaceDiagram.exists_diffeomorph_of_chart
    (B := B) hB (hp.2 e ψ hψ) (isCompact_closedBall 0 (ρ + 1))
    (by rw [hψ.target_eq]; exact subset_univ _) Gt
    (by rintro ⟨t, x⟩; rw [hGt])
    (fun x => by rw [hGt, hτ0, hH0, add_zero])
    (fun t x hx => by rw [hGt, hHK _ x hx, add_zero])
  -- the diffeomorphism read in the chart
  have hφe : ∀ q ∈ e.source, φ q ∈ e.source ∧ e (φ q) = e q + Hd (u, e q) := by
    intro q hq
    obtain ⟨h1, h2⟩ := hφin q hq
    refine ⟨h1, ?_⟩
    rw [h2, hGt, hτ1]
  have hfix : ∀ q ∈ e.source, Hd (u, e q) = 0 → φ q = q := by
    intro q hq hq0
    obtain ⟨h1, h2⟩ := hφe q hq
    rw [hq0, add_zero] at h2
    exact e.injOn h1 hq h2
  refine ⟨φ, hφB, hφiso, fun q hq => ?_, fun i s => ?_⟩
  · -- outside the disc of radius `ρ + 1` nothing moves
    by_cases hqs : q ∈ e.source
    · exact hfix q hqs (hHK u _ fun h => hq ⟨e q, h, e.left_inv hqs⟩)
    · exact hφout q hqs
  -- the values of `G` at the time `u₀`
  have hGu₀ : ∀ i s, p (c i s) ∈ e.symm '' Metric.closedBall 0 (ρ + 1) →
      G (u₀, e (p (c i s))) = e (p (c i s)) := by
    intro i s hs
    rw [hGc u₀ (by rw [sub_self, abs_zero]; exact hδ) i s hs, h0]
  by_cases hs : p (c i s) ∈ e.symm '' Metric.closedBall 0 ρ
  · -- over the disc of radius `ρ` the displacement is that of the shadows
    obtain ⟨x, hx, hxq⟩ := hs
    have hxt : x ∈ e.target := by rw [hψ.target_eq]; exact mem_univ x
    have hq : p (c i s) ∈ e.source := by rw [← hxq]; exact e.map_target hxt
    have hex : e (p (c i s)) = x := by rw [← hxq]; exact e.right_inv hxt
    have hs' : p (c i s) ∈ e.symm '' Metric.closedBall 0 (ρ + 1) :=
      ⟨x, Metric.closedBall_subset_closedBall (by linarith) hx, hxq⟩
    obtain ⟨h1, h2⟩ := hφe _ hq
    have hχ : χ (e (p (c i s))) = 1 := by rw [hex]; exact χ.one_of_mem_closedBall hx
    have h3 : Hd (u, e (p (c i s))) = e (p (c' u i s)) - e (p (c i s)) := by
      show χ (e (p (c i s))) • (G (u, e (p (c i s))) - G (u₀, e (p (c i s)))) = _
      rw [hχ, one_smul, hGc u huδ i s hs', hGu₀ i s hs']
    rw [h3, add_sub_cancel] at h2
    exact e.injOn h1 (hsrc u huδ i s hs') h2
  · -- elsewhere the curves do not move and the diffeomorphism fixes their shadows
    rw [hstat u huδ i s hs]
    by_cases hq : p (c i s) ∈ e.source
    · refine hfix _ hq ?_
      by_cases hx : e (p (c i s)) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (ρ + 1)
      · have hs' : p (c i s) ∈ e.symm '' Metric.closedBall 0 (ρ + 1) := ⟨_, hx, e.left_inv hq⟩
        have h1 : G (u, e (p (c i s))) = e (p (c i s)) := by
          rw [hGc u huδ i s hs', hstat u huδ i s hs]
        show χ (e (p (c i s))) • (G (u, e (p (c i s))) - G (u₀, e (p (c i s)))) = 0
        rw [h1, hGu₀ i s hs', sub_self, smul_zero]
      · exact hHK u _ hx
    · exact hφout _ hq

variable {R : Type*} [CommRing R] {A : Rˣ} {T : Set F → Prop}

/-- **Regular shadows move by isotopies, locally in time.**  Let the shadows of a smooth family
`C u` of core systems be regular at all times, and let the family move only over a disc of the
base chart of a fibre chart.  Then every time `u₀` has a neighbourhood of times `u` such that
every shadow diagram of `C u₀` is carried to every shadow diagram of `C u` by an isotopy of the
surface supported in the domain of the chart: the two diagrams are locally equal in this
domain, for the diagrams of every marked surface `(F, B)`. -/
theorem exists_pos_forall_localEq_shadow [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space M] [T2Space F] (hp : IsSmoothlyFibred o p) {B : Set F}
    (hB : B ⊆ (𝓡∂ 2).boundary F) (hψ : IsFibreChart o p e ψ)
    (hCsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => C q.1 i q.2)
    (hcore : ∀ u, IsCoreSystem I (C u)) (hreg : ∀ u, IsRegularOver o p (C u) univ) {r : ℝ}
    (hr : 0 ≤ r) (hloc : ∀ i s, (∀ u, C u i s = C 0 i s) ∨
      ∀ u, p (C u i s) ∈ e.symm '' Metric.closedBall 0 r) (u₀ : ℝ) :
    ∃ δ > 0, ∀ u, |u - u₀| < δ → ∀ D₀ D : SurfaceDiagram (∅ : Set F),
      IsShadowDiagram o p (C u₀) D₀ → IsShadowDiagram o p (C u) D →
      LocalEq T R A B e.source 0 D₀ D := by
  obtain ⟨δA, hδA, ρ, hρsm, hρ0, hρper, hρd, hρdp, hρloc, hρchart⟩ :=
    exists_reparam_freezing hp.1 hψ hCsm hcore hreg hloc u₀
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
    exists_pos_forall_mem_source hp.1 hψ hCsm hcore hρsm hρ0 hρper (r + 3)
  set δ₁ : ℝ := min δA δS with hδ₁
  have hδ₁pos : 0 < δ₁ := lt_min hδA hδS
  -- the extension to the plane of the chart
  obtain ⟨G, hG, hGc⟩ := exists_contDiff_extension_shadow hp.1 hψ (hcore u₀) (hreg u₀)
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
  -- the diffeomorphisms of the surface
  have hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ⊆
      Metric.closedBall 0 (r + 1) := Metric.closedBall_subset_closedBall (by linarith)
  have hball₂ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r + 1 + 1) ⊆
      Metric.closedBall 0 (r + 3) := Metric.closedBall_subset_closedBall (by linarith)
  obtain ⟨δC, hδC, hφ⟩ := exists_diffeomorph_of_extension hp hB hψ (c := C u₀) (c' := C')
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
  refine ⟨min δC (δ₁ / 2), lt_min hδC (half_pos hδ₁pos), fun u hu D₀ D hD₀ hD => ?_⟩
  have huA : |u - u₀| < δA :=
    ((hu.trans_le (min_le_right _ _)).trans (half_lt_self hδ₁pos)).trans_le (min_le_left _ _)
  obtain ⟨φ, hφB, hφiso, hφK, hφc⟩ := hφ u (hu.trans_le (min_le_left _ _))
  have hbetween : ∀ v ∈ uIcc u₀ u, |v - u₀| < δA := fun v hv =>
    (Set.abs_sub_left_of_mem_uIcc hv).trans_lt huA
  -- the shadow diagram of the reparametrised cores
  obtain ⟨D', hD'⟩ := exists_isShadowDiagram hp (hC'core u huA) (hC'reg u huA)
  have him : IsImage φ D₀ D' :=
    IsShadowDiagram.isImage_of_family hp hC'sm (u₀ := u₀) (u₁ := u)
      (fun v hv => hC'core v (hbetween v hv)) (fun v hv => hC'reg v (hbetween v hv))
      (fun v hv i j s t => by
        show p (C v i (ρ v i s)) = p (C v j (ρ v j t)) ↔
          p (C u₀ i (ρ u₀ i s)) = p (C u₀ j (ρ u₀ j t))
        rw [hρ0, hρ0]
        exact hρdp v (hbetween v hv) i j s t)
      (fun i j s t hdp => by
        rw [hC'0] at hdp
        obtain ⟨e₁, ψ₁, h₁, hmem⟩ := hρchart i j s t hdp
        exact ⟨e₁, ψ₁, h₁, fun v hv => hmem v (hbetween v hv)⟩)
      φ (fun i s => by rw [hC'0]; exact hφc i s) (by rw [hC'0]; exact hD₀) hD'
  have hD'u : IsShadowDiagram o p (C u) D' :=
    hD'.of_reparam (hcore u) (σ := Equiv.refl _) (ρ := ρ u)
      (fun i => ⟨hρu u i, fun s => (hρd u huA i s).ne', Or.inl (hρper u i)⟩) (fun i s => rfl)
  rw [hD.unique hp (hcore u) (hreg u) hD'u]
  refine LocalEq.of_isImage
    (hψ.isCompact_symm_image (isCompact_closedBall 0 (r + 1 + 1))).isClosed ?_ hφK hφB hφiso him
  rintro _ ⟨x, -, rfl⟩
  exact e.map_target (by rw [hψ.target_eq]; exact mem_univ x)

/-- **Regular shadows move by an isotopy of the surface.**  Let a smooth family of core systems
move only over a disc of the base chart of a fibre chart, with regular shadows at all times of
`[a, b]`.  Then shadow diagrams of the cores at the times `a` and `b` are locally equal in the
domain of the chart, with factor `1`, for the diagrams of every marked surface `(F, B)`. -/
theorem localEq_of_forall_isRegularOver [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space M] [T2Space F] (hp : IsSmoothlyFibred o p) {B : Set F}
    (hB : B ⊆ (𝓡∂ 2).boundary F)
    (hψ : IsFibreChart o p e ψ) {r : ℝ} (hC : IsCoreFamily I C)
    (hloc : IsLocalCoreFamily p e r C) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hreg : ∀ u ∈ Set.Icc a b, IsRegularOver o p (C u) Set.univ)
    {Da Db : SurfaceDiagram (∅ : Set F)} (hDa : IsShadowDiagram o p (C a) Da)
    (hDb : IsShadowDiagram o p (C b) Db) :
    LocalEq T R A B e.source 0 Da Db := by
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
  -- the set of the times whose shadow diagrams have the class of those of the time `0`
  set S : Set ℝ := {v | ∀ D₀ D : SurfaceDiagram (∅ : Set F), IsShadowDiagram o p (C' 0) D₀ →
    IsShadowDiagram o p (C' v) D → LocalEq T R A B e.source 0 D₀ D} with hS
  have hnear := exists_pos_forall_localEq_shadow (T := T) (R := R) (A := A) hp hB hψ hC'sm
    hC'core hC'reg (le_max_right r 0) hC'loc
  have hclopen : IsClopen S := by
    constructor
    · rw [← closure_subset_iff_isClosed]
      intro v hv D₀ D hD₀ hD
      obtain ⟨δ, hδ, hiso⟩ := hnear v
      obtain ⟨w, hw, hwv⟩ := Metric.mem_closure_iff.mp hv δ hδ
      obtain ⟨Dw, hDw⟩ := exists_isShadowDiagram hp (hC'core w) (hC'reg w)
      have h1 : LocalEq T R A B e.source 0 D Dw :=
        hiso w (by rw [← Real.dist_eq, dist_comm]; exact hwv) D Dw hD hDw
      exact ((hw D₀ Dw hD₀ hDw).trans e.open_source h1.symm).congr (by norm_num)
    · rw [Metric.isOpen_iff]
      intro v hv
      obtain ⟨δ, hδ, hiso⟩ := hnear v
      refine ⟨δ, hδ, fun w hw D₀ D hD₀ hD => ?_⟩
      obtain ⟨Dv, hDv⟩ := exists_isShadowDiagram hp (hC'core v) (hC'reg v)
      have h1 : LocalEq T R A B e.source 0 Dv D :=
        hiso w (by rw [← Real.dist_eq]; exact hw) Dv D hDv hD
      exact ((hv D₀ Dv hD₀ hDv).trans e.open_source h1).congr (by norm_num)
  have h0S : (0 : ℝ) ∈ S := fun D₀ D hD₀ hD => by
    rw [hD₀.unique hp (hC'core 0) (hC'reg 0) hD]
    exact LocalEq.refl _ D
  have huniv : S = univ := hclopen.eq_univ ⟨0, h0S⟩
  have h1S : (1 : ℝ) ∈ S := huniv ▸ mem_univ 1
  refine h1S Da Db ?_ ?_
  · show IsShadowDiagram o p (C (τ 0)) Da
    rw [hτ0]
    exact hDa
  · show IsShadowDiagram o p (C (τ 1)) Db
    rw [hτ1]
    exact hDb

end Skein.Fibred
