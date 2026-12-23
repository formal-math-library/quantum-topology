/-
Standard crossings and smoothings of systems of closed curves and arcs, and diffeomorphisms
fixing the points over a square.
-/
import Canon.Lemmas.Skein.Fibred.StandardStable
import Canon.Lemmas.Skein.RelFibred.CollarRegular
import Canon.Lemmas.Skein.RelFibred.GeneralPosition
import Canon.Lemmas.Skein.RelFibred.StandardGerm

/-!
# Standard position of relative links and diffeomorphisms fixing the points over a square

A diffeomorphism of a fibred manifold which fixes every point over a closed square of a fibre
chart keeps the standard pictures of `Canon.Lemmas.Skein.RelFibred.StandardGerm` over the open
square: the standard crossing and the standard smoothings of systems of germs of bands along
closed curves and arcs.  For closed band germs these are the statements of
`Canon.Lemmas.Skein.Fibred.StandardStable`.

## Main results

* `Skein.RelFibred.IsGermOf.comp_left`, `Skein.RelFibred.SameGermsOver.comp_left_of_forall_mem`:
  germ correspondences pass to the images of the systems under a map.
* `Skein.RelFibred.IsCrossingGermOn.comp_left`, `Skein.RelFibred.IsSmoothingGermOn.comp_left`:
  an injective map fixing the points over a closed square keeps a standard crossing and a
  standard smoothing of arbitrary systems.
* `Skein.RelFibred.IsCrossingGermOn.comp_diffeomorph`,
  `Skein.RelFibred.IsSmoothingGermOn.comp_diffeomorph`: the same for the systems of relative
  band germs and a diffeomorphism.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred

section Germs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] {N N' : ℕ}

omit [TopologicalSpace M] in
/-- A germ correspondence of two systems passes to their images under a map. -/
theorem IsGermOf.comp_left {g : Fin N → ℝ × ℝ → M} {per : Fin N → Bool} {x : Fin N} {σ : ℝ}
    {g' : Fin N' → ℝ × ℝ → M} {x' : Fin N'} {σ' : ℝ} (h : IsGermOf g per x σ g' x' σ')
    (f : M → M) :
    IsGermOf (fun x q => f (g x q)) per x σ (fun x q => f (g' x q)) x' σ' := by
  obtain ⟨θ, φ, hθ, hθ', hθσ, hφ, hφ', hφ0, hev⟩ := h
  refine ⟨θ, φ, hθ, hθ', hθσ, hφ, hφ', hφ0, ?_⟩
  filter_upwards [hev] with s hs
  filter_upwards [hs] with t ht
  rw [ht]

omit [TopologicalSpace M] [TopologicalSpace F] in
/-- Let the map `f` carry to the points over `Ω'` only points over `Ω`.  If two systems have the
same germs over `Ω`, their images under `f` have the same germs over `Ω'`. -/
theorem SameGermsOver.comp_left_of_forall_mem {p : M → F} {Ω Ω' : Set F}
    {g : Fin N → ℝ × ℝ → M} {per : Fin N → Bool} {g' : Fin N' → ℝ × ℝ → M}
    {per' : Fin N' → Bool} (h : SameGermsOver p Ω g per g' per') {f : M → M}
    (hf : ∀ y, p (f y) ∈ Ω' → p y ∈ Ω) :
    SameGermsOver p Ω' (fun x q => f (g x q)) per (fun x q => f (g' x q)) per' := by
  constructor
  · intro x σ hσ hx
    obtain ⟨x', σ', hσ', hgerm⟩ := h.1 x σ hσ (hf _ hx)
    exact ⟨x', σ', hσ', hgerm.comp_left f⟩
  · intro x σ hσ hx
    obtain ⟨x', σ', hσ', hgerm⟩ := h.2 x σ hσ (hf _ hx)
    exact ⟨x', σ', hσ', hgerm.comp_left f⟩

/-- An injective map of `M` fixing the points over a closed square carries a standard crossing
over a larger open square to a standard crossing over the open square. -/
theorem IsCrossingGermOn.comp_left {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    {ρ ρ' : ℝ} {g : Fin N → ℝ × ℝ → M} {per : Fin N → Bool}
    (h : IsCrossingGermOn o p e ψ ρ' g per) (hρ : ρ ≤ ρ') {Ψ : M → M}
    (hinj : Function.Injective Ψ)
    (hΨ : ∀ x, p x ∈ e.symm '' {v | |v 0| ≤ ρ ∧ |v 1| ≤ ρ} → Ψ x = x) :
    IsCrossingGermOn o p e ψ ρ (fun x q => Ψ (g x q)) per where
  chart := h.chart
  strip := by
    intro x s hs q h0 h1 hq
    have hq' : g x (s, 0) = ψ q := h.chart.eq_of_apply_eq hinj hΨ h0.le h1.le hq
    obtain ⟨σ, a, w, ε, hσ, hw, hε, hev⟩ :=
      h.strip x s hs q (h0.trans_le hρ) (h1.trans_le hρ) hq'
    refine ⟨σ, a, w, ε, hσ, hw, hε, ?_⟩
    have hσc : Continuous σ := by
      rcases hσ with rfl | rfl
      exacts [continuous_overStrip, continuous_underStrip]
    have hcont : ContinuousAt (fun r : ℝ × ℝ => σ (a + w * r.1, ε * r.2)) (s, 0) :=
      (hσc.comp (by fun_prop)).continuousAt
    have hval : σ (a + w * s, ε * 0) = q :=
      h.chart.injective (hev.self_of_nhds.symm.trans hq')
    have hmem : ∀ᶠ r in 𝓝 ((s, 0) : ℝ × ℝ),
        σ (a + w * r.1, ε * r.2) ∈ {q : EuclideanSpace ℝ (Fin 3) | |q 0| < ρ ∧ |q 1| < ρ} :=
      hcont.eventually ((isOpen_space_openBox ρ).mem_nhds (by
        change σ (a + w * s, ε * 0) ∈ _
        rw [hval]
        exact ⟨h0, h1⟩))
    filter_upwards [hev, hmem] with r hr hm
    rw [hr]
    exact h.chart.apply_eq_of_forall_apply_eq hΨ hm.1.le hm.2.le
  over_mem := by
    intro t ht
    obtain ⟨x, s, hs, hx⟩ := h.over_mem t (ht.trans_le hρ)
    refine ⟨x, s, hs, ?_⟩
    rw [hx]
    exact h.chart.apply_eq_of_forall_apply_eq hΨ (by simpa using ht.le)
      (by simpa using (abs_nonneg t).trans ht.le)
  under_mem := by
    intro t ht
    obtain ⟨x, s, hs, hx⟩ := h.under_mem t (ht.trans_le hρ)
    refine ⟨x, s, hs, ?_⟩
    rw [hx]
    exact h.chart.apply_eq_of_forall_apply_eq hΨ
      (by simpa using (abs_nonneg t).trans ht.le) (by simpa using ht.le)

/-- An injective map of `M` fixing the points over a closed square of half side at least `5/2`
carries a standard smoothing over a larger open square to a standard smoothing over the open
square, when the maps of the smoothing are continuous at the parameters of the centre lines
whose points lie in the fibre chart. -/
theorem IsSmoothingGermOn.comp_left {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsFibreChart o p e ψ) {ρ ρ' : ℝ} {C : Set (EuclideanSpace ℝ (Fin 3))}
    {g : Fin N → ℝ × ℝ → M} {per : Fin N → Bool} {g' : Fin N' → ℝ × ℝ → M}
    {per' : Fin N' → Bool} (h : IsSmoothingGermOn p e ψ ρ' C g per g' per')
    (hcont : ∀ x, ∀ s ∈ window per' x, g' x (s, 0) ∈ range ψ → ContinuousAt (g' x) (s, 0))
    (hρ : ρ ≤ ρ') (hρ5 : 5 / 2 ≤ ρ) {Ψ : M → M} (hinj : Function.Injective Ψ)
    (hΨ : ∀ x, p x ∈ e.symm '' {v | |v 0| ≤ ρ ∧ |v 1| ≤ ρ} → Ψ x = x) :
    IsSmoothingGermOn p e ψ ρ C (fun x q => Ψ (g x q)) per (fun x q => Ψ (g' x q)) per' where
  arc := by
    intro x s hs q h0 h1 hq
    exact h.arc x s hs q (h0.trans_le hρ) (h1.trans_le hρ)
      (hψ.eq_of_apply_eq hinj hΨ h0.le h1.le hq)
  arc_mem := by
    intro q hq h0 h1
    obtain ⟨x, s, hs, hx⟩ := h.arc_mem q hq (h0.trans_le hρ) (h1.trans_le hρ)
    refine ⟨x, s, hs, ?_⟩
    rw [hx]
    exact hψ.apply_eq_of_forall_apply_eq hΨ h0.le h1.le
  twist := by
    intro x s hs q h0 h1 hq
    have hq' : g' x (s, 0) = ψ q := hψ.eq_of_apply_eq hinj hΨ h0.le h1.le hq
    have hev : (fun x q => Ψ (g' x q)) x =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] g' x :=
      hψ.eventually_apply_eq hΨ (hcont x s hs ⟨q, hq'.symm⟩) h0 h1 hq'
    rw [twistDet_eq_of_eventuallyEq hev]
    exact h.twist x s hs q (h0.trans_le hρ) (h1.trans_le hρ) hq'
  sameGermsOver :=
    h.sameGermsOver.comp_left_of_forall_mem fun _ hy =>
      proj_notMem_of_proj_apply_notMem hρ5 hΨ hy

end Germs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]
  {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → W}

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- A diffeomorphism fixing the points over a closed square keeps a standard crossing of a
system of closed germs and rectangles. -/
theorem IsCrossingGermOn.comp_diffeomorph {ρ ρ' : ℝ} {n m : ℕ} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} (h : IsCrossingGermOn o p e ψ ρ' (relGerm b a) (relPer n m))
    (hρ : ρ ≤ ρ') (Ψ : W ≃ₘ⟮I, I⟯ W)
    (hΨ : ∀ x, p x ∈ e.symm '' {v | |v 0| ≤ ρ ∧ |v 1| ≤ ρ} → Ψ x = x) :
    IsCrossingGermOn o p e ψ ρ (relGerm (fun i q => Ψ (b i q)) fun j q => Ψ (a j q))
      (relPer n m) := by
  have hrel : relGerm (fun i q => Ψ (b i q)) (fun j q => Ψ (a j q)) =
      fun x q => Ψ (relGerm b a x q) := by
    funext x q
    exact relGerm_comp_left Ψ b a x q
  rw [hrel]
  exact h.comp_left hρ Ψ.injective hΨ

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A diffeomorphism fixing the points over a closed square of half side at least `5/2` keeps a
standard smoothing of systems of closed germs and rectangles, the smoothing being a relative
band germ with ends in standard position. -/
theorem IsSmoothingGermOn.comp_diffeomorph (hψ : IsFibreChart o p e ψ)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ) {ρ ρ' : ℝ}
    {C : Set (EuclideanSpace ℝ (Fin 3))} {n m n' m' : ℕ} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W} {δ' : ℝ}
    (hba' : IsRelBandGerm I s χ δ' b' a')
    (h : IsSmoothingGermOn p e ψ ρ' C (relGerm b a) (relPer n m) (relGerm b' a') (relPer n' m'))
    (hρ : ρ ≤ ρ') (hρ5 : 5 / 2 ≤ ρ) (Ψ : W ≃ₘ⟮I, I⟯ W)
    (hΨ : ∀ x, p x ∈ e.symm '' {v | |v 0| ≤ ρ ∧ |v 1| ≤ ρ} → Ψ x = x) :
    IsSmoothingGermOn p e ψ ρ C (relGerm (fun i q => Ψ (b i q)) fun j q => Ψ (a j q))
      (relPer n m) (relGerm (fun i q => Ψ (b' i q)) fun j q => Ψ (a' j q)) (relPer n' m') := by
  have hrel : relGerm (fun i q => Ψ (b i q)) (fun j q => Ψ (a j q)) =
      fun x q => Ψ (relGerm b a x q) := by
    funext x q
    exact relGerm_comp_left Ψ b a x q
  have hrel' : relGerm (fun i q => Ψ (b' i q)) (fun j q => Ψ (a' j q)) =
      fun x q => Ψ (relGerm b' a' x q) := by
    funext x q
    exact relGerm_comp_left Ψ b' a' x q
  rw [hrel, hrel']
  refine h.comp_left hψ (fun x σ hσ hx => ?_) hρ hρ5 Ψ.injective hΨ
  obtain ⟨q, hq⟩ := hx
  have hsrc : p (relGerm b' a' x (σ, 0)) ∈ e.source := by
    rw [← hq, hψ.proj]
    exact e.map_target (by rw [hψ.target_eq]; exact mem_univ _)
  exact (hba'.eventually_contMDiffAt_relGerm
    (hba'.window_mem_nhds_of_mem_source hps hst hψ hσ hsrc)).self_of_nhds.continuousAt

end Skein.RelFibred
