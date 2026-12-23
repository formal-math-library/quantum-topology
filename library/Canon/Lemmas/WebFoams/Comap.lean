/-
Bifolds carried by homeomorphisms and diffeomorphisms.
-/
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.WebFoams.Iso

/-!
# Bifolds along diffeomorphisms

A homeomorphism of pairs that is a local diffeomorphism off the singular sets carries a bifold with
its metric.  Along a diffeomorphism of pairs a bifold is carried back with its metric, its
orientation, its normal coordinates and those cylindrical ends that the diffeomorphism fixes.

## Main definitions

* `InstantonWeb.BifoldAtlas.move`, `InstantonWeb.BifoldMetric.move`: a bifold carried by a
  homeomorphism.
* `InstantonWeb.BifoldAtlas.comap`, `InstantonWeb.BifoldMetric.comap`,
  `InstantonWeb.ProductEnd.comap`: a bifold carried back along a diffeomorphism.

## Main results

* `InstantonWeb.BifoldAtlas.isBifoldIsoOn_comap`: the diffeomorphism is an isomorphism.
* `InstantonWeb.BifoldAtlas.isConicalAt_comap`: normal coordinates are kept.
-/

open scoped Manifold ContDiff
open Set Function WebFoams

noncomputable section

namespace InstantonWeb

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S S' : Set M}

/-- A bifold carried by a homeomorphism of pairs that is a local diffeomorphism in the charts at
the free points. -/
def BifoldAtlas.move (A : BifoldAtlas n I M S) (h : M ≃ₜ M) (hS : ∀ p, h p ∈ S' ↔ p ∈ S)
    (hs : ∀ i, ∀ x ∈ A.domain i, IsFree (A.axes i) x →
      ContMDiffAt 𝓘(ℝ, Coord n) I ∞ (h ∘ A.chart i) x ∧
        Bijective (mfderiv 𝓘(ℝ, Coord n) I (h ∘ A.chart i) x)) : BifoldAtlas n I M S' where
  Index := A.Index
  axes := A.axes
  card_axes := A.card_axes
  domain := A.domain
  isOpen_domain := A.isOpen_domain
  stable_domain := A.stable_domain
  chart i := h ∘ A.chart i
  continuousOn_chart i := h.continuous.comp_continuousOn (A.continuousOn_chart i)
  isOpen_image i U hU hUd := by
    rw [image_comp]
    exact h.isOpenMap _ (A.isOpen_image i U hU hUd)
  chart_eq_iff i x hx y hy := h.injective.eq_iff.trans (A.chart_eq_iff i x hx y hy)
  chart_mem_iff i x hx := (hS _).trans (A.chart_mem_iff i x hx)
  exists_chart p := by
    obtain ⟨i, x, hx, e⟩ := A.exists_chart (h.symm p)
    exact ⟨i, x, hx, by rw [comp_apply, e, h.apply_symm_apply]⟩
  contMDiffAt_chart i x hx hf := (hs i x hx hf).1
  bijective_mfderiv i x hx hf := (hs i x hx hf).2
  exists_lift i j x hx y hy e := by
    obtain ⟨U, ψ, hU, hxU, hUd, hψx, hm, hψ, hc⟩ := A.exists_lift i j x hx y hy (h.injective e)
    exact ⟨U, ψ, hU, hxU, hUd, hψx, hm, hψ, fun r hr => congrArg h (hc r hr)⟩

/-- The changes of charts are kept. -/
theorem BifoldAtlas.isLift_of_move {A : BifoldAtlas n I M S} {h : M ≃ₜ M}
    {hS : ∀ p, h p ∈ S' ↔ p ∈ S} {hs} {i j : A.Index} {U : Set (Coord n)} {ψ : Coord n → Coord n}
    (hψ : (A.move h hS hs).IsLift i j U ψ) : A.IsLift i j U ψ :=
  ⟨hψ.1, hψ.2.1, hψ.2.2.1, hψ.2.2.2.1, fun r hr => h.injective (hψ.2.2.2.2 r hr)⟩

/-- A metric on the bifold carried by a homeomorphism. -/
def BifoldMetric.move {A : BifoldAtlas n I M S} (g : BifoldMetric A) {h : M ≃ₜ M}
    {hS : ∀ p, h p ∈ S' ↔ p ∈ S} {hs} : BifoldMetric (A.move h hS hs) where
  gram := g.gram
  contDiffOn_gram := g.contDiffOn_gram
  posDef_gram := g.posDef_gram
  gram_lift i j U ψ hψ := g.gram_lift i j U ψ (BifoldAtlas.isLift_of_move hψ)

variable (φ : M ≃ₘ^∞⟮I, I⟯ M) (hφ : ∀ p, φ p ∈ S' ↔ p ∈ S)

/-- A bifold carried back along a diffeomorphism of pairs. -/
def BifoldAtlas.comap (A : BifoldAtlas n I M S') : BifoldAtlas n I M S :=
  A.move φ.symm.toHomeomorph
    (fun p => (hφ _).symm.trans (iff_of_eq (congrArg (· ∈ S') (φ.apply_symm_apply p))))
    fun i x hx hf => by
      have hc := A.contMDiffAt_chart i x hx hf
      refine ⟨φ.symm.contMDiff.contMDiffAt.comp x hc, ?_⟩
      have h := mfderiv_comp x (φ.symm.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
        (hc.mdifferentiableAt (by simp))
      rw [show φ.symm.toHomeomorph ∘ A.chart i = φ.symm ∘ A.chart i from rfl, h]
      exact (φ.symm.mfderivToContinuousLinearEquiv (by simp) _).bijective.comp
        (A.bijective_mfderiv i x hx hf)

/-- A metric carried back along a diffeomorphism of pairs. -/
def BifoldMetric.comap {A : BifoldAtlas n I M S'} (g : BifoldMetric A) :
    BifoldMetric (A.comap φ hφ) :=
  g.move

namespace BifoldAtlas

variable {A : BifoldAtlas n I M S'}

/-- The diffeomorphism is an isomorphism from the bifold that is carried back. -/
theorem isBifoldIsoOn_comap : IsBifoldIsoOn (A.comap φ hφ) A univ φ.toHomeomorph := by
  constructor
  · intro i j x hx y hy _ e
    obtain ⟨U, ψ, hU, hxU, hUd, hψx, hm, hψ, hc⟩ := A.exists_lift i j x hx y hy
      ((φ.apply_symm_apply _).symm.trans e)
    exact ⟨U, ψ, hU, hxU, hUd, hψx, hm, hψ,
      fun r hr => (hc r hr).trans (φ.apply_symm_apply _).symm⟩
  · intro i j x hx y hy _ e
    obtain ⟨U, ψ, hU, hxU, hUd, hψx, hm, hψ, hc⟩ := A.exists_lift i j x hx y hy (φ.symm.injective e)
    exact ⟨U, ψ, hU, hxU, hUd, hψx, hm, hψ, fun r hr => congrArg φ.symm (hc r hr)⟩

/-- A bifold that is carried back is oriented if the bifold is. -/
theorem isOriented_comap (hA : A.IsOriented) : (A.comap φ hφ).IsOriented :=
  fun i j V ψ h => hA i j V ψ (isLift_of_move h)

/-- A diffeomorphism keeps normal coordinates along the singular set. -/
theorem isConicalAt_comap {p : M} (h : A.IsConicalAt (φ p)) : (A.comap φ hφ).IsConicalAt p := by
  obtain ⟨i, e, ψ, q, h0, hp, he, hψ, hq, hc⟩ := h
  exact ⟨i, e, φ.symm ∘ ψ, q, h0, (congrArg φ.symm hp).trans (φ.symm_apply_apply p), he,
    hψ.comp I M (φ.symm.isLocalDiffeomorph _), hq, hc.mono fun v hv => congrArg φ.symm hv⟩

end BifoldAtlas

/-- A cylindrical end that the diffeomorphism fixes is an end of the bifold carried back. -/
def ProductEnd.comap {S S' : Set (ℝ × M)} {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S'}
    {g : BifoldMetric A} {R : Set M} {A₃ : BifoldAtlas 3 I M R} {g₃ : BifoldMetric A₃} {T : Set ℝ}
    (e : ProductEnd g g₃ T) (φ : (ℝ × M) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod I⟯ (ℝ × M))
    (hφ : ∀ p, φ p ∈ S' ↔ p ∈ S) (hT : ∀ p, p.1 ∈ T → φ p = p) :
    ProductEnd (g.comap φ hφ) g₃ T where
  index := e.index
  axes_index := e.axes_index
  domain_index := e.domain_index
  chart_index i t ht x hx := (congrArg φ.symm (e.chart_index i t ht x hx)).trans
    (by rw [← hT (t, A₃.chart i x) ht, φ.symm_apply_apply, hT _ ht])
  gram_index := e.gram_index

end InstantonWeb

end
