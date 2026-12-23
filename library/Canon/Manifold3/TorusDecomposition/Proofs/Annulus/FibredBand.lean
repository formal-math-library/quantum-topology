/-
A Seifert fibration of a manifold cut along a band of circles extends over the band.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.NormalSurfaces.TorusFamily.FibredGluing
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.BandModels
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.Cut
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-!
# A fibred band

If the components of a manifold cut along a band have Seifert fibrations in which the circles of
the two sides of the band are fibres, the circles of the band fill them out to a Seifert
fibration of the manifold.

The fibrations meet along annuli, which are not open in the boundary of the cut manifold, so the
gluing along boundary tori does not apply.  A local model at a side is made of a half tube of the
cut manifold and a rectangle of the band times the circle; at a rim the half plane of the half
tube is first folded onto a quadrant.

## Main results

* `NormalSurfaces.AnnulusCut.exists_seifertFibration_attachBand`: the fibration over the band.
-/

noncomputable section

open Set Function Topology Metric Filter Manifold3 NormalSurfaces.TorusFamily
open scoped unitInterval

namespace NormalSurfaces.AnnulusCut

variable {X : Type} [TopologicalSpace X] {c : (Circle × I) × ℝ → X}

variable {r : Setoid X}

namespace IsBand

variable (hc : IsBand c)
include hc

/-- At an inner circle of the band the band itself is a model. -/
private theorem exists_nhds_inner [T2Space X]
    (hband : ∀ q : (Circle × I) × ℝ, |q.2| ≤ 1 → ∀ y,
      r (c q) y ↔ ∃ w, y = c ((w, q.1.2), q.2))
    {q : (Circle × I) × ℝ} (hq : |q.2| < 1) :
    ∃ (N : Set X) (p k : ℤ) (e : N ≃ₜ closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ {y | r y (c q)} ∧ (∀ a ∈ N, ∀ b, r a b → b ∈ N) ∧ IsCoprime p k ∧
        k ≠ 0 ∧ ∀ a b : N, r a b ↔ (fibredSolidTorus p k).r (e a) (e b) := by
  obtain ⟨⟨z₀, t₀⟩, s₀⟩ := q
  obtain ⟨a, b, hab, ht₀, hsub, -, hnear⟩ := exists_params t₀ univ_mem
  obtain ⟨δ, hδ, hs⟩ : ∃ δ, 0 < δ ∧ Icc (s₀ - δ) (s₀ + δ) ⊆ Icc (-1) 1 :=
    ⟨1 - |s₀|, sub_pos.2 hq, Icc_subset_Icc (by linarith [neg_le_abs s₀])
      (by linarith [le_abs_self s₀])⟩
  let f : ↥(Icc a b ×ℂ Icc (s₀ - δ) (s₀ + δ)) × Circle → X := fun v =>
    c ((v.2, projIcc 0 1 zero_le_one v.1.1.re), v.1.1.im)
  have hτ : ∀ v : ↥(Icc a b ×ℂ Icc (s₀ - δ) (s₀ + δ)),
      (projIcc 0 1 zero_le_one v.1.re : ℝ) = v.1.re := fun v => by
    rw [projIcc_of_mem _ (hsub v.2.1)]
  have hp : (⟨t₀, s₀⟩ : ℂ) ∈ Icc a b ×ℂ Icc (s₀ - δ) (s₀ + δ) :=
    ⟨ht₀, by constructor <;> simp [hδ.le]⟩
  have hx : f (⟨_, hp⟩, z₀) = c ((z₀, t₀), s₀) := by simp [f]
  rw [← hx]
  have hfc : Continuous f := by
    refine hc.isOpenEmbedding.continuous.comp (Continuous.prodMk (Continuous.prodMk ?_ ?_) ?_)
    exacts [continuous_snd, continuous_projIcc.comp
      (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst)),
      Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)]
  refine exists_nhds_of_disc (isCompact_Icc.reProdIm isCompact_Icc)
    (convex_rectangle _ _ _ _) ?_ hfc (fun v v' h => ?_) (fun v y => ?_) _ fun θ => ?_
  · rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]
    exact ⟨⟨(a + b) / 2, s₀⟩, ⟨by simp; linarith, by simp; linarith⟩,
      by simp [hδ], by simp [hδ]⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (hc.isOpenEmbedding.injective h)
    obtain ⟨h1, h3⟩ := Prod.mk.inj h1
    exact Prod.ext (Subtype.ext (Complex.ext
      (by rw [← hτ v.1, ← hτ v'.1, h3]) h2)) h1
  · have h : v.1.1.im ∈ Icc (s₀ - δ) (s₀ + δ) := v.1.2.2
    exact hband ((v.2, projIcc 0 1 zero_le_one v.1.1.re), v.1.1.im) (abs_le.2 (hs h)) y
  have hT : (fun p : (Circle × I) × ℝ => p.1.2) ⁻¹' {t : I | (t : ℝ) ∈ Icc a b} ∩
      Prod.snd ⁻¹' Icc (s₀ - δ) (s₀ + δ) ∈ 𝓝 ((θ, t₀), s₀) :=
    inter_mem ((continuous_snd.comp continuous_fst).continuousAt.preimage_mem_nhds hnear)
      (continuous_snd.continuousAt.preimage_mem_nhds
        (Icc_mem_nhds (by linarith) (by linarith)))
  have hfθ : f (⟨_, hp⟩, θ) = c ((θ, t₀), s₀) := by simp [f]
  rw [hfθ]
  refine mem_of_superset (hc.isOpenEmbedding.isOpenMap.image_mem_nhds hT) ?_
  rintro _ ⟨⟨⟨z, t⟩, s⟩, ⟨ht, hs'⟩, rfl⟩
  exact ⟨(⟨⟨t, s⟩, ht, hs'⟩, z), by simp [f]⟩

/-- A half tube at a circle of a side, read along the circles of the side near it. -/
private theorem exists_sideCoordinates
    (hM : Canon.IsTopologicalManifoldWithBoundary 3 X) (S : Setoid (cut c))
    (hhalf : ∀ x ∈ TopManifold.boundary 3 (cut c),
      ∃ α : {z : ℂ // 0 ≤ z.im} × Circle → cut c, IsOpenEmbedding α ∧
        (∃ θ, α (⟨0, le_rfl⟩, θ) = x) ∧ (∀ v w, S (α v) (α w) ↔ v.1 = w.1) ∧
        (∀ v y, S (α v) y → y ∈ range α) ∧
        ∀ v, α v ∈ TopManifold.boundary 3 (cut c) ↔ v.1.1.im = 0)
    {s : ℝ} (hs : |s| = 1)
    (hS : ∀ (t : I) (z : Circle) (y : cut c),
      S ⟨c ((z, t), s), hc.side_subset_cut hs (mem_range_self (z, t))⟩ y ↔
        ∃ w, (y : X) = c ((w, t), s))
    (z₀ : Circle) (t₀ : I) :
    ∃ (α : {z : ℂ // 0 ≤ z.im} × Circle → cut c) (a b : ℝ) (u : ℝ → ℝ)
      (Θ : ℝ → Circle → Circle),
      IsOpenEmbedding α ∧ (∀ v w, S (α v) (α w) ↔ v.1 = w.1) ∧
      (∀ v y, S (α v) y → y ∈ range α) ∧ a < b ∧ (t₀ : ℝ) ∈ Icc a b ∧
      Icc a b ⊆ Icc 0 1 ∧ {t : I | (t : ℝ) ∈ Icc a b} ∈ 𝓝 t₀ ∧ Continuous u ∧
      InjOn u (Icc a b) ∧ u t₀ = 0 ∧ Continuous (uncurry Θ) ∧
      (∀ t, t ∈ Icc a b → Bijective (Θ t)) ∧
      ∀ t, t ∈ Icc a b → ∀ z, (α (⟨u t, by simp⟩, Θ t z) : X) =
        c ((z, projIcc 0 1 zero_le_one t), s) := by
  have := hM.t2Space
  let P : I × Circle → cut c := fun q =>
    ⟨c ((q.2, q.1), s), hc.side_subset_cut hs (mem_range_self (q.2, q.1))⟩
  have hP : Continuous P := (hc.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _
  have hPr : ∀ q y, S (P q) y ↔ ∃ w, y = P (q.1, w) := fun q y =>
    (hS q.1 q.2 y).trans
      (exists_congr fun w => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)
  have heq : TopManifold.boundary 3 (cut c) = Canon.manifoldBoundary 3 (cut c) :=
    TopManifold.boundary_eq_other_of_other (hc.isTopologicalManifoldWithBoundary_cut hM)
  have hPb : ∀ q, P q ∈ TopManifold.boundary 3 (cut c) := fun q =>
    heq ▸ (hc.mem_boundary_cut_iff hM).2 (.inr ⟨((q.2, q.1), s), hs, rfl⟩)
  obtain ⟨α, hα, ⟨θ₀, hθ₀⟩, hαr, hαs, hαb⟩ := hhalf _ (hPb (t₀, z₀))
  have hU : {t : I | P (t, 1) ∈ range α} ∈ 𝓝 t₀ := by
    refine (hα.isOpen_range.preimage (hP.comp (by fun_prop))).mem_nhds ?_
    exact hαs _ _ (hθ₀.symm ▸ (hPr (t₀, z₀) _).2 ⟨1, rfl⟩)
  obtain ⟨a, b, hab, ht₀, hsub, hin, hnear⟩ := exists_params t₀ hU
  let τ : ℝ → I := projIcc 0 1 zero_le_one
  have hτ : ∀ {t}, t ∈ Icc a b → (τ t : ℝ) = t := fun ht => by
    simp only [τ, projIcc_of_mem _ (hsub ht)]
  have hE : ∀ e : ↥(Icc a b) × Circle, ∃ v, α v = P (τ e.1, e.2) := fun e => by
    obtain ⟨v, hv⟩ := hin (τ e.1) (by rw [hτ e.1.2]; exact e.1.2)
    exact hαs v _ (hv ▸ (hPr _ _).2 ⟨e.2, rfl⟩)
  choose E hE using hE
  have hτc : Continuous τ := continuous_projIcc
  have hEc : Continuous E := hα.isEmbedding.continuous_iff.2
    ((hP.comp (((hτc.comp continuous_subtype_val).comp continuous_fst).prodMk
      continuous_snd)).congr fun e => (hE e).symm)
  have hEim : ∀ e, (E e).1.1.im = 0 := fun e => (hαb _).1 (hE e ▸ hPb _)
  have hEfst : ∀ t θ θ', (E (t, θ)).1 = (E (t, θ')).1 := fun t θ θ' =>
    (hαr _ _).1 (by rw [hE, hE]; exact (hPr _ _).2 ⟨θ', rfl⟩)
  let π : ℝ → ↥(Icc a b) := projIcc a b hab.le
  have hπc : Continuous π := continuous_projIcc
  have hπ : ∀ t : ↥(Icc a b), π t = t := projIcc_val _
  let u : ℝ → ℝ := fun t => (E (π t, 1)).1.1.re
  let Θ : ℝ → Circle → Circle := fun t z => (E (π t, z)).2
  have hu : Continuous u := by fun_prop
  have hEu : ∀ (t : ↥(Icc a b)) θ, ((E (t, θ)).1 : ℂ) = u t := fun t θ => by
    rw [hEfst t θ 1]
    exact Complex.ext (by simp [u, hπ]) (by simp [hEim])
  have hαu : ∀ t, t ∈ Icc a b → ∀ z, α (⟨u t, by simp⟩, Θ t z) = P (τ t, z) := by
    intro t ht z
    rw [← hE (⟨t, ht⟩, z)]
    exact congrArg α (Prod.ext (Subtype.ext (hEu ⟨t, ht⟩ z).symm)
      (by simp only [Θ, show π t = ⟨t, ht⟩ from hπ ⟨t, ht⟩]))
  refine ⟨α, a, b, u, Θ, hα, hαr, hαs, hab, ht₀, hsub, hnear, hu, fun t ht t' ht' h => ?_, ?_,
    continuous_snd.comp (hEc.comp ((hπc.comp continuous_fst).prodMk continuous_snd)),
    fun t ht => ⟨fun z z' h => ?_, fun η => ?_⟩, fun t ht z => congrArg Subtype.val (hαu t ht z)⟩
  · have h2 : S (P (τ t, 1)) (P (τ t', 1)) := by
      rw [← hαu t ht 1, ← hαu t' ht' 1, hαr]
      exact Subtype.ext (by rw [show u t = u t' from h])
    obtain ⟨w, hw⟩ := (hPr _ _).1 h2
    have h3 := congrArg (fun q => (q.1.2 : ℝ)) (hc.isOpenEmbedding.injective
      (congrArg Subtype.val hw))
    simpa [hτ ht, hτ ht'] using h3.symm
  · have h := hE (⟨t₀, ht₀⟩, z₀)
    rw [show τ t₀ = t₀ from projIcc_val _ t₀, ← hθ₀] at h
    simpa [hα.injective h] using (hEu ⟨t₀, ht₀⟩ z₀).symm
  · have h1 := (hαu t ht z).symm.trans
      ((congrArg (fun w => α (⟨u t, by simp⟩, w)) h).trans (hαu t ht z'))
    exact congrArg (fun q => q.1.1) (hc.isOpenEmbedding.injective (congrArg Subtype.val h1))
  · obtain ⟨w, hw⟩ := (hPr (τ t, 1) (α (⟨u t, by simp⟩, η))).1
      (by rw [← hαu t ht 1]; exact (hαr _ _).2 rfl)
    exact ⟨w, congrArg Prod.snd (hα.injective ((hαu t ht w).trans hw.symm))⟩

/-- At a circle of a side the half tube and the band make a model. -/
private theorem exists_nhds_side
    (hM : Canon.IsTopologicalManifoldWithBoundary 3 X) (S : Setoid (cut c))
    (hhalf : ∀ x ∈ TopManifold.boundary 3 (cut c),
      ∃ α : {z : ℂ // 0 ≤ z.im} × Circle → cut c, IsOpenEmbedding α ∧
        (∃ θ, α (⟨0, le_rfl⟩, θ) = x) ∧ (∀ v w, S (α v) (α w) ↔ v.1 = w.1) ∧
        (∀ v y, S (α v) y → y ∈ range α) ∧
        ∀ v, α v ∈ TopManifold.boundary 3 (cut c) ↔ v.1.1.im = 0)
    (hcut : ∀ a b : cut c, r a b ↔ S a b) (hsat : ∀ (a : cut c) y, r a y → y ∈ cut c)
    (hband : ∀ q : (Circle × I) × ℝ, |q.2| ≤ 1 → ∀ y,
      r (c q) y ↔ ∃ w, y = c ((w, q.1.2), q.2))
    (z₀ : Circle) (t₀ : I) {s : ℝ} (hs : |s| = 1) :
    ∃ (N : Set X) (p k : ℤ) (e : N ≃ₜ closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ {y | r y (c ((z₀, t₀), s))} ∧ (∀ a ∈ N, ∀ b, r a b → b ∈ N) ∧ IsCoprime p k ∧
        k ≠ 0 ∧ ∀ a b : N, r a b ↔ (fibredSolidTorus p k).r (e a) (e b) := by
  have := hM.t2Space
  have hss : s * s = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
  obtain ⟨α, a, b, u, Θ, hα, hαr, hαs, hab, ht₀, hsub, hnear, hu, hui, hu0, hΘc, hΘ, hαc⟩ :=
    hc.exists_sideCoordinates hM S hhalf hs
      (fun t z y => (hcut _ y).symm.trans (hband ((z, t), s) hs.le y)) z₀ t₀
  obtain ⟨δ, hδ, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 := ⟨1 / 2, by norm_num, le_rfl⟩
  obtain ⟨κ, hκ, hκe, hκi, hκim, hκn⟩ := exists_edgeFold hab ht₀ hδ hu hui hu0
  let τ : ℝ → I := projIcc 0 1 zero_le_one
  have hτc : Continuous τ := continuous_projIcc
  have hτ : ∀ {t}, t ∈ Icc a b → (τ t : ℝ) = t := fun ht => by
    simp only [τ, projIcc_of_mem _ (hsub ht)]
  have hτt₀ : τ t₀ = t₀ := projIcc_val _ t₀
  -- the model
  let K : ℂ → {z : ℂ // 0 ≤ z.im} := fun w =>
    ⟨κ (Complex.equivRealProdCLM.symm (w.re, max w.im 0)), hκim _ (by simp)⟩
  have hK : Continuous K := (hκ.comp (by fun_prop)).subtype_mk _
  let D : Set ℂ := Icc a b ×ℂ Icc (-δ) δ
  have hKeq : ∀ w : ℂ, 0 ≤ w.im → (K w : ℂ) = κ w := fun w hw =>
    congrArg κ (Complex.ext (by simp) (by simp [hw]))
  let up : D × Circle → X := fun v => α (K v.1, Θ v.1.1.re v.2)
  let down : D × Circle → X := fun v => c ((v.2, τ v.1.1.re), s * (1 + v.1.1.im))
  have hedge : ∀ v : D × Circle, v.1.1.im = 0 → up v = down v := fun v hv => by
    have h1 : K v.1 = ⟨u v.1.1.re, by simp⟩ := Subtype.ext (by
      rw [hKeq _ hv.ge, show (v.1.1 : ℂ) = (v.1.1.re : ℂ) from
        Complex.ext rfl (by simp [hv])]
      simpa using hκe _ v.1.2.1)
    simp only [up, down, h1, hv, add_zero, mul_one]
    exact hαc _ v.1.2.1 v.2
  have hlev : ∀ v : D × Circle, v.1.1.im ≤ 0 → |s * (1 + v.1.1.im)| = 1 + v.1.1.im :=
    fun v hv => by
      rw [abs_mul, hs, one_mul, abs_of_nonneg (by linarith [v.1.2.2.1])]
  have hupc : Continuous up := by
    refine continuous_subtype_val.comp (hα.continuous.comp ((hK.comp (by fun_prop)).prodMk ?_))
    exact hΘc.comp (f := fun v : D × Circle => (v.1.1.re, v.2)) (by fun_prop)
  have hdownc : Continuous down := by
    refine hc.isOpenEmbedding.continuous.comp (Continuous.prodMk (Continuous.prodMk ?_ ?_) ?_)
    exacts [continuous_snd, hτc.comp (by fun_prop), by fun_prop]
  have hupi : ∀ v v' : D × Circle, 0 ≤ v.1.1.im → 0 ≤ v'.1.1.im → up v = up v' → v = v' :=
    fun v v' hv hv' h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hα.injective (Subtype.ext h))
      have h3 : v.1.1 = v'.1.1 := hκi ⟨v.1.2.1, hv, v.1.2.2.2⟩ ⟨v'.1.2.1, hv', v'.1.2.2.2⟩
        (by rw [← hKeq _ hv, ← hKeq _ hv', h1])
      rw [h3] at h2
      exact Prod.ext (Subtype.ext h3) ((hΘ _ v'.1.2.1).1 h2)
  obtain ⟨f, hfc, hfi, hup, hdown⟩ := exists_glued (h := fun v : D × Circle => v.1.1.im)
    (by fun_prop) hupc hdownc hedge hupi (fun v v' hv hv' h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hc.isOpenEmbedding.injective h)
      obtain ⟨h1, h3⟩ := Prod.mk.inj h1
      have h4 : v.1.1.re = v'.1.1.re := by rw [← hτ v.1.2.1, ← hτ v'.1.2.1, h3]
      have h5 : v.1.1.im = v'.1.1.im := by
        linear_combination s * h2 - (v.1.1.im - v'.1.1.im) * hss
      exact Prod.ext (Subtype.ext (Complex.ext h4 h5)) h1)
    (fun v v' hv hv' h => by
      have h1 : down v' ∈ cut c := h ▸ Subtype.coe_prop _
      have h2 := hc.mem_cut_iff.1 h1
      rw [hlev v' hv'] at h2
      linarith)
  have hfr : ∀ v y, r (f v) y ↔ ∃ θ, y = f (v.1, θ) := fun v y => by
    rcases le_total 0 v.1.1.im with hv | hv
    · have hv' : ∀ θ, f (v.1, θ) = up (v.1, θ) := fun θ => hup (v.1, θ) hv
      rw [hup v hv]
      constructor
      · intro h
        have hy := hsat _ y h
        have h1 : S (α (K v.1, Θ v.1.1.re v.2)) ⟨y, hy⟩ := (hcut _ _).1 h
        obtain ⟨⟨k, η⟩, hk⟩ := hαs _ _ h1
        obtain rfl : K v.1 = k := (hαr _ (k, η)).1 (hk.symm ▸ h1)
        obtain ⟨θ, hθ⟩ := (hΘ v.1.1.re v.1.2.1).2 η
        exact ⟨θ, by rw [hv']; simp only [up, hθ, hk]⟩
      · rintro ⟨θ, rfl⟩
        rw [hv']
        exact (hcut _ _).2 ((hαr _ _).2 rfl)
    · rw [hdown v hv, hband _ (by rw [hlev v hv]; linarith)]
      exact exists_congr fun θ => by rw [hdown (v.1, θ) hv]
  have hp : (⟨t₀, 0⟩ : ℂ) ∈ D := ⟨ht₀, by constructor <;> simp [hδ.le]⟩
  have hxθ : ∀ θ, f (⟨_, hp⟩, θ) = c ((θ, t₀), s) := fun θ => by
    rw [hdown _ le_rfl]
    simp [down, hτt₀]
  rw [← hxθ z₀]
  refine exists_nhds_of_disc (isCompact_Icc.reProdIm isCompact_Icc)
    (convex_rectangle _ _ _ _) ?_ hfc hfi hfr _ fun θ => ?_
  · rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]
    exact ⟨⟨(a + b) / 2, 0⟩, ⟨by simp; linarith, by simp; linarith⟩, by simp [hδ], by simp [hδ]⟩
  rw [hxθ θ]
  -- inside the cut manifold the upper half covers, inside the band the lower half
  set H : Set {z : ℂ // 0 ≤ z.im} := Subtype.val ⁻¹' (κ '' (Icc a b ×ℂ Icc 0 δ))
  have hH : H ∈ 𝓝 (⟨(u t₀ : ℂ), by simp⟩ : {z : ℂ // 0 ≤ z.im}) := by
    rw [show (⟨(u t₀ : ℂ), by simp⟩ : {z : ℂ // 0 ≤ z.im}) = ⟨0, le_rfl⟩ from
      Subtype.ext (by simp [hu0])]
    exact (preimage_coe_mem_nhds_subtype (s := {z : ℂ | 0 ≤ z.im})
      (a := ⟨0, show (0 : ℝ) ≤ (0 : ℂ).im from le_rfl⟩)).2 hκn
  have hAX : Subtype.val '' (α '' (H ×ˢ univ)) ∈ 𝓝[cut c] (c ((θ, t₀), s)) := by
    rw [show c ((θ, t₀), s) = _ from
      ((hαc t₀ ht₀ θ).trans (by rw [projIcc_val _ t₀])).symm, ← map_nhds_subtype_val]
    exact image_mem_map (hα.isOpenMap.image_mem_nhds (prod_mem_nhds hH univ_mem))
  obtain ⟨V, hV, hVA⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hAX
  have hT : (fun p : (Circle × I) × ℝ => p.1.2) ⁻¹' {t : I | (t : ℝ) ∈ Icc a b} ∩
      (fun p : (Circle × I) × ℝ => s * p.2) ⁻¹' Ioi (1 - δ) ∈ 𝓝 ((θ, t₀), s) :=
    inter_mem ((continuous_snd.comp continuous_fst).continuousAt.preimage_mem_nhds hnear)
      ((continuous_const.mul continuous_snd).continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (by simp only [Pi.mul_apply]; rw [hss]; linarith)))
  refine mem_of_superset (inter_mem hV (hc.isOpenEmbedding.isOpenMap.image_mem_nhds hT)) ?_
  rintro _ ⟨hyV, ⟨⟨z, t⟩, s'⟩, ⟨ht, hs'⟩, rfl⟩
  rcases le_total 1 |s'| with h | h
  · obtain ⟨_, ⟨⟨k, η⟩, ⟨⟨w, hw, hwk⟩, -⟩, rfl⟩, hky⟩ := hVA ⟨hyV, hc.mem_cut_iff.2 h⟩
    obtain ⟨θ', hθ'⟩ := (hΘ w.re hw.1).2 η
    have hwD : w ∈ D := ⟨hw.1, (neg_nonpos.2 hδ.le).trans hw.2.1, hw.2.2⟩
    refine ⟨(⟨w, hwD⟩, θ'), ?_⟩
    rw [hup (⟨w, hwD⟩, θ') hw.2.1, ← hky]
    simp only [up, show K w = k from Subtype.ext ((hKeq w hw.2.1).trans hwk), hθ']
  · have h1 : s * s' ≤ 1 := (le_abs_self _).trans (by rw [abs_mul, hs, one_mul]; exact h)
    have hwD : (⟨t, s * s' - 1⟩ : ℂ) ∈ D :=
      ⟨ht, by linarith [show 1 - δ < s * s' from hs'], by simp only; linarith⟩
    refine ⟨(⟨_, hwD⟩, z), ?_⟩
    rw [hdown (⟨_, hwD⟩, z) (by simpa using h1)]
    simp [down, τ, ← mul_assoc, hss]

end IsBand

/-- Fibrations of the components of the cut manifold are one partition of it, with local models,
half tubes at its boundary and the circles of the sides as classes. -/
private theorem exists_componentSetoid (hc : IsBand c)
    (hM : Canon.IsTopologicalManifoldWithBoundary 3 X)
    (hS : ∀ Z : Set X, (∃ x ∈ cut c, Z = connectedComponentIn (cut c) x) →
      ∃ S : SeifertFibration Z, ∀ (t : I) (s : ℝ), s = 1 ∨ s = -1 →
        (range fun z => c ((z, t), s)) ⊆ Z →
        (Subtype.val ⁻¹' range fun z => c ((z, t), s) : Set Z) ∈ S.fibres.classes) :
    ∃ sA : Setoid (cut c),
    (∀ a : cut c, ∃ (N : Set (cut c)) (p q : ℤ) (e : N ≃ₜ closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ {y | sA y a} ∧ (∀ v ∈ N, ∀ w, sA v w → w ∈ N) ∧ IsCoprime p q ∧ q ≠ 0 ∧
        ∀ v w : N, sA v w ↔ (fibredSolidTorus p q).r (e v) (e w)) ∧
    (∀ x ∈ TopManifold.boundary 3 (cut c),
      ∃ α : {z : ℂ // 0 ≤ z.im} × Circle → cut c, IsOpenEmbedding α ∧
        (∃ θ, α (⟨0, le_rfl⟩, θ) = x) ∧ (∀ v w, sA (α v) (α w) ↔ v.1 = w.1) ∧
        (∀ v y, sA (α v) y → y ∈ range α) ∧
        ∀ v, α v ∈ TopManifold.boundary 3 (cut c) ↔ v.1.1.im = 0) ∧
    ∀ (q : (Circle × I) × ℝ) (hq : c q ∈ cut c), |q.2| = 1 → ∀ y : cut c,
      sA ⟨c q, hq⟩ y ↔ ∃ w, (y : X) = c ((w, q.1.2), q.2) := by
  have := hM.t2Space
  have := (hc.isTopologicalManifoldWithBoundary_cut hM).locallyPathConnectedSpace
  choose SZ hSZ using hS
  -- the partition of the cut manifold by the fibres of its components
  let Z : cut c → Set X := fun a => connectedComponentIn (cut c) a
  have hZ : ∀ a, ∃ x ∈ cut c, Z a = connectedComponentIn (cut c) x := fun a => ⟨a, a.2, rfl⟩
  have hmem : ∀ a, (a : X) ∈ Z a := fun a => mem_connectedComponentIn a.2
  have hZeq : ∀ {Y : Set X}, (∃ x ∈ cut c, Y = connectedComponentIn (cut c) x) →
      ∀ {a : cut c}, (a : X) ∈ Y → Y = Z a := by
    rintro Y ⟨x, hx, rfl⟩ a ha
    exact connectedComponentIn_eq ha
  let R : cut c → cut c → Prop := fun a b => ∃ (Y : Set X)
    (h : ∃ x ∈ cut c, Y = connectedComponentIn (cut c) x) (u v : Y),
      (SZ Y h).fibres u v ∧ (u : X) = a ∧ (v : X) = b
  have hR : ∀ {Y : Set X} (h : ∃ x ∈ cut c, Y = connectedComponentIn (cut c) x) (u v : Y)
      {a b : cut c}, (u : X) = a → (v : X) = b → (R a b ↔ (SZ Y h).fibres u v) := by
    intro Y h u v a b hu hv
    refine ⟨?_, fun huv => ⟨Y, h, u, v, huv, hu, hv⟩⟩
    rintro ⟨Y', h', u', v', huv, hu', hv'⟩
    obtain rfl : Y = Y' := (hZeq h (hu ▸ u.2)).trans (hZeq h' (hu' ▸ u'.2)).symm
    rwa [Subtype.ext (hu.trans hu'.symm), Subtype.ext (hv.trans hv'.symm)]
  have hRsame : ∀ {a b}, R a b → (b : X) ∈ Z a := fun {a b} ⟨Y, h, u, v, _, hu, hv⟩ =>
    hZeq h (hu ▸ u.2) ▸ hv ▸ v.2
  let sA : Setoid (cut c) := ⟨R, fun a => (hR (hZ a) ⟨a, hmem a⟩ ⟨a, hmem a⟩ rfl rfl).2
    ((SZ _ (hZ a)).fibres.refl _), fun {a b} ⟨Y, h, u, v, huv, hu, hv⟩ =>
      ⟨Y, h, v, u, (SZ Y h).fibres.symm huv, hv, hu⟩, fun {a b d} hab hbd => by
      obtain ⟨Y, h, u, v, huv, hu, hv⟩ := hab
      have hd : (d : X) ∈ Y := hZeq h (hv ▸ v.2) ▸ hRsame hbd
      exact ⟨Y, h, u, ⟨d, hd⟩,
        (SZ Y h).fibres.trans huv ((hR h v ⟨d, hd⟩ hv rfl).1 hbd), hu, rfl⟩⟩
  have hsub : ∀ a, Z a ⊆ cut c := fun a => connectedComponentIn_subset _ _
  have hinc : ∀ a, IsOpenEmbedding (inclusion (hsub a)) := fun a => by
    refine ⟨.inclusion (hsub a), ?_⟩
    rw [range_inclusion]
    have h : {y : cut c | (y : X) ∈ Z a} = connectedComponent a := by
      show Subtype.val ⁻¹' connectedComponentIn (cut c) a = _
      rw [connectedComponentIn_eq_image a.2, Subtype.val_injective.preimage_image]
    exact h ▸ isOpen_connectedComponent
  have hincR : ∀ a u v, (SZ _ (hZ a)).fibres u v ↔
      sA (inclusion (hsub a) u) (inclusion (hsub a) v) :=
    fun a u v => (hR (hZ a) u v rfl rfl).symm
  have hincs : ∀ a u y, sA (inclusion (hsub a) u) y → y ∈ range (inclusion (hsub a)) :=
    fun a u y h => ⟨⟨y, by rw [hZeq (hZ a) (a := inclusion (hsub a) u) u.2]; exact hRsame h⟩, rfl⟩
  have hloc : ∀ a : cut c, ∃ (N : Set (cut c)) (p q : ℤ)
      (e : N ≃ₜ closedBall (0 : ℂ) 1 × Circle), N ∈ 𝓝ˢ {y | sA y a} ∧
        (∀ v ∈ N, ∀ w, sA v w → w ∈ N) ∧ IsCoprime p q ∧ q ≠ 0 ∧
          ∀ v w : N, sA v w ↔ (fibredSolidTorus p q).r (e v) (e w) := fun a =>
    have h := exists_nhds_of_isOpenEmbedding (U := Z a) (Y := cut c) (hinc a)
      (s := (SZ _ (hZ a)).fibres) (r := sA) (u := ⟨a, hmem a⟩) (hincR a) (hincs a)
      ((SZ _ (hZ a)).exists_nhds ⟨a, hmem a⟩)
    have e : inclusion (hsub a) ⟨a, hmem a⟩ = a := Subtype.ext rfl
    e ▸ h
  have hhalf : ∀ x ∈ TopManifold.boundary 3 (cut c),
      ∃ α : {z : ℂ // 0 ≤ z.im} × Circle → cut c, IsOpenEmbedding α ∧
        (∃ θ, α (⟨0, le_rfl⟩, θ) = x) ∧ (∀ v w, sA (α v) (α w) ↔ v.1 = w.1) ∧
        (∀ v y, sA (α v) y → y ∈ range α) ∧
        ∀ v, α v ∈ TopManifold.boundary 3 (cut c) ↔ v.1.1.im = 0 := fun x hx => by
    obtain ⟨α, hα, ⟨θ, hθ⟩, hαr, hαs, hαb⟩ := exists_halfTube (SZ _ (hZ x))
      ((TopManifold.mem_boundary_iff_of_isOpenEmbedding (hinc x) ⟨x, hmem x⟩).1 hx)
    refine ⟨inclusion (hsub x) ∘ α, (hinc x).comp hα, ⟨θ, congrArg (inclusion (hsub x)) hθ⟩,
      fun v w => (hincR x _ _).symm.trans (hαr v w), fun v y h => ?_,
      fun v => (TopManifold.mem_boundary_iff_of_isOpenEmbedding (hinc x) (α v)).trans (hαb v)⟩
    obtain ⟨u, rfl⟩ := hincs x _ y h
    obtain ⟨w, rfl⟩ := hαs v u ((hincR x _ _).2 h)
    exact ⟨w, rfl⟩
  have hside : ∀ (q : (Circle × I) × ℝ) (hq : c q ∈ cut c), |q.2| = 1 → ∀ y : cut c,
      sA ⟨c q, hq⟩ y ↔ ∃ w, (y : X) = c ((w, q.1.2), q.2) := fun q hq hs y => by
    set a : cut c := ⟨c q, hq⟩
    have hcZ : (range fun z => c ((z, q.1.2), q.2)) ⊆ Z a :=
      (isPreconnected_range (hc.isOpenEmbedding.continuous.comp
        (by fun_prop : Continuous fun z : Circle => ((z, q.1.2), q.2)))).subset_connectedComponentIn
        ⟨q.1.1, rfl⟩ (range_subset_iff.2 fun z => hc.mem_cut_iff.2 hs.ge)
    have hclass := hSZ _ (hZ a) q.1.2 q.2 ((abs_eq zero_le_one).1 hs) hcZ
    have heq := Setoid.eq_of_mem_classes hclass (show (⟨a, hmem a⟩ : Z a) ∈ _ from ⟨q.1.1, rfl⟩)
      ((SZ _ (hZ a)).fibres.mem_classes _) ((SZ _ (hZ a)).fibres.refl _)
    constructor
    · intro h
      have hy : (y : X) ∈ Z a := hRsame h
      have h1 : (⟨y, hy⟩ : Z a) ∈ {v | (SZ _ (hZ a)).fibres v ⟨a, hmem a⟩} :=
        (SZ _ (hZ a)).fibres.symm ((hR (hZ a) ⟨a, hmem a⟩ ⟨y, hy⟩ rfl rfl).1 h)
      rw [← heq] at h1
      obtain ⟨w, hw⟩ := h1
      exact ⟨w, hw.symm⟩
    · rintro ⟨w, hw⟩
      have h1 : (⟨y, hw ▸ hcZ ⟨w, rfl⟩⟩ : Z a) ∈
          (Subtype.val ⁻¹' range fun z => c ((z, q.1.2), q.2) : Set (Z a)) := ⟨w, hw.symm⟩
      rw [heq] at h1
      exact (hR (hZ a) ⟨a, hmem a⟩ _ rfl rfl).2 ((SZ _ (hZ a)).fibres.symm h1)
  exact ⟨sA, hloc, hhalf, hside⟩

/-- A partition of the cut manifold with local models, half tubes and the circles of the sides as
classes extends by the circles of the band. -/
private theorem exists_seifertFibration_of_setoid [CompactSpace X] (hc : IsBand c)
    (hXo : IsOrientableManifold X) (hM : Canon.IsTopologicalManifoldWithBoundary 3 X)
    (sA : Setoid (cut c))
    (hloc : ∀ a : cut c, ∃ (N : Set (cut c)) (p q : ℤ) (e : N ≃ₜ closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ {y | sA y a} ∧ (∀ v ∈ N, ∀ w, sA v w → w ∈ N) ∧ IsCoprime p q ∧ q ≠ 0 ∧
        ∀ v w : N, sA v w ↔ (fibredSolidTorus p q).r (e v) (e w))
    (hhalf : ∀ x ∈ TopManifold.boundary 3 (cut c),
      ∃ α : {z : ℂ // 0 ≤ z.im} × Circle → cut c, IsOpenEmbedding α ∧
        (∃ θ, α (⟨0, le_rfl⟩, θ) = x) ∧ (∀ v w, sA (α v) (α w) ↔ v.1 = w.1) ∧
        (∀ v y, sA (α v) y → y ∈ range α) ∧
        ∀ v, α v ∈ TopManifold.boundary 3 (cut c) ↔ v.1.1.im = 0)
    (hside : ∀ (q : (Circle × I) × ℝ) (hq : c q ∈ cut c), |q.2| = 1 → ∀ y : cut c,
      sA ⟨c q, hq⟩ y ↔ ∃ w, (y : X) = c ((w, q.1.2), q.2)) :
    ∃ S : SeifertFibration X, ∀ (t : I) (s : ℝ), |s| ≤ 1 →
      (range fun z => c ((z, t), s)) ∈ S.fibres.classes := by
  classical
  have := hM.t2Space
  -- the classes: those of the components and the circles of the band
  let circle : (Circle × I) × ℝ → Set X := fun q => range fun z => c ((z, q.1.2), q.2)
  have houter : ∀ x, x ∉ cut c → ∃ q : (Circle × I) × ℝ, c q = x := fun x hx => by
    obtain ⟨q, -, hq⟩ := not_not.1 hx
    exact ⟨q, hq⟩
  let Cl : X → Set X := fun x =>
    if hx : x ∈ cut c then Subtype.val '' {y : cut c | sA ⟨x, hx⟩ y}
    else circle (houter x hx).choose
  have hClcut : ∀ a : cut c, Cl a = Subtype.val '' {y : cut c | sA a y} := fun a => dif_pos a.2
  have hClband : ∀ q : (Circle × I) × ℝ, |q.2| ≤ 1 → Cl (c q) = circle q := fun q hq => by
    rcases hq.lt_or_eq with h | h
    · have hx : c q ∉ cut c := fun hx => (hc.mem_cut_iff.1 hx).not_gt h
      rw [show Cl (c q) = circle (houter _ hx).choose from dif_neg hx,
        hc.isOpenEmbedding.injective (houter _ hx).choose_spec]
    · have hx : c q ∈ cut c := hc.mem_cut_iff.2 h.ge
      rw [show Cl (c q) = _ from dif_pos hx]
      ext y
      refine ⟨?_, fun ⟨w, hw⟩ => ⟨⟨y, hw ▸ hc.mem_cut_iff.2 h.ge⟩,
        (hside q hx h _).2 ⟨w, hw.symm⟩, rfl⟩⟩
      rintro ⟨b, hb, rfl⟩
      obtain ⟨w, hw⟩ := (hside q hx h b).1 hb
      exact ⟨w, hw.symm⟩
  have hcases : ∀ x, (∃ a : cut c, (a : X) = x) ∨ ∃ q, |q.2| < 1 ∧ c q = x := fun x => by
    by_cases hx : x ∈ cut c
    exacts [.inl ⟨⟨x, hx⟩, rfl⟩, .inr (not_not.1 hx)]
  have hrefl : ∀ x, x ∈ Cl x := fun x => by
    rcases hcases x with ⟨a, rfl⟩ | ⟨q, hq, rfl⟩
    · exact hClcut a ▸ ⟨a, sA.refl a, rfl⟩
    · exact hClband q hq.le ▸ ⟨q.1.1, rfl⟩
  have hconst : ∀ x y, y ∈ Cl x → Cl y = Cl x := fun x y hy => by
    rcases hcases x with ⟨a, rfl⟩ | ⟨q, hq, rfl⟩
    · rw [hClcut] at hy ⊢
      obtain ⟨b, hb, rfl⟩ := hy
      rw [hClcut]
      congr 1
      ext y
      exact ⟨fun h => sA.trans hb h, fun h => sA.trans (sA.symm hb) h⟩
    · rw [hClband q hq.le] at hy ⊢
      obtain ⟨w, rfl⟩ := hy
      exact hClband ((w, q.1.2), q.2) hq.le
  let r : Setoid X := Setoid.ker Cl
  have hr : ∀ x y, r x y ↔ y ∈ Cl x := fun x y =>
    ⟨fun h => (show Cl x = Cl y from h) ▸ hrefl y, fun h => (hconst x y h).symm⟩
  have hcut : ∀ a b : cut c, r a b ↔ sA a b := fun a b => by
    rw [hr, hClcut]
    refine ⟨?_, fun h => ⟨b, h, rfl⟩⟩
    rintro ⟨b', hb', h⟩
    exact Subtype.ext h ▸ hb'
  have hsat : ∀ (a : cut c) y, r a y → y ∈ cut c := fun a y h => by
    rw [hr, hClcut] at h
    obtain ⟨b, -, rfl⟩ := h
    exact b.2
  have hband : ∀ q : (Circle × I) × ℝ, |q.2| ≤ 1 → ∀ y,
      r (c q) y ↔ ∃ w, y = c ((w, q.1.2), q.2) := fun q hq y => by
    rw [hr, hClband q hq]
    exact exists_congr fun w => eq_comm
  refine ⟨SeifertFibration.ofLocalModels hXo r fun x => ?_, fun t s hs => ⟨c ((1, t), s), ?_⟩⟩
  swap
  · ext y
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨z, rfl⟩
      exact r.symm ((hband ((1, t), s) hs _).2 ⟨z, rfl⟩)
    · obtain ⟨w, rfl⟩ := (hband ((1, t), s) hs y).1 (r.symm h)
      exact mem_range_self w
  by_cases hx : x ∈ c '' {q | |q.2| ≤ 1}
  · obtain ⟨⟨⟨z, t⟩, s⟩, hs, rfl⟩ := hx
    rcases (show |s| ≤ 1 from hs).lt_or_eq with h | h
    exacts [hc.exists_nhds_inner hband h, hc.exists_nhds_side hM sA hhalf hcut hsat hband z t h]
  -- away from the band the fibration is the given one
  have hxcut : x ∈ cut c := fun ⟨q, hq, h⟩ => hx ⟨q, (show |q.2| < 1 from hq).le, h⟩
  let U : Set (cut c) := Subtype.val ⁻¹' (c '' {q | |q.2| ≤ 1})ᶜ
  have hU : IsOpen U :=
    hc.isCompact_closedBand.isClosed.isOpen_compl.preimage continuous_subtype_val
  have hUsat : ∀ a ∈ U, ∀ b, sA a b → b ∈ U := by
    rintro a ha b hab ⟨q, hq, hqb⟩
    have h : r (c q) a := by rw [hqb]; exact (hcut b a).2 (sA.symm hab)
    obtain ⟨w, hw⟩ := (hband q hq a).1 h
    exact ha ⟨((w, q.1.2), q.2), hq, hw.symm⟩
  have hj : IsOpenEmbedding fun v : U => ((v : cut c) : X) := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    have : range (fun v : U => ((v : cut c) : X)) = (c '' {q | |q.2| ≤ 1})ᶜ := by
      ext y
      exact ⟨fun ⟨v, hv⟩ => hv ▸ v.2, fun hy =>
        ⟨⟨⟨y, fun ⟨q, hq, h⟩ => hy ⟨q, (show |q.2| < 1 from hq).le, h⟩⟩, hy⟩, rfl⟩⟩
    rw [this]
    exact hc.isCompact_closedBand.isClosed.isOpen_compl
  exact exists_nhds_of_isOpenEmbedding hj (s := Setoid.comap Subtype.val sA) (r := r)
    (u := ⟨⟨x, hxcut⟩, hx⟩) (fun a b => (hcut a b).symm)
    (fun a y h => ⟨⟨⟨y, hsat _ y h⟩, hUsat _ a.2 _ ((hcut a.1 ⟨y, hsat _ y h⟩).1 h)⟩, rfl⟩)
    (exists_nhds_restrict hloc U hU hUsat _)

/-- **The fibration over a band.**  Fibrations of the components of the manifold cut along a
band, in which the circles of both sides are fibres, extend by the circles of the band. -/
theorem exists_seifertFibration_attachBand [CompactSpace X] (hc : IsBand c)
    (hXo : IsOrientableManifold X) (hM : Canon.IsTopologicalManifoldWithBoundary 3 X)
    (hS : ∀ Z : Set X, (∃ x ∈ cut c, Z = connectedComponentIn (cut c) x) →
      ∃ S : SeifertFibration Z, ∀ (t : I) (s : ℝ), s = 1 ∨ s = -1 →
        (range fun z => c ((z, t), s)) ⊆ Z →
        (Subtype.val ⁻¹' range fun z => c ((z, t), s) : Set Z) ∈ S.fibres.classes) :
    ∃ S : SeifertFibration X, ∀ (t : I) (s : ℝ), |s| ≤ 1 →
      (range fun z => c ((z, t), s)) ∈ S.fibres.classes := by
  obtain ⟨sA, hloc, hhalf, hside⟩ := exists_componentSetoid hc hM hS
  exact exists_seifertFibration_of_setoid hc hXo hM sA hloc hhalf hside

end NormalSurfaces.AnnulusCut
