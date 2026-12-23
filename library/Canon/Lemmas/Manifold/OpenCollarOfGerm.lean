/-
Collars over a bottom that need not be compact.
-/
import Canon.Lemmas.Manifold.CollarTwist
import Canon.Lemmas.Manifold.EmbeddedCollar
import Canon.Lemmas.Manifold.ProperFunction
import Mathlib.Geometry.Manifold.Metrizable

/-!
# Collars over a bottom that need not be compact

A map of the half-open cylinder over a manifold `S` into a manifold with boundary which is a local
diffeomorphism along the bottom and embeds the bottom as a closed set is squeezed to a collar, an
open embedding of the whole cylinder.  The width of the collar varies with the point of `S`, and the
parts of bounded height are closed.

## Main results

* `Manifold.exists_isOpen_injOn_of_isEmbedding`: a locally injective map which embeds a set is
  injective near the set.
* `Manifold.exists_contMDiff_width`: a smooth width inside an open set.
* `Manifold.exists_closedCollar_of_germ`: the collar.
-/

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Manifold

/-- A continuous map which embeds a subspace and is injective near each of its points is injective
on an open set about it. -/
theorem exists_isOpen_injOn_of_isEmbedding {A Z W : Type*} [TopologicalSpace A]
    [TopologicalSpace Z] [MetrizableSpace Z] [TopologicalSpace W] [MetrizableSpace W] {i : A → Z}
    (hi : Continuous i) {f : Z → W} (hf : Continuous f) (hfi : IsEmbedding (f ∘ i))
    (hl : ∀ a, ∃ u ∈ 𝓝 (i a), InjOn f u) : ∃ V, IsOpen V ∧ range i ⊆ V ∧ InjOn f V := by
  let := metrizableSpaceMetric Z
  let := metrizableSpaceMetric W
  have h : ∀ a, ∃ δ > 0, ∃ r, δ ≤ r / 2 ∧ InjOn f (Metric.ball (i a) r) ∧
      ∀ b, dist (f (i b)) (f (i a)) < 2 * δ → dist (i b) (i a) < r / 2 := fun a => by
    obtain ⟨u, hu, hinj⟩ := hl a
    obtain ⟨r, hr, hru⟩ := Metric.mem_nhds_iff.1 hu
    obtain ⟨η, hη, h⟩ := ((Metric.nhds_basis_ball (x := f (i a))).comap (f ∘ i)).mem_iff.1
      (hfi.nhds_eq_comap a ▸ hi.continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds (i a) (half_pos hr)))
    exact ⟨min (r / 2) (η / 2), by positivity, r, min_le_left _ _, hinj.mono hru, fun b hb =>
      h (show dist (f (i b)) (f (i a)) < η by linarith [min_le_right (r / 2) (η / 2)])⟩
  choose δ hδ r hδr hinj hb using h
  refine ⟨⋃ a, Metric.ball (i a) (δ a) ∩ f ⁻¹' Metric.ball (f (i a)) (δ a),
    isOpen_iUnion fun a => Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage hf),
    range_subset_iff.2 fun a => mem_iUnion.2 ⟨a, Metric.mem_ball_self (hδ _),
      Metric.mem_ball_self (hδ _)⟩, fun x hx y hy hxy => ?_⟩
  obtain ⟨a, hxa, hfa⟩ := mem_iUnion.1 hx
  obtain ⟨b, hyb, hfb⟩ := mem_iUnion.1 hy
  wlog hab : δ b ≤ δ a generalizing x y a b
  · exact (this y hy x hx hxy.symm b hyb hfb a hxa hfa (le_of_not_ge hab)).symm
  rw [Metric.mem_ball] at hxa hyb
  rw [mem_preimage, Metric.mem_ball] at hfa hfb
  rw [hxy] at hfa
  have h1 := hb a b (by linarith [dist_triangle_left (f (i b)) (f (i a)) (f y)])
  exact hinj a (Metric.mem_ball.2 (by linarith [hδr a, hδ a]))
    (Metric.mem_ball.2 (by linarith [hδr a, dist_triangle y (i b) (i a)])) hxy

variable {m : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin m)) S]
  [IsManifold (𝓡 m) ∞ S] [T2Space S] [SigmaCompactSpace S]

/-- An open set of the half-open cylinder that contains the bottom contains all heights below a
smooth positive function. -/
theorem exists_contMDiff_width {O : Set (EuclideanHalfSpace 1 × S)} (hO : IsOpen O)
    (h0 : ∀ x, (halfLineMk 0, x) ∈ O) :
    ∃ ε : S → ℝ, ContMDiff (𝓡 m) 𝓘(ℝ) ∞ ε ∧
      ∀ x, 0 < ε x ∧ ∀ t, halfLineCoord t < ε x → (t, x) ∈ O := by
  obtain ⟨ε, hε⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (𝓡 m) (n := ⊤)
    (t := fun x => {r : ℝ | 0 < r ∧ ∀ t, halfLineCoord t < r → (t, x) ∈ O})
    (fun x => OrdConnected.convex (ordConnected_def.2 fun a ha b hb r hr => ⟨ha.1.trans_le hr.1,
      fun t ht => hb.2 t (ht.trans_le hr.2)⟩)) fun x => by
      obtain ⟨u, v, hu, h0u, hv, hxv, huv⟩ := mem_nhds_prod_iff'.1 (hO.mem_nhds (h0 x))
      obtain ⟨r, hr, hru⟩ := exists_halfLineCoord_lt_subset hu h0u
      exact ⟨r, mem_of_superset (hv.mem_nhds hxv) fun y hy => ⟨hr, fun t ht => huv ⟨hru t ht, hy⟩⟩⟩
  exact ⟨ε, ε.contMDiff, hε⟩

variable {W : Type*} [TopologicalSpace W] [T2Space W] [SigmaCompactSpace W]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W]

/-- **A collar with closed parts of bounded height.** -/
theorem exists_closedCollar_of_germ {c₀ : EuclideanHalfSpace 1 × S → W} (hc : Continuous c₀)
    (hj : IsClosedEmbedding fun x => c₀ (halfLineMk 0, x))
    (hl : ∀ x, IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c₀ (halfLineMk 0, x)) :
    ∃ c : EuclideanHalfSpace 1 × S → W,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c ∧ IsOpenEmbedding c ∧
      (∀ x, c (halfLineMk 0, x) = c₀ (halfLineMk 0, x)) ∧
      ∀ r, IsClosed (c '' {p | halfLineCoord p.1 ≤ r}) := by
  have : MetrizableSpace S := Manifold.metrizableSpace (𝓡 m) S
  have : MetrizableSpace (EuclideanHalfSpace 1) := IsEmbedding.subtypeVal.metrizableSpace
  have : MetrizableSpace W := Manifold.metrizableSpace (𝓡∂ (m + 1)) W
  obtain ⟨h, hh, hhc⟩ := exists_contMDiff_isCompact_preimage_Iic (𝓡∂ (m + 1)) W
  obtain ⟨V, hV, hV0, hVi⟩ := exists_isOpen_injOn_of_isEmbedding
    (Continuous.prodMk_right (halfLineMk 0)) hc hj.isEmbedding fun x => (hl x).exists_injOn
  set O : Set (EuclideanHalfSpace 1 × S) :=
    {p | IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c₀ p}
  have hO : IsOpen O := isOpen_iff_mem_nhds.2 fun p ⟨Φ, hp, hΦ⟩ =>
    mem_of_superset (Φ.open_source.mem_nhds hp) fun q hq => ⟨Φ, hq, hΦ⟩
  have hB : IsOpen {p : EuclideanHalfSpace 1 × S | h (c₀ (halfLineMk 0, p.2)) < h (c₀ p) + 1} :=
    isOpen_lt (hh.continuous.comp (hc.comp (continuous_const.prodMk continuous_snd)))
      ((hh.continuous.comp hc).add continuous_const)
  obtain ⟨ε, hε, hεO⟩ := exists_contMDiff_width (m := m) ((hV.inter hO).inter hB)
    fun x => ⟨⟨hV0 (mem_range_self x), hl x⟩, show h (c₀ _) < h (c₀ _) + 1 from lt_add_one _⟩
  -- squeeze the cylinder into the part below the width
  obtain ⟨κ, hκ, hκd, hκid, hκlt⟩ := exists_contDiff_squeeze one_pos
  have hκ0 : κ 0 = 0 := hκid 0 (by positivity)
  have hκmono : StrictMono κ := strictMono_of_deriv_pos hκd
  have hκnn : ∀ t, 0 ≤ κ (halfLineCoord t) := fun t =>
    hκ0 ▸ hκmono.monotone (halfLineCoord_nonneg t)
  have hscale : ∀ {ε : S → ℝ}, ContMDiff (𝓡 m) 𝓘(ℝ) ∞ ε → (∀ x, 0 < ε x) →
      ContMDiff ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞ fun p : EuclideanHalfSpace 1 × S =>
        (halfLineMk (ε p.2 * halfLineCoord p.1), p.2) := fun hε h0 =>
    (contMDiff_halfLineMk_comp ((hε.comp contMDiff_snd).mul (contMDiff_halfLineCoord.comp
      contMDiff_fst)) fun p => mul_nonneg (h0 _).le (halfLineCoord_nonneg _)).prodMk contMDiff_snd
  have hback : ∀ {a b : ℝ} (t : EuclideanHalfSpace 1), 0 < a → b * a = 1 →
      halfLineMk (b * halfLineCoord (halfLineMk (a * halfLineCoord t))) = t := fun t ha hab => by
    rw [halfLineCoord_mk_of_nonneg (mul_nonneg ha.le (halfLineCoord_nonneg t)), ← mul_assoc, hab,
      one_mul, halfLineMk_coord]
  let D : (EuclideanHalfSpace 1 × S) ≃ₘ⟮(𝓡∂ 1).prod (𝓡 m), (𝓡∂ 1).prod (𝓡 m)⟯
      (EuclideanHalfSpace 1 × S) :=
    { toFun := fun p => (halfLineMk (ε p.2 * halfLineCoord p.1), p.2)
      invFun := fun p => (halfLineMk ((ε p.2)⁻¹ * halfLineCoord p.1), p.2)
      left_inv := fun p => Prod.ext (hback _ (hεO p.2).1 (inv_mul_cancel₀ (hεO p.2).1.ne')) rfl
      right_inv := fun p => Prod.ext (hback _ (inv_pos.2 (hεO p.2).1)
        (mul_inv_cancel₀ (hεO p.2).1.ne')) rfl
      contMDiff_toFun := hscale hε fun x => (hεO x).1
      contMDiff_invFun := hscale (hε.inv₀ fun x => (hεO x).1.ne') fun x => inv_pos.2 (hεO x).1 }
  let g : EuclideanHalfSpace 1 × S → EuclideanHalfSpace 1 × S := D ∘ Prod.map (halfLineMap κ) id
  have hgO : ∀ p, g p ∈ _ := fun p => (hεO p.2).2 _ (by
    show halfLineCoord (halfLineMk (ε p.2 * halfLineCoord (halfLineMap κ p.1))) < _
    have := (hεO p.2).1
    rw [halfLineCoord_map (hκnn _), halfLineCoord_mk_of_nonneg (mul_nonneg this.le (hκnn _))]
    exact mul_lt_of_lt_one_right this (hκlt _))
  have hg0 : ∀ x, g (halfLineMk 0, x) = (halfLineMk 0, x) := fun x => by
    show (halfLineMk (ε x * halfLineCoord (halfLineMk (κ (halfLineCoord (halfLineMk 0))))), x) = _
    simp [hκ0]
  have hloc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ (c₀ ∘ g) := fun p =>
    IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
      (((isLocalDiffeomorph_halfLineMap_of_deriv_pos hκ hκd hκ0).prodMap
        (Diffeomorph.refl (𝓡 m) S ∞).isLocalDiffeomorph) p) (D.isLocalDiffeomorph _)) (hgO p).1.2
  have hinj : Function.Injective (c₀ ∘ g) := fun p q h => injective_prodMap_halfLineMap hκmono hκ0
    (D.injective (hVi (hgO p).1.1 (hgO q).1.1 h))
  refine ⟨c₀ ∘ g, hloc, .of_continuous_injective_isOpenMap hloc.contMDiff.continuous hinj
    hloc.isOpenMap, fun x => congrArg c₀ (hg0 x), fun r => isClosed_of_closure_subset ?_⟩
  intro y hy
  let K : Set (EuclideanHalfSpace 1 × S) := {t | halfLineCoord t ≤ r} ×ˢ
    ((fun x => c₀ (halfLineMk 0, x)) ⁻¹' (h ⁻¹' Iic (h y + 1 + 1)))
  have hK : IsCompact K := (isCompact_halfLineCoord_le r).prod (hj.isCompact_preimage (hhc _))
  have hsub : {z | h z < h y + 1} ∩ (c₀ ∘ g) '' {p | halfLineCoord p.1 ≤ r} ⊆ (c₀ ∘ g) '' K := by
    rintro _ ⟨hz, p, hp, rfl⟩
    have h1 : h (c₀ (halfLineMk 0, p.2)) < h (c₀ (g p)) + 1 := (hgO p).2
    have h2 : h (c₀ (g p)) < h y + 1 := hz
    exact ⟨p, ⟨hp, show h (c₀ (halfLineMk 0, p.2)) ≤ _ by linarith⟩, rfl⟩
  exact image_mono (fun p hp => hp.1) ((hK.image
    hloc.contMDiff.continuous).isClosed.closure_subset_iff.2 hsub
      ((isOpen_lt hh.continuous continuous_const).inter_closure ⟨lt_add_one (h y), hy⟩))

end Manifold
