import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.BandTube
import Canon.Other.Proofs.Lemmas.Manifold.SolidTorusRecognition.MeridianBand
import Canon.Other.Proofs.Lemmas.Manifold.SolidTorusRecognition.MeridianDisc
import Canon.Other.Proofs.Lemmas.Manifold.SolidTorusRecognition.TubeSide
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingGluing

/-!
# Recognition of solid tori

A bicollared torus lying in an open solid torus of a 3-manifold, with a compact connected side
there in which a curve of slope `p / q` is null-homotopic, bounds a solid torus: that side is the
range of a tube whose meridian has slope `p / q`. Handles are assumed to straighten. The open
solid torus is read in the 3-sphere by the standard tube.

## Main results

* `Canon.exists_tube_of_null_meridian`: the side in the 3-sphere;
* `Canon.exists_solidTorus_of_null_slope`: the side in an open solid torus.
-/

noncomputable section

open Set Metric Topology Function

namespace Canon

open Smoothing

/-- Where handles straighten, a connected side of a bicollared torus in the 3-sphere in which the
meridian is null-homotopic is a tube with boundary parametrised by a homeomorphism that takes the
meridian to a curve of meridian slope. -/
theorem exists_tube_of_null_meridian (H : ∀ k ≤ 3, HandleStraightens k)
    {e : Torus × ℝ → SphereThree} (he : IsOpenEmbedding e) {V : Set SphereThree}
    (hVc : IsPreconnected V) (hside : ∀ p, e p ∈ V ↔ 0 ≤ p.2)
    (hfr : frontier V = range fun x => e (x, 0))
    (γ₀ : C(Circle, V)) (hγ₀ : ∀ z, (γ₀ z : SphereThree) = e ((1, z), 0))
    (hnull : γ₀.Nullhomotopic) :
    ∃ σ : SolidTorus → SphereThree, IsTube σ ∧ range σ = V ∧ ∃ φ : Torus ≃ₜ Torus,
      (∀ t, σ (SolidTorus.boundaryMap t) = e (φ t, 0)) ∧
        Slope.meridian.IsRepresentedBy (φ '' SolidTorus.meridian) := by
  obtain ⟨d, hd, hmeet, hdV, j, hj, hje, hslope⟩ :=
    exists_meridian_thickDisc H he hside hfr γ₀ hγ₀ hnull
  obtain ⟨g, hjg⟩ := exists_homeomorph_meridianBand hj hslope
  set a := Real.pi / 2
  set c := 1 / (2 * Real.pi)
  have ha : 0 < a := by positivity
  have hc : 0 < c := by positivity
  let d' : ℂ × ℝ → SphereThree := fun p => d (p.1, c * p.2)
  obtain ⟨σ, hσ, hσb, hσd⟩ := exists_tube_of_band he
    (show IsOpenEmbedding d' from
      hd.comp ((Homeomorph.refl ℂ).prodCongr (Homeomorph.mulLeft₀ c hc.ne')).isOpenEmbedding)
    (fun p => hmeet _) g ha fun z s hs => by
      rw [← hjg z s hs]
      exact (hje z (c * s)).symm
  refine ⟨σ, hσ, ?_, g, hσb, ?_⟩
  · refine hσ.range_eq_side he hVc hside hfr ?_ (p₀ := SolidTorus.core 1)
      (by simp [SolidTorus.openPart, SolidTorus.core]) ?_
    · rw [← range_comp, show σ ∘ SolidTorus.boundaryMap = (fun x => e (x, 0)) ∘ g from funext hσb,
        g.surjective.range_comp]
    · have h1 : σ (SolidTorus.core 1) = d ((0 : ℂ), c * 0) := hσd ⟨0, by simp⟩
      rw [h1]
      by_contra hi
      have hV : d ((0 : ℂ), c * 0) ∈ V := (hdV _).2 (by simp)
      have hm := (hmeet ((0 : ℂ), c * 0)).1 (hfr.subset ⟨subset_closure hV, hi⟩)
      simp at hm
  · convert hslope using 1
    have hg : ∀ z, g (1, z) = j (z, 0) := fun z => by
      simpa using (hjg z 0 (by simpa using ha.le)).symm
    ext x
    constructor
    · rintro ⟨⟨u, z⟩, (rfl : u = 1), rfl⟩
      exact ⟨z, (hg z).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(1, z), rfl, hg z⟩

variable {N : Type*} [TopologicalSpace N] [T2Space N]

/-- Where handles straighten, a compact connected side of a bicollared torus inside an open solid
torus, in which the curve `p μ + q λ` of the torus is null-homotopic, is a tube inside that open
solid torus, glued to the torus so that its meridian goes to a curve of slope `p / q`. -/
theorem exists_solidTorus_of_null_slope (H : ∀ k ≤ 3, HandleStraightens k)
    {σ : Circle × ℂ → N} (hσ : IsOpenEmbedding σ) {θ : Torus × ℝ → N} (hθ : IsOpenEmbedding θ)
    {V : Set N} (hV : IsCompact V) (hVc : IsPreconnected V) (hVσ : V ⊆ range σ)
    (hside : ∀ p, θ p ∈ V ↔ 0 ≤ p.2) (hfr : frontier V = range fun x => θ (x, 0))
    {p q : ℤ} (hpq : IsCoprime p q) (γ : C(Circle, V))
    (hγ : ∀ z, (γ z : N) = θ (torusCurve p q z, 0)) (hnull : γ.Nullhomotopic) :
    ∃ f : SolidTorus → N, IsTube f ∧ range f = V ∧ ∃ φ : Torus ≃ₜ Torus,
      (∀ t, f (SolidTorus.boundaryMap t) = θ (φ t, 0)) ∧
        (Slope.ofCoprime p q hpq).IsRepresentedBy (φ '' SolidTorus.meridian) := by
  -- a thinner collar inside the open solid torus
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Torus))
    (isCompact_singleton (x := (0 : ℝ))) (hσ.isOpen_range.preimage hθ.continuous) (by
      rintro ⟨x, t⟩ ⟨-, rfl : t = 0⟩
      exact hVσ ((hside (x, 0)).2 le_rfl))
  obtain ⟨δ, hδ, hδv⟩ := Metric.isOpen_iff.1 hv _ (hv0 rfl)
  let g : ℝ → ℝ := fun t => δ * (orderIsoIooNegOneOne ℝ t : Ioo (-1 : ℝ) 1)
  have hg : IsOpenEmbedding g := (Homeomorph.mulLeft₀ δ hδ.ne').isOpenEmbedding.comp
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
      (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding)
  have hg0 : g 0 = 0 := by simp [g, orderIsoIooNegOneOne, Set.codRestrict]
  have hgm : StrictMono g := fun a b hab =>
    mul_lt_mul_of_pos_left ((orderIsoIooNegOneOne ℝ).strictMono hab :) hδ
  have hgs : ∀ t, 0 ≤ g t ↔ 0 ≤ t := fun t => by
    simpa only [hg0] using hgm.le_iff_le (a := 0) (b := t)
  have hgσ : ∀ x t, θ (x, g t) ∈ range σ := fun x t => huv ⟨hu (mem_univ x), hδv (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    simp only [g, abs_mul, abs_of_pos hδ]
    exact mul_lt_of_lt_one_right hδ (abs_lt.2 (orderIsoIooNegOneOne ℝ t).2))⟩
  -- coordinates in which the curve is the meridian
  obtain ⟨α, β, hαβ⟩ := id hpq
  let A := linearGluing p q α β hαβ
  have hA : ∀ z, A (1, z) = torusCurve p q z := fun z => by
    simp [A, linearGluing, torusCurve]
  -- the picture in the sphere
  let Ψ : OpenPartialHomeomorph N SphereThree :=
    (hσ.toOpenPartialHomeomorph σ).symm.trans
      (isOpenEmbedding_standardTubeMap.toOpenPartialHomeomorph standardTubeMap)
  have hΨs : Ψ.source = range σ := by simp [Ψ]
  let θ' : Torus × ℝ → N := θ ∘ Prod.map A g
  have hθ' : IsOpenEmbedding θ' := hθ.comp (A.isOpenEmbedding.prodMap hg)
  have hsrc : ∀ x, θ' x ∈ Ψ.source := fun x => hΨs ▸ hgσ _ _
  let e : Torus × ℝ → SphereThree := Ψ ∘ θ'
  have he : IsOpenEmbedding e :=
    ((hθ'.toOpenPartialHomeomorph θ').trans Ψ).isOpenEmbedding (by ext x; simp [hsrc x])
  have hVs : V ⊆ Ψ.source := hΨs ▸ hVσ
  have hmem : ∀ y ∈ Ψ.source, Ψ y ∈ Ψ '' V ↔ y ∈ V := fun y hy =>
    ⟨fun ⟨x, hx, hxy⟩ => Ψ.injOn (hVs hx) hy hxy ▸ hx, mem_image_of_mem Ψ⟩
  have hV' : IsCompact (Ψ '' V) := hV.image_of_continuousOn (Ψ.continuousOn.mono hVs)
  have hint : ∀ y ∈ V, Ψ y ∈ interior (Ψ '' V) ↔ y ∈ interior V := fun y hy => by
    refine ⟨fun h => mem_interior.2 ⟨Ψ.source ∩ Ψ ⁻¹' interior (Ψ '' V), fun z hz =>
      (hmem z hz.1).1 (interior_subset hz.2),
      Ψ.continuousOn.isOpen_inter_preimage Ψ.open_source isOpen_interior, hVs hy, h⟩,
      fun h => mem_interior.2 ⟨Ψ '' interior V, image_mono interior_subset,
        Ψ.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hVs),
        mem_image_of_mem Ψ h⟩⟩
  have hmid : ∀ x, θ' (x, 0) = θ (A x, 0) := fun x => by simp [θ', hg0]
  have hfr' : frontier (Ψ '' V) = range fun x => e (x, 0) := by
    rw [hV'.isClosed.frontier_eq]
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hxi⟩
      obtain ⟨b, hb⟩ := hfr.subset ⟨subset_closure hx, fun h => hxi ((hint x hx).2 h)⟩
      refine ⟨A.symm b, ?_⟩
      show Ψ (θ' _) = _
      rw [hmid, A.apply_symm_apply]
      exact congrArg Ψ hb
    · rintro ⟨x, rfl⟩
      have hx : θ' (x, 0) ∈ frontier V := hfr.symm.subset ⟨A x, (hmid x).symm⟩
      have hxV : θ' (x, 0) ∈ V := hV.isClosed.frontier_subset hx
      exact ⟨mem_image_of_mem Ψ hxV, fun h => hx.2 ((hint _ hxV).1 h)⟩
  let γ₀ : C(Circle, Ψ '' V) := ⟨fun z => ⟨Ψ (γ z), mem_image_of_mem Ψ (γ z).2⟩,
    Continuous.subtype_mk (Ψ.continuousOn.comp_continuous
      (continuous_subtype_val.comp γ.continuous) fun z => hVs (γ z).2) _⟩
  obtain ⟨τ, hτ, hτV, φ, hφ, hφs⟩ := exists_tube_of_null_meridian H he
    (hVc.image Ψ (Ψ.continuousOn.mono hVs))
    (fun x => (hmem _ (hsrc x)).trans ((hside _).trans (hgs _))) hfr' γ₀
    (fun z => by
      show Ψ (γ z) = Ψ (θ' ((1, z), 0))
      rw [hγ, hmid, hA])
    (by
      obtain ⟨y, hy⟩ := hnull.comp_right (⟨fun y => ⟨Ψ y, mem_image_of_mem Ψ y.2⟩,
        Continuous.subtype_mk (Ψ.continuousOn.comp_continuous continuous_subtype_val
          fun y => hVs y.2) _⟩ : C(V, Ψ '' V))
      exact ⟨y, hy⟩)
  -- back in the manifold
  obtain ⟨F, hF, hFt, hτF⟩ := hτ.exists_extension_subset Ψ.open_target
    (hτV ▸ image_subset_iff.2 fun y hy => Ψ.map_source (hVs hy))
  have hback : IsOpenEmbedding (Ψ.symm ∘ F) :=
    ((hF.toOpenPartialHomeomorph F).trans Ψ.symm).isOpenEmbedding (by
      ext x; simpa using hFt (mem_range_self x))
  refine ⟨Ψ.symm ∘ τ, ⟨Ψ.symm ∘ F, hback, fun t => congrArg Ψ.symm (hτF t)⟩, ?_,
    φ.trans A, fun t => ?_, ?_⟩
  · rw [range_comp, hτV]
    exact Ψ.toPartialEquiv.symm_image_image_of_subset_source hVs
  · show Ψ.symm (τ _) = _
    rw [hφ]
    show Ψ.symm (Ψ (θ' _)) = _
    rw [Ψ.left_inv (hsrc _), hmid]
    rfl
  · rw [show ⇑(φ.trans A) = A ∘ φ from rfl, image_comp]
    refine Slope.IsRepresentedBy.map_ofCoprime (p := 1) (q := 0) (h := isCoprime_one_left) A ?_ hφs
    rw [← range_comp]
    exact congrArg range (funext fun z => by
      show A (z ^ (0 : ℤ), z ^ (1 : ℤ)) = _
      rw [zpow_zero, zpow_one, hA])

end Canon

end
