/-
A surface in space less a link, read in the 3-sphere.
-/
import Canon.Lemmas.Knot.CrowellMurasugi.MeridianGeneration
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereComplementGroup
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.SkeinStructure.StateSurface.TubeMeridian

/-!
# Surfaces of space in the 3-sphere

The inverse stereographic projection carries a surface less a link of space onto the image surface
less the link of the 3-sphere, and it is an isomorphism on the fundamental groups of the two link
complements, so injectivity on fundamental groups, and the absence of powers of meridians among
the loops of the surface, pass to the sphere.

## Main results

* `SkeinStructure.StateSurface.isPathConnected_compl_carrier_toSphere`
* `SkeinStructure.StateSurface.homotopic_of_toSphere`
* `SkeinStructure.StateSurface.injective_map_toSphere`
* `SkeinStructure.StateSurface.eq_zero_of_meridian_of_space`
-/

open scoped Manifold Real
open Filter Metric Set Topology
open Knot (stereoInv stereoInv_injective spherePole range_stereoInv_eq_compl_pole)

namespace SkeinStructure.StateSurface

variable {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)

/-- The complement in the 3-sphere of a link of space is path connected. -/
theorem isPathConnected_compl_carrier_toSphere : IsPathConnected L.toSphere.carrierᶜ := by
  rw [Knot.Link.carrier_toSphere]
  exact Knot.isPathConnected_compl_image_stereoInv L.isCompact_carrier
    L.isPathConnected_carrier_compl

/-- Paths of the complement in space are homotopic when their images in the complement in the
3-sphere are. -/
theorem homotopic_of_toSphere {x : ↥L.carrierᶜ} {p q : Path x x} {x' : ↥L.toSphere.carrierᶜ}
    {P Q : Path x' x'}
    (hP : ∀ t, (P t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = stereoInv (p t))
    (hQ : ∀ t, (Q t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = stereoInv (q t))
    (h : P.Homotopic Q) : p.Homotopic q := by
  have hcar : L.toSphere.carrier = stereoInv '' L.carrier := Knot.Link.carrier_toSphere L
  have hAC : ∀ z, stereoInv z ∈ L.toSphere.carrier ↔ z ∈ L.carrier := fun z => by
    rw [hcar, stereoInv_injective.mem_set_image]
  have hpole : spherePole ∉ L.toSphere.carrier := by
    rw [hcar]
    rintro ⟨z, -, hz⟩
    have h1 : stereoInv z ∈ range stereoInv := mem_range_self z
    rw [range_stereoInv_eq_compl_pole] at h1
    exact h1 hz
  have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_compl_carrier_toSphere L)
  let ι : C(↥L.carrierᶜ, ↥L.toSphere.carrierᶜ) :=
    ⟨fun z => ⟨stereoInv z, mt (hAC z).1 z.2⟩,
      (Knot.contMDiff_stereoInv.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hx : ι x = x' := Subtype.ext (by simpa [ι] using (hP 0).symm)
  have h' : (p.map ι.continuous).Homotopic (q.map ι.continuous) := by
    convert h.pathCast hx hx using 1 <;> refine Path.ext (funext fun t => Subtype.ext ?_)
    exacts [(hP t).symm, (hQ t).symm]
  exact Path.Homotopic.Quotient.eq.1 <| (Knot.map_bijective_of_coe_eq_stereoInv
    L.toSphere.isClosed_carrier hpole hAC ι (fun _ => rfl) x).1
    (a₁ := Path.Homotopic.Quotient.mk p) (a₂ := Path.Homotopic.Quotient.mk q)
    (Path.Homotopic.Quotient.eq.2 h')

/-- The surface in the sphere less the link is pulled back continuously to space. -/
theorem exists_pullback (F : Set (EuclideanSpace ℝ (Fin 3))) :
    ∃ g : C(↥(stereoInv '' F \ L.toSphere.carrier), ↥(F \ L.carrier)),
      ∀ z, stereoInv (g z) = z := by
  have hpre : ∀ z : ↥(stereoInv '' F \ L.toSphere.carrier),
      ∃ x : ↥(F \ L.carrier), stereoInv x = z := by
    rintro ⟨_, ⟨x, hx, rfl⟩, hz⟩
    refine ⟨⟨x, hx, fun hxL => hz ?_⟩, rfl⟩
    rw [Knot.Link.carrier_toSphere]
    exact mem_image_of_mem _ hxL
  choose g hg using hpre
  exact ⟨⟨g, (Knot.isEmbedding_stereoInv.comp .subtypeVal).continuous_iff.2
    (by simpa only [Function.comp_def, hg] using continuous_subtype_val)⟩, hg⟩

/-- A set less the link that is injective on fundamental groups in the complement of the link of
space is so in the 3-sphere. -/
theorem injective_map_toSphere {F : Set (EuclideanSpace ℝ (Fin 3))}
    (hinj : ∀ y : ↥(F \ L.carrier), Function.Injective (FundamentalGroup.map
      (⟨fun y => ⟨y, y.2.2⟩, by fun_prop⟩ : C(↥(F \ L.carrier), ↥L.carrierᶜ)) y))
    (y : ↥(stereoInv '' F \ L.toSphere.carrier)) :
    Function.Injective (FundamentalGroup.map (⟨fun y => ⟨y, y.2.2⟩, by fun_prop⟩ :
      C(↥(stereoInv '' F \ L.toSphere.carrier), ↥L.toSphere.carrierᶜ)) y) := by
  obtain ⟨g, hg⟩ := exists_pullback L F
  let Y : C(↥(F \ L.carrier), ↥L.carrierᶜ) := ⟨fun y => ⟨y, y.2.2⟩, by fun_prop⟩
  let back : C(↥(F \ L.carrier), ↥(stereoInv '' F \ L.toSphere.carrier)) :=
    ⟨fun x => ⟨stereoInv x, mem_image_of_mem _ x.2.1, by
      rw [Knot.Link.carrier_toSphere, stereoInv_injective.mem_set_image]
      exact x.2.2⟩,
      (Knot.contMDiff_stereoInv.continuous.comp continuous_subtype_val).subtype_mk _⟩
  intro a b hab
  induction a using Path.Homotopic.Quotient.ind with
  | mk α =>
  induction b using Path.Homotopic.Quotient.ind with
  | mk β =>
  have hY : ((α.map g.continuous).map Y.continuous).Homotopic
      ((β.map g.continuous).map Y.continuous) :=
    homotopic_of_toSphere L (fun t => (hg (α t)).symm) (fun t => (hg (β t)).symm)
      (Path.Homotopic.Quotient.eq.1 hab)
  have h' := (Path.Homotopic.Quotient.eq.1 (@hinj (g y)
    (Path.Homotopic.Quotient.mk (α.map g.continuous))
    (Path.Homotopic.Quotient.mk (β.map g.continuous))
    (Path.Homotopic.Quotient.eq.2 hY))).map back
  refine Path.Homotopic.Quotient.eq.2 ?_
  have hb : ∀ z, z = back (g z) := fun z => Subtype.ext (hg z).symm
  have := h'.pathCast (hb y) (hb y)
  convert this using 1 <;> exact Path.ext (funext fun t => hb _)

/-- No power of a fibre circle of a tube about a component in the 3-sphere is a loop of the
surface, given this in space for small circles round the axis of one chart at that component. -/
theorem eq_zero_of_meridian_of_space {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : Fin n → Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hν : ∀ i, IsOpenEmbedding (ν i))
    (hcore : ∀ i, ν i '' {p | p.2 = 0} = range (L.toSphere i))
    (hdisj : Pairwise fun i j => Disjoint (range (ν i)) (range (ν j))) (i : Fin n)
    {u : C(Circle, Circle)}
    (hray : ∀ (z : Circle) (w : ℂ), ‖w‖ ≤ 1 →
      (ν i (z, w) ∈ stereoInv '' F ↔ w = (‖w‖ : ℂ) * (u z : ℂ)))
    (hM : ∃ e : ℂ × ℝ → EuclideanSpace ℝ (Fin 3), IsOpenEmbedding e ∧
      (∀ p, e p ∈ L.carrier ↔ p.1 = 0) ∧ e (0, 0) ∈ range (L i) ∧
      ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℝ)), ∀ (k : ℤ) (y : ↥(F \ L.carrier)) (γ : Path y y)
        (μ : Path (⟨y, y.2.2⟩ : ↥L.carrierᶜ) ⟨y, y.2.2⟩),
        (y : EuclideanSpace ℝ (Fin 3)) = e p →
        (∀ t, (μ t : EuclideanSpace ℝ (Fin 3)) =
          e (p.1 * Circle.exp (2 * π * k * t), p.2)) →
        (γ.map (f := fun y => (⟨y, y.2.2⟩ : ↥L.carrierᶜ)) (by fun_prop)).Homotopic μ → k = 0)
    (j : ℤ) (z : Circle) (y : ↥(stereoInv '' F \ L.toSphere.carrier)) (γ : Path y y)
    (δ : Path (⟨y, y.2.2⟩ : ↥L.toSphere.carrierᶜ) ⟨y, y.2.2⟩)
    (hy : (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = ν i (z, (u z : ℂ)))
    (hδ : ∀ t, (δ t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      ν i (z, ((u z * Circle.exp (2 * π * j * t) : Circle) : ℂ)))
    (h : (γ.map (f := fun y => (⟨y, y.2.2⟩ : ↥L.toSphere.carrierᶜ)) (by fun_prop)).Homotopic δ) :
    j = 0 := by
  obtain ⟨e, he, heK, he0, hev⟩ := hM
  have hνK : ∀ q, ν i q ∈ L.toSphere.carrier ↔ q.2 = 0 := fun q => by
    refine ⟨fun hq => ?_, fun hq => mem_iUnion.2 ⟨i, hcore i ▸ mem_image_of_mem _ hq⟩⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hq
    rw [← hcore k] at hk
    obtain ⟨p, hp, hpq⟩ := hk
    obtain rfl : k = i := by
      by_contra hki
      exact disjoint_left.1 (hdisj hki) (mem_range_self p) (hpq ▸ mem_range_self q)
    exact (hν k).injective hpq ▸ hp
  have he' : IsOpenEmbedding (stereoInv ∘ e) := Knot.isOpenEmbedding_stereoInv.comp he
  have heK' : ∀ p, (stereoInv ∘ e) p ∈ L.toSphere.carrier ↔ p.1 = 0 := fun p => by
    rw [Knot.Link.carrier_toSphere, Function.comp_apply, stereoInv_injective.mem_set_image, heK]
  obtain ⟨t₀, ht₀⟩ := he0
  obtain ⟨⟨z₀, w₀⟩, rfl : w₀ = 0, hz₀⟩ :
      ∃ p, p.2 = 0 ∧ ν i p = (stereoInv ∘ e) (0, 0) := by
    have : (stereoInv ∘ e) (0, 0) ∈ ν i '' {p | p.2 = 0} := by
      rw [hcore i]
      exact ⟨t₀, by simp [ht₀]⟩
    exact this
  obtain ⟨ε, hε, s, hs, htube⟩ := exists_tube_fibre_homotopic (hν i) he' hνK heK' hz₀.symm
  -- a radius at which the ray point is near the axis
  obtain ⟨r₀, hr₀, hrε, p₀, hp₀, hep₀⟩ : ∃ r₀ : ℝ, r₀ ∈ Ioc 0 1 ∧ r₀ < ε ∧
      ∃ p ∈ {p | ∀ (k : ℤ) (y : ↥(F \ L.carrier)) (γ : Path y y)
        (μ : Path (⟨y, y.2.2⟩ : ↥L.carrierᶜ) ⟨y, y.2.2⟩),
        (y : EuclideanSpace ℝ (Fin 3)) = e p →
        (∀ t, (μ t : EuclideanSpace ℝ (Fin 3)) =
          e (p.1 * Circle.exp (2 * π * k * t), p.2)) →
        (γ.map (f := fun y => (⟨y, y.2.2⟩ : ↥L.carrierᶜ)) (by fun_prop)).Homotopic μ → k = 0},
        (stereoInv ∘ e) p = ν i (z₀, (r₀ : ℂ) * u z₀) := by
    have hc : Tendsto (fun r : ℝ => ν i (z₀, (r : ℂ) * u z₀)) (𝓝 0)
        (𝓝 ((stereoInv ∘ e) (0, 0))) := by
      refine ((hν i).continuous.comp (by fun_prop)).tendsto' _ _ ?_
      simpa using hz₀
    have hmem := hc.eventually (he'.isOpenMap.image_mem_nhds hev)
    obtain ⟨r, ⟨⟨p, hp, hpe⟩, hlt⟩, hr⟩ := (((hmem.and (Iio_mem_nhds (lt_min hε one_pos))
      ).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
    exact ⟨r, ⟨hr, (hlt.trans_le (min_le_right _ _)).le⟩, hlt.trans_le (min_le_left _ _), p, hp,
      hpe⟩
  refine eq_zero_of_fibre_homotopic (hν i).continuous hνK hray (z₀ := z₀) hr₀ ?_ j z (r := 1)
    ⟨one_pos, le_rfl⟩ y γ δ (by simpa using hy) (by simpa using hδ) h
  intro k y γ δ hy hδ h
  obtain ⟨a, τ, ha, heq, hμ⟩ := htube r₀ ⟨hr₀.1, hrε⟩ (u z₀)
  obtain rfl : (a, τ) = p₀ := he'.injective (heq.trans hep₀.symm)
  obtain ⟨g, hg⟩ := exists_pullback L F
  have hyg : (g y : EuclideanSpace ℝ (Fin 3)) = e (a, τ) :=
    stereoInv_injective ((hg y).trans (hy.trans heq.symm))
  let μ : Path (⟨g y, (g y).2.2⟩ : ↥L.carrierᶜ) ⟨g y, (g y).2.2⟩ :=
    { toFun := fun t => ⟨e (a * Circle.exp (2 * π * (s * k : ℤ) * t), τ),
        fun hK => mul_ne_zero ha (Circle.coe_ne_zero _) ((heK _).1 hK)⟩
      continuous_toFun := (he.continuous.comp (by fun_prop)).subtype_mk _
      source' := Subtype.ext (by simp [hyg])
      target' := Subtype.ext (by
        have : Circle.exp (2 * π * (s * k : ℤ)) = 1 := Circle.exp_eq_one.2 ⟨s * k, by ring⟩
        simp only [Icc.coe_one, mul_one, this, Circle.coe_one, hyg]) }
  have hAC : ∀ x, stereoInv x ∈ L.toSphere.carrier ↔ x ∈ L.carrier := fun x => by
    rw [Knot.Link.carrier_toSphere, stereoInv_injective.mem_set_image]
  let ι : C(↥L.carrierᶜ, ↥L.toSphere.carrierᶜ) :=
    ⟨fun x => ⟨stereoInv x, mt (hAC x).1 x.2⟩,
      (Knot.contMDiff_stereoInv.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hyι : (⟨y, y.2.2⟩ : ↥L.toSphere.carrierᶜ) = ι ⟨g y, (g y).2.2⟩ :=
    Subtype.ext (hg y).symm
  let μ' := (μ.map ι.continuous).cast hyι hyι
  have hδμ := hμ k _ δ μ' hδ fun _ => rfl
  have h' := homotopic_of_toSphere L (p := (γ.map g.continuous).map
    (f := fun y => (⟨y, y.2.2⟩ : ↥L.carrierᶜ)) (by fun_prop)) (q := μ)
    (fun t => (hg (γ t)).symm) (fun _ => rfl) (h.trans hδμ)
  rcases mul_eq_zero.1 (hp₀ (s * k) (g y) (γ.map g.continuous) μ hyg (fun _ => rfl) h') with
    hs0 | hk
  · rcases hs with rfl | rfl <;> simp at hs0
  · exact hk

end SkeinStructure.StateSurface
