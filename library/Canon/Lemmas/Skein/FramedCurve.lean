/-
Framed links given by a curve and a normal field, as framed links given by bands.
-/
import Canon.Lemmas.Knot.Framed
import Canon.Lemmas.Knot.FlatDisc
import Canon.Lemmas.Knot.TorusPoint
import Canon.Lemmas.Diagram.BlackboardWitness
import Canon.Lemmas.Analysis.NormalBand
import Canon.Lemmas.Skein.BandGerm
import Canon.Skein.FramedLink

/-!
# From normal fields to bands

A framed link in a real normed space `F` can be given by curves with a nowhere-tangent vector
field (`Knot.FramedLink F n`) or by the union of embedded annuli (`Skein.FramedLink 𝓘(ℝ, F) F`).
This file compares the two descriptions.  The band of half-width `w` of a framed link `L` is
`(s, t) ↦ L i (2π s) + (w t) • L.framing i (2π s)`; for small `w > 0` these bands form a family
of pairwise disjoint embedded annuli, and the framed links swept out for two admissible widths
are joined by an isotopy of bands.  So every `L` has a well defined class
`L.skeinClass : Skein.LinkClass 𝓘(ℝ, F) F`.  Framed links that are isotopic as curves with a
normal field, or differ by a relabelling of the components, have the same class
(`Knot.FramedLink.IsotopicB.skeinClass_eq`, `Knot.FramedLink.Equivalent.skeinClass_eq`): along a
smooth deformation the bands of one small width form an isotopy of bands.

Conversely the cores of a family of embedded annuli, with the derivative across the cores as
normal field, form a framed link `Knot.FramedLink.ofBands` whose class is that of the annuli
(`Knot.FramedLink.skeinClass_ofBands`), so every class of framed links given by annuli is the
class of some curves with a normal field (`Knot.FramedLink.exists_skeinClass_eq`).

As examples, the bands along the unit circle framed by its inward horizontal normals sweep out a
flat round annulus, those along the unit circle framed by the constant vertical field sweep out a
cylinder, and the two framed links are isotopic
(`Diagram.exists_isotopic_annulus_cylinder`).
-/

open scoped Manifold ContDiff

namespace Knot

namespace FramedLink

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- Along a framed link the velocity and the vector of the field are linearly independent. -/
theorem linearIndependent_deriv_framing (L : FramedLink F n) (i : Fin n) (t : ℝ) :
    LinearIndependent ℝ ![deriv (L.toFun i) t, L.framing i t] :=
  (LinearIndependent.pair_iff' (L.toLink.deriv_ne_zero i t)).2
    fun a h => L.not_tangent' i t a h.symm

/-- The band of a framed link: there is `ε > 0` such that the maps
`(t, u) ↦ L i t + u • L.framing i t` with `|u| ≤ ε` are jointly injective, modulo `2π` in `t`,
over all components, and their partial derivatives `(L i)' t + u • (L.framing i)' t` and
`L.framing i t` are linearly independent. -/
theorem exists_pos_band (L : FramedLink F n) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ (i j : Fin n) (s t u w : ℝ), |u| ≤ ε → |w| ≤ ε →
        L.toFun i s + u • L.framing i s = L.toFun j t + w • L.framing j t →
          i = j ∧ u = w ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      ∀ (i : Fin n) (t u : ℝ), |u| ≤ ε →
        LinearIndependent ℝ
          ![deriv (L.toFun i) t + u • deriv (L.framing i) t, L.framing i t] :=
  NormalBand.exists_pos_band (c := L.toFun) (v := L.framing) Real.two_pi_pos
    (fun i => (L.toLink.contDiff i).of_le (by exact_mod_cast le_top))
    (fun i => (L.contDiff_framing' i).of_le (by exact_mod_cast le_top))
    (fun i => L.toLink.periodic i) (fun i => L.periodic_framing' i)
    L.toLink.injective' (fun i t => L.linearIndependent_deriv_framing i t)

/-- The band of half-width `w` of a framed link, with period `1` in the first variable: the
point of parameter `(s, t)` on the `i`-th band is `L i (2π s) + (w t) • L.framing i (2π s)`. -/
noncomputable def bandOfWidth (L : FramedLink F n) (w : ℝ) (i : Fin n) (p : ℝ × ℝ) : F :=
  L.toFun i (2 * Real.pi * p.1) + (w * p.2) • L.framing i (2 * Real.pi * p.1)

/-- The band of a framed link is the band along its curves in the direction of its field. -/
theorem bandOfWidth_eq_curveBand (L : FramedLink F n) (w : ℝ) :
    L.bandOfWidth w = Skein.curveBand L.toFun L.framing w :=
  rfl

/-- The centre line of each band is the component of the link. -/
theorem bandOfWidth_zero_right (L : FramedLink F n) (w : ℝ) (i : Fin n) (s : ℝ) :
    L.bandOfWidth w i (s, 0) = L.toFun i (2 * Real.pi * s) := by
  simp [bandOfWidth]

/-- If the bands of half-width `w > 0` form a family of pairwise disjoint embedded annuli, so do
the thinner bands. -/
theorem isBandFamily_bandOfWidth_of_le (L : FramedLink F n) {w w' : ℝ} (hw' : 0 < w')
    (hle : w' ≤ w) (h : Skein.IsBandFamily 𝓘(ℝ, F) (L.bandOfWidth w)) :
    Skein.IsBandFamily 𝓘(ℝ, F) (L.bandOfWidth w') :=
  Skein.isBandFamily_curveBand_of_le hw' hle h

/-- The bands of half-width `w` form a family of pairwise disjoint embedded annuli as soon as
`0 < w ≤ ε` and the maps `(t, a) ↦ L i t + a • L.framing i t` with `|a| ≤ ε` are jointly
injective modulo `2π` and have linearly independent partial derivatives. -/
theorem isBandFamily_bandOfWidth (L : FramedLink F n) {ε w : ℝ} (hw : 0 < w) (hwε : w ≤ ε)
    (hinj : ∀ (i j : Fin n) (s t a b : ℝ), |a| ≤ ε → |b| ≤ ε →
      L.toFun i s + a • L.framing i s = L.toFun j t + b • L.framing j t →
        i = j ∧ a = b ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hind : ∀ (i : Fin n) (t a : ℝ), |a| ≤ ε →
      LinearIndependent ℝ ![deriv (L.toFun i) t + a • deriv (L.framing i) t, L.framing i t]) :
    Skein.IsBandFamily 𝓘(ℝ, F) (L.bandOfWidth w) :=
  Skein.isBandFamily_curveBand (fun i => L.toLink.contDiff i) (fun i => L.contDiff_framing i)
    (fun i => L.toLink.periodic i) (fun i => L.periodic_framing i) hw hwε hinj hind

/-- The band of a framed link: there is `ε > 0` such that for every half-width `0 < w ≤ ε` the
bands `L.bandOfWidth w i` form a family of pairwise disjoint embedded annuli.  So a framed link
given by curves and a nowhere-tangent field sweeps out a framed link in the sense of bands. -/
theorem exists_pos_isBandFamily (L : FramedLink F n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε →
      Skein.IsBandFamily 𝓘(ℝ, F) (L.bandOfWidth w) := by
  obtain ⟨ε, hε, hinj, hind⟩ := L.exists_pos_band
  exact ⟨ε, hε, fun w hw hwε => L.isBandFamily_bandOfWidth hw hwε hinj hind⟩

/-- The framed link swept out by the bands of half-width `w` of a framed link given by curves
and a normal field, when these bands form a family of pairwise disjoint embedded annuli. -/
noncomputable def bandLink (L : FramedLink F n) (w : ℝ)
    (h : Skein.IsBandFamily 𝓘(ℝ, F) (L.bandOfWidth w)) : Skein.FramedLink 𝓘(ℝ, F) F where
  carrier := Skein.bandSet (L.bandOfWidth w)
  exists_bands := ⟨n, L.bandOfWidth w, h, rfl⟩

/-- The underlying set of the framed link swept out by the bands of half-width `w`. -/
theorem coe_bandLink (L : FramedLink F n) (w : ℝ)
    (h : Skein.IsBandFamily 𝓘(ℝ, F) (L.bandOfWidth w)) :
    (L.bandLink w h : Set F) = Skein.bandSet (L.bandOfWidth w) :=
  rfl

/-- The framed link swept out by the bands contains the link. -/
theorem carrier_subset_bandLink (L : FramedLink F n) (w : ℝ)
    (h : Skein.IsBandFamily 𝓘(ℝ, F) (L.bandOfWidth w)) :
    L.toLink.carrier ⊆ (L.bandLink w h : Set F) := by
  intro x hx
  obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
  refine ⟨i, t / (2 * Real.pi), 0, by simp, ?_⟩
  rw [bandOfWidth_zero_right]
  congr 1
  field_simp

/-- The framed links swept out by the bands of two admissible widths of the same framed link are
joined by an isotopy of bands: the width moves along the segment between the two. -/
theorem bandIsotopic_bandLink (L : FramedLink F n) {w w' : ℝ} (hw : 0 < w) (hw' : 0 < w')
    (h : Skein.IsBandFamily 𝓘(ℝ, F) (L.bandOfWidth w))
    (h' : Skein.IsBandFamily 𝓘(ℝ, F) (L.bandOfWidth w')) :
    (L.bandLink w h).BandIsotopic (L.bandLink w' h') := by
  refine ⟨n, fun u => L.bandOfWidth ((1 - u) * w + u * w'), fun i => ?_, fun u hu => ?_, ?_, ?_⟩
  · refine contMDiff_iff_contDiff.2 ?_
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ((1 - p.1) * w + p.1 * w', p.2) :=
      (((contDiff_const.sub contDiff_fst).mul contDiff_const).add
        (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd
    exact (Skein.contDiff_curveBand_uncurry (fun i => L.toLink.contDiff i)
      (fun i => L.contDiff_framing i) i).comp h1
  · have hpos : 0 < (1 - u) * w + u * w' := by
      rcases hu.1.eq_or_lt with h0 | h0
      · rw [← h0]
        simpa using hw
      · have := mul_pos h0 hw'
        have := mul_nonneg (sub_nonneg.2 hu.2) hw.le
        linarith
    rcases le_total w w' with hle | hle
    · refine L.isBandFamily_bandOfWidth_of_le hpos ?_ h'
      nlinarith [hu.1, hu.2]
    · refine L.isBandFamily_bandOfWidth_of_le hpos ?_ h
      nlinarith [hu.1, hu.2]
  · simp [coe_bandLink]
  · simp [coe_bandLink]

/-- The isotopy class of the framed link swept out by thin bands along a framed link given by
curves and a normal field.  It does not depend on the width of the bands
(`Knot.FramedLink.skeinClass_eq`). -/
noncomputable def skeinClass (L : FramedLink F n) : Skein.LinkClass 𝓘(ℝ, F) F :=
  Quotient.mk (Skein.FramedLink.isotopySetoid 𝓘(ℝ, F) F)
    (L.bandLink (Classical.choose L.exists_pos_isBandFamily)
      ((Classical.choose_spec L.exists_pos_isBandFamily).2 _
        (Classical.choose_spec L.exists_pos_isBandFamily).1 le_rfl))

/-- The class of a framed link is the class of the framed link swept out by its bands of any
admissible half-width. -/
theorem skeinClass_eq (L : FramedLink F n) {w : ℝ} (hw : 0 < w)
    (h : Skein.IsBandFamily 𝓘(ℝ, F) (L.bandOfWidth w)) :
    L.skeinClass = Quotient.mk (Skein.FramedLink.isotopySetoid 𝓘(ℝ, F) F) (L.bandLink w h) :=
  Quotient.sound (Skein.FramedLink.BandIsotopic.isotopic (L.bandIsotopic_bandLink
    (Classical.choose_spec L.exists_pos_isBandFamily).1 hw _ h))

/-- Isotopic framed links (curves with a normal field, deformed through such) have the same
class: the bands of one small width along the deformation are an isotopy of bands. -/
theorem IsotopicB.skeinClass_eq {L L' : FramedLink F n} (h : L.IsotopicB L') :
    L.skeinClass = L'.skeinClass := by
  obtain ⟨G, hG1, hG2, rfl, rfl⟩ := h
  obtain ⟨ε, hε, hband⟩ := NormalBand.exists_pos_band_family
    (c := fun u i => (G u).toFun i) (v := fun u i => (G u).framing i) Real.two_pi_pos
    (fun i => (hG1 i).of_le (by exact_mod_cast le_top))
    (fun i => (hG2 i).of_le (by exact_mod_cast le_top))
    (fun u i => (G u).toLink.periodic i) (fun u i => (G u).periodic_framing i)
    (fun u _ => (G u).toLink.injective')
    (fun u _ i t => (G u).linearIndependent_deriv_framing i t)
  have hfam : ∀ u ∈ Set.Icc (0 : ℝ) 1, Skein.IsBandFamily 𝓘(ℝ, F) ((G u).bandOfWidth ε) :=
    fun u hu => (G u).isBandFamily_bandOfWidth hε le_rfl (hband u hu).1 (hband u hu).2
  have h0 := hfam 0 (Set.left_mem_Icc.2 zero_le_one)
  have h1 := hfam 1 (Set.right_mem_Icc.2 zero_le_one)
  rw [(G 0).skeinClass_eq hε h0, (G 1).skeinClass_eq hε h1]
  exact Quotient.sound (Skein.FramedLink.BandIsotopic.isotopic
    (Skein.FramedLink.bandIsotopic_curveBand_family (C := fun u i => (G u).toFun i)
      (V := fun u i => (G u).framing i) hG1 hG2 (fun u i => (G u).toLink.periodic i)
      (fun u i => (G u).periodic_framing i) hε le_rfl hband rfl rfl))

/-- Relabelling the components of a framed link does not change its class: the bands sweep out
the same set. -/
theorem skeinClass_eq_of_perm {L K : FramedLink F n} (σ : Equiv.Perm (Fin n))
    (hc : ∀ i t, K.toFun i t = L.toFun (σ i) t) (hv : ∀ i t, K.framing i t = L.framing (σ i) t) :
    K.skeinClass = L.skeinClass := by
  obtain ⟨ε, hε, hL⟩ := L.exists_pos_isBandFamily
  have h := hL ε hε le_rfl
  have hb : K.bandOfWidth ε = fun j => L.bandOfWidth ε (σ j) := by
    funext j p
    simp only [bandOfWidth, hc, hv]
  have h' : Skein.IsBandFamily 𝓘(ℝ, F) (K.bandOfWidth ε) := by
    rw [hb]
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨fun j => h1 (σ j), fun j => h2 (σ j), fun j => h3 (σ j),
      fun i j s t s' t' ht ht' heq => ?_, fun j => h5 (σ j)⟩
    obtain ⟨hij, htt, hk⟩ := h4 (σ i) (σ j) s t s' t' ht ht' heq
    exact ⟨σ.injective hij, htt, hk⟩
  rw [K.skeinClass_eq hε h', L.skeinClass_eq hε h]
  congr 1
  apply Skein.FramedLink.ext
  rw [coe_bandLink, coe_bandLink, hb]
  ext x
  constructor
  · rintro ⟨j, s, t, ht, rfl⟩
    exact ⟨σ j, s, t, ht, rfl⟩
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨σ.symm i, s, t, ht, by simp⟩

/-- Equivalent framed links (isotopic after a relabelling of the components) have the same
class. -/
theorem Equivalent.skeinClass_eq {L L' : FramedLink F n} (h : L.Equivalent L') :
    L.skeinClass = L'.skeinClass := by
  obtain ⟨σ, K, hc, hv, hK⟩ := h
  rw [← skeinClass_eq_of_perm σ hc hv]
  exact hK.skeinClass_eq

/-! ### From bands back to curves with a normal field -/

/-- The derivative of a map of the plane of period `1` in the first variable has the same
period. -/
theorem fderiv_add_one_of_periodic {f : ℝ × ℝ → F} (hper : ∀ s t, f (s + 1, t) = f (s, t))
    (s t : ℝ) : fderiv ℝ f (s + 1, t) = fderiv ℝ f (s, t) := by
  have h1 : (fun x : ℝ × ℝ => f (x + ((1 : ℝ), (0 : ℝ)))) = f := by
    funext x
    have e : x + ((1 : ℝ), (0 : ℝ)) = (x.1 + 1, x.2) := by
      ext <;> simp
    rw [e, hper]
  have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := ((s, t) : ℝ × ℝ))
    ((1 : ℝ), (0 : ℝ))
  rw [h1] at h2
  rw [h2]
  simp

/-- The velocity of the core curve `θ ↦ b (θ / 2π, 0)` of a smooth map `b` of the plane. -/
theorem hasDerivAt_core {b : ℝ × ℝ → F} (hb : ContDiff ℝ ∞ b) (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => b (θ / (2 * Real.pi), 0))
      ((2 * Real.pi)⁻¹ • fderiv ℝ b (θ / (2 * Real.pi), 0) (1, 0)) θ := by
  have hline : HasDerivAt (fun r : ℝ => ((r / (2 * Real.pi), (0 : ℝ)) : ℝ × ℝ))
      (((2 * Real.pi)⁻¹, (0 : ℝ)) : ℝ × ℝ) θ := by
    have h1 : HasDerivAt (fun r : ℝ => r / (2 * Real.pi)) ((2 * Real.pi)⁻¹) θ := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id θ).mul_const ((2 * Real.pi)⁻¹)
    exact h1.prodMk (hasDerivAt_const θ (0 : ℝ))
  have h2 := ((hb.differentiable (by simp)).differentiableAt.hasFDerivAt
    (x := ((θ / (2 * Real.pi), (0 : ℝ)) : ℝ × ℝ))).comp_hasDerivAt θ hline
  have e : (((2 * Real.pi)⁻¹, (0 : ℝ)) : ℝ × ℝ) = (2 * Real.pi)⁻¹ • ((1 : ℝ), (0 : ℝ)) := by
    simp
  rw [e, map_smul] at h2
  exact h2

/-- The framed link, given by curves with a normal field, of a family of pairwise disjoint
embedded annuli in a normed space: the curves are the cores `θ ↦ b i (θ / 2π, 0)` and the field
is the derivative of the band across the core. -/
noncomputable def ofBands (b : Fin n → ℝ × ℝ → F) (hb : Skein.IsBandFamily 𝓘(ℝ, F) b) :
    FramedLink F n :=
  ofContDiff (fun i θ => b i (θ / (2 * Real.pi), 0))
    (fun i θ => fderiv ℝ (b i) (θ / (2 * Real.pi), 0) (0, 1))
    (fun i => ((Skein.isBandFamily_iff_fderiv.1 hb).1 i).comp
      ((contDiff_id.div_const _).prodMk contDiff_const))
    (fun i θ => by
      have h := (Skein.isBandFamily_iff_fderiv.1 hb).2.1 i (θ / (2 * Real.pi)) 0
      have e : (θ + 2 * Real.pi) / (2 * Real.pi) = θ / (2 * Real.pi) + 1 := by
        field_simp
      simp only [e, h])
    (fun i θ => by
      have hb0 := Skein.isBandFamily_iff_fderiv.1 hb
      rw [(hasDerivAt_core (hb0.1 i) θ).deriv]
      intro h0
      have hpi : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero Real.two_pi_pos.ne'
      have h1 : fderiv ℝ (b i) (θ / (2 * Real.pi), 0) ((1 : ℝ), (0 : ℝ)) = 0 :=
        (smul_eq_zero.1 h0).resolve_left hpi
      have h2 := hb0.2.2.1 i (θ / (2 * Real.pi)) 0 (by simp) (a₂ := 0) (by rw [h1, map_zero])
      rw [Prod.mk_eq_zero] at h2
      exact one_ne_zero h2.1)
    (fun i j s t h => by
      have hb0 := Skein.isBandFamily_iff_fderiv.1 hb
      obtain ⟨hij, -, k, hk⟩ := hb0.2.2.2 i j _ 0 _ 0 (by simp) (by simp) h
      refine ⟨hij, -k, ?_⟩
      have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
      have e : t = s + k * (2 * Real.pi) := by
        field_simp at hk
        linarith
      rw [e]
      push_cast
      ring)
    (fun i => by
      have hb0 := Skein.isBandFamily_iff_fderiv.1 hb
      have h1 : ContDiff ℝ ∞ (fderiv ℝ (b i)) := (hb0.1 i).fderiv_right (by simp)
      have h2 : ContDiff ℝ ∞ fun θ : ℝ => fderiv ℝ (b i) (θ / (2 * Real.pi), 0) :=
        h1.comp ((contDiff_id.div_const _).prodMk contDiff_const)
      exact h2.clm_apply contDiff_const)
    (fun i θ => by
      have hb0 := Skein.isBandFamily_iff_fderiv.1 hb
      have e : (θ + 2 * Real.pi) / (2 * Real.pi) = θ / (2 * Real.pi) + 1 := by
        field_simp
      simp only [e, fderiv_add_one_of_periodic (hb0.2.1 i)])
    (fun i θ c h => by
      have hb0 := Skein.isBandFamily_iff_fderiv.1 hb
      rw [(hasDerivAt_core (hb0.1 i) θ).deriv, smul_smul] at h
      have h1 : fderiv ℝ (b i) (θ / (2 * Real.pi), 0)
          ((-(c * (2 * Real.pi)⁻¹), (1 : ℝ)) : ℝ × ℝ) = 0 := by
        have e : ((-(c * (2 * Real.pi)⁻¹), (1 : ℝ)) : ℝ × ℝ) =
            (-(c * (2 * Real.pi)⁻¹)) • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
          simp
        rw [e, map_add, map_smul, h]
        module
      have h2 := hb0.2.2.1 i (θ / (2 * Real.pi)) 0 (by simp) (a₂ := 0) (by rw [h1, map_zero])
      rw [Prod.mk_eq_zero] at h2
      exact one_ne_zero h2.2)

/-- The curves of the framed link of a family of bands are the cores of the bands. -/
theorem ofBands_toFun (b : Fin n → ℝ × ℝ → F) (hb : Skein.IsBandFamily 𝓘(ℝ, F) b) (i : Fin n)
    (θ : ℝ) : (ofBands b hb).toFun i θ = b i (θ / (2 * Real.pi), 0) :=
  rfl

/-- The field of the framed link of a family of bands is the derivative across the core. -/
theorem ofBands_framing (b : Fin n → ℝ × ℝ → F) (hb : Skein.IsBandFamily 𝓘(ℝ, F) b) (i : Fin n)
    (θ : ℝ) : (ofBands b hb).framing i θ = fderiv ℝ (b i) (θ / (2 * Real.pi), 0) (0, 1) :=
  rfl

/-- **A family of bands is recovered, up to isotopy, from its cores and its field.**  The class
of the framed link given by the cores of a family of pairwise disjoint embedded annuli with the
derivative across the cores as normal field is the class of the framed link swept out by the
annuli. -/
theorem skeinClass_ofBands (b : Fin n → ℝ × ℝ → F) (hb : Skein.IsBandFamily 𝓘(ℝ, F) b)
    {K : Skein.FramedLink 𝓘(ℝ, F) F} (hK : (K : Set F) = Skein.bandSet b) :
    (ofBands b hb).skeinClass = Quotient.mk (Skein.FramedLink.isotopySetoid 𝓘(ℝ, F) F) K := by
  obtain ⟨ε, hε, hfam⟩ := (ofBands b hb).exists_pos_isBandFamily
  have hw := hfam ε hε le_rfl
  rw [(ofBands b hb).skeinClass_eq hε hw]
  refine Quotient.sound (Relation.EqvGen.symm _ _ ?_)
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  refine Skein.FramedLink.isotopic_of_core_eq hb hw (fun i s => ?_) (fun i s => ?_) hK
    (coe_bandLink _ _ _)
  · rw [bandOfWidth_zero_right, ofBands_toFun]
    congr 2
    field_simp
  · refine ⟨ε, hε, 0, ?_⟩
    rw [bandOfWidth_eq_curveBand,
      (Skein.hasFDerivAt_curveBand (fun i => (ofBands b hb).toLink.contDiff i)
        (fun i => (ofBands b hb).contDiff_framing i) ε i (s, 0)).fderiv]
    simp only [ContinuousLinearMap.comp_apply, Skein.bandScale_apply, NormalBand.bandDeriv_apply,
      mul_zero, zero_smul, add_zero, mul_one, zero_add, ofBands_framing]
    have e : 2 * Real.pi * s / (2 * Real.pi) = s := by
      field_simp
    rw [e]

/-- **Every framed link of a normed space is the band of curves with a normal field.**  Each
isotopy class of framed links, as families of annuli, is the class of the thin bands along some
framed link given by curves with a normal field. -/
theorem exists_skeinClass_eq (K : Skein.FramedLink 𝓘(ℝ, F) F) :
    ∃ (n : ℕ) (L : FramedLink F n),
      L.skeinClass = Quotient.mk (Skein.FramedLink.isotopySetoid 𝓘(ℝ, F) F) K := by
  obtain ⟨n, b, hb, hK⟩ := K.exists_bands
  exact ⟨n, ofBands b hb, skeinClass_ofBands b hb hK⟩

end FramedLink

end Knot

/-! ### The flat annulus and the cylinder over the unit circle -/

namespace Diagram

open Knot

/-- The bands of every half-width `w > 0` along the vertically framed unknot form a family of
embedded annuli: the band is the cylinder over the unit circle of height `2w`. -/
theorem isBandFamily_verticalUnknot {w : ℝ} (hw : 0 < w) :
    Skein.IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (verticalUnknot.bandOfWidth w) := by
  refine verticalUnknot.isBandFamily_bandOfWidth hw le_rfl
    (fun i j s t a b _ _ h => ?_) (fun i t a _ => ?_)
  · have h' : unknotCurve s + a • vertical = unknotCurve t + b • vertical := h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h'
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h'
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h'
    simp [unknotCurve] at h0 h1 h2
    exact ⟨Subsingleton.elim i j, h2, cos_sin_eq_iff.1 ⟨h0, h1⟩⟩
  · have hf : verticalUnknot.framing i = fun _ => vertical := rfl
    have hd : deriv (verticalUnknot.framing i) t = 0 := by
      rw [hf]
      exact deriv_const t vertical
    rw [hd, smul_zero, add_zero]
    exact verticalUnknot.linearIndependent_deriv_framing i t

/-- The bands of half-width `w > 0` along the vertically framed unknot sweep out the cylinder
`x² + y² = 1`, `|z| ≤ w`. -/
theorem bandSet_verticalUnknot {w : ℝ} (hw : 0 < w) :
    Skein.bandSet (verticalUnknot.bandOfWidth w) =
      {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ |p 2| ≤ w} := by
  ext p
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    have hb : verticalUnknot.bandOfWidth w i (s, t) =
        unknotCurve (2 * Real.pi * s) + (w * t) • vertical := rfl
    rw [hb]
    refine ⟨?_, ?_⟩
    · simp [unknotCurve]
    · simp only [unknotCurve, PiLp.add_apply, PiLp.smul_apply, vertical_apply_two, smul_eq_mul,
        mul_one]
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_add]
      rw [abs_mul, abs_of_pos hw]
      exact mul_le_of_le_one_right hw.le ht
  · rintro ⟨h1, h2⟩
    obtain ⟨θ, hc, hs⟩ := exists_cos_sin_of_sq_add_sq_eq_one h1
    refine ⟨0, θ / (2 * Real.pi), p 2 / w, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hw]
      exact (div_le_one hw).2 h2
    · have hb : verticalUnknot.bandOfWidth w 0 (θ / (2 * Real.pi), p 2 / w) =
          unknotCurve (2 * Real.pi * (θ / (2 * Real.pi))) + (w * (p 2 / w)) • vertical := rfl
      rw [hb]
      have e1 : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by field_simp
      have e2 : w * (p 2 / w) = p 2 := by field_simp
      rw [e1, e2]
      ext k
      fin_cases k
      · simp [unknotCurve, hc]
      · simp [unknotCurve, hs]
      · simp [unknotCurve]

/-- The field of the inward framed unknot is the opposite of the position vector. -/
theorem inwardUnknot_framing_eq_neg (i : Fin 1) :
    inwardUnknot.framing i = fun t => -unknotCurve t := by
  funext t
  rw [inwardUnknot_framing]
  ext k
  fin_cases k <;> simp [unknotCurve]

/-- The points of the bands along the inward framed unknot: the point of parameter `(t, a)` is
the point of the circle of parameter `t` scaled by `1 - a`. -/
theorem inwardUnknot_band_apply (i : Fin 1) (t a : ℝ) :
    inwardUnknot.toFun i t + a • inwardUnknot.framing i t = (1 - a) • unknotCurve t := by
  rw [inwardUnknot_framing_eq_neg]
  have h : inwardUnknot.toFun i t = unknotCurve t := rfl
  rw [h, sub_smul, one_smul, smul_neg, sub_eq_add_neg]

/-- The bands of half-width `0 < w < 1` along the inward framed unknot form a family of embedded
annuli: the band is a flat round annulus. -/
theorem isBandFamily_inwardUnknot {w : ℝ} (hw : 0 < w) (hw1 : w < 1) :
    Skein.IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (inwardUnknot.bandOfWidth w) := by
  refine inwardUnknot.isBandFamily_bandOfWidth hw le_rfl
    (fun i j s t a b ha hb h => ?_) (fun i t a ha => ?_)
  · rw [inwardUnknot_band_apply, inwardUnknot_band_apply] at h
    have hA : 0 < 1 - a := by linarith [(abs_le.1 ha).2]
    have hB : 0 < 1 - b := by linarith [(abs_le.1 hb).2]
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    simp [unknotCurve] at h0 h1
    have hsq : (1 - a) ^ 2 = (1 - b) ^ 2 := by
      have e1 := Real.sin_sq_add_cos_sq s
      have e2 := Real.sin_sq_add_cos_sq t
      calc (1 - a) ^ 2 = ((1 - a) * Real.cos s) ^ 2 + ((1 - a) * Real.sin s) ^ 2 := by
            linear_combination (-(1 - a) ^ 2) * e1
        _ = ((1 - b) * Real.cos t) ^ 2 + ((1 - b) * Real.sin t) ^ 2 := by rw [h0, h1]
        _ = (1 - b) ^ 2 := by linear_combination ((1 - b) ^ 2) * e2
    have hAB : 1 - a = 1 - b := by
      have hprod : ((1 - a) - (1 - b)) * ((1 - a) + (1 - b)) = 0 := by linear_combination hsq
      rcases mul_eq_zero.1 hprod with h' | h'
      · linarith
      · linarith
    rw [hAB] at h0 h1
    refine ⟨Subsingleton.elim i j, by linarith, cos_sin_eq_iff.1
      ⟨mul_left_cancel₀ hB.ne' h0, mul_left_cancel₀ hB.ne' h1⟩⟩
  · have hA : 0 < 1 - a := by linarith [(abs_le.1 ha).2]
    have hd : deriv (inwardUnknot.framing i) t = -deriv (inwardUnknot.toFun i) t := by
      rw [inwardUnknot_framing_eq_neg]
      have h : inwardUnknot.toFun i = unknotCurve := rfl
      rw [h]
      exact deriv.neg
    have hv : deriv (inwardUnknot.toFun i) t + a • deriv (inwardUnknot.framing i) t =
        (1 - a) • deriv (inwardUnknot.toFun i) t := by
      rw [hd, sub_smul, one_smul, smul_neg, sub_eq_add_neg]
    rw [hv]
    have hli := inwardUnknot.linearIndependent_deriv_framing i t
    rw [LinearIndependent.pair_iff] at hli ⊢
    intro x y hxy
    rw [smul_smul] at hxy
    obtain ⟨g1, g2⟩ := hli _ _ hxy
    exact ⟨(mul_eq_zero.1 g1).resolve_right hA.ne', g2⟩

/-- The bands of half-width `0 < w < 1` along the inward framed unknot sweep out the flat round
annulus `z = 0`, `(1 - w)² ≤ x² + y² ≤ (1 + w)²`. -/
theorem bandSet_inwardUnknot {w : ℝ} (hw : 0 < w) (hw1 : w < 1) :
    Skein.bandSet (inwardUnknot.bandOfWidth w) =
      {p : EuclideanSpace ℝ (Fin 3) |
        p 2 = 0 ∧ (1 - w) ^ 2 ≤ p 0 ^ 2 + p 1 ^ 2 ∧ p 0 ^ 2 + p 1 ^ 2 ≤ (1 + w) ^ 2} := by
  have hb : ∀ (i : Fin 1) (s t : ℝ), inwardUnknot.bandOfWidth w i (s, t) =
      (1 - w * t) • unknotCurve (2 * Real.pi * s) := fun i s t =>
    inwardUnknot_band_apply i (2 * Real.pi * s) (w * t)
  ext p
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    rw [hb]
    have hsq : ((1 - w * t) • unknotCurve (2 * Real.pi * s)) 0 ^ 2 +
        ((1 - w * t) • unknotCurve (2 * Real.pi * s)) 1 ^ 2 = (1 - w * t) ^ 2 := by
      simp only [unknotCurve, PiLp.smul_apply, smul_eq_mul]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination ((1 - w * t) ^ 2) * Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    obtain ⟨ht1, ht2⟩ := abs_le.1 ht
    have hwt1 : w * t ≤ w := mul_le_of_le_one_right hw.le ht2
    have hwt2 : -w ≤ w * t := by nlinarith
    refine ⟨by simp [unknotCurve], ?_, ?_⟩
    · rw [hsq]
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    · rw [hsq]
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  · rintro ⟨h2, h3, h4⟩
    set r : ℝ := Real.sqrt (p 0 ^ 2 + p 1 ^ 2) with hr
    have hnn : 0 ≤ p 0 ^ 2 + p 1 ^ 2 := by positivity
    have hrsq : r ^ 2 = p 0 ^ 2 + p 1 ^ 2 := Real.sq_sqrt hnn
    have hr1 : 1 - w ≤ r := Real.le_sqrt_of_sq_le h3
    have hr2 : r ≤ 1 + w := by
      rw [hr]
      exact Real.sqrt_le_iff.2 ⟨by linarith, h4⟩
    have hr0 : 0 < r := by linarith
    have hunit : (p 0 / r) ^ 2 + (p 1 / r) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, hrsq]
      exact div_self (by rw [← hrsq]; positivity)
    obtain ⟨θ, hc, hs⟩ := exists_cos_sin_of_sq_add_sq_eq_one hunit
    refine ⟨0, θ / (2 * Real.pi), (1 - r) / w, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hw, div_le_one hw, abs_le]
      constructor <;> linarith
    · rw [hb]
      have e1 : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by field_simp
      have e2 : 1 - w * ((1 - r) / w) = r := by field_simp; ring
      rw [e1, e2]
      ext k
      fin_cases k
      · simp [unknotCurve, hc]
        field_simp
      · simp [unknotCurve, hs]
        field_simp
      · simp [unknotCurve, h2]

/-- The flat round annulus and the cylinder over the unit circle are isotopic framed links of
`ℝ³`: they are swept out by the bands along the unknot framed by its inward horizontal normals
and by the constant vertical field, and turning the field from one to the other is an isotopy
of framed links. -/
theorem isotopic_bandLink_inwardUnknot_verticalUnknot {w w' : ℝ} (hw : 0 < w) (hw1 : w < 1)
    (hw' : 0 < w') :
    (inwardUnknot.bandLink w (isBandFamily_inwardUnknot hw hw1)).IsotopicB
      (verticalUnknot.bandLink w' (isBandFamily_verticalUnknot hw')) := by
  have h : verticalUnknot.IsotopicB inwardUnknot :=
    roundCircle_isProjectionOf_unknot.blackboard_isotopic_horizontalFramed
  have hcl := h.skeinClass_eq
  rw [verticalUnknot.skeinClass_eq hw' (isBandFamily_verticalUnknot hw'),
    inwardUnknot.skeinClass_eq hw (isBandFamily_inwardUnknot hw hw1)] at hcl
  exact Quotient.exact hcl.symm

/-- A concrete pair of isotopic framed links of `ℝ³` that are different subsets: the flat round
annulus `z = 0`, `1/4 ≤ x² + y² ≤ 9/4` and the cylinder `x² + y² = 1`, `|z| ≤ 1/2`. -/
theorem exists_isotopic_annulus_cylinder :
    ∃ K K' : Skein.FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      (K : Set (EuclideanSpace ℝ (Fin 3))) =
        {p | p 2 = 0 ∧ 1 / 4 ≤ p 0 ^ 2 + p 1 ^ 2 ∧ p 0 ^ 2 + p 1 ^ 2 ≤ 9 / 4} ∧
      (K' : Set (EuclideanSpace ℝ (Fin 3))) = {p | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ |p 2| ≤ 1 / 2} ∧
      K.IsotopicB K' := by
  have hw : (0 : ℝ) < 1 / 2 := by norm_num
  have hw1 : (1 / 2 : ℝ) < 1 := by norm_num
  refine ⟨inwardUnknot.bandLink (1 / 2) (isBandFamily_inwardUnknot hw hw1),
    verticalUnknot.bandLink (1 / 2) (isBandFamily_verticalUnknot hw), ?_, ?_,
    isotopic_bandLink_inwardUnknot_verticalUnknot hw hw1 hw⟩
  · rw [Knot.FramedLink.coe_bandLink, bandSet_inwardUnknot hw hw1]
    norm_num
  · rw [Knot.FramedLink.coe_bandLink, bandSet_verticalUnknot hw]

end Diagram
