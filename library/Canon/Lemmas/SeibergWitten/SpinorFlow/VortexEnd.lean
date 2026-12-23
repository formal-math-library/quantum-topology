/-
The spectral flow from vortices along closed orbits to large spinors, for a turned field.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.ZeroTame
import Canon.Lemmas.SeibergWitten.SpinorFlow.ConjugateFlow
import Canon.Lemmas.SeibergWitten.SpinorFlow.CoreBound
import Canon.Lemmas.SeibergWitten.SpinorFlow.VortexFlow
import Canon.Lemmas.SeibergWitten.SpinorFlow.VortexPath

/-!
# From vortices to large spinors, for a turned field

A unit quaternion at each point turns the field into one for which the vortices along the closed
orbits have no phases.  In the letters of the given field the flow from the vortices to large
spinors is the same.

## Main results

* `SeibergWitten.SpinorFlow.exists_flow_conjugate`: the flow from a pair near vortices.
* `SeibergWitten.SpinorFlow.exists_path_flow`: the large spinor is joined to sections of the two
  line bundles.
-/

open Complex Manifold Manifold3 MonopoleFloer Set
open FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.SpinorFlow

section Tube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {f X : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {h : Y → ℍ[ℝ]}

/-- In a tube the conjugate of the map which turns the field is a section of the second line
bundle. -/
theorem imQ_mul_star {T : LinearTube e} (hT : T.IsAdapted he X v b)
    (h1 : ∀ y, Quaternion.normSq (h y) = 1)
    (hX : ∀ y, imQ (direction he X y) = star (h y) * imQ (direction he f y) * h y) {y : Y}
    (hy : y ∈ T.image T.radius) :
    star (h y) ≠ 0 ∧ imQ (v y) * star (h y) = -(star (h y) * imQ (direction he f y)) := by
  have hs : h y * star (h y) = 1 := by rw [Quaternion.self_mul_star, h1, Quaternion.coe_one]
  refine ⟨fun h0 => ?_, ?_⟩
  · rw [h0, mul_zero] at hs
    exact zero_ne_one hs
  · obtain ⟨p, hp, rfl⟩ := hy
    have h2 : imQ (v (T p)) = -imQ (direction he X (T p)) := by
      rw [hT.field_eq p hp, hT.direction_eq p hp]
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    rw [h2, hX, neg_mul, mul_assoc, hs, mul_one]

end Tube

variable (D : SliceDatum) {c₀ : MonopoleFloer.Field D.Slice}
  {X : (y : D.Slice) → TangentSpace (𝓡 3) y} {h : D.Slice → ℍ[ℝ]} {v : D.Slice → Fin 3 → ℝ}
  {ι : Type*} [Fintype ι] {T : ι → LinearTube D.frame} {κ : ℝ} {m : ι → ℕ} {g : ι → ℂ → ℝ}
  {η : ι → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} {x : MonopoleFloer.Field D.Slice}
  {Φ : ι → ℝ → ℂ →L[ℝ] ℂ}

/-- **From vortices to large spinors**: adding the core to the spinor removes its zeros, and the
flow to large multiples is given by the indices of the orbits. -/
theorem exists_flow_conjugate (hq : D.perturbation = fun _ => c₀)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, X y⟩ : TangentBundle (𝓡 3) D.Slice))
    (hX0 : ∀ y, X y ≠ 0) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ h)
    (h1 : ∀ y, Quaternion.normSq (h y) = 1) (hhX : ∀ y, imQ (direction D.isLocalFrameOn X y) =
      star (h y) * imQ (direction D.isLocalFrameOn D.field y) * h y)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hκ : 0 < κ) (hm : IsVortexSet D.isLocalFrameOn X v T κ m g η x)
    (hΦ0 : ∀ i, Φ i 0 = ContinuousLinearMap.id ℝ ℂ) (hΦ : ∀ i t z, HasDerivAt (fun s => Φ i s z)
      (VortexLine.flow ((T i).rotation t) ((T i).shear t) (Φ i t z)) t)
    (hN : ∀ i, ∀ k ∈ Finset.Icc 1 (m i), ∀ z, Φ i (k * (T i).period) z = z → z = 0) (C : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ ρ₀, ∀ ρ, ρ₀ ≤ ρ → ∀ w, IsApproximate T κ (fun i => realConnection (g i))
      (fun i z => z ^ m i * Real.exp (g i z)) x η C ρ
        (conjugateField D.isLocalFrameOn D.field h w) → ∀ φ : D.Slice → ℍ[ℝ],
      (φ = fun y => (conjugateField D.isLocalFrameOn D.field h w).2 y +
        ε • ∑ i, (T i).extend ((T i).core κ (g i) ρ) y) →
        (∀ y, φ y ≠ 0) ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ ∧ IsSmoothField w ∧
          ∀ s : ℝ, 1 ≤ s → D.flow w (w.1, s • fun y => φ y * star (h y)) =
            -∑ i, ∑ k ∈ Finset.Icc 1 (m i), conleyZehnderIndex (Φ i) (k * (T i).period) := by
  have hT0 := FramedSlice.isTame_zero
    (Y := { Slice := D.Slice, frame := D.frame, isLocalFrameOn := D.isLocalFrameOn }) hX hX0
  have hdir := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  have hdirX := contMDiff_direction D.isLocalFrameOn X hX hX0
  have hs1 (y : D.Slice) : star (h y) * h y = 1 := by
    rw [Quaternion.star_mul_self, h1, Quaternion.coe_one]
  let D' : SliceDatum := { D with
    field := X, contMDiff_field := hX, field_ne_zero := hX0, perturbation := fun _ => 0,
    isTame := hT0, allowed := univ, gaugeField_mem := fun _ _ _ _ => trivial }
  obtain ⟨ε, hε, hε'⟩ := exists_flow_smul (x := x) D' (c := 0) rfl hm.isAdapted hd hκ hm.contDiff
    hm.eq_of_norm_eq hm.isVortex hm.isCorrection hm.le_one_or hΦ0 hΦ hN C
  obtain ⟨ρ₀, hρ⟩ := hε' ε hε le_rfl
  refine ⟨ε, hε, ρ₀, fun ρ hρ' w hw φ hφ => ?_⟩
  obtain ⟨hφ0, hflow⟩ := hρ ρ hρ' _ hw φ hφ
  have hφs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ := by
    rw [hφ]
    have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
        fun y => ∑ i, (T i).extend ((T i).core κ (g i) ρ) y :=
      contMDiff_finsetSum fun i _ =>
        (T i).contMDiff_extend_core D.isLocalFrameOn (hm.contDiff i) ρ
    exact hw.smooth.2.add ((ε • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp h2)
  have hws : IsSmoothField w := by
    have h2 := hw.smooth.conjugateField hdirX (contMDiff_star_quaternion hh)
    rwa [conjugateField_star hh h1 hhX] at h2
  refine ⟨hφ0, hφs, hws, fun s hs => ?_⟩
  have h2 : conjugateField D.isLocalFrameOn D.field h (w.1, s • fun y => φ y * star (h y)) =
      ((conjugateField D.isLocalFrameOn D.field h w).1, s • φ) := by
    refine Prod.ext rfl (funext fun y => ?_)
    show s • (φ y * star (h y)) * h y = s • φ y
    rw [smul_mul_assoc, mul_assoc, hs1, mul_one]
  have h3 := flow_conjugateField D hq hh h1 hX hX0 hhX hT0 hws (y := (w.1, s • fun y =>
    φ y * star (h y))) ⟨hws.1, ?_⟩
  · rw [← h3, h2]
    exact hflow s hs
  · exact (s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp
      (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hφs (contMDiff_star_quaternion hh))

/-- **From vortices to a section**: the spinor which is joined to the vortices by large multiples is
joined without zeros to any section of the two line bundles that is near the vacuum. -/
theorem exists_path_flow (hq : D.perturbation = fun _ => c₀)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, X y⟩ : TangentBundle (𝓡 3) D.Slice))
    (hX0 : ∀ y, X y ≠ 0) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ h)
    (h1 : ∀ y, Quaternion.normSq (h y) = 1) (hhX : ∀ y, imQ (direction D.isLocalFrameOn X y) =
      star (h y) * imQ (direction D.isLocalFrameOn D.field y) * h y)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hκ : 0 < κ) (hm : IsVortexSet D.isLocalFrameOn X v T κ m g η x)
    (hΦ0 : ∀ i, Φ i 0 = ContinuousLinearMap.id ℝ ℂ) (hΦ : ∀ i t z, HasDerivAt (fun s => Φ i s z)
      (VortexLine.flow ((T i).rotation t) ((T i).shear t) (Φ i t z)) t)
    (hN : ∀ i, ∀ k ∈ Finset.Icc 1 (m i), ∀ z, Φ i (k * (T i).period) z = z → z = 0)
    {o : Manifold.Orientation (𝓡 3) D.Slice} (e : InstantonFloer.Closed.OrientedFrame o)
    (he : e.toFun = D.frame) (C : ℝ) :
    ∃ ρ₀, ∀ ρ, ρ₀ ≤ ρ → ∀ w, IsApproximate T κ (fun i => realConnection (g i))
      (fun i z => z ^ m i * Real.exp (g i z)) x η C ρ
        (conjugateField D.isLocalFrameOn D.field h w) → ∀ a b : D.Slice → ℍ[ℝ], Continuous a →
      Continuous b → (∀ y, imQ (v y) * a y = a y * imQ (direction D.isLocalFrameOn D.field y)) →
      (∀ y, imQ (v y) * b y = -(b y * imQ (direction D.isLocalFrameOn D.field y))) →
      (∀ i p, ‖p.2‖ ≤ (T i).radius / 2 → b (T i p) = star (h (T i p))) →
      (∀ y, (∀ i, y ∉ (T i).image ((T i).radius / 4)) → ‖a y * h y - x.2 y‖ < 1) →
      ∃ φ : ℝ → D.Slice → ℍ[ℝ], Continuous (fun q : ℝ × D.Slice => φ q.1 q.2) ∧
        (∀ y, φ 1 y = a y + b y) ∧ (∀ t ∈ Icc (0 : ℝ) 1, ∀ y, φ t y ≠ 0) ∧
        ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (φ 0) ∧ IsSmoothField w ∧
          ∀ s : ℝ, 1 ≤ s → D.flow w (w.1, s • φ 0) =
            -∑ i, ∑ k ∈ Finset.Icc 1 (m i), conleyZehnderIndex (Φ i) (k * (T i).period) := by
  obtain ⟨f, hf, he'⟩ := e
  obtain rfl : f = D.frame := he
  obtain ⟨ε, hε, ρ₁, hρ₁⟩ := exists_flow_conjugate D hq hX hX0 hh h1 hhX hd hκ hm hΦ0 hΦ hN C
  obtain ⟨ρ₂, hρ₂⟩ := exists_path_add ⟨D.frame, D.isLocalFrameOn, he'⟩ hX0 hd hκ hm C hε
  have hs1 (y : D.Slice) : h y * star (h y) = 1 := by
    rw [Quaternion.self_mul_star, h1, Quaternion.coe_one]
  have hs2 (y : D.Slice) : star (h y) * h y = 1 := by
    rw [Quaternion.star_mul_self, h1, Quaternion.coe_one]
  have hhc := hh.continuous
  refine ⟨max ρ₁ ρ₂, fun ρ hρ w hw a b ha hb hav hbv hbT hax => ?_⟩
  have h2 (y : D.Slice) : imQ (v y) * (a y * h y) =
      a y * h y * imQ (direction D.isLocalFrameOn X y) := by
    rw [← mul_assoc, hav, hhX]
    simp only [mul_assoc]
    rw [← mul_assoc (h y) (star (h y)), hs1, one_mul]
  have h3 (y : D.Slice) : imQ (v y) * (b y * h y) =
      -(b y * h y * imQ (direction D.isLocalFrameOn X y)) := by
    rw [← mul_assoc, hbv, hhX]
    simp only [mul_assoc, neg_mul]
    rw [← mul_assoc (h y) (star (h y)), hs1, one_mul]
  obtain ⟨φ, hφ, hφ0, hφ1, hφz⟩ := hρ₂ ρ ((le_max_right _ _).trans hρ) _ hw
    (fun y => a y * h y) (fun y => b y * h y) (ha.mul hhc) (hb.mul hhc) h2 h3
    (fun i p hp => by rw [hbT i p hp, hs2]) hax
  obtain ⟨-, hs, hws, hflow⟩ := hρ₁ ρ ((le_max_left _ _).trans hρ) w hw (φ 0) hφ0
  refine ⟨fun t y => φ t y * star (h y), hφ.mul (hhc.star.comp continuous_snd), fun y => ?_,
    fun t ht y => mul_ne_zero (hφz t ht y) fun h0 => ?_, ?_, hws, hflow⟩
  · show φ 1 y * star (h y) = a y + b y
    rw [hφ1, ← add_mul, mul_assoc, hs1, mul_one]
  · have h4 := hs1 y
    rw [h0, mul_zero] at h4
    exact zero_ne_one h4
  · exact contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hs (contMDiff_star_quaternion hh)

end SeibergWitten.SpinorFlow
