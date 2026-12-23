import Canon.Other.Proofs.Floer.Heegaard.CurveSystem
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Examples.SphereLune
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Frame

/-!
# Two great circles on the sphere with two base points

The round sphere with the equator `z₂ = 0` as the alpha circle, the great circle `z₀ = 0` as the
beta circle and base points in two opposite lunes. The other two lunes are bigons from the
crossing `(0, 1, 0)` to the crossing `(0, -1, 0)`.
-/

noncomputable section

open Metric Set Function Module
open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard.Examples

/-- The orientation of the round sphere as boundary of the ball. -/
abbrev roundSphere : ManifoldOrientation (𝓡 2) S2 := ManifoldOrientation.sphere 2

/-- The point `(3/5, 0, 4/5)` or its antipode. -/
def lunePole (t : Bool) : S2 :=
  ⟨!₂[sign' t * (3 / 5), 0, sign' t * (4 / 5)], mem_sphere_zero_iff_norm.2 <| by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_one]
    cases t <;> simp [sign'] <;> norm_num⟩

/-- Two great circles and base points in two opposite lunes. -/
def sphereBigon : CurveSystem S2 1 2 :=
  ⟨fun _ => {z | z.1 2 = 0}, fun _ => {z | z.1 0 = 0}, ![lunePole true, lunePole false]⟩

theorem alphaUnion_sphereBigon : sphereBigon.alphaUnion = {z : S2 | z.1 2 = 0} := by
  simp [CurveSystem.alphaUnion, sphereBigon, iUnion_const]

theorem betaUnion_sphereBigon : sphereBigon.betaUnion = {z : S2 | z.1 0 = 0} := by
  simp [CurveSystem.betaUnion, sphereBigon, iUnion_const]

/-- One of the two crossings `(0, ±1, 0)`. -/
def pole (s : Bool) : S2 :=
  ⟨!₂[0, sign' s, 0], mem_sphere_zero_iff_norm.2 <| by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_one]
    cases s <;> simp [sign']⟩

theorem pole_injective : Injective pole := fun s t h => by
  have := congrArg (fun z : S2 => z.1 1) h
  cases s <;> cases t <;> first | rfl | (simp [pole, sign'] at this; linarith)

theorem crossings_sphereBigon : sphereBigon.crossings = range pole := by
  rw [CurveSystem.crossings, alphaUnion_sphereBigon, betaUnion_sphereBigon]
  refine Set.ext fun z => ⟨fun ⟨h2, h0⟩ => ?_, ?_⟩
  · have h2 : z.1 2 = 0 := h2
    have h0 : z.1 0 = 0 := h0
    have h := sum_sq z
    rw [h0, h2] at h
    have h1 : z.1 1 = 1 ∨ z.1 1 = -1 := sq_eq_one_iff.1 (by linarith)
    rcases h1 with h1 | h1
    · exact ⟨true, Subtype.ext (PiLp.ext fun i => by
        fin_cases i <;> simp [pole, sign', h0, h1, h2])⟩
    · exact ⟨false, Subtype.ext (PiLp.ext fun i => by
        fin_cases i <;> simp [pole, sign', h0, h1, h2])⟩
  · rintro ⟨s, rfl⟩
    exact ⟨by simp [pole], by simp [pole]⟩

theorem mem_complement_sphereBigon {z : S2} :
    z ∈ sphereBigon.complement ↔ z.1 0 ≠ 0 ∧ z.1 2 ≠ 0 := by
  simp [CurveSystem.complement, alphaUnion_sphereBigon, betaUnion_sphereBigon, and_comm]

/-- The signs of the outer coordinates at a point. -/
def sidePair (z : S2) : Bool × Bool := (decide (0 < z.1 0), decide (0 < z.1 2))

theorem mem_openLune_sidePair {z : S2} (hz : z ∈ sphereBigon.complement) :
    z ∈ openLune (sidePair z) := by
  obtain ⟨h0, h2⟩ := mem_complement_sphereBigon.1 hz
  constructor
  · rcases h0.lt_or_gt with h | h <;> simp [sidePair, sign', h, h.not_gt]
  · rcases h2.lt_or_gt with h | h <;> simp [sidePair, sign', h, h.not_gt]

theorem sidePair_eq_of_mem {z : S2} {s : Bool × Bool} (hz : z ∈ openLune s) :
    sidePair z = s := by
  obtain ⟨⟨⟩, ⟨⟩⟩ := s <;> obtain ⟨h0, h2⟩ := hz <;> simp [sign'] at h0 h2 <;>
    simp [sidePair] <;> constructor <;> linarith

theorem openLune_subset_complement (s : Bool × Bool) :
    openLune s ⊆ sphereBigon.complement := fun z hz =>
  mem_complement_sphereBigon.2 ⟨fun h => by simp [openLune, h] at hz,
    fun h => by simp [openLune, h] at hz⟩

theorem continuous_sidePair :
    Continuous fun z : sphereBigon.complement => sidePair z.1 := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_)
  filter_upwards [((isOpen_openLune (sidePair z.1)).preimage continuous_subtype_val).mem_nhds
    (mem_openLune_sidePair z.2)] with w hw
  exact sidePair_eq_of_mem hw

/-- The signs belonging to a region. -/
def regionPair : sphereBigon.Region → Bool × Bool := continuous_sidePair.connectedComponentsLift

theorem regionPair_mk (z : sphereBigon.complement) :
    regionPair (ConnectedComponents.mk z) = sidePair z.1 :=
  rfl

theorem regionPair_injective : Injective regionPair := by
  intro R R' h
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe R
  obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe R'
  rw [regionPair_mk, regionPair_mk] at h
  have hsub : Subtype.val '' (Subtype.val ⁻¹' openLune (sidePair z.1) :
      Set sphereBigon.complement) = openLune (sidePair z.1) := by
    rw [Subtype.image_preimage_coe]
    exact inter_eq_right.2 (openLune_subset_complement _)
  have hpre : IsPreconnected (Subtype.val ⁻¹' openLune (sidePair z.1) :
      Set sphereBigon.complement) :=
    Topology.IsInducing.subtypeVal.isPreconnected_image.1 (hsub.symm ▸ isPreconnected_openLune _)
  exact ConnectedComponents.coe_eq_coe'.2 (hpre.subset_connectedComponent
    (show w.1 ∈ openLune (sidePair z.1) from h ▸ mem_openLune_sidePair w.2)
    (show z.1 ∈ openLune (sidePair z.1) from mem_openLune_sidePair z.2))

/-- A point of the open lune with the given signs. -/
def luneCentre (s : Bool × Bool) : S2 :=
  lunePoint s ⟨0, mem_closedBall_zero_iff.2 (by simp)⟩

theorem luneCentre_mem (s : Bool × Bool) : luneCentre s ∈ openLune s :=
  lunePoint_mem_open s _ (by simp)

/-- The region filling a lune. -/
def luneRegion (s : Bool × Bool) : sphereBigon.Region :=
  ConnectedComponents.mk ⟨luneCentre s, openLune_subset_complement s (luneCentre_mem s)⟩

theorem regionPair_luneRegion (s : Bool × Bool) : regionPair (luneRegion s) = s :=
  sidePair_eq_of_mem (luneCentre_mem s)

theorem luneRegion_surjective : Surjective luneRegion := fun R =>
  ⟨regionPair R, regionPair_injective (regionPair_luneRegion _)⟩

theorem luneRegion_injective : Injective luneRegion := fun s t h => by
  rw [← regionPair_luneRegion s, ← regionPair_luneRegion t, h]

theorem regionSet_luneRegion (s : Bool × Bool) :
    sphereBigon.regionSet (luneRegion s) = openLune s := by
  refine Set.ext fun z => ⟨?_, fun hz => ⟨⟨z, openLune_subset_complement s hz⟩, ?_, rfl⟩⟩
  · rintro ⟨w, hw, rfl⟩
    have := congrArg regionPair (show ConnectedComponents.mk w = luneRegion s from hw)
    rw [regionPair_mk, regionPair_luneRegion] at this
    exact this ▸ mem_openLune_sidePair w.2
  · exact regionPair_injective ((regionPair_mk _).trans
      ((sidePair_eq_of_mem hz).trans (regionPair_luneRegion s).symm))

theorem mult_of_mem_openLune (φ : sphereBigon.Chain) {z : S2} {s : Bool × Bool}
    (hz : z ∈ openLune s) : sphereBigon.mult φ z = φ (luneRegion s) := by
  rw [CurveSystem.mult, dif_pos (openLune_subset_complement s hz)]
  exact congrArg φ (regionPair_injective ((regionPair_mk _).trans
    ((sidePair_eq_of_mem hz).trans (regionPair_luneRegion s).symm)))

/-- A positively ordered orthonormal basis starting at a crossing. -/
def poleBasis (s : Bool) : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  OrthonormalBasis.ofRepr
    { toFun := fun z => !₂[sign' s * z 1, -sign' s * z 0, z 2]
      invFun := fun r => !₂[-sign' s * r 1, sign' s * r 0, r 2]
      left_inv := fun z => by
        ext i; fin_cases i <;> simp [← mul_assoc, sign'_mul_self]
      right_inv := fun r => by
        ext i; fin_cases i <;> simp [← mul_assoc, sign'_mul_self]
      map_add' := fun z w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c z => by ext i; fin_cases i <;> simp <;> ring
      norm_map' := fun z => by
        simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three,
          Fin.sum_univ_three]
        simp [sq_abs, mul_pow, sq (sign' s), sign'_mul_self]
        ring_nf }

theorem poleBasis_repr (s : Bool) (z : EuclideanSpace ℝ (Fin 3)) :
    (poleBasis s).repr z = !₂[sign' s * z 1, -sign' s * z 0, z 2] :=
  rfl

theorem det_poleBasis_pos (s : Bool) :
    0 < (Matrix.of fun i => (poleBasis s i).ofLp).det := by
  have h : ∀ i, poleBasis s i = (poleBasis s).repr.symm (EuclideanSpace.single i (1 : ℝ)) :=
    fun i => ((poleBasis s).repr_symm_single i).symm
  have hs : ∀ r : EuclideanSpace ℝ (Fin 3),
      (poleBasis s).repr.symm r = !₂[-sign' s * r 1, sign' s * r 0, r 2] := fun r => rfl
  simp [Matrix.det_fin_three, h, hs, sign'_mul_self]

/-- The crossing chart at a crossing: the gnomonic chart about it. -/
def poleChart (s : Bool) : sphereBigon.CrossingChart roundSphere (pole s) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨gnomonicChart (poleBasis s), ⟨gnomonicChart_mem_maximalAtlas _, fun z hz =>
    preservesOrientation_differential_gnomonicChart _ (det_poleBasis_pos s) hz⟩, ?_, ?_, rfl,
    fun z hz => ?_, fun z hz => ?_⟩
  · show 0 < (poleBasis s).repr (pole s : EuclideanSpace ℝ (Fin 3)) 0
    simp [poleBasis_repr, pole, sign'_mul_self]
  · refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [gnomonicChart_apply, poleBasis_repr, pole]
  · have hz : 0 < (poleBasis s).repr z.1 0 := hz
    rw [alphaUnion_sphereBigon, gnomonicChart_apply, div_eq_zero_iff, or_iff_left hz.ne']
    simp [poleBasis_repr]
  · have hz : 0 < (poleBasis s).repr z.1 0 := hz
    rw [betaUnion_sphereBigon, gnomonicChart_apply, div_eq_zero_iff, or_iff_left hz.ne']
    simp [poleBasis_repr, sign'_ne_zero]

theorem isTransverse_sphereBigon : sphereBigon.IsTransverse roundSphere := by
  intro p hp
  rw [crossings_sphereBigon] at hp
  obtain ⟨s, rfl⟩ := hp
  exact ⟨poleChart s⟩

/-- The signs of the outer coordinates in a quadrant at a crossing. -/
def quadrantPair (s : Bool) (q : Fin 4) : Bool × Bool :=
  ((![!s, s, s, !s] : Fin 4 → Bool) q, (![true, true, false, false] : Fin 4 → Bool) q)

theorem symm_quadrant_mem (s : Bool) (q : Fin 4) :
    (poleChart s).chart.symm (CurveSystem.quadrant q) ∈ openLune (quadrantPair s q) := by
  set u := CurveSystem.quadrant q with hu
  have hpos := norm_pos_iff.2 (gnomonicPoint_ne_zero (poleBasis s) u)
  have h1 := repr_gnomonicSymm_succ (poleBasis s) u 0
  have h2 := repr_gnomonicSymm_succ (poleBasis s) u 1
  rw [poleBasis_repr] at h1 h2
  simp at h1 h2
  show gnomonicSymm (poleBasis s) u ∈ openLune _
  have hn := inv_pos.2 hpos
  generalize ‖gnomonicPoint (poleBasis s) u‖⁻¹ = N at h1 h2 hn
  constructor
  · cases s <;> fin_cases q <;>
      simp [quadrantPair, sign', hu, CurveSystem.quadrant] at h1 ⊢ <;> linarith
  · fin_cases q <;>
      simp [quadrantPair, sign', hu, CurveSystem.quadrant] at h2 ⊢ <;> linarith

theorem quadrantMult_pole (s : Bool) (φ : sphereBigon.Chain) (q : Fin 4) :
    sphereBigon.quadrantMult roundSphere (poleChart s) φ q =
      φ (luneRegion (quadrantPair s q)) :=
  mult_of_mem_openLune φ (symm_quadrant_mem s q)

theorem cornerSum_pole (s : Bool) (φ : sphereBigon.Chain) :
    sphereBigon.cornerSum roundSphere φ (pole s) =
      φ (luneRegion (true, true)) + φ (luneRegion (false, true)) +
        φ (luneRegion (true, false)) + φ (luneRegion (false, false)) := by
  rw [CurveSystem.cornerSum_eq (poleChart s), Fin.sum_univ_four]
  simp only [quadrantMult_pole, quadrantPair]
  cases s <;> simp <;> ring

theorem alphaVertexBoundary_pole (s : Bool) (φ : sphereBigon.Chain) :
    sphereBigon.alphaVertexBoundary roundSphere φ (pole s) =
      (if s then 1 else -1) * (φ (luneRegion (true, true)) + φ (luneRegion (false, false)) -
        φ (luneRegion (false, true)) - φ (luneRegion (true, false))) := by
  rw [CurveSystem.alphaVertexBoundary_eq (poleChart s)]
  simp only [quadrantMult_pole, quadrantPair]
  cases s <;> simp <;> ring

theorem base_mem_openLune (i : Fin 2) :
    sphereBigon.base i ∈ openLune (![(true, true), (false, false)] i) := by
  fin_cases i <;> simp [sphereBigon, lunePole, openLune, sign']

theorem mult_sphereBigon_base (φ : sphereBigon.Chain) (i : Fin 2) :
    sphereBigon.mult φ (sphereBigon.base i) =
      φ (luneRegion (![(true, true), (false, false)] i)) :=
  mult_of_mem_openLune φ (base_mem_openLune i)

end Canon.Floer.Heegaard.Examples

end
