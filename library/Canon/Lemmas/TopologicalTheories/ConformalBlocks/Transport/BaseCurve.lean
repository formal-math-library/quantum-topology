/-
Pointed curves exist, and have extensions by fresh further points.
-/
import Canon.TopologicalTheories.ConformalBlocks.Vacua
import Canon.Lemmas.Bordism.ComponentOrthogonal
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.BaseStructure

/-!
# The existence of pointed curves

On a complex structure every point has a holomorphic coordinate vanishing there whose differential
takes a given nonzero tangent vector to `1`.  With one further point in each component free of
marked points, and such coordinates along the tangent rays, this gives a pointed curve on every
marked surface.  A pointed curve extends by any further points off its points.

## Main results

* `FarTopology.ConformalBlocks.ComplexStructure.exists_coordinate`: the coordinates.
* `FarTopology.ConformalBlocks.exists_pointedCurve_of_complexStructure`: on each structure.
* `FarTopology.ConformalBlocks.exists_pointedCurve`: pointed curves exist.
* `FarTopology.ConformalBlocks.PointedCurve.exists_extension_coord`,
  `FarTopology.ConformalBlocks.PointedCurve.exists_extension`: fresh further points.
-/

noncomputable section

open BordismB Set Filter Manifold
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

/-- **Coordinates with a given direction**: at every point a holomorphic coordinate vanishes and
its differential takes a given nonzero vector to `1`. -/
theorem ComplexStructure.exists_coordinate {S : BordismB.ClosedOrientedManifold 2}
    (C : ComplexStructure S) (p : S.carrier) {v : TangentSpace (𝓡 2) p} (hv : v ≠ 0) :
    ∃ e : OpenPartialHomeomorph C.Curve ℂ, e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.Curve ∧
      (p : C.Curve) ∈ e.source ∧ e p = 0 ∧
      coordinateDifferential (X := S.carrier) (e : S.carrier → ℂ) p v = 1 := by
  let χ := chartAt ℂ (M := C.Curve) p
  have hp : (p : C.Curve) ∈ χ.source := mem_chart_source ℂ (M := C.Curve) p
  have hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.Curve :=
    IsManifold.chart_mem_maximalAtlas (M := C.Curve) p
  have hd : MDifferentiableAt (M := S.carrier) (𝓡 2) 𝓘(ℝ, ℂ) χ p :=
    ((C.contMDiffOn_chart χ (chart_mem_atlas ℂ (M := C.Curve) p)).contMDiffAt
      (χ.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  set a : ℂ := coordinateDifferential (X := S.carrier) (χ : S.carrier → ℂ) p v
  have ha : a ≠ 0 := fun h0 => hv ((bijective_coordinateDifferential_of_preservesAt
    (C.preservesAt_chart χ (chart_mem_atlas ℂ (M := C.Curve) p) p hp)).1
      (h0.trans (map_zero (mfderiv (M := S.carrier) (𝓡 2) 𝓘(ℝ, ℂ) χ p)).symm))
  let A : ℂ ≃ₜ ℂ := (Homeomorph.addRight (-(χ p))).trans (Homeomorph.mulLeft₀ a⁻¹ (inv_ne_zero ha))
  refine ⟨χ.transHomeomorph A, OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_, hp,
    show a⁻¹ * (χ p + -(χ p)) = 0 by simp, ?_⟩
  · exact ((contDiff_const.mul (contDiff_id.add contDiff_const)).contMDiff.comp_contMDiffOn
      (contMDiffOn_of_mem_maximalAtlas hχ))
  · have hA : ⇑A.symm = fun z : ℂ => a * z + χ p := funext fun z =>
      show a⁻¹⁻¹ * z + -(-(χ p)) = a * z + χ p by simp
    have hs : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω ⇑A.symm := by
      rw [hA]
      exact ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff
    exact (contMDiffOn_symm_of_mem_maximalAtlas hχ).comp hs.contMDiffOn fun z hz => hz
  · let M : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ a⁻¹
    have hM : HasFDerivAt (fun z => a⁻¹ * (z + -(χ p))) M (χ p) :=
      M.hasFDerivAt.comp (χ p) ((hasFDerivAt_id _).add_const _)
    let χ' : OpenPartialHomeomorph S.carrier ℂ := χ
    refine (DFunLike.congr_fun ((hM.hasMFDerivAt).comp (f := χ') p
      hd.hasMFDerivAt).mfderiv v).trans ?_
    exact inv_mul_cancel₀ ha

/-- **Every complex structure carries a pointed curve.** -/
theorem exists_pointedCurve_of_complexStructure {S : MarkedSurface}
    (C : ComplexStructure S.surface) :
    ∃ m, ∃ c : PointedCurve S m, c.complexStructure = C := by
  classical
  have := S.surface.finite_connectedComponents
  let T := {K : ConnectedComponents S.surface.carrier //
    ∀ p : S.points, ConnectedComponents.mk (p : S.surface.carrier) ≠ K}
  have : Fintype T := Fintype.ofFinite T
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
  let x : T → S.surface.carrier := fun K => (ConnectedComponents.surjective_coe K.1).choose
  have hx : ∀ K : T, ConnectedComponents.mk (x K) = K.1 := fun K =>
    (ConnectedComponents.surjective_coe K.1).choose_spec
  choose e he hmem h0 h1 using fun p : S.points =>
    C.exists_coordinate (p : S.surface.carrier) (S.ray p).someVector_ne_zero
  choose f hf hfmem hf0 _ using fun K : T => C.exists_coordinate (x K) (v := v) hv
  let j := (Fintype.equivFin T).symm
  let pt : PointIndex S (Fintype.card T) ↪ C.Curve :=
    ⟨Sum.elim (fun p => (p : S.surface.carrier)) fun k => x (j k), by
      rintro (p | k) (q | l) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact absurd ((congrArg ConnectedComponents.mk h).trans (hx (j l))) ((j l).2 p)
      · exact absurd ((congrArg ConnectedComponents.mk h.symm).trans (hx (j k))) ((j k).2 q)
      · exact congrArg Sum.inr (j.injective (Subtype.ext
          ((hx (j k)).symm.trans ((congrArg ConnectedComponents.mk h).trans (hx (j l))))))⟩
  refine ⟨Fintype.card T, ⟨C, ⟨(pt, Sum.elim e fun k => f (j k)), ?_⟩, fun p => rfl, fun y => ?_,
    fun p w hw hr => ?_⟩, rfl⟩
  · rintro (p | k)
    · exact ⟨he p, hmem p, h0 p⟩
    · exact ⟨hf (j k), hfmem (j k), hf0 (j k)⟩
  · by_cases hy : ∃ p : S.points, ConnectedComponents.mk (p : S.surface.carrier) =
        ConnectedComponents.mk (y : S.surface.carrier)
    · obtain ⟨p, hp⟩ := hy
      exact ⟨Sum.inl p, ConnectedComponents.coe_eq_coe'.1 hp⟩
    · let K : T := ⟨ConnectedComponents.mk (y : S.surface.carrier), not_exists.1 hy⟩
      refine ⟨Sum.inr (j.symm K), ConnectedComponents.coe_eq_coe'.1 ?_⟩
      show ConnectedComponents.mk (x (j (j.symm K))) = _
      rw [j.apply_symm_apply, hx K]
      rfl
  · rw [← (S.ray p).someVector_ray, ray_eq_iff] at hr
    obtain ⟨s, hs0, hsw⟩ := hr.exists_pos_left hw (S.ray p).someVector_ne_zero
    obtain ⟨r, hr0, rfl⟩ : ∃ r : ℝ, 0 < r ∧ w = r • (S.ray p).someVector :=
      ⟨s⁻¹, inv_pos.2 hs0, by rw [← hsw, inv_smul_smul₀ hs0.ne']⟩
    have hval : coordinateDifferential (X := S.surface.carrier) (e p : S.surface.carrier → ℂ)
        (p : S.surface.carrier) (r • (S.ray p).someVector) = r • (1 : ℂ) := by
      rw [← h1 p]
      exact map_smul (mfderiv (M := S.surface.carrier) (𝓡 2) 𝓘(ℝ, ℂ) (e p) p) r _
    refine ⟨?_, ?_⟩
    · refine (congrArg Complex.im hval).trans ?_
      simp
    · refine hr0.trans_eq (Eq.symm ((congrArg Complex.re hval).trans ?_))
      simp

/-- **Pointed curves exist**: every marked surface carries a pointed curve. -/
theorem exists_pointedCurve (S : MarkedSurface) : ∃ m, Nonempty (PointedCurve S m) :=
  let ⟨C⟩ := exists_complexStructure S.surface
  let ⟨m, c, _⟩ := exists_pointedCurve_of_complexStructure C
  ⟨m, ⟨c⟩⟩

namespace PointedCurve

variable {S : MarkedSurface} {m : ℕ}

/-- **Fresh further points with given coordinates**: a pointed curve extends, with the same
complex structure and coordinates, by distinct points off its points with given coordinates. -/
theorem exists_extension_coord (c : PointedCurve S m) {n : ℕ} (x : Fin n ↪ S.surface.carrier)
    (hx : ∀ k, x k ∉ Set.range c.point)
    {f : Fin n → OpenPartialHomeomorph c.complexStructure.Curve ℂ}
    (hf : ∀ k, f k ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω c.complexStructure.Curve)
    (hfmem : ∀ k, (x k : c.complexStructure.Curve) ∈ (f k).source) (hf0 : ∀ k, f k (x k) = 0) :
    ∃ c' : PointedCurve S (m + n), c'.complexStructure = c.complexStructure ∧
      IsExtension (Fin.castAddEmb n) c c' ∧
      (∀ i : PointIndex S m, c'.coord (i.map id (Fin.castAddEmb n)) = c.coord i ∧
        c'.coordDomain (i.map id (Fin.castAddEmb n)) = c.coordDomain i) ∧
      ∀ k, c'.point (Sum.inr (Fin.natAdd m k)) = x k ∧
        c'.coord (Sum.inr (Fin.natAdd m k)) = (f k : S.surface.carrier → ℂ) ∧
        c'.coordDomain (Sum.inr (Fin.natAdd m k)) = (f k).source := by
  let g : Fin (m + n) → S.surface.carrier := Fin.addCases (fun k => c.point (Sum.inr k)) x
  let F : Fin (m + n) → OpenPartialHomeomorph c.complexStructure.Curve ℂ :=
    Fin.addCases (fun k => c.insertion.coord (Sum.inr k)) f
  have gl : ∀ k, g (Fin.castAdd n k) = c.point (Sum.inr k) := fun k =>
    Fin.addCases_left (motive := fun _ => S.surface.carrier) k
  have gr : ∀ k, g (Fin.natAdd m k) = x k := fun k =>
    Fin.addCases_right (motive := fun _ => S.surface.carrier) k
  have Fl : ∀ k, F (Fin.castAdd n k) = c.insertion.coord (Sum.inr k) := fun k =>
    Fin.addCases_left (motive := fun _ => OpenPartialHomeomorph c.complexStructure.Curve ℂ) k
  have Fr : ∀ k, F (Fin.natAdd m k) = f k := fun k =>
    Fin.addCases_right (motive := fun _ => OpenPartialHomeomorph c.complexStructure.Curve ℂ) k
  have hne : ∀ i k, c.point i ≠ x k := fun i k h => hx k ⟨i, h⟩
  let pt : PointIndex S (m + n) ↪ c.complexStructure.Curve :=
    ⟨Sum.elim (fun p => c.point (Sum.inl p)) g, by
      rintro (p | k) (q | l) h
      · exact congrArg Sum.inl (Sum.inl_injective (c.insertion.point_injective h))
      · replace h : c.point (Sum.inl p) = g l := h
        induction l using Fin.addCases with
        | left l => exact absurd (c.insertion.point_injective (h.trans (gl l))) Sum.inl_ne_inr
        | right l => exact absurd (h.trans (gr l)) (hne _ l)
      · replace h : c.point (Sum.inl q) = g k := h.symm
        induction k using Fin.addCases with
        | left k => exact absurd (c.insertion.point_injective (h.trans (gl k))) Sum.inl_ne_inr
        | right k => exact absurd (h.trans (gr k)) (hne _ k)
      · replace h : g k = g l := h
        induction k using Fin.addCases with
        | left k =>
          rw [gl] at h
          induction l using Fin.addCases with
          | left l =>
            exact congrArg (Sum.inr ∘ Fin.castAdd n)
              (Sum.inr_injective (c.insertion.point_injective (h.trans (gl l))))
          | right l => exact absurd (h.trans (gr l)) (hne _ l)
        | right k =>
          rw [gr] at h
          induction l using Fin.addCases with
          | left l => exact absurd (h.trans (gl l)).symm (hne _ k)
          | right l => exact congrArg (Sum.inr ∘ Fin.natAdd m) (x.injective (h.trans (gr l)))⟩
  refine ⟨⟨c.complexStructure, ⟨(pt, Sum.elim (fun p => c.insertion.coord (Sum.inl p)) F), ?_⟩,
    c.point_inl, fun y => ?_, c.coord_ray⟩, rfl, ⟨mdifferentiable_id, ?_⟩, ?_, fun k => ⟨gr k, ?_⟩⟩
  · rintro (p | k)
    · exact c.insertion.2 (Sum.inl p)
    · show F k ∈ _ ∧ (g k : c.complexStructure.Curve) ∈ (F k).source ∧ F k (g k) = 0
      induction k using Fin.addCases with
      | left k => rw [Fl, gl]; exact c.insertion.2 (Sum.inr k)
      | right k => rw [Fr, gr]; exact ⟨hf k, hfmem k, hf0 k⟩
  · obtain ⟨i, hi⟩ := c.exists_point_mem y
    rcases i with p | k
    · exact ⟨Sum.inl p, hi⟩
    · refine ⟨Sum.inr (Fin.castAdd n k), ?_⟩
      show (g (Fin.castAdd n k) : c.complexStructure.Curve) ∈ _
      rw [gl]
      exact hi
  · rintro (p | k)
    · exact ⟨rfl, EventuallyEq.rfl⟩
    · refine ⟨gl k, EventuallyEq.of_eq ?_⟩
      show (F (Fin.castAdd n k) : S.surface.carrier → ℂ) = c.insertion.coord (Sum.inr k)
      rw [Fl]
  · rintro (p | k)
    · exact ⟨rfl, rfl⟩
    · constructor
      · show (F (Fin.castAdd n k) : S.surface.carrier → ℂ) = c.insertion.coord (Sum.inr k)
        rw [Fl]
      · show (F (Fin.castAdd n k)).source = _
        rw [Fl]
        rfl
  · show (F (Fin.natAdd m k) : S.surface.carrier → ℂ) = f k ∧ (F (Fin.natAdd m k)).source = _
    rw [Fr]
    exact ⟨rfl, rfl⟩

/-- **Fresh further points**: a pointed curve extends, with the same complex structure, by any
distinct points off its points. -/
theorem exists_extension (c : PointedCurve S m) {n : ℕ} (x : Fin n ↪ S.surface.carrier)
    (hx : ∀ k, x k ∉ Set.range c.point) :
    ∃ c' : PointedCurve S (m + n), c'.complexStructure = c.complexStructure ∧
      IsExtension (Fin.castAddEmb n) c c' ∧ ∀ k, c'.point (Sum.inr (Fin.natAdd m k)) = x k := by
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
  choose f hf hfmem hf0 _ using fun k => c.complexStructure.exists_coordinate (x k) (v := v) hv
  obtain ⟨c', hC, hext, -, hnew⟩ := c.exists_extension_coord x hx hf hfmem hf0
  exact ⟨c', hC, hext, fun k => (hnew k).1⟩

end PointedCurve

end FarTopology.ConformalBlocks

end
