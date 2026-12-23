/-
The exterior of the great circle of the 3-sphere as an oriented manifold with boundary.
-/
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.OutwardMinimum
import Canon.Lemmas.Manifold.RegularSuperlevelSubdomain
import Canon.Manifold.Orientation.Sphere
import Canon.Sutured.Basic

/-!
# The solid torus in the 3-sphere

`Sutured.SolidTorus` is the set of the points `x` of the 3-sphere with `x₀² + x₁² ≤ 1/2`, the
exterior of the standard tube about the great circle `x₂ = x₃ = 0`.  It is a manifold with
boundary the torus `x₀² + x₁² = 1/2`, with the orientation of the sphere.

## Main results

* `Sutured.SolidTorus.mem_boundary_iff`: the boundary.
* `Sutured.SolidTorus.ambient_deriv_of_outward`: outward vectors increase `x₀² + x₁²`.
* `Sutured.SolidTorus.isPositiveFrame_of_det_pos`: positive frames by determinants in `ℝ⁴`.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Module Set Manifold Filter

noncomputable section

namespace Sutured

namespace SolidTorus

/-- Euclidean four-space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 4)

/-- The 3-sphere. -/
abbrev Sphere : Type := Metric.sphere (0 : Space) 1

/-- The squared distance of a point from the plane of the last two coordinates. -/
def radial (x : Space) : ℝ := x 0 ^ 2 + x 1 ^ 2

/-- The function whose superlevel set is the solid torus. -/
def gauge (x : Sphere) : ℝ := 1 / 2 - radial x

/-- The points of the solid torus in the sphere. -/
def carrier : Set Sphere := {x | 0 ≤ gauge x}

end SolidTorus

/-- The solid torus of the points of the 3-sphere with `x₀² + x₁² ≤ 1/2`. -/
def SolidTorus : Type := SolidTorus.carrier

namespace SolidTorus

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

theorem contDiff_radial : ContDiff ℝ ∞ radial :=
  ((EuclideanSpace.proj (0 : Fin 4) : Space →L[ℝ] ℝ).contDiff.pow 2).add
    ((EuclideanSpace.proj (1 : Fin 4) : Space →L[ℝ] ℝ).contDiff.pow 2)

theorem fderiv_radial (x w : Space) : fderiv ℝ radial x w = 2 * (x 0 * w 0 + x 1 * w 1) := by
  have h : ∀ i : Fin 4, HasFDerivAt (fun y : Space => y i ^ 2)
      ((2 * x i) • (EuclideanSpace.proj i : Space →L[ℝ] ℝ)) x := fun i => by
    refine ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 2 |>.congr_fderiv ?_
    simp
  have h2 : HasFDerivAt radial _ x := (h 0).add (h 1)
  rw [h2.fderiv]
  simp
  ring

theorem contMDiff_gauge : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ gauge :=
  (contDiff_const.sub contDiff_radial).comp_contMDiff contMDiff_coe_sphere

/-- The differential of the gauge in coordinates of space. -/
theorem mfderiv_gauge (x : Sphere) (v : TangentSpace (𝓡 3) x) :
    @id ℝ (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) gauge x v) =
      -fderiv ℝ radial x (mvfderiv (𝓡 3) ((↑) : Sphere → Space) x v) := by
  have hg : DifferentiableAt ℝ (fun y => 1 / 2 - radial y) (x : Space) :=
    (contDiff_const.sub contDiff_radial).differentiable (by simp) _
  have hι : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Space) ((↑) : Sphere → Space) x :=
    (contMDiff_coe_sphere (n := 3) (m := ∞) x).mdifferentiableAt (by simp)
  have h := mfderiv_comp x hg.mdifferentiableAt hι
  rw [mfderiv_eq_fderiv] at h
  have h' := congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] ℝ => L v) h
  simp only [fderiv_const_sub] at h'
  exact h'

theorem regular (x : Sphere) (hx : gauge x = 0) :
    Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) gauge x) := by
  set y : Space := (x : Space) with hy
  have hn : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 = 1 := by
    have h : ‖y‖ ^ 2 = 1 := by rw [hy, mem_sphere_zero_iff_norm.1 x.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at h
    simpa [sq_abs] using h
  have hr : y 0 ^ 2 + y 1 ^ 2 = 1 / 2 := by
    unfold gauge radial at hx
    linarith
  have hw : (!₂[y 0, y 1, -y 2, -y 3] : Space) ∈ (ℝ ∙ y)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply, Fin.sum_univ_four]
    simp
    linarith
  rw [hy, ← range_mvfderiv_subtypeVal (n := 3) x] at hw
  obtain ⟨v, hv⟩ := hw
  intro (r : ℝ)
  refine ⟨(-r) • v, ?_⟩
  show @id ℝ (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) gauge x _) = r
  rw [mfderiv_gauge, map_smul, fderiv_radial]
  have hv' : mvfderiv (𝓡 3) ((↑) : Sphere → Space) x v = !₂[y 0, y 1, -y 2, -y 3] := hv
  rw [hv']
  simp [← hy]
  linear_combination (2 * r) * hr

theorem mem_interior_of_pos {x : Sphere} (hx : 0 < gauge x) : x ∈ interior carrier :=
  mem_interior.2 ⟨{y | 0 < gauge y}, fun y (hy : 0 < gauge y) => (le_of_lt hy : 0 ≤ gauge y),
    isOpen_lt continuous_const contMDiff_gauge.continuous, hx⟩

theorem exists_chart (x : carrier) :
    ∃ c : SubdomainChart 3 carrier, (x : Sphere) ∈ c.toFlat.source := by
  rcases (show 0 ≤ gauge x from x.2).lt_or_eq with h | h
  · exact SubdomainChart.exists_of_mem_interior (mem_interior_of_pos h)
  · exact (exists_subdomainChart_superlevel (m := 2) contMDiff_gauge
      (fun _ => Iff.rfl) regular h.symm).imp fun c hc => hc.1

instance : TopologicalSpace SolidTorus := inferInstanceAs (TopologicalSpace carrier)

instance : T2Space SolidTorus := inferInstanceAs (T2Space carrier)

instance : SecondCountableTopology SolidTorus :=
  inferInstanceAs (SecondCountableTopology carrier)

instance instChartedSpace : ChartedSpace (EuclideanHalfSpace 3) SolidTorus :=
  SubdomainChart.chartedSpace exists_chart

instance : IsManifold (𝓡∂ 3) ∞ SolidTorus :=
  SubdomainChart.isManifold exists_chart

instance : CompactSpace SolidTorus :=
  isCompact_iff_compactSpace.1
    (isClosed_le continuous_const contMDiff_gauge.continuous).isCompact

/-- The point of the sphere underlying a point of the solid torus. -/
def val (p : SolidTorus) : Sphere := Subtype.val p

/-- The point of the solid torus given by a point of the sphere in it. -/
def mk (x : Sphere) (hx : x ∈ carrier) : SolidTorus := ⟨x, hx⟩

@[simp]
theorem val_mk (x : Sphere) (hx : x ∈ carrier) : (mk x hx).val = x := rfl

@[ext]
theorem ext {p q : SolidTorus} (h : p.val = q.val) : p = q := Subtype.ext h

theorem val_mem (p : SolidTorus) : p.val ∈ carrier := p.2

theorem range_val : range val = carrier :=
  Set.ext fun x => ⟨fun ⟨p, hp⟩ => hp ▸ p.2, fun hx => ⟨mk x hx, rfl⟩⟩

theorem continuous_val : Continuous val := continuous_subtype_val

theorem isEmbedding_val : Topology.IsEmbedding val := Topology.IsEmbedding.subtypeVal

theorem contMDiff_val : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ val :=
  SubdomainChart.contMDiff_val exists_chart

theorem bijective_mfderiv_val (p : SolidTorus) :
    Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3) val p) :=
  SubdomainChart.bijective_mfderiv_val exists_chart p

/-- A map into the solid torus is smooth when it is smooth as a map into the sphere. -/
theorem contMDiff_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {f : X → SolidTorus} (hf : ContMDiff J (𝓡 3) ∞ fun x => (f x).val) :
    ContMDiff J (𝓡∂ 3) ∞ f :=
  fun x => SubdomainChart.contMDiffWithinAt_of_comp_val exists_chart (hf x)

/-- The point of space underlying a point of the solid torus. -/
def ambient (p : SolidTorus) : Space := p.val

theorem continuous_ambient : Continuous ambient :=
  continuous_subtype_val.comp continuous_val

theorem ambient_injective : Function.Injective ambient :=
  fun _ _ h => ext (Subtype.ext h)

theorem sum_sq_ambient (p : SolidTorus) :
    p.ambient 0 ^ 2 + p.ambient 1 ^ 2 + p.ambient 2 ^ 2 + p.ambient 3 ^ 2 = 1 := by
  have h : ‖p.ambient‖ ^ 2 = 1 := by
    rw [show ‖p.ambient‖ = 1 from mem_sphere_zero_iff_norm.1 p.val.2, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at h
  simpa [sq_abs] using h

theorem contMDiff_ambient : ContMDiff (𝓡∂ 3) 𝓘(ℝ, Space) ∞ ambient :=
  contMDiff_coe_sphere.comp contMDiff_val

/-- The boundary of the solid torus is the torus `x₀² + x₁² = 1/2`. -/
theorem mem_boundary_iff (p : SolidTorus) :
    p ∈ (𝓡∂ 3).boundary SolidTorus ↔ radial p.ambient = 1 / 2 := by
  show (𝓡∂ 3).IsBoundaryPoint p ↔ _
  have e : gauge p.val = 0 ↔ radial p.ambient = 1 / 2 := by
    show 1 / 2 - radial p.ambient = 0 ↔ _
    rw [sub_eq_zero, eq_comm]
  rw [← e]
  rcases (show 0 ≤ gauge p.val from p.2).lt_or_eq with h | h
  · refine iff_of_false (fun hb => ?_) h.ne'
    exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint p).1
      (SubdomainChart.isInteriorPoint_of_mem_interior exists_chart (mem_interior_of_pos h)) hb
  · obtain ⟨c, hcp, hc⟩ := exists_subdomainChart_superlevel (m := 2) contMDiff_gauge
      (fun _ => Iff.rfl) regular h.symm
    refine (SubdomainChart.isBoundaryPoint_iff exists_chart c p hcp).trans ?_
    show c.toFlat p.val 0 = 0 ↔ _
    exact iff_of_eq (congrArg (· = 0) (hc _ hcp))

/-- The orientation of the solid torus is that of the sphere. -/
def orientation : Manifold.Orientation (𝓡∂ 3) SolidTorus :=
  (sphereOrientation 3).comap val (contMDiff_val.of_le (by simp)) bijective_mfderiv_val

theorem preserves_val : orientation.Preserves (sphereOrientation 3) val :=
  Manifold.Orientation.preserves_comap _ _ _ _

/-- The differential of the map to space factors through that of the sphere. -/
theorem mvfderiv_ambient (p : SolidTorus) (v : TangentSpace (𝓡∂ 3) p) :
    mvfderiv (𝓡∂ 3) ambient p v =
      mvfderiv (𝓡 3) ((↑) : Sphere → Space) p.val (mfderiv (𝓡∂ 3) (𝓡 3) val p v) := by
  have h := mfderiv_comp p ((contMDiff_coe_sphere (n := 3) (m := ∞) p.val).mdifferentiableAt
    (by simp)) ((contMDiff_val p).mdifferentiableAt (by simp))
  exact congrArg (fun L : TangentSpace (𝓡∂ 3) p →L[ℝ] Space => L v) h

/-- The images of tangent vectors are orthogonal to the position. -/
theorem inner_ambient_deriv (p : SolidTorus) (v : TangentSpace (𝓡∂ 3) p) :
    p.ambient 0 * mvfderiv (𝓡∂ 3) ambient p v 0 + p.ambient 1 * mvfderiv (𝓡∂ 3) ambient p v 1 +
      p.ambient 2 * mvfderiv (𝓡∂ 3) ambient p v 2 +
        p.ambient 3 * mvfderiv (𝓡∂ 3) ambient p v 3 = 0 := by
  have h : mvfderiv (𝓡∂ 3) ambient p v ∈ (ℝ ∙ (p.val : Space))ᗮ := by
    rw [mvfderiv_ambient, ← range_mvfderiv_subtypeVal (n := 3) p.val]
    exact ⟨_, rfl⟩
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply,
    Fin.sum_univ_four] at h
  simp [ambient] at h ⊢
  linarith

/-- An outward vector increases `x₀² + x₁²`. -/
theorem ambient_deriv_of_outward {p : SolidTorus} {v : TangentSpace (𝓡∂ 3) p}
    (hv : IsOutwardPointing (𝓡∂ 3) p v) :
    0 < p.ambient 0 * mvfderiv (𝓡∂ 3) ambient p v 0 +
      p.ambient 1 * mvfderiv (𝓡∂ 3) ambient p v 1 := by
  have h0 : gauge p.val = 0 := by
    have := (mem_boundary_iff p).1 hv.1
    show 1 / 2 - radial p.ambient = 0
    linarith
  have hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) gauge p.val :=
    (contMDiff_gauge p.val).mdifferentiableAt (by simp)
  have hval : MDifferentiableAt (𝓡∂ 3) (𝓡 3) val p :=
    (contMDiff_val p).mdifferentiableAt (by simp)
  have hchain := mfderiv_comp p hg hval
  have hne : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (gauge ∘ val) p ≠ 0 := by
    rw [hchain]
    intro h
    obtain ⟨u, hu⟩ := regular p.val h0 (1 : ℝ)
    obtain ⟨u', rfl⟩ := (bijective_mfderiv_val p).2 u
    have := congrArg (fun L => L u') h
    exact (one_ne_zero (α := ℝ)) (hu.symm.trans this)
  have hneg := hv.mfderiv_neg (f := gauge ∘ val) (hg.comp p hval)
    (fun x => h0.le.trans x.2) hne
  rw [hchain] at hneg
  have hneg' : @id ℝ (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) gauge p.val (mfderiv (𝓡∂ 3) (𝓡 3) val p v)) < 0 :=
    hneg
  rw [mfderiv_gauge, ← mvfderiv_ambient, fderiv_radial] at hneg'
  show 0 < (p.val : Space) 0 * _ + (p.val : Space) 1 * _
  linarith

/-- Three tangent vectors make a positive frame when their images in space, after the position,
have positive determinant. -/
theorem isPositiveFrame_of_det_pos {p : SolidTorus} (v : Fin 3 → TangentSpace (𝓡∂ 3) p)
    (h : 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (Fin.cons p.ambient fun i => mvfderiv (𝓡∂ 3) ambient p (v i))) :
    IsPositiveFrame orientation p v := by
  have hli0 := ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.is_basis_iff_det.2
    (isUnit_iff_ne_zero.2 h.ne')).1
  have hvli : LinearIndependent ℝ v :=
    LinearIndependent.of_comp (mvfderiv (𝓡∂ 3) ambient p).toLinearMap
      (linearIndependent_finCons.1 hli0).1
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :=
    ⟨Fin.cast finrank_euclideanSpace_fin.symm 0⟩
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡∂ 3) p) :=
    basisOfLinearIndependentOfCardEqFinrank
      (hvli.comp (Fin.cast finrank_euclideanSpace_fin) (Fin.cast_injective _))
      (Fintype.card_fin _)
  have hb : ∀ i, b i = v (Fin.cast finrank_euclideanSpace_fin i) := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i
  refine ⟨b, hb, ?_⟩
  obtain ⟨A, hA, hAo⟩ := preserves_val p
  have hAo' : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) A
      (orientation.toFun p) = (sphereOrientation 3).toFun p.val :=
    (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo
  have hpos : (b.map A).orientation = (sphereOrientation 3).toFun p.val := by
    rw [basis_orientation_eq_sphereOrientation_iff]
    convert h using 3
    · rfl
    · funext j
      rw [Basis.map_apply, hA, ← mvfderiv_ambient, hb]
      rfl
  rw [Basis.orientation_map] at hpos
  exact (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) A).injective
    (hpos.trans hAo'.symm)

/-- The velocity of a curve in the solid torus, seen in space. -/
theorem mvfderiv_ambient_velocity {c : ℝ → SolidTorus} {s₀ : ℝ} {p : SolidTorus} (hc0 : c s₀ = p)
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c s₀) {w : Space}
    (hw : HasDerivAt (fun s => (c s).ambient) w s₀) :
    mvfderiv (𝓡∂ 3) ambient p (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c s₀ (1 : ℝ)) = w := by
  have h1 := mvfderiv_comp_mfderiv ((contMDiff_ambient (c s₀)).mdifferentiableAt (by simp)) hc
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space) (ambient ∘ c) s₀ = fderiv ℝ (ambient ∘ c) s₀ :=
    mfderiv_eq_fderiv
  have h3 := congrArg (fun L => L (1 : ℝ)) h1
  simp only [mvfderiv] at h3
  rw [hc0] at h3
  refine h3.symm.trans ?_
  rw [h2]
  exact congrArg (fun L : ℝ →L[ℝ] _ => L 1) hw.hasFDerivAt.fderiv |>.trans (by simp)

end SolidTorus

end Sutured
