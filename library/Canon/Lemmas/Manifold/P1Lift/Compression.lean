/-
Complex frames of the oriented planes and the homotopy fibre of the first Pontryagin class.
-/
import Canon.Lemmas.EilenbergMacLane.PathSpace
import Canon.Lemmas.Manifold.P1Lift.Indivisible
import Canon.Lemmas.Manifold.P1Lift.Joined
import Canon.Lemmas.Topology.CompressionHomotopyGroup
import Canon.Lemmas.Topology.CompressionTransport

/-!
# Complex frames and the homotopy fibre of the first Pontryagin class

Let `p : BSO(3) → K(ℤ, 4)` represent the first Pontryagin class.  A map over `BSO(3)` from the
complex frames of the oriented planes to the homotopy fibre of `p` sends the frames of one plane,
that is the complex matrices of positive determinant, to the paths between two points of `K(ℤ, 4)`.
Up to degree three both spaces have only one homotopy group, the third one, and it is infinite
cyclic.  The map is bijective on it, because the class of the paths of the unit quaternions is not
divisible.  So the map has the compression property up to dimension four on all fibres.

## Main results

* `Manifold.P1Fibre.bijective_piMap_three`: the map on the third homotopy group.
* `Manifold.P1Fibre.isCompressingAt_fibreMap`: the compression property.
-/

open AlgebraicTopology ContinuousMap.HomotopyFiberOver DeltaGeneratedQuillen FibrewiseMap Kirby
open Metric Set TopCat
open EilenbergMacLane (IsFundamentalClass)
open scoped Quaternion Topology Topology.Homotopy unitInterval

noncomputable section

namespace Manifold.P1Fibre

open P1Lift

/-- A loop which covers the unit quaternions once. -/
theorem exists_isCollapse_quaternion :
    ∃ c : Ω^ (Fin 3) (sphere (0 : ℍ[ℝ]) 1) 1, GenLoop.IsCollapse c := by
  let h := threeSphereHomeomorph
  let κ := SphereCollapse.collapse 3
  refine ⟨⟨⟨fun s => h (κ s) * (h (SphereCollapse.northPole 3))⁻¹, by fun_prop⟩, fun s hs => ?_⟩,
    fun q => ?_, fun s s' hs => ?_⟩
  · change h (κ s) * (h (SphereCollapse.northPole 3))⁻¹ = 1
    rw [show κ s = SphereCollapse.northPole 3 from κ.2 s hs, mul_inv_cancel]
  · obtain ⟨s, hs⟩ := SphereCollapse.collapse_surjective (k := 3) (by norm_num)
      (h.symm (q * h (SphereCollapse.northPole 3)))
    refine ⟨s, ?_⟩
    change h (κ s) * (h (SphereCollapse.northPole 3))⁻¹ = q
    rw [hs, h.apply_symm_apply, mul_inv_cancel_right]
  · exact SphereCollapse.eq_of_collapse_eq (h.injective (mul_right_cancel hs))

variable {K : Type} [TopologicalSpace K] {ι : singularCohomologyB ℤ K ℤ 4}
  {p : C(infiniteOrientedGrassmannian 3, K)} {k₀ : K}

/-- The plane of the third basis vector of `ℂ³`. -/
def apexPlane : infiniteOrientedGrassmannian 3 :=
  lines (ProjectivePlane.mk ⟨_, apex_ne_zero⟩)

/-- The matrices as complex frames of this plane. -/
def apexFramed : C(PosDet, {x : FramedPlane // x.plane = apexPlane}) :=
  ⟨fun A => ⟨lineFramed _ apex_ne_zero A, rfl⟩,
    (continuous_lineFramed continuous_const _ continuous_id).subtype_mk _⟩

/-- All complex frames of this plane are given by matrices. -/
theorem exists_apexFramed_eq :
    ∃ r : C({x : FramedPlane // x.plane = apexPlane}, PosDet), ∀ x, apexFramed (r x) = x := by
  let w : Fin 3 → (ℕ →₀ ℝ) := fun i => finiteCoordinates 7 (lineFrame ![0, 0, 1] i)
  have hw : LinearIndependent ℝ w :=
    independent_finiteCoordinates (linearIndependent_lineFrame apex_ne_zero)
  choose b hb hbw using fun x : {x : FramedPlane // x.plane = apexPlane} =>
    exists_basis_of_orientedSpan_eq (u := w) (h := hw) x.2.symm
  refine ⟨⟨fun x => ⟨_, x.1.det_mem (b x) (hb x)⟩, Continuous.subtype_mk
    (continuous_matrix fun i j => (continuous_apply i).comp ?_) _⟩, fun x => Subtype.ext
      (eq_framed x.1 (hb x) hw (fun j => (hbw x j).symm) fun i j => rfl).symm⟩
  exact continuous_eval continuous_subtype_val
    (fun m => continuous_const.congr fun x => congrArg (fun v => v m) (hbw x j).symm)
      fun x => (b x j).2

variable (hK : IsFundamentalClass ι) (hp : RepresentsPontryagin ι p)
  {Θ : C(FramedPlane, p.HomotopyFiberOver k₀)} (hΘ : (proj p k₀).comp Θ = plane)

include hK hp hΘ

/-- **Complex frames of one plane and paths**: the map is bijective on the third homotopy group. -/
theorem bijective_piMap_three {c : C(PosDet, {z : p.HomotopyFiberOver k₀ // z.1.2 = apexPlane})}
    (hc : ∀ A, (c A).1 = Θ (apexFramed A).1) (A : PosDet) :
    Function.Bijective (piMap c (x := A) rfl 3) := by
  have := pathConnectedSpace_posDet
  obtain ⟨Y, _, h, g, v, hg, hv, hdiv⟩ := exists_indivisible hp hΘ
  obtain ⟨l, hl⟩ := exists_isCollapse_quaternion
  refine hK.bijective_piMap_of_sphere (m := 2) threeSphereHomeomorph.symm (quaternionOrbit twist) h
    hg (fun y => (hv y).trans ?_) (fun n a ha => hdiv n a ha.symm)
    ⟨_, exists_piMap_quaternionOrbit_zpow A hl⟩
  rw [hc, coneFrame_zero]
  rfl

/-- The map of the fibres over one plane has the compression property up to dimension four. -/
theorem isCompressingAt_apexPlane {n : ℕ} (hn : n ≤ 4) :
    IsCompressingAt (fibreMap Θ (proj p k₀) apexPlane) n := by
  have hq : ∀ x, proj p k₀ (Θ x) = x.plane := DFunLike.congr_fun hΘ
  obtain ⟨r, hr⟩ := exists_apexFramed_eq
  have hr' (x h) : (apexFramed (r ⟨x, h⟩)).1 = x := congrArg Subtype.val (hr ⟨x, h⟩)
  let i : C(PosDet, {x // proj p k₀ (Θ x) = apexPlane}) :=
    ⟨fun A => ⟨(apexFramed A).1, (hq _).trans (apexFramed A).2⟩,
      (continuous_subtype_val.comp apexFramed.continuous).subtype_mk _⟩
  refine isCompressingAt_of_comp i
    (r.comp ⟨fun x => ⟨x.1, (hq x.1).symm.trans x.2⟩, continuous_subtype_val.subtype_mk _⟩)
    (fun x => Subtype.ext (hr' x.1 _)) ?_
  have h3 := bijective_piMap_three hK hp hΘ (c := (fibreMap Θ (proj p k₀) apexPlane).comp i)
    fun _ => rfl
  generalize (fibreMap Θ (proj p k₀) apexPlane).comp i = c at h3
  have hpath (m : ℕ) (hm : m ≠ 3) (e : {z // proj p k₀ z = apexPlane}) :
      Subsingleton (π_ m _ e) :=
    subsingleton_homotopyFiberOver (hK.subsingleton (m + 1) (by omega)) e
  have := pathConnectedSpace_posDet
  cases n with
  | zero =>
    obtain ⟨A⟩ := PathConnectedSpace.nonempty (X := PosDet)
    refine isCompressingAt_zero fun a => ⟨.mk A, ?_⟩
    have := hpath 0 (by decide) (c A)
    exact (HomotopyGroup.pi0EquivZerothHomotopy (x := c A)).symm.injective (Subsingleton.elim _ _)
  | succ k =>
    refine isCompressingAt_succ (fun A => ?_) fun A => ?_
    · have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h with rfl | rfl | rfl | rfl
      · have := (HomotopyGroup.pi0EquivZerothHomotopy (x := A)).injective.subsingleton
        exact Function.injective_of_subsingleton _
      · have := subsingleton_pi_posDet A (d := 0) (by decide)
        exact Function.injective_of_subsingleton _
      · have := subsingleton_pi_posDet A (d := 1) (by decide)
        exact Function.injective_of_subsingleton _
      · exact (h3 A).1
    · by_cases hk : k = 2
      · subst hk
        exact (h3 A).2
      · have := hpath (k + 1) (by omega) (c A)
        exact fun a => ⟨1, Subsingleton.elim _ _⟩

/-- **The compression property on the fibres**: complex frames and paths in `K(ℤ, 4)` have the same
homotopy groups up to degree three. -/
theorem isCompressingAt_fibreMap {n : ℕ} (hn : n ≤ 4) (b : infiniteOrientedGrassmannian 3) :
    IsCompressingAt (fibreMap Θ (proj p k₀) b) n :=
  isCompressingAt_fibreMap_of_joined (hΘ ▸ isSerreFibration_plane) (isSerreFibration_proj p k₀)
    (joined_infiniteOrientedGrassmannian b apexPlane) (isCompressingAt_apexPlane hK hp hΘ hn)

end Manifold.P1Fibre
