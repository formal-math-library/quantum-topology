import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SublinkParity
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AngleCharacter
import Canon.Other.Proofs.Lemmas.Topology.CircleHom

/-!
# The sublink of a spin structure on a surgery

A spin structure of a surgery is trivial on the circles bounding discs in the new solid tori, so
the sublink that it determines by its values on the disc circles of the tubes is characteristic.

## Main results

* `Canon.Link.IsSurgeryGluing.exists_longitude`
* `Canon.SpatialFramedLink.exists_sublink`
* `Canon.SpatialFramedLink.existsUnique_sublink`
-/

noncomputable section

open Module Set Function Bundle Metric
open scoped Manifold ContDiff Topology Real

namespace Canon

open SpinBall (PosMatrix rowVector matrixParity)
open Skein.FrameParity (E3)
open UnknotTube (splitEquiv)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

lemma splitEquiv_single_zero : splitEquiv (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = (1, 0) :=
  Prod.ext (by simp [splitEquiv]) (Complex.ext (by simp [splitEquiv]) (by simp [splitEquiv]))

lemma splitEquiv_single_one : splitEquiv (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) = (0, 1) :=
  Prod.ext (by simp [splitEquiv]) (Complex.ext (by simp [splitEquiv]) (by simp [splitEquiv]))

/-- The circle of radius `r` in the disc at the start of a solid torus, which it bounds. -/
theorem Link.IsSurgeryGluing.exists_discBoundary {L : Link}
    {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
    {σ : Fin L.numComponents → ℝ × ℂ → M} (g : L.IsSurgeryGluing o τ ψ σ)
    (i : Fin L.numComponents) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    ∃ m : C(Circle, ↥(Link.IsSurgeryGluing.solidTorus σ i)),
      (∀ z : Circle, (m z).1 = σ i (0, (r : ℂ) * z)) ∧ closedCurveClass m = 0 := by
  have hmem : ∀ z : Circle, (r : ℂ) * z ∈ ball (0 : ℂ) 1 := fun z => by
    rwa [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, Circle.norm_coe,
      mul_one]
  have : ContractibleSpace ↥(ball (0 : ℂ) 1) :=
    (convex_ball _ _).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  let circ : C(Circle, ↥(ball (0 : ℂ) 1)) := ⟨fun z => ⟨_, hmem z⟩, by fun_prop⟩
  let p : C(↥(ball (0 : ℂ) 1), ↥(Link.IsSurgeryGluing.solidTorus σ i)) :=
    ⟨fun w => ⟨σ i (0, w.1), mem_image_of_mem _ ⟨trivial, w.2⟩⟩,
      ((g.continuous_solid i).comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  refine ⟨p.comp circ, fun z => rfl, ?_⟩
  rw [← singularHomologyMap_closedCurveClass, closedCurveClass_eq_zero, map_zero]

/-- Along the circle of a disc of a new solid torus its frame is the coordinate frame of space
along a longitude times matrices of the parity of the framing. -/
theorem Link.IsSurgeryGluing.exists_longitude {L : Link}
    {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
    {σ : Fin L.numComponents → ℝ × ℂ → M} (g : L.IsSurgeryGluing o τ ψ σ)
    {f : Fin L.numComponents → ℤ} (hfr : L.HasTubeFramings τ f) (i : Fin L.numComponents)
    {η : ℝ} (e : C(↥(Link.IsSurgeryGluing.solidTorus σ i), PositiveFrames o 3))
    (he : ∀ (p : ℝ × ℂ) (hp : p.2 ∈ ball (0 : ℂ) 1) (k : Fin 3),
      (e ⟨σ i p, mem_image_of_mem _ ⟨trivial, hp⟩⟩).1 k = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i)
        ⟨p, splitEquiv (rowVector (lastSignMatrix η) k)⟩)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (m : C(Circle, ↥(Link.IsSurgeryGluing.solidTorus σ i)))
    (hm : ∀ z : Circle, (m z).1 = σ i (0, (r : ℂ) * z)) :
    ∃ (c : C(Circle, ↥L.complement)) (A : C(Circle, PosMatrix)),
      (∀ t, (c (Circle.exp (2 * π * t))).1 = τ i (t, (r : ℂ))) ∧
      matrixParity (closedCurveClass A) = (f i : ZMod 2) ∧
      (∀ z, g.spatial (c z) = (m z).1) ∧
      e.comp m = PositiveFrames.combineMap A (g.exteriorFrame.comp c) := by
  have hτ := hfr.1
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  obtain ⟨c, hc⟩ := exists_circleMap_of_periodic
    (f := fun t => (⟨τ i (t, (r : ℂ)), hτ.apply_notMem_image t hrne⟩ : ↥L.complement))
    (((hτ.smooth i).continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _)
    fun t => Subtype.ext (hτ.periodic i t _)
  have hc' : ∀ t, (c (Circle.exp (2 * π * t))).1 = τ i (t, (r : ℂ)) := fun t =>
    congrArg Subtype.val (hc t)
  have hspatial : ∀ z, g.spatial (c z) = (m z).1 := fun z => by
    obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq z
    show ψ (toSphereThree (c _).1) = _
    have h := g.gluing i 0 t r hr
    rw [show unitPoint (0 : ℝ) = 1 by simp [unitPoint], mul_one] at h
    rw [hc', hm, ← h]
    rfl
  have hrz : ∀ t, (r : ℂ) * unitPoint t ∈ ball (0 : ℂ) 1 := fun t => by
    rwa [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      unitPoint, Circle.norm_coe, mul_one]
  have hrow : ∀ (k : Fin 3) (t : ℝ), ((e.comp m) (Circle.exp (2 * π * t))).1 k =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i)
        ⟨(0, (r : ℂ) * unitPoint t), splitEquiv (rowVector (lastSignMatrix η) k)⟩ := fun k t => by
    rw [← he (0, (r : ℂ) * unitPoint t) (hrz t) k]
    exact congrArg (fun y => (e y).1 k) (Subtype.ext (hm _))
  have hfoot : ∀ z, PositiveFrames.foot o 3 ((g.exteriorFrame.comp c) z) =
      PositiveFrames.foot o 3 ((e.comp m) z) := fun z => by
    obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq z
    refine Eq.trans ?_ (PositiveFrames.proj_eq _ 0)
    rw [hrow]
    exact (hspatial _).trans (hm _)
  refine ⟨c, PositiveFrames.ratioMap (g.exteriorFrame.comp c) (e.comp m) hfoot, hc', ?_, hspatial,
    ContinuousMap.ext fun z => (PositiveFrames.combine_ratio _ _ (hfoot z)).symm⟩
  refine g.matrixParity_longitude hfr i hr c hc' (e.comp m) (fun t => ?_) (fun t => ?_) hfoot
  · rw [hrow, rowVector_lastSignMatrix_zero, splitEquiv_single_zero]
  · rw [hrow, rowVector_lastSignMatrix_one, splitEquiv_single_one]

namespace SpatialFramedLink

variable {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M}

/-- A class modulo two on a longitude is the sum of its values on the disc circles weighted by the
linking matrix. -/
theorem apply_longitude_eq_sum (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (α : singularHomology 1 ↥F.toLink.complement →+ ZMod 2) (i : Fin F.numComponents) {r : ℝ}
    (hr : 0 < r) (c : C(Circle, ↥F.toLink.complement))
    (hc : ∀ t, (c (Circle.exp (2 * π * t))).1 = τ i (t, (r : ℂ))) :
    α (closedCurveClass c) =
      ∑ j, α (closedCurveClass (hτ.1.discCircle j)) * (F.linkingMatrix i j : ZMod 2) := by
  have hd : ∀ j, AreDisjointLoops (fun t => τ i (t, (r : ℂ))) (F.curve j) := fun j =>
    { contDiff_left := ((hτ.1.smooth i).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
      contDiff_right := (F.smooth j).of_le (by simp)
      periodic_left := fun t => hτ.1.periodic i t _
      periodic_right := F.periodic j
      apply_ne := fun s t e => hr.ne' (Complex.ofReal_eq_zero.1
        (hτ.1.eq_imp i j _ _ (e.trans (hτ.1.core j t).symm)).2.1) }
  rw [hτ.1.apply_eq_sum_linkingNumber α c hd hc]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (fun n : ℤ => _ * (n : ZMod 2))
    ((linkingNumber_comm (hd j).symm).trans (linkingNumber_longitude_of_pos hτ i j hr (hd j).symm))

/-- The monodromy of the exterior frame on a longitude is the framing. -/
theorem monodromy_longitude (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing o τ ψ σ) (s : ManifoldSpinStructure o 3)
    (i : Fin F.numComponents) :
    ∑ j, s.monodromy (closedCurveClass (g.exteriorFrame.comp (hτ.1.discCircle j))) *
        (F.linkingMatrix i j : ZMod 2) = (F.linkingMatrix i i : ZMod 2) := by
  obtain ⟨η, e, -, -, he⟩ := g.exists_solidFrame i
  obtain ⟨m, hm, hm0⟩ := g.exists_discBoundary i (r := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨c, A, hc, hA, -, hcomb⟩ :=
    g.exists_longitude hτ i e he (r := 1 / 2) (by norm_num) (by norm_num) m hm
  have h := congrArg (fun γ => s.monodromy (closedCurveClass γ)) hcomb
  simp only [s.monodromy_combine, hA, ← singularHomologyMap_closedCurveClass e, hm0,
    map_zero] at h
  have hsum := apply_longitude_eq_sum hτ
    (s.monodromy.comp (singularHomologyMap 1 g.exteriorFrame)) i (by norm_num) c hc
  simp only [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass] at hsum
  rw [← hsum, show F.linkingMatrix i i = F.framingNumber i from dif_pos rfl]
  exact (CharTwo.add_eq_zero.1 h.symm).symm

/-- A spin structure of a surgery has the parity of exactly one sublink, and that sublink is
characteristic. -/
theorem existsUnique_sublink (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing o τ ψ σ) (s : ManifoldSpinStructure o 3) :
    ∃! C : Finset (Fin F.numComponents), IsCharacteristicSet F.linkingMatrix C ∧
      F.HasSublinkParity C s ψ := by
  classical
  set a := fun j => s.monodromy (closedCurveClass (g.exteriorFrame.comp (hτ.1.discCircle j)))
  have hbit : ∀ j, a j = if a j = 1 then 1 else 0 := fun j => by
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (a j) with h | h <;> simp [h]
  have hiff : ∀ C, F.HasSublinkParity C s ψ ↔ C = Finset.univ.filter fun j => a j = 1 := fun C => by
    rw [hasSublinkParity_iff g]
    constructor
    · intro h
      ext j
      have := h j
      by_cases hj : j ∈ C <;> simp_all [a]
    · rintro rfl j
      simpa using hbit j
  refine ⟨_, ⟨fun i => ?_, (hiff _).2 rfl⟩, fun C hC => (hiff C).1 hC.2⟩
  rw [← monodromy_longitude hτ g s i, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  show _ = a j * _
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (a j) with h | h <;> simp [h]

/-- Every spin structure of a surgery has the parity of a characteristic sublink. -/
theorem exists_sublink (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing o τ ψ σ) (s : ManifoldSpinStructure o 3) :
    ∃ C : Finset (Fin F.numComponents), IsCharacteristicSet F.linkingMatrix C ∧
      F.HasSublinkParity C s ψ :=
  (existsUnique_sublink hτ g s).exists

end SpatialFramedLink

end Canon

end
