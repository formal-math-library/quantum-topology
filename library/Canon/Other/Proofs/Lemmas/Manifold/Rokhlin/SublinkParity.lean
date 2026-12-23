import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MeridianClasses
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SurgeryPieces
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TubeFrames
import Canon.Other.Proofs.Lemmas.Manifold.SpinBall.SpinorParity
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The parity of a spin structure along framed knots off the link

The monodromy of a spin structure of a surgery along the frames of a framed knot is one more than
its framing number and the value on the knot of a class of the exterior. So a structure has the
parity of a sublink exactly when that class is one on the disc circles of the sublink alone.

## Main results

* `Canon.SpatialFramedLink.exists_isFrameCurve`
* `Canon.SpatialFramedLink.monodromy_of_isFrameCurve`
* `Canon.SpatialFramedLink.hasSublinkParity_iff`
-/

noncomputable section

open Module Set Function Bundle
open scoped Manifold ContDiff Topology Real Matrix

namespace Canon

open SpinBall (PosMatrix rowVector matrixParity)
open Skein.FrameParity (E3)

/-- Two independent vectors and their cross product are the rows of a positive matrix. -/
lemma det_crossRows_pos {a b : E3} (h : LinearIndependent ℝ ![a, b]) :
    0 < (Matrix.of ![a.ofLp, b.ofLp, a.ofLp ⨯₃ b.ofLp]).det := by
  have h' : LinearIndependent ℝ ![a.ofLp, b.ofLp] := by
    refine LinearIndependent.pair_iff.2 fun s t e => LinearIndependent.pair_iff.1 h s t ?_
    exact WithLp.ofLp_injective 2 (by simpa using e)
  have hne := crossProduct_ne_zero_iff_linearIndependent.2 h'
  rw [show (Matrix.of ![a.ofLp, b.ofLp, a.ofLp ⨯₃ b.ofLp]).det =
      (a.ofLp ⨯₃ b.ofLp) ⬝ᵥ (a.ofLp ⨯₃ b.ofLp) by
    simp [Matrix.det_fin_three, cross_apply, dotProduct, Fin.sum_univ_three]
    ring]
  exact lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    (Ne.symm (mt dotProduct_self_eq_zero.1 hne))

namespace SpatialFramedLink

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

/-- A component is a framed knot with the same framing number. -/
theorem exists_isKnot_component (K : SpatialFramedLink) (i : Fin K.numComponents) :
    ∃ (G : SpatialFramedLink) (j : Fin G.numComponents), G.IsKnot ∧ G.curve j = K.curve i ∧
      G.framing j = K.framing i ∧ G.framingNumber j = K.framingNumber i := by
  let G : SpatialFramedLink :=
    { numComponents := 1
      curve := fun _ => K.curve i
      smooth := fun _ => K.smooth i
      periodic := fun _ => K.periodic i
      deriv_ne_zero := fun _ => K.deriv_ne_zero i
      eq_imp := fun _ _ s t e => ⟨Subsingleton.elim _ _, (K.eq_imp i i s t e).2⟩
      framing := fun _ => K.framing i
      isFraming := fun _ => K.isFraming i }
  exact ⟨G, ⟨0, Nat.one_pos⟩, rfl, rfl, rfl,
    G.framingNumber_eq_of_hasPushOffLinking _ (K.hasPushOffLinking_framingNumber i)⟩

/-- A component off a link is a circle in the complement. -/
lemma exists_circleMap_complement (K : SpatialFramedLink) (i : Fin K.numComponents) {L : Link}
    (hK : ∀ t, K.curve i t ∉ L.image) :
    ∃ c : C(Circle, ↥L.complement), ∀ t, (c (Circle.exp (2 * π * t))).1 = K.curve i t := by
  obtain ⟨c, hc⟩ := exists_circleMap_of_periodic
    (f := fun t => (⟨K.curve i t, hK t⟩ : ↥L.complement))
    ((K.smooth i).continuous.subtype_mk _) fun t => Subtype.ext (K.periodic i t)
  exact ⟨c, fun t => congrArg Subtype.val (hc t)⟩

variable {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M}

/-- The velocity, the framing and a vector across them give a curve of frames along a framed knot
off the link. -/
theorem exists_isFrameCurve (g : F.toLink.IsSurgeryGluing o τ ψ σ) (K : SpatialFramedLink)
    (i : Fin K.numComponents) (hK : ∀ t, K.curve i t ∉ F.toLink.image) :
    ∃ γ : C(Circle, PositiveFrames o 3), K.IsFrameCurve (ψ ∘ toSphereThree) i γ := by
  obtain ⟨c, hc⟩ := K.exists_circleMap_complement i hK
  obtain ⟨a, ha⟩ := exists_circleMap_of_periodic (f := deriv (K.curve i))
    ((K.smooth i).continuous_deriv (by simp)) fun t => by
      rw [← deriv_comp_add_const, funext (K.periodic i)]
  obtain ⟨b, hb⟩ := exists_circleMap_of_periodic (f := K.framing i)
    (K.isFraming i).smooth.continuous (K.isFraming i).periodic
  have hab : ∀ z, LinearIndependent ℝ ![a z, b z] := fun z => by
    obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq z
    rw [ha, hb]
    exact K.linearIndependent_deriv_framing i t
  let A : C(Circle, PosMatrix) :=
    ⟨fun z => ⟨_, det_crossRows_pos (hab z)⟩, by
      refine Continuous.subtype_mk (continuous_matrix fun p q => ?_) _
      fin_cases p <;> fin_cases q <;> simp [cross_apply] <;> fun_prop⟩
  refine ⟨PositiveFrames.combineMap A (g.exteriorFrame.comp c), fun t => ?_⟩
  set z := Circle.exp (2 * π * t)
  show (PositiveFrames.combine (A z) (g.exteriorFrame (c z))).1 0 = _ ∧
    (PositiveFrames.combine (A z) (g.exteriorFrame (c z))).1 1 = _
  rw [g.combine_exteriorFrame, g.combine_exteriorFrame, hc,
    show rowVector (A z).1 0 = a z from rfl, show rowVector (A z).1 1 = b z from rfl, ha, hb]
  exact ⟨rfl, rfl⟩

/-- The parity of a map into positive matrices is that of the pair of its first rows. -/
lemma matrixParity_eq_spacePairMap (R : C(Circle, PosMatrix)) (a b : C(Circle, E3))
    (h : ∀ z, LinearIndependent ℝ ![a z, b z]) (ha : ∀ z, rowVector (R z).1 0 = a z)
    (hb : ∀ z, rowVector (R z).1 1 = b z) :
    matrixParity (closedCurveClass R) = SpinBall.parity (loopHomologyClass (spacePairMap a b h)) := by
  rw [matrixParity, AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass,
    closedCurveClass_eq_loopHomologyClass]
  refine congrArg (fun p => SpinBall.parity (loopHomologyClass p)) ?_
  refine ContinuousMap.ext fun z => Subtype.ext ?_
  show SpinBall.framePair 1 (spaceQuaternion (rowVector (R z).1 0))
      (spaceQuaternion (rowVector (R z).1 1)) =
    SpinBall.framePair 1 (spaceQuaternion (a z)) (spaceQuaternion (b z))
  rw [ha, hb]

/-- Along a framed knot off the link the monodromy is one more than the framing number and the
monodromy of the coordinate frame of the exterior. -/
theorem monodromy_of_isFrameCurve (g : F.toLink.IsSurgeryGluing o τ ψ σ)
    (s : ManifoldSpinStructure o 3) (K : SpatialFramedLink) (i : Fin K.numComponents)
    (c : C(Circle, ↥F.toLink.complement))
    (hc : ∀ t, (c (Circle.exp (2 * π * t))).1 = K.curve i t)
    (γ : C(Circle, PositiveFrames o 3)) (hγ : K.IsFrameCurve (ψ ∘ toSphereThree) i γ) :
    s.monodromy (closedCurveClass γ) = 1 + (K.framingNumber i : ZMod 2) +
      s.monodromy (closedCurveClass (g.exteriorFrame.comp c)) := by
  have hfoot : ∀ z, PositiveFrames.foot o 3 ((g.exteriorFrame.comp c) z) =
      PositiveFrames.foot o 3 (γ z) := fun z => by
    obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq z
    refine Eq.trans ?_ (PositiveFrames.proj_eq _ 0)
    rw [(hγ t).1]
    show ψ (toSphereThree (c _).1) = ψ (toSphereThree (K.curve i t))
    rw [hc]
  set R := PositiveFrames.ratioMap (g.exteriorFrame.comp c) γ hfoot with hR
  have hγR : γ = PositiveFrames.combineMap R (g.exteriorFrame.comp c) :=
    ContinuousMap.ext fun z => (PositiveFrames.combine_ratio _ _ (hfoot z)).symm
  rw [hγR, s.monodromy_combine]
  congr 1
  let a : C(Circle, E3) :=
    ⟨fun z => rowVector (R z).1 1, (SpinBall.continuous_rowVector 1).comp (by fun_prop)⟩
  let b : C(Circle, E3) :=
    ⟨fun z => rowVector (R z).1 0, (SpinBall.continuous_rowVector 0).comp (by fun_prop)⟩
  have ha : ∀ t, a (Circle.exp (2 * π * t)) = K.framing i t := fun t =>
    g.rowVector_ratio_exteriorFrame _ (γ _) (hfoot _) ((hγ t).2.trans (by rw [hc]))
  have hb : ∀ t, b (Circle.exp (2 * π * t)) = deriv (K.curve i) t := fun t =>
    g.rowVector_ratio_exteriorFrame _ (γ _) (hfoot _) ((hγ t).1.trans (by rw [hc]; rfl))
  let S : PosMatrix := ⟨!![0, 1, 0; 1, 0, 0; 0, 0, -1], by simp [Matrix.det_fin_three]⟩
  let R' : C(Circle, PosMatrix) := ⟨fun z => ⟨S.1 * (R z).1, by
    rw [Matrix.det_mul]
    exact mul_pos S.2 (R z).2⟩, by fun_prop⟩
  rw [closedCurveClass_eq_of_homotopic
    (SpinBall.homotopic_mul R R' S ⟨1, by simp⟩ fun z => (mul_one _).symm)]
  have h : ∀ z, LinearIndependent ℝ ![a z, b z] := fun z => by
    obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq z
    rw [ha, hb]
    exact LinearIndependent.pair_symm_iff.1 (K.linearIndependent_deriv_framing i t)
  rw [matrixParity_eq_spacePairMap R' a b h
    (fun z => by ext j; simp [R', S, a, Matrix.vecMul, dotProduct, Fin.sum_univ_three])
    fun z => by ext j; simp [R', S, b, Matrix.vecMul, dotProduct, Fin.sum_univ_three]]
  obtain ⟨G, j, hG, hcurve, hfr, hn⟩ := K.exists_isKnot_component i
  rw [← hn]
  exact G.parity_frame_eq hG j a b h (fun t => (ha t).trans (congrFun hfr t).symm)
    fun t => (hb t).trans (by rw [hcurve])

/-- A spin structure has the parity of a sublink exactly when its monodromy along the coordinate
frame over the disc circles of the tubes is one on the sublink alone. -/
theorem hasSublinkParity_iff (g : F.toLink.IsSurgeryGluing o τ ψ σ)
    (C : Finset (Fin F.numComponents)) (s : ManifoldSpinStructure o 3) :
    F.HasSublinkParity C s ψ ↔
      ∀ j, s.monodromy (closedCurveClass (g.exteriorFrame.comp (g.tubes.discCircle j))) =
        if j ∈ C then 1 else 0 := by
  classical
  constructor
  · intro hs j
    obtain ⟨K, i, hKi⟩ := g.tubes.exists_meridianKnot j
    have hK : ∀ t, K.curve i t ∉ F.toLink.image := fun t => by
      rw [hKi]
      exact g.tubes.apply_notMem_image _ (Circle.coe_ne_zero _)
    have hc : ∀ t, (g.tubes.discCircle j (Circle.exp (2 * π * t))).1 = K.curve i t := fun t => by
      rw [hKi]
      rfl
    obtain ⟨γ, hγ⟩ := exists_isFrameCurve g K i hK
    have h := hs K i hK γ hγ
      (fun k => linkingNumber (g.tubes.areDisjointLoops_tubeMeridian j k)) fun k => by
        rw [linkingNumber_cast, hKi]
    rw [monodromy_of_isFrameCurve g s K i _ hc γ hγ] at h
    rw [add_left_cancel h]
    simp [g.tubes.intCast_linkingNumber_tubeMeridian]
  · intro hs K i hK γ hγ lk hlk
    obtain ⟨c, hc⟩ := K.exists_circleMap_complement i hK
    have hd : ∀ j, AreDisjointLoops (K.curve i) (F.curve j) := fun j =>
      { contDiff_left := (K.smooth i).of_le (by simp)
        contDiff_right := (F.smooth j).of_le (by simp)
        periodic_left := K.periodic i
        periodic_right := F.periodic j
        apply_ne := fun a b h => hK a (mem_iUnion.2 ⟨j, b, h.symm⟩) }
    have hα := g.tubes.apply_eq_sum_linkingNumber
      (s.monodromy.comp (singularHomologyMap 1 g.exteriorFrame)) c hd hc
    simp only [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass] at hα
    rw [monodromy_of_isFrameCurve g s K i c hc γ hγ, hα]
    congr 1
    simp only [hs, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    exact Finset.sum_congr rfl fun j _ => by
      rw [linkingNumber_eq_of_eq_intCast (hd j) (hlk j).symm]

end SpatialFramedLink

end Canon

end
