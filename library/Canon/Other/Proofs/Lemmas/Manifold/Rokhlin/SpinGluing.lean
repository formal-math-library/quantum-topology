import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.FrameFields
import Canon.Other.Proofs.Lemmas.Topology.FirstCohomologyUnion

/-!
# Spin structures glued from pieces with frame fields

On the frames over an open set with a field of frames, the monodromies that are odd on turns
correspond to the homomorphisms on the first homology of the set. They glue along path connected
intersections.

## Main results

* `Canon.existsUnique_turnOdd_of_field`
* `Canon.existsUnique_spin_of_pieces`
-/

noncomputable section

open Module Set Bundle
open scoped Manifold ContDiff Topology

namespace Canon

open SpinBall (PosMatrix turnMatrix matrixParity)
open Skein.FrameParity (E3)
open PositiveFrames

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {U V W : Set M}

/-- The frames with foot in a set. -/
abbrev framesOver (o : ManifoldOrientation (𝓡 3) M) (W : Set M) : Set (PositiveFrames o 3) :=
  PositiveFrames.foot o 3 ⁻¹' W

/-- A homomorphism on a set of frames is odd on the turns in it. -/
def IsTurnOdd {S : Set (PositiveFrames o 3)} (u : singularHomology 1 S →+ ZMod 2) : Prop :=
  ∀ γ : C(Circle, S),
    IsPlaneTurn ((⟨Subtype.val, continuous_subtype_val⟩ : C(S, PositiveFrames o 3)).comp γ) →
      u (closedCurveClass γ) = 1

lemma IsTurnOdd.restrictHom {S T : Set (PositiveFrames o 3)} {u : singularHomology 1 T →+ ZMod 2}
    (hu : IsTurnOdd u) (h : S ⊆ T) : IsTurnOdd (restrictHom h u) := fun γ hγ => by
  rw [restrictHom_closedCurveClass]
  exact hu _ hγ

/-- A field of frames, lifted to the frames over its set. -/
def fieldLift (e : C(W, PositiveFrames o 3))
    (he : ∀ x : W, PositiveFrames.foot o 3 (e x) = x.1) : C(W, ↥(framesOver o W)) where
  toFun x := ⟨e x, Set.mem_preimage.2 (Set.mem_of_eq_of_mem (he x) x.2)⟩
  continuous_toFun := e.continuous.subtype_mk _

/-- A homomorphism that is odd on turns is known from the curves of a field. -/
theorem IsTurnOdd.apply_closedCurveClass {u : singularHomology 1 ↥(framesOver o W) →+ ZMod 2}
    (hu : IsTurnOdd u) (e : C(W, PositiveFrames o 3))
    (he : ∀ x, PositiveFrames.foot o 3 (e x) = x) (γ : C(Circle, ↥(framesOver o W)))
    (c : C(Circle, W)) (A : C(Circle, PosMatrix))
    (hγ : ∀ z, (γ z).1 = combine (A z) (e (c z))) :
    u (closedCurveClass γ) =
      matrixParity (closedCurveClass A) + u (closedCurveClass ((fieldLift e he).comp c)) := by
  have hp : ∀ p : ↥W × PosMatrix, combine p.2 (e p.1) ∈ framesOver o W := fun p =>
    Set.mem_preimage.2
      (Set.mem_of_eq_of_mem ((foot_combine p.2 (e p.1)).trans (he p.1)) p.1.2)
  let G : C(↥W × PosMatrix, ↥(framesOver o W)) :=
    ⟨fun p => ⟨combine p.2 (e p.1), hp p⟩,
      (continuous_combine continuous_snd (e.continuous.comp continuous_fst)).subtype_mk hp⟩
  rw [show γ = G.comp (c.prodMk A) from ContinuousMap.ext fun z => Subtype.ext (hγ z)]
  refine (apply_combine_eq u G (fun x => hu _ (isPlaneTurn_combine_turnMatrix (e x))) c A).trans ?_
  congr 3
  exact ContinuousMap.ext fun z => Subtype.ext (combine_one (e (c z)))

/-- Homomorphisms odd on turns that agree on a field are equal. -/
theorem IsTurnOdd.ext_of_field {u v : singularHomology 1 ↥(framesOver o W) →+ ZMod 2}
    (hu : IsTurnOdd u) (hv : IsTurnOdd v) (e : C(W, PositiveFrames o 3))
    (he : ∀ x, PositiveFrames.foot o 3 (e x) = x)
    (h : ∀ c : C(Circle, W), u (closedCurveClass ((fieldLift e he).comp c)) =
      v (closedCurveClass ((fieldLift e he).comp c))) : u = v := by
  refine addMonoidHom_ext_closedCurveClass fun γ => ?_
  let c : C(Circle, W) :=
    ⟨fun z => ⟨PositiveFrames.foot o 3 (γ z).1, (γ z).2⟩,
      ((PositiveFrames.foot o 3).continuous.comp
        (continuous_subtype_val.comp γ.continuous)).subtype_mk _⟩
  have hf : ∀ z, PositiveFrames.foot o 3 (e (c z)) = PositiveFrames.foot o 3 (γ z).1 := fun z =>
    he (c z)
  let A := ratioMap (e.comp c)
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥(framesOver o W), PositiveFrames o 3)).comp γ) hf
  have hγ : ∀ z, (γ z).1 = combine (A z) (e (c z)) := fun z => (combine_ratio _ _ (hf z)).symm
  rw [hu.apply_closedCurveClass e he γ c A hγ, hv.apply_closedCurveClass e he γ c A hγ, h]

/-- Over a set with a field every homomorphism on the first homology of the set gives exactly one
homomorphism odd on turns. -/
theorem existsUnique_turnOdd_of_field (e : C(W, PositiveFrames o 3))
    (he : ∀ x, PositiveFrames.foot o 3 (e x) = x) (α : singularHomology 1 W →+ ZMod 2) :
    ∃! u : singularHomology 1 ↥(framesOver o W) →+ ZMod 2, IsTurnOdd u ∧
      ∀ c : C(Circle, W), u (closedCurveClass ((fieldLift e he).comp c)) =
        α (closedCurveClass c) := by
  let f : C(↥(framesOver o W), W) :=
    ⟨fun p => ⟨PositiveFrames.foot o 3 p.1, p.2⟩,
      ((PositiveFrames.foot o 3).continuous.comp continuous_subtype_val).subtype_mk _⟩
  let R : C(↥(framesOver o W), PosMatrix) :=
    ratioMap (e.comp f) ⟨Subtype.val, continuous_subtype_val⟩ fun p => he (f p)
  let u := matrixParity.comp (singularHomologyMap 1 R) + α.comp (singularHomologyMap 1 f)
  have hval : ∀ γ, u (closedCurveClass γ) =
      matrixParity (closedCurveClass (R.comp γ)) + α (closedCurveClass (f.comp γ)) := fun γ => by
    simp [u, singularHomologyMap_closedCurveClass]
  have hu : IsTurnOdd u := fun γ hγ => by
    obtain ⟨e₀, he₀⟩ := exists_eq_combine_of_isPlaneTurn hγ
    have hz : ∀ z, (γ z).1 = combine (turnMatrix z) e₀ := fun z => DFunLike.congr_fun he₀ z
    have hfc : f.comp γ = ContinuousMap.const _ (f (γ 1)) := ContinuousMap.ext fun z =>
      Subtype.ext ((congrArg (PositiveFrames.foot o 3) (hz z)).trans
        (congrArg (PositiveFrames.foot o 3) (hz 1)).symm)
    set x := f (γ 1)
    have h0 : PositiveFrames.foot o 3 (e x) = PositiveFrames.foot o 3 e₀ :=
      (he x).trans ((congrArg (PositiveFrames.foot o 3) (hz 1)).trans (foot_combine _ _))
    set B := ratio (e x) e₀ h0
    have hR : ∀ z, ((R.comp γ) z).1 = (⟨1, by simp⟩ : PosMatrix).1 * (turnMatrix z).1 * B.1 :=
      fun z => by
      show componentsMatrix (γ z).1.1 * (componentsMatrix (e (f (γ z))).1)⁻¹ = _
      rw [show f (γ z) = x from DFunLike.congr_fun hfc z, hz, Matrix.one_mul]
      show componentsMatrix (combineVectors _ _) * _ = _ * (componentsMatrix e₀.1 * _)
      rw [componentsMatrix_combineVectors, Matrix.mul_assoc]
    rw [hval, hfc, closedCurveClass_const, map_zero, add_zero,
      ← closedCurveClass_eq_of_homotopic
        (SpinBall.homotopic_mul turnMatrix (R.comp γ) _ _ hR),
      SpinBall.matrixParity_turnMatrix]
  have hc : ∀ c : C(Circle, W), u (closedCurveClass ((fieldLift e he).comp c)) =
      α (closedCurveClass c) := fun c => by
    have h1 : R.comp ((fieldLift e he).comp c) = ContinuousMap.const _ ⟨1, by simp⟩ :=
      ContinuousMap.ext fun z => Subtype.ext (by
        show componentsMatrix (e (c z)).1 *
          (componentsMatrix (e (f (fieldLift e he (c z)))).1)⁻¹ = 1
        rw [show f (fieldLift e he (c z)) = c z from Subtype.ext (he _)]
        exact Matrix.mul_nonsing_inv _ (componentsMatrix_det_ne _).isUnit)
    rw [hval, h1, closedCurveClass_const, map_zero, zero_add,
      show f.comp ((fieldLift e he).comp c) = c from ContinuousMap.ext fun z => Subtype.ext (he _)]
  exact ⟨u, ⟨hu, hc⟩, fun v hv => hv.1.ext_of_field hu e he fun c => (hv.2 c).trans (hc c).symm⟩

/-- Over a path connected set with a field the frames are path connected. -/
theorem isPathConnected_frames (hW : IsPathConnected W) (e : C(W, PositiveFrames o 3))
    (he : ∀ x, PositiveFrames.foot o 3 (e x) = x) : IsPathConnected (framesOver o W) := by
  have := isPathConnected_iff_pathConnectedSpace.1 hW
  rw [show framesOver o W = range fun p : ↥W × PosMatrix => combine p.2 (e p.1) from ?_]
  · exact isPathConnected_range
      (continuous_combine continuous_snd (e.continuous.comp continuous_fst))
  ext f
  constructor
  · exact fun hf => ⟨(⟨_, hf⟩,
        ratio (e ⟨PositiveFrames.foot o 3 f, hf⟩) f (he ⟨PositiveFrames.foot o 3 f, hf⟩)),
      combine_ratio _ _ (he ⟨PositiveFrames.foot o 3 f, hf⟩)⟩
  · rintro ⟨p, rfl⟩
    show PositiveFrames.foot o 3 (combine p.2 (e p.1)) ∈ W
    rw [foot_combine, he]
    exact p.1.2

/-- A homomorphism odd on turns over pairwise disjoint pieces and one more open set covering the
manifold, extending uniquely to each piece, gives exactly one spin structure. -/
theorem existsUnique_spin_of_pieces {ι : Type*} [Finite ι] {P : ι → Set M} (hU : IsOpen U)
    (hP : ∀ a, IsOpen (P a)) (hdisj : Pairwise fun a b => Disjoint (P a) (P b))
    (hcover : ∀ x, x ∈ U ∨ ∃ a, x ∈ P a) (e : C(U, PositiveFrames o 3))
    (he : ∀ x, PositiveFrames.foot o 3 (e x) = x) (hconn : ∀ a, IsPathConnected (U ∩ P a))
    (u₀ : singularHomology 1 ↥(framesOver o U) →+ ZMod 2) (hu₀ : IsTurnOdd u₀)
    (hpiece : ∀ a, ∃! u : singularHomology 1 ↥(framesOver o (P a)) →+ ZMod 2, IsTurnOdd u ∧
      restrictHom (inter_subset_right (s := framesOver o U)) u = restrictHom inter_subset_left u₀) :
    ∃! s : ManifoldSpinStructure o 3,
      s.monodromy.comp (singularHomologyMap 1 (subtypeInclusion (framesOver o U))) = u₀ := by
  classical
  have := Fintype.ofFinite ι
  let S : Finset ι → Set (PositiveFrames o 3) := fun k =>
    framesOver o U ∪ ⋃ a ∈ k, framesOver o (P a)
  have hS : ∀ k, framesOver o U ⊆ S k := fun k => subset_union_left
  have hSo : ∀ k, IsOpen (S k) := fun k =>
    (hU.preimage (PositiveFrames.foot o 3).continuous).union
      (isOpen_biUnion fun a _ => (hP a).preimage (PositiveFrames.foot o 3).continuous)
  have main : ∀ k : Finset ι, ∃! w : singularHomology 1 ↥(S k) →+ ZMod 2,
      IsTurnOdd w ∧ restrictHom (hS k) w = u₀ := by
    intro k
    induction k using Finset.induction_on with
    | empty =>
      have h : S ∅ ⊆ framesOver o U := by simp [S]
      refine ⟨restrictHom h u₀, ⟨hu₀.restrictHom h, ?_⟩, fun w hw => ?_⟩
      · rw [restrictHom_restrictHom]
        exact AddMonoidHom.ext fun x => congrArg u₀ (singularHomologyMap_id x)
      · rw [← hw.2, restrictHom_restrictHom]
        exact AddMonoidHom.ext fun x => (congrArg w (singularHomologyMap_id x)).symm
    | insert a k hak ih =>
      obtain ⟨w, ⟨hw, hwu⟩, hwuniq⟩ := ih
      obtain ⟨v, ⟨hv, hvu⟩, hvuniq⟩ := hpiece a
      have hC : S k ∪ framesOver o (P a) = S (insert a k) := by
        ext f
        simp [S, or_left_comm, or_comm]
      have hI : S k ∩ framesOver o (P a) = framesOver o U ∩ framesOver o (P a) := by
        refine Subset.antisymm (fun f hf => ⟨?_, hf.2⟩) fun f hf => ⟨hS k hf.1, hf.2⟩
        rcases hf.1 with h | h
        · exact h
        · obtain ⟨b, hb, hfb⟩ := mem_iUnion₂.1 h
          exact absurd hf.2 fun h => (hdisj (fun hab : b = a => hak (hab ▸ hb))).le_bot ⟨hfb, h⟩
      have hIc : IsPathConnected (S k ∩ framesOver o (P a)) := by
        rw [hI]
        exact isPathConnected_frames (hconn a)
          (e.comp (ContinuousMap.inclusion inter_subset_left)) fun x => he _
      have hagree : restrictHom inter_subset_left w =
          restrictHom (inter_subset_right (s := S k) (t := framesOver o (P a))) v := by
        have e1 := restrictHom_restrictHom hI.le (inter_subset_left (s := framesOver o U)) u₀
        have e2 := restrictHom_restrictHom hI.le (inter_subset_right (s := framesOver o U)) v
        rw [hvu] at e2
        rw [e1] at e2
        rw [← e2, ← hwu, restrictHom_restrictHom]
      obtain ⟨x, ⟨hxw, hxv⟩, hxuniq⟩ := existsUnique_hom_union (hSo k)
        ((hP a).preimage (PositiveFrames.foot o 3).continuous) hC hIc w v hagree
      have hxodd : IsTurnOdd x := fun γ hγ => by
        obtain ⟨p, hp⟩ := hγ.foot_const
        have hfoot : ∀ z, PositiveFrames.foot o 3 (γ z).1 = p := fun z => DFunLike.congr_fun hp z
        have hsub : ∀ T : Set M, p ∈ T → ∀ z, (γ z).1 ∈ framesOver o T := fun T hT z => by
          show PositiveFrames.foot o 3 (γ z).1 ∈ T
          rw [hfoot]
          exact hT
        by_cases hpa : p ∈ P a
        · refine Eq.trans ?_ (hv ⟨fun z => ⟨(γ z).1, hsub _ hpa z⟩, by fun_prop⟩ hγ)
          rw [← hxv, restrictHom_closedCurveClass]
          rfl
        · have hmem : ∀ z, (γ z).1 ∈ S k := fun z => by
            have h := (Set.ext_iff.1 hC _).2 (γ z).2
            refine h.resolve_right fun h => hpa ?_
            rw [← hfoot z]
            exact h
          refine Eq.trans ?_ (hw ⟨fun z => ⟨(γ z).1, hmem z⟩, by fun_prop⟩ hγ)
          rw [← hxw, restrictHom_closedCurveClass]
          rfl
      refine ⟨x, ⟨hxodd, ?_⟩, fun y hy => hxuniq y ⟨hwuniq _ ⟨hy.1.restrictHom _, ?_⟩,
        hvuniq _ ⟨hy.1.restrictHom _, ?_⟩⟩⟩
      · rw [← hwu, ← hxw, restrictHom_restrictHom]
      · rw [restrictHom_restrictHom]
        exact hy.2
      · rw [restrictHom_restrictHom, ← hy.2, restrictHom_restrictHom]
  obtain ⟨w, ⟨hw, hwu⟩, huniq⟩ := main Finset.univ
  have hall : ∀ f, f ∈ S Finset.univ := fun f =>
    (hcover (PositiveFrames.foot o 3 f)).imp id fun ⟨a, ha⟩ =>
      mem_iUnion₂.2 ⟨a, Finset.mem_univ a, ha⟩
  let j : C(PositiveFrames o 3, ↥(S Finset.univ)) :=
    ⟨fun f => ⟨f, hall f⟩, continuous_id.subtype_mk _⟩
  refine ⟨⟨finrank_euclideanSpace_fin, w.comp (singularHomologyMap 1 j), fun γ hγ => ?_⟩, ?_,
    fun s hs => ManifoldSpinStructure.ext ?_⟩
  · rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
    exact hw _ hγ
  · refine AddMonoidHom.ext fun x => ?_
    rw [← hwu]
    simp only [restrictHom, AddMonoidHom.comp_apply, ← singularHomologyMap_comp]
    rfl
  · have := huniq (s.monodromy.comp (singularHomologyMap 1 (subtypeInclusion _)))
      ⟨fun γ hγ => by
        rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
        exact s.monodromy_planeTurn _ hγ, by
        rw [← hs]
        refine AddMonoidHom.ext fun x => ?_
        simp only [restrictHom, AddMonoidHom.comp_apply, ← singularHomologyMap_comp]
        rfl⟩
    show s.monodromy = w.comp (singularHomologyMap 1 j)
    rw [← this]
    refine AddMonoidHom.ext fun x => ?_
    simp only [AddMonoidHom.comp_apply, ← singularHomologyMap_comp]
    exact (congrArg s.monodromy (singularHomologyMap_id x)).symm

end Canon

end
