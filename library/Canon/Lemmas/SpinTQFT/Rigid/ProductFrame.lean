/-
The frames of a cylinder made of the unit vector of the segment and a frame of the base.
-/
import Canon.Bordism.Cylinder
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.FramePush
import Canon.Lemmas.Manifold.IntervalUnitFrame

/-!
# Frames of products and of cylinders

A frame of each of two oriented manifolds makes a frame of their product, continuously in both.
The unit field is a positive frame of the segment.  So a time and a frame of a closed manifold
make a frame of the cylinder: the adapted frames of the product spin structure.

## Main definitions

* `Manifold.OrientedFrameBundle.prodMap`: the frame of a product.
* `BordismB.cylinderFrame M`: the adapted frames of the cylinder.

## Main results

* `BordismB.isAdapted_cylinderFrame`, `BordismB.eq_cylinderFrame`: they are the only ones.
-/

open scoped Manifold ContDiff
open Module Set

noncomputable section

namespace Manifold

namespace OrientedFrameBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {R : Type*} [TopologicalSpace R] [ChartedSpace H R] [IsManifold I 1 R]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P] [IsManifold J 1 P]

/-- The frame of a product with the vectors of the frame of the first factor first. -/
def prodMap (oR : Orientation I R) (oP : Orientation J P) :
    C(OrientedFrameBundle oR × OrientedFrameBundle oP, OrientedFrameBundle (oR.prod oP)) where
  toFun z := ⟨((z.1.1.1, z.2.1.1), fun k => (equivTangentBundleProd I R J P).symm
      (Sum.elim (fun i => (z.1.1.2 i, (⟨z.2.1.1, 0⟩ : TangentBundle J P)))
        (fun i => ((⟨z.1.1.1, 0⟩ : TangentBundle I R), z.2.1.2 i))
        ((_root_.Orientation.finSumFinrankEquiv ℝ E F).symm k))), by
    obtain ⟨b, hb, hu⟩ := z.1.2
    obtain ⟨c, hc, hv⟩ := z.2.2
    let bE : Basis (Fin (finrank ℝ E)) ℝ E := b
    let cF : Basis (Fin (finrank ℝ F)) ℝ F := c
    refine ⟨(bE.prod cF).reindex (_root_.Orientation.finSumFinrankEquiv ℝ E F), ?_, fun k => ?_⟩
    · refine (_root_.Orientation.prod_basis_orientation bE cF).symm.trans ?_
      rw [Manifold.Orientation.prod_toFun]
      exact congrArg₂ _ hb hc
    · obtain ⟨l, rfl⟩ := (_root_.Orientation.finSumFinrankEquiv ℝ E F).surjective k
      simp only [Equiv.symm_apply_apply]
      cases l with
      | inl i =>
        simp only [Sum.elim_inl]
        rw [hu i]
        refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
        refine Eq.trans ?_ ((Basis.reindex_apply _ _ _).trans
          (congrArg (bE.prod cF) (Equiv.symm_apply_apply _ _))).symm
        exact Prod.ext (Basis.prod_apply_inl_fst bE cF i).symm
          (Basis.prod_apply_inl_snd bE cF i).symm
      | inr i =>
        simp only [Sum.elim_inr]
        rw [hv i]
        refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
        refine Eq.trans ?_ ((Basis.reindex_apply _ _ _).trans
          (congrArg (bE.prod cF) (Equiv.symm_apply_apply _ _))).symm
        exact Prod.ext (Basis.prod_apply_inr_fst bE cF i).symm
          (Basis.prod_apply_inr_snd bE cF i).symm⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hR : Continuous fun z : OrientedFrameBundle oR × OrientedFrameBundle oP => z.1.1.1 :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
    have hP : Continuous fun z : OrientedFrameBundle oR × OrientedFrameBundle oP => z.2.1.1 :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
    refine (hR.prodMk hP).prodMk (continuous_pi fun k => ?_)
    refine (contMDiff_equivTangentBundleProd_symm (I := I) (M := R) (I' := J) (M' := P)
      (n := 0)).continuous.comp ?_
    cases (_root_.Orientation.finSumFinrankEquiv ℝ E F).symm k with
    | inl i =>
      exact ((continuous_apply i).comp (continuous_snd.comp (continuous_subtype_val.comp
        continuous_fst))).prodMk ((Bundle.contMDiff_zeroSection ℝ
          (TangentSpace J : P → Type _) (IB := J) (n := 0)).continuous.comp hP)
    | inr i =>
      exact ((Bundle.contMDiff_zeroSection ℝ (TangentSpace I : R → Type _) (IB := I)
        (n := 0)).continuous.comp hR).prodMk ((continuous_apply i).comp
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))

end OrientedFrameBundle

/-- The unit field of the segment, as a frame. -/
def unitFrame : C(Icc (0 : ℝ) 1, OrientedFrameBundle (Orientation.icc (0 : ℝ) 1)) where
  toFun t := ⟨(t, fun _ => ⟨t, 1⟩), by
    let bE : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
      (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)
    let b₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (TangentSpace (𝓡∂ 1) t) := bE
    have hk : ∀ k, k = (⟨0, by simp⟩ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) := fun k => by
      have := k.2
      simp only [finrank_euclideanSpace_fin] at this
      exact Fin.ext (Nat.lt_one_iff.1 this)
    have hb₀ : ∀ k, bE k = EuclideanSpace.single 0 1 := fun k => by
      show ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex _) k = _
      rw [Basis.reindex_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
        Subsingleton.elim ((finCongr _).symm k) 0]
    by_cases h : (t : ℝ) < 1
    · refine ⟨b₀, (if_pos h).symm, fun k => ?_⟩
      refine congrArg (Bundle.TotalSpace.mk t) (PiLp.ext fun i => ?_)
      rw [Subsingleton.elim i 0]
      refine (Models.Interval.one_coord t).trans ?_
      rw [if_pos h]
      show (1 : ℝ) = bE k 0
      rw [hb₀]
      simp
    · refine ⟨b₀.unitsSMul (Function.update 1 ⟨0, by simp⟩ (-1)),
        (Basis.orientation_neg_single _ _).trans (if_neg h).symm, fun k => ?_⟩
      refine congrArg (Bundle.TotalSpace.mk t) (PiLp.ext fun i => ?_)
      rw [Subsingleton.elim i 0]
      refine (Models.Interval.one_coord t).trans ?_
      rw [if_neg h, hk k]
      show (-1 : ℝ) = bE.unitsSMul (Function.update 1 ⟨0, by simp⟩ (-1)) ⟨0, by simp⟩ 0
      rw [Basis.unitsSMul_apply, Function.update_self, hb₀]
      simp⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_id.prodMk (continuous_pi fun _ => Models.Interval.continuous_unitField)

end Manifold

namespace BordismB

variable {m : ℕ} (M : ClosedOrientedManifold m)

theorem finrank_prod_eq : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m)) =
    finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by
  simp [Nat.add_comm]

/-- The identity of the product, onto the cylinder, preserves the orientation. -/
theorem preserves_cylinderDiffeomorph_symm :
    ((Manifold.Orientation.icc (0 : ℝ) 1).prod M.orientation).Preserves (cylinder M).orientation
      (cylinderDiffeomorph M).symm :=
  Manifold.ModelChange.preserves_equiv _ _ _

/-- The frame of the cylinder at the time `t` made of a frame of `M`: the unit vector of the
segment first. -/
def cylinderFrame :
    C(Icc (0 : ℝ) 1 × Manifold.OrientedFrameBundle M.orientation,
      Manifold.OrientedFrameBundle (cylinder M).orientation) :=
  (Manifold.OrientedFrameBundle.pushMap (preserves_cylinderDiffeomorph_symm M)
      ((cylinderDiffeomorph M).symm.contMDiff.of_le (by simp)) finrank_prod_eq).comp
    ((Manifold.OrientedFrameBundle.prodMap _ M.orientation).comp
      (Manifold.unitFrame.prodMap (ContinuousMap.id _)))

variable {M}

/-- A cylinder frame lies over the time and the foot of the frame. -/
@[simp]
theorem proj_cylinderFrame (z : Icc (0 : ℝ) 1 × Manifold.OrientedFrameBundle M.orientation) :
    cylinderDiffeomorph M (Manifold.OrientedFrameBundle.proj (cylinderFrame M z)) =
      (z.1, z.2.1.1) :=
  (cylinderDiffeomorph M).apply_symm_apply _

/-- The frame `p'` of the cylinder is adapted to the frame `p` of `M`: the conditions of
`BordismB.IsProductSpin`. -/
def IsAdapted (p' : Manifold.OrientedFrameBundle (cylinder M).orientation)
    (p : Manifold.OrientedFrameBundle M.orientation) : Prop :=
  (cylinderDiffeomorph M p'.1.1).2 = p.1.1 ∧
    (tangentMap (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (fun w => ((cylinderDiffeomorph M w).1 : ℝ))
      (p'.1.2 (Fin.cast finrank_euclideanSpace_fin.symm 0))).2 = (1 : ℝ) ∧
    (tangentMap (𝓡∂ (m + 1)) (𝓡 m) (fun w => (cylinderDiffeomorph M w).2)
      (p'.1.2 (Fin.cast finrank_euclideanSpace_fin.symm 0))).2 =
        (0 : EuclideanSpace ℝ (Fin m)) ∧
    ∀ i : Fin m,
      (tangentMap (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (fun w => ((cylinderDiffeomorph M w).1 : ℝ))
        (p'.1.2 (Fin.cast finrank_euclideanSpace_fin.symm i.succ))).2 = (0 : ℝ) ∧
      tangentMap (𝓡∂ (m + 1)) (𝓡 m) (fun w => (cylinderDiffeomorph M w).2)
        (p'.1.2 (Fin.cast finrank_euclideanSpace_fin.symm i.succ)) =
        p.1.2 (Fin.cast finrank_euclideanSpace_fin.symm i)

/-- The vectors of the cylinder seen in the product. -/
theorem tangentMap_fst_snd (u : TangentBundle (𝓡∂ (m + 1)) (cylinder M).carrier) :
    (tangentMap (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (fun w => ((cylinderDiffeomorph M w).1 : ℝ)) u).2 =
        Models.Interval.dval
          (tangentMap (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) (cylinderDiffeomorph M) u).1.1
          (tangentMap (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) (cylinderDiffeomorph M) u).2.1 ∧
      tangentMap (𝓡∂ (m + 1)) (𝓡 m) (fun w => (cylinderDiffeomorph M w).2) u =
        ⟨(tangentMap (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) (cylinderDiffeomorph M) u).1.2,
          (tangentMap (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) (cylinderDiffeomorph M) u).2.2⟩ := by
  have hΦ : MDifferentiableAt (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) (cylinderDiffeomorph M) u.1 :=
    (cylinderDiffeomorph M).mdifferentiable (by simp) _
  constructor
  · rw [show (fun w => ((cylinderDiffeomorph M w).1 : ℝ)) =
      (Subtype.val ∘ Prod.fst) ∘ (cylinderDiffeomorph M) from rfl,
      tangentMap_comp_at u ((contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero).comp
        (cylinderDiffeomorph M u.1) mdifferentiableAt_fst) hΦ,
      tangentMap_comp_at _ (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero)
        mdifferentiableAt_fst, tangentMap_prodFst]
    rfl
  · rw [show (fun w => (cylinderDiffeomorph M w).2) =
      (Prod.snd : Icc (0 : ℝ) 1 × M.carrier → M.carrier) ∘ (cylinderDiffeomorph M) from rfl,
      tangentMap_comp_at u mdifferentiableAt_snd hΦ, tangentMap_prodSnd]

/-- The differential of the identity of the product onto the cylinder, undone. -/
theorem tangentMap_cylinderDiffeomorph_symm
    (v : TangentBundle ((𝓡∂ 1).prod (𝓡 m)) (Icc (0 : ℝ) 1 × M.carrier)) :
    tangentMap (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) (cylinderDiffeomorph M)
      (tangentMap ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) (cylinderDiffeomorph M).symm v) = v := by
  rw [← tangentMap_comp_at v ((cylinderDiffeomorph M).mdifferentiable (by simp) _)
    ((cylinderDiffeomorph M).symm.mdifferentiable (by simp) _),
    show (cylinderDiffeomorph M) ∘ (cylinderDiffeomorph M).symm = id from
      funext (cylinderDiffeomorph M).apply_symm_apply, tangentMap_id]
  rfl

/-- Cylinder frames are adapted. -/
theorem isAdapted_cylinderFrame (t : Icc (0 : ℝ) 1)
    (p : Manifold.OrientedFrameBundle M.orientation) :
    IsAdapted (cylinderFrame M (t, p)) p := by
  have h0 : Fin.cast (finrank_prod_eq (m := m)).symm (Fin.cast finrank_euclideanSpace_fin.symm 0) =
      _root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin m))
        (Sum.inl (Fin.cast finrank_euclideanSpace_fin.symm 0)) := Fin.ext rfl
  have hs : ∀ i : Fin m, Fin.cast (finrank_prod_eq (m := m)).symm
      (Fin.cast finrank_euclideanSpace_fin.symm i.succ) =
      _root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin m))
        (Sum.inr (Fin.cast finrank_euclideanSpace_fin.symm i)) := fun i => Fin.ext (by
    show (i : ℕ) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 1)) + (i : ℕ)
    rw [finrank_euclideanSpace_fin, Nat.add_comm])
  have hvec : ∀ k, tangentMap (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) (cylinderDiffeomorph M)
      ((cylinderFrame M (t, p)).1.2 k) = (equivTangentBundleProd (𝓡∂ 1) (Icc (0 : ℝ) 1) (𝓡 m)
        M.carrier).symm (Sum.elim
          (fun _ => ((⟨t, 1⟩ : TangentBundle (𝓡∂ 1) (Icc (0 : ℝ) 1)),
            (⟨p.1.1, 0⟩ : TangentBundle (𝓡 m) M.carrier)))
          (fun i => (⟨t, 0⟩, p.1.2 i))
          ((_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
            (EuclideanSpace ℝ (Fin m))).symm (Fin.cast (finrank_prod_eq (m := m)).symm k))) :=
    fun k => tangentMap_cylinderDiffeomorph_symm _
  refine ⟨congrArg Prod.snd (proj_cylinderFrame (t, p)), ?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · rw [(tangentMap_fst_snd _).1, hvec, h0, Equiv.symm_apply_apply]
    exact mfderiv_subtypeVal_Icc_one (x := 0) (y := 1) t
  · rw [(tangentMap_fst_snd _).2, hvec, h0, Equiv.symm_apply_apply]
    rfl
  · rw [(tangentMap_fst_snd _).1, hvec, hs, Equiv.symm_apply_apply]
    exact map_zero _
  · rw [(tangentMap_fst_snd _).2, hvec, hs, Equiv.symm_apply_apply]
    obtain ⟨c, -, hv⟩ := p.2
    simp only [Sum.elim_inr]
    rw [hv]
    rfl

/-- An adapted frame is a cylinder frame. -/
theorem eq_cylinderFrame {p' : Manifold.OrientedFrameBundle (cylinder M).orientation}
    {p : Manifold.OrientedFrameBundle M.orientation} (h : IsAdapted p' p) :
    p' = cylinderFrame M ((cylinderDiffeomorph M p'.1.1).1, p) := by
  have g := isAdapted_cylinderFrame (cylinderDiffeomorph M p'.1.1).1 p
  have hx : p'.1.1 = (cylinderFrame M ((cylinderDiffeomorph M p'.1.1).1, p)).1.1 :=
    (cylinderDiffeomorph M).injective (((Prod.ext rfl h.1 :
      cylinderDiffeomorph M p'.1.1 = ((cylinderDiffeomorph M p'.1.1).1, p.1.1))).trans
        (proj_cylinderFrame ((cylinderDiffeomorph M p'.1.1).1, p)).symm)
  refine Manifold.OrientedFrameBundle.eq_of_forall_vec_eq _ _ hx fun k => ?_
  obtain ⟨k, rfl⟩ : ∃ l : Fin (m + 1),
      k = Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + 1)).symm l :=
    ⟨Fin.cast finrank_euclideanSpace_fin k, by simp⟩
  set q := cylinderFrame M ((cylinderDiffeomorph M p'.1.1).1, p)
  set l := Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + 1)).symm k
  suffices hu : p'.1.2 l = q.1.2 l from congrArg (fun u => (u.2 : EuclideanSpace ℝ (Fin (m + 1)))) hu
  have hinj : Function.Injective
      (tangentMap (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) (cylinderDiffeomorph M)) :=
    fun u v huv => by
      have e : ∀ w, tangentMap ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) (cylinderDiffeomorph M).symm
          (tangentMap (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) (cylinderDiffeomorph M) w) = w := fun w => by
        rw [← tangentMap_comp_at w ((cylinderDiffeomorph M).symm.mdifferentiable (by simp) _)
          ((cylinderDiffeomorph M).mdifferentiable (by simp) _),
          show (cylinderDiffeomorph M).symm ∘ (cylinderDiffeomorph M) = id from
            funext (cylinderDiffeomorph M).symm_apply_apply, tangentMap_id]
        rfl
      rw [← e u, huv, e]
  -- the two parts of the image agree
  have hparts : (tangentMap (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (fun w => ((cylinderDiffeomorph M w).1 : ℝ))
        (p'.1.2 l)).2 = (tangentMap (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ)
          (fun w => ((cylinderDiffeomorph M w).1 : ℝ)) (q.1.2 l)).2 ∧
      tangentMap (𝓡∂ (m + 1)) (𝓡 m) (fun w => (cylinderDiffeomorph M w).2) (p'.1.2 l) =
        tangentMap (𝓡∂ (m + 1)) (𝓡 m) (fun w => (cylinderDiffeomorph M w).2) (q.1.2 l) := by
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
    · refine ⟨h.2.1.trans g.2.1.symm, Bundle.TotalSpace.ext ?_ (heq_of_eq (h.2.2.1.trans
        g.2.2.1.symm))⟩
      rw [← Manifold.OrientedFrameBundle.totalSpaceMk_vec p' l,
        ← Manifold.OrientedFrameBundle.totalSpaceMk_vec q l]
      exact congrArg (fun x => (cylinderDiffeomorph M x).2) hx
    · exact ⟨(h.2.2.2 i).1.trans (g.2.2.2 i).1.symm, (h.2.2.2 i).2.trans (g.2.2.2 i).2.symm⟩
  obtain ⟨h1, h2⟩ := hparts
  rw [(tangentMap_fst_snd _).1, (tangentMap_fst_snd _).1] at h1
  rw [(tangentMap_fst_snd _).2, (tangentMap_fst_snd _).2] at h2
  apply hinj
  set u := tangentMap (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) (cylinderDiffeomorph M) (p'.1.2 l) with hu
  set v := tangentMap (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) (cylinderDiffeomorph M) (q.1.2 l) with hv
  have hb : u.1 = v.1 := by
    show cylinderDiffeomorph M (p'.1.2 l).1 = cylinderDiffeomorph M (q.1.2 l).1
    rw [← Manifold.OrientedFrameBundle.totalSpaceMk_vec p' l,
      ← Manifold.OrientedFrameBundle.totalSpaceMk_vec q l]
    exact congrArg _ hx
  obtain ⟨⟨a, b⟩, va⟩ := u
  obtain ⟨⟨a', b'⟩, va'⟩ := v
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
  have e2 : va.2 = va'.2 := eq_of_heq (Bundle.TotalSpace.mk.inj h2).2
  refine congrArg (Bundle.TotalSpace.mk _) (Prod.ext ?_ e2)
  rw [Models.Interval.eq_smul_one a va.1, Models.Interval.eq_smul_one a va'.1,
    ← Models.Interval.dval_eq, ← Models.Interval.dval_eq]
  exact congrArg (fun r : ℝ => r • (1 : TangentSpace (𝓡∂ 1) a)) h1

end BordismB

end
