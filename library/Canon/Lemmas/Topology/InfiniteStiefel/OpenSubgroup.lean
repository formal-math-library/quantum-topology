import Canon.Lemmas.Topology.InfiniteStiefel.Classifying
import Canon.Lemmas.Topology.PrincipalBundle
import Canon.Lemmas.Topology.PullbackFibre
import Canon.Topology.RotationGroup

/-!
# The classifying pair of the rotation group

A principal bundle is one for every open subgroup, over the space of orbits of the subgroup.  So the
classifying pair of the orthogonal group gives one of the rotation group: the orthonormal frames of
planes in `ℝ^∞`, over the oriented planes.

## Main results

* `IsPrincipalBundle.quotient_of_isOpen`: the principal bundle of an open subgroup.
* `Bundle.IsClassifyingReduction.subgroup`: the classifying pair of an open subgroup.
* `RealInfinity.OrthonormalFrames.isClassifyingReduction_rotationGroup`: that of the rotation group.
-/

open Bundle Topology

noncomputable section

section Quotient

variable {G P X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace P] [TopologicalSpace X] [MulAction G P] {pr : P → X}

open Classical in
/-- A principal bundle is a principal bundle for every open subgroup, over the space of the orbits
of the subgroup. -/
theorem IsPrincipalBundle.quotient_of_isOpen (h : IsPrincipalBundle G pr) {H : Subgroup G}
    (hH : IsOpen (H : Set G)) : IsPrincipalBundle H (Quotient.mk (MulAction.orbitRel H P)) := by
  have := h.continuousSMul
  refine IsPrincipalBundle.of_leftChart fun y => ?_
  obtain ⟨p₀, rfl⟩ := Quotient.exists_rep y
  obtain ⟨e, hx, he⟩ := h.exists_leftChart (pr p₀)
  have hp₀ : p₀ ∈ e.source := e.mem_source.2 hx
  let q : Quotient (MulAction.orbitRel H P) → X := Quotient.lift pr fun a b hab => by
    obtain ⟨g, rfl⟩ := hab
    exact h.map_smul _ _
  have hq : Continuous q := h.continuous.quotient_lift _
  let c : P → G := fun p => (e p).2 * ((e p₀).2)⁻¹
  have hcs : ∀ p ∈ e.source, ∀ g : G, c (g • p) = g * c p := fun p hp g => by
    simp only [c, (he p hp g).2, mul_assoc]
  have hcc : ContinuousOn c e.source :=
    (continuous_snd.comp_continuousOn e.continuousOn_toFun).mul continuousOn_const
  let r : G → H := fun g => if hg : g ∈ H then ⟨g, hg⟩ else 1
  have hr : ∀ g : H, r g = g := fun g => dif_pos g.2
  have hrc : ContinuousOn r H := by
    refine IsInducing.subtypeVal.continuousOn_iff.2 (continuousOn_id.congr fun g hg => ?_)
    exact congrArg Subtype.val (hr ⟨g, hg⟩)
  let U : Set P := {p | p ∈ e.source ∧ c p ∈ H}
  have hU : IsOpen U := hcc.isOpen_inter_preimage e.open_source hH
  have hUs : Quotient.mk (MulAction.orbitRel H P) ⁻¹' (Quotient.mk _ '' U) = U := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
    rintro p ⟨p', hp', hpp'⟩
    obtain ⟨g, rfl⟩ := Quotient.exact hpp'.symm
    exact ⟨(he p' hp'.1 g).1, (hcs p' hp'.1 g).symm ▸ H.mul_mem g.2 hp'.2⟩
  have key : ∀ p ∈ U, ∀ g : H, e.toOpenPartialHomeomorph.symm (pr p, g * (e p₀).2) =
      ((g : G) * (c p)⁻¹) • p := by
    intro p hp g
    obtain ⟨h1, h2⟩ := he p hp.1 (g * (c p)⁻¹)
    refine (e.eq_symm_apply h1 ?_).2 ?_ |>.symm
    · exact e.mem_target.2 (e.mem_source.1 hp.1)
    · exact h2.trans (Prod.ext (e.coe_fst hp.1) (by simp [c, mul_assoc]))
  refine ⟨{
    toFun p := (Quotient.mk _ p, r (c p))
    invFun z := e.toOpenPartialHomeomorph.symm (q z.1, z.2 * (e p₀).2)
    source := U
    target := (Quotient.mk _ '' U) ×ˢ Set.univ
    map_source' p hp := ⟨⟨p, hp, rfl⟩, Set.mem_univ _⟩
    map_target' := by
      rintro ⟨_, g⟩ ⟨⟨p, hp, rfl⟩, -⟩
      change e.toOpenPartialHomeomorph.symm (pr p, g * (e p₀).2) ∈ U
      rw [key p hp]
      exact ⟨(he p hp.1 _).1, (hcs p hp.1 _).symm ▸ by simp⟩
    left_inv' p hp := by
      change e.toOpenPartialHomeomorph.symm (pr p, r (c p) * (e p₀).2) = p
      rw [key p hp, hr ⟨c p, hp.2⟩]
      simp
    right_inv' := by
      rintro ⟨_, g⟩ ⟨⟨p, hp, rfl⟩, -⟩
      change (Quotient.mk _ (e.toOpenPartialHomeomorph.symm (pr p, g * (e p₀).2)),
        r (c (e.toOpenPartialHomeomorph.symm (pr p, g * (e p₀).2)))) = _
      rw [key p hp, hcs p hp.1, inv_mul_cancel_right, hr]
      exact Prod.ext (Quotient.sound ⟨g * ⟨c p, hp.2⟩⁻¹, rfl⟩) rfl
    open_source := hU
    open_target := (isOpenMap_quotient_mk'_mul _ hU).prod isOpen_univ
    continuousOn_toFun := continuous_quotient_mk'.continuousOn.prodMk
      (hrc.comp (hcc.mono fun p hp => hp.1) fun p hp => hp.2)
    continuousOn_invFun := e.toOpenPartialHomeomorph.continuousOn_symm.comp
      ((hq.comp continuous_fst).prodMk
        ((continuous_subtype_val.comp continuous_snd).mul continuous_const)).continuousOn (by
          rintro ⟨_, g⟩ ⟨⟨p, hp, rfl⟩, -⟩
          exact e.mem_target.2 (e.mem_source.1 hp.1))
    baseSet := Quotient.mk _ '' U
    open_baseSet := isOpenMap_quotient_mk'_mul _ hU
    source_eq := hUs.symm
    target_eq := rfl
    proj_toFun _ _ := rfl }, ⟨p₀, ⟨hp₀, ?_⟩, rfl⟩, fun p hp g => ⟨?_, ?_⟩⟩
  · exact (congrArg (· ∈ H) (mul_inv_cancel (e p₀).2)).mpr H.one_mem
  · exact ⟨(he p hp.1 g).1, (hcs p hp.1 g).symm ▸ H.mul_mem g.2 hp.2⟩
  · refine Prod.ext (Quotient.sound ⟨g, rfl⟩) ((congrArg r (hcs p hp.1 g)).trans ?_)
    exact (hr (g * ⟨c p, hp.2⟩)).trans (congrArg (g * ·) (hr ⟨c p, hp.2⟩).symm)

end Quotient

namespace Bundle.IsClassifyingReduction

variable {P X : Type*} [TopologicalSpace P] [TopologicalSpace X] {n : ℕ}
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P] {E : X → Type*} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle n E).TotalSpace}
  (hφ : IsClassifyingReduction (MonoidHom.id (Matrix.orthogonalGroup (Fin n) ℝ)) pr φ)
  (H : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ))

/-- The map from the orbits of a subgroup to those of the orthogonal group. -/
def orbitProj : C(Quotient (MulAction.orbitRel H P), X) where
  toFun := Quotient.lift (fun p => OrthonormalFrameB.proj (φ p)) fun a b hab => by
    obtain ⟨g, rfl⟩ := hab
    exact (hφ.2.2.2.1 _).trans ((hφ.1.map_smul (g : Matrix.orthogonalGroup (Fin n) ℝ) b).trans
      (hφ.2.2.2.1 b).symm)
  continuous_toFun := (hφ.1.continuous.congr fun p => (hφ.2.2.2.1 p).symm).quotient_lift _

/-- A frame as a frame of the bundle pulled back to the orbits of a subgroup. -/
def orbitFrame (p : P) :
    (orthonormalFrameBundle n (PullbackFibre (hφ.orbitProj H) E)).TotalSpace :=
  OrthonormalFrameB.mk (Quotient.mk _ p) (OrthonormalFrameB.basis (φ p))

variable {H}

/-- **The classifying pair of an open subgroup of the orthogonal group.** -/
theorem subgroup (hH : IsOpen (H : Set (Matrix.orthogonalGroup (Fin n) ℝ))) :
    IsClassifyingReduction H.subtype (Quotient.mk (MulAction.orbitRel H P)) (hφ.orbitFrame H) := by
  refine ⟨hφ.1.quotient_of_isOpen hH, hφ.2.1, ?_, fun _ => rfl, fun g p => ?_⟩
  · refine OrthonormalFrameB.isInducing_toProd.continuous_iff.2
      (continuous_quotient_mk'.prodMk (continuous_pi fun i => ?_))
    refine (inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin n)) E
      (hφ.orbitProj H)).continuous_iff.2 (continuous_quotient_mk'.prodMk ?_)
    exact (OrthonormalFrameB.continuous_basis_apply i).comp hφ.2.2.1
  · have key : ∀ P Q : OrthonormalFrameB n (PullbackFibre (hφ.orbitProj H) E), P.proj = Q.proj →
        (∀ i, (⟨hφ.orbitProj H P.proj, P.basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
          ⟨hφ.orbitProj H Q.proj, Q.basis i⟩) → P = Q := by
      rintro ⟨y, b⟩ ⟨y', c⟩ rfl h
      have hbc : ∀ i, b i = c i := fun i => TotalSpace.mk_inj (F := EuclideanSpace ℝ (Fin n))
        (E := E) (b := hφ.orbitProj H y) |>.1 (h i)
      exact congrArg (OrthonormalFrameB.mk y) (DFunLike.ext _ _ hbc)
    refine key _ _ (Quotient.sound ⟨g, rfl⟩) fun i => ?_
    exact congrArg (fun Q : OrthonormalFrameB n E =>
      (⟨Q.proj, Q.basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E))
        (hφ.2.2.2.2 (g : Matrix.orthogonalGroup (Fin n) ℝ) p)

end Bundle.IsClassifyingReduction

/-- The rotations form an open subgroup of the orthogonal group. -/
theorem Matrix.isOpen_rotationGroup (n : ℕ) :
    IsOpen (rotationGroup n : Set (orthogonalGroup (Fin n) ℝ)) := by
  have hdet : Continuous fun g : orthogonalGroup (Fin n) ℝ => (g : Matrix (Fin n) (Fin n) ℝ).det :=
    continuous_subtype_val.matrix_det
  convert (isOpen_Ioi (a := (0 : ℝ))).preimage hdet using 1
  ext g
  refine ⟨fun h => (zero_lt_one' ℝ).trans_eq (MonoidHom.mem_ker.1 h).symm, fun h => ?_⟩
  have h1 : 0 < (g : Matrix (Fin n) (Fin n) ℝ).det := h
  have h2 := congrArg Matrix.det ((mem_orthogonalGroup_iff (Fin n) ℝ).1 g.2)
  rw [det_mul, det_transpose, det_one] at h2
  exact MonoidHom.mem_ker.2 (show (g : Matrix (Fin n) (Fin n) ℝ).det = 1 by nlinarith)

open scoped RealInfinity BO.universalBundle in
/-- **The classifying pair of the rotation group**: the orthonormal frames of planes in `ℝ^∞`, over
the oriented planes. -/
theorem RealInfinity.OrthonormalFrames.isClassifyingReduction_rotationGroup (n : ℕ) :
    IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ)
      (Quotient.mk (MulAction.orbitRel (Matrix.rotationGroup n) (OrthonormalFrames n)))
      ((isClassifyingReduction_frame n).orbitFrame (Matrix.rotationGroup n)) :=
  (isClassifyingReduction_frame n).subgroup (Matrix.isOpen_rotationGroup n)

open scoped RealInfinity BO.universalBundle in
/-- The rotation group has a classifying pair. -/
theorem exists_isClassifyingReduction_rotationGroup (n : ℕ) : ∃ (X P : Type)
    (_ : TopologicalSpace X) (_ : TopologicalSpace P) (_ : MulAction (Matrix.rotationGroup n) P)
    (E : X → Type) (_ : ∀ x, NormedAddCommGroup (E x)) (_ : ∀ x, InnerProductSpace ℝ (E x))
    (_ : TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E))
    (_ : FiberBundle (EuclideanSpace ℝ (Fin n)) E) (_ : VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E)
    (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E) (pr : P → X)
    (φ : P → (orthonormalFrameBundle n E).TotalSpace), IsClassifyingReduction
      (Matrix.rotationGroup.inclusion n :
        Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
    RealInfinity.OrthonormalFrames.isClassifyingReduction_rotationGroup n⟩
