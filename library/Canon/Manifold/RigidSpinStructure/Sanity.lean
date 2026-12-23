/-
Tests for spin structures in rigid form.
-/
import Canon.Manifold.RigidSpinStructure
import Canon.Lemmas.Manifold.FlatTorusTwoSpin
import Canon.Lemmas.Manifold.FlatTorusTwoLoops
import Canon.Lemmas.Manifold.FlatTorusTwoQuadratic
import Canon.Lemmas.Manifold.FlatTorusDiffeo
import Canon.Manifold.SpinStructure.Sanity
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Tests for spin structures in rigid form

* The transport of a constant path is `1`, of a reversed path that of the path; in dimension at
  least two it is not the trivial function, and on an empty manifold there is one structure.
* On a connected manifold every spin structure comes from one in rigid form, and two structures in
  rigid form are isomorphic exactly when they give the same spin structure.  So the three-sphere
  has, up to isomorphism, exactly one, and the plane has one.
* The exponential map, which is not onto, pulls back a structure of the line.  Relative to all
  frames a map pulls back at most one structure.  A translation of the three-torus pulls back
  the translation invariant structure to itself and not to the one that turns.
* The pull-back by the identity fixing every frame is equality; fixing fewer frames it is an
  isomorphism that does not move the marks over those frames, and changing the marks by any
  function gives an isomorphic structure, in general a different one.
* On the flat two-torus the spin structures are the classes of the frame bundle that are non-trivial
  on each fibre; on the velocity frames of a small round circle every one is `-1`, and on the
  constant frames along a coordinate circle the values `1` and `-1` both occur.
* The spin structures of structures in rigid form are a torsor under `H¹(M; ℤ/2)`, and on the flat
  two-torus minus their values on the velocity frames of simple closed lines are the quadratic
  refinements of the intersection form modulo two, each from one spin structure.
-/

noncomputable section

namespace Manifold.RigidSpinStructure

open scoped Manifold
open Module CategoryTheory Bundle

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M}

/-- A structure is its transport. -/
theorem ext_toFun {q q' : RigidSpinStructure o}
    (h : ∀ (p₁ p₂ : OrientedFrameBundle o) (γ : Path p₁ p₂), q.toFun γ = q'.toFun γ) : q = q' := by
  have e : @RigidSpinStructure.toFun _ _ _ _ _ _ _ _ _ _ _ q =
      @RigidSpinStructure.toFun _ _ _ _ _ _ _ _ _ _ _ q' := by
    funext p₁ p₂ γ
    exact h p₁ p₂ γ
  cases q
  cases q'
  cases e
  rfl

/-- An empty manifold has exactly one structure. -/
theorem subsingleton_of_isEmpty [IsEmpty M] (q : RigidSpinStructure o) : q = .ofIsEmpty o :=
  ext_toFun fun p₁ _ _ => isEmptyElim p₁.1.1

/-- The transport along a reversed path is the transport along the path. -/
theorem map_symm (q : RigidSpinStructure o) {p₁ p₂ : OrientedFrameBundle o} (γ : Path p₁ p₂) :
    q.toFun γ.symm = q.toFun γ := by
  have h : q.toFun γ * q.toFun γ.symm = 1 := by
    rw [← q.map_trans, ← q.map_refl p₁]
    exact q.map_homotopic (Path.Homotopic.symm ⟨Path.Homotopy.reflTransSymm γ⟩)
  rw [← inv_eq_of_mul_eq_one_right h, Int.units_inv_eq_self]

/-- In dimension at least two a structure takes the value `-1` on a loop at every frame, so the
transport that is `1` on every path is no structure. -/
theorem exists_loop_eq_neg_one (q : RigidSpinStructure o) (p : OrientedFrameBundle o)
    (i j : Fin (finrank ℝ E)) (h : i ≠ j) : ∃ γ : Path p p, q.toFun γ = -1 := by
  have he := OrientedFrameBundle.rotationLoop_one p i j h
  refine ⟨(FundamentalGroup.circleLoop (OrientedFrameBundle.rotationLoop p i j h)).cast
    he.symm he.symm, ?_⟩
  have key : ∀ (a : OrientedFrameBundle o) (hp : p = a) (γ : Path a a),
      q.toFun (γ.cast hp hp) = q.toFun γ := by
    rintro _ rfl γ
    rfl
  rw [key _ he.symm, q.map_rotationLoop]

/-- The pull-back by the identity relative to every frame is equality. -/
theorem isPullback_id_univ_iff (q q' : RigidSpinStructure o) :
    q.IsPullback id q' Set.univ ↔ q = q' := by
  constructor
  · rintro ⟨h, h1, hq⟩
    refine ext_toFun fun p₁ p₂ γ => ?_
    obtain ⟨p₁', p₂', γ', hi, hv⟩ := hq p₁ p₂ γ
    have he : ∀ t, γ' t = γ t := fun t => Subtype.ext (Prod.ext (hi t).1 (funext fun i => by
      rw [(hi t).2 i, tangentMap_id]; rfl))
    obtain rfl : p₁' = p₁ := γ'.source.symm.trans ((he 0).trans γ.source)
    obtain rfl : p₂' = p₂ := γ'.target.symm.trans ((he 1).trans γ.target)
    rw [hv, h1 p₁' trivial, h1 p₂' trivial, one_mul, mul_one, Path.ext (funext he)]
  · rintro rfl
    exact ⟨1, fun _ _ => rfl, fun p₁ p₂ γ => ⟨p₁, p₂, γ,
      fun t => ⟨rfl, fun i => by rw [tangentMap_id]; rfl⟩, by simp⟩⟩

/-- Relative to all frames a map, whatever it is, pulls back at most one structure: the transport
along a path is the transport along its image. -/
theorem isPullback_univ_unique {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
    {o' : Orientation I' M'} {f : M → M'} {q q₂ : RigidSpinStructure o}
    {q' : RigidSpinStructure o'} (hq : q.IsPullback f q' Set.univ)
    (hq₂ : q₂.IsPullback f q' Set.univ) : q = q₂ := by
  obtain ⟨h, h1, hh⟩ := hq
  obtain ⟨k, k1, hk⟩ := hq₂
  refine ext_toFun fun p₁ p₂ γ => ?_
  obtain ⟨a, b, δ, hδ, e⟩ := hh p₁ p₂ γ
  obtain ⟨a', b', δ', hδ', e'⟩ := hk p₁ p₂ γ
  have he : ∀ t, δ' t = δ t := fun t => Subtype.ext (Prod.ext ((hδ' t).1.trans (hδ t).1.symm)
    (funext fun i => ((hδ' t).2 i).trans ((hδ t).2 i).symm))
  obtain rfl : a' = a := δ'.source.symm.trans ((he 0).trans δ.source)
  obtain rfl : b' = b := δ'.target.symm.trans ((he 1).trans δ.target)
  rw [e, e', h1 p₁ trivial, h1 p₂ trivial, k1 p₁ trivial, k1 p₂ trivial, Path.ext (funext he)]

/-- The structure with the marks changed by the function `h`. -/
def remark (q : RigidSpinStructure o) (h : OrientedFrameBundle o → ℤˣ) : RigidSpinStructure o where
  toFun {p₁ p₂} γ := h p₁ * q.toFun γ * h p₂
  map_homotopic hγ := by simp only [q.map_homotopic hγ]
  map_trans {p₁ p₂ p₃} γ γ' := by
    rw [q.map_trans, show h p₁ * q.toFun γ * h p₂ * (h p₂ * q.toFun γ' * h p₃) =
      h p₁ * (q.toFun γ * q.toFun γ') * h p₃ * (h p₂ * h p₂) by ac_rfl, Int.units_mul_self, mul_one]
  map_rotationLoop p i j hij := by
    rw [mul_comm, ← mul_assoc, Int.units_mul_self, one_mul, q.map_rotationLoop]

/-- Changing the marks gives a structure isomorphic relative to the frames whose marks stay. -/
theorem isPullback_remark (q : RigidSpinStructure o) (h : OrientedFrameBundle o → ℤˣ)
    (A : Set (OrientedFrameBundle o)) (hA : ∀ p ∈ A, h p = 1) :
    (q.remark h).IsPullback id q A :=
  ⟨h, hA, fun p₁ p₂ γ => ⟨p₁, p₂, γ, fun t => ⟨rfl, fun i => by rw [tangentMap_id]; rfl⟩, rfl⟩⟩

/-- Changing the marks at one of two frames that a path joins gives another structure, which is
isomorphic but is no pull-back relative to all frames. -/
theorem exists_isomorphic_ne (q : RigidSpinStructure o) {p₁ p₂ : OrientedFrameBundle o}
    (hne : p₁ ≠ p₂) (γ : Path p₁ p₂) :
    ∃ q' : RigidSpinStructure o, q'.IsPullback id q ∅ ∧ ¬ q'.IsPullback id q Set.univ := by
  classical
  refine ⟨q.remark fun p => if p = p₁ then -1 else 1, isPullback_remark q _ ∅ (by simp), ?_⟩
  rw [isPullback_id_univ_iff]
  intro he
  have h := congrArg (fun r : RigidSpinStructure o => r.toFun γ) he
  simp only [remark, if_pos, if_neg (Ne.symm hne), mul_one, neg_one_mul] at h
  rcases Int.units_eq_one_or (q.toFun γ) with h1 | h1 <;> rw [h1] at h <;>
    exact absurd h (by decide)

section Connected

variable [ConnectedSpace M] {p₀ : OrientedFrameBundle o}

/-- The spin structure of a structure in rigid form has on a based loop the transport of the
loop. -/
theorem spinStructure_apply (q : RigidSpinStructure o) (γ : Path p₀ p₀) :
    (q.spinStructure p₀).1 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      q.toFun γ :=
  rfl

/-- Every spin structure comes from a structure in rigid form. -/
theorem exists_spinStructure_eq (σ : SpinStructureB o p₀) :
    ∃ q : RigidSpinStructure o, q.spinStructure p₀ = σ := by
  classical
  let δ : ∀ p : OrientedFrameBundle o,
      FundamentalGroupoid.mk p₀ ⟶ FundamentalGroupoid.mk p := fun p =>
    FundamentalGroupoid.fromPath
      (Path.Homotopic.Quotient.mk (OrientedFrameBundle.joined p₀ p).somePath)
  let cls : ∀ {p₁ p₂ : OrientedFrameBundle o}, Path p₁ p₂ →
      FundamentalGroup (OrientedFrameBundle o) p₀ := fun {p₁ p₂} γ =>
    FundamentalGroup.fromArrow (δ p₁ ≫
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ) ≫ Groupoid.inv (δ p₂))
  refine ⟨⟨fun γ => σ.1 (cls γ), fun {p₁ p₂ γ γ'} h => ?_, fun {p₁ p₂ p₃} γ γ' => ?_,
    fun p i j h => ?_⟩, Subtype.ext (MonoidHom.ext fun g => ?_)⟩
  · simp only [cls]
    rw [Path.Homotopic.Quotient.eq.2 h]
  · have e : cls (γ.trans γ') = cls γ' * cls γ := by
      show δ p₁ ≫ (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ) ≫
          FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ')) ≫ Groupoid.inv (δ p₃) =
        (δ p₁ ≫ FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ) ≫
            Groupoid.inv (δ p₂)) ≫
          δ p₂ ≫ FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ') ≫
            Groupoid.inv (δ p₃)
      simp [Category.assoc]
    show σ.1 _ = σ.1 _ * σ.1 _
    rw [e, map_mul, mul_comm]
  · refine σ.2 p i j h _ (FundamentalGroup.representsLoop_iff_exists_hom.2 ⟨δ _, ?_⟩)
    simp only [cls, FundamentalGroup.circleClass]
    simp [Category.assoc]
  · induction g using Quotient.inductionOn with
    | h γ =>
      show σ.1 (cls γ) = σ.1 _
      have h1 : (cls γ : FundamentalGroup (OrientedFrameBundle o) p₀) =
          (FundamentalGroup.fromArrow (δ p₀))⁻¹ *
            FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) *
            FundamentalGroup.fromArrow (δ p₀) := rfl
      rw [h1, map_mul, map_mul, map_inv, mul_comm (_⁻¹), inv_mul_cancel_right]
      rfl

/-- Two structures in rigid form on a connected manifold are isomorphic exactly when they give
the same spin structure. -/
theorem isPullback_id_empty_iff (q q' : RigidSpinStructure o) :
    q.IsPullback id q' ∅ ↔ q.spinStructure p₀ = q'.spinStructure p₀ := by
  classical
  constructor
  · rintro ⟨h, -, hq⟩
    refine Subtype.ext (MonoidHom.ext fun g => ?_)
    induction g using Quotient.inductionOn with
    | h γ =>
      obtain ⟨p₁', p₂', γ', hi, hv⟩ := hq p₀ p₀ γ
      have he : ∀ t, γ' t = γ t := fun t => Subtype.ext (Prod.ext (hi t).1 (funext fun i => by
        rw [(hi t).2 i, tangentMap_id]; rfl))
      obtain rfl : p₁' = p₀ := γ'.source.symm.trans ((he 0).trans γ.source)
      obtain rfl : p₂' = p₁' := γ'.target.symm.trans ((he 1).trans γ.target)
      rw [show γ' = γ from Path.ext (funext he), mul_comm, ← mul_assoc, Int.units_mul_self,
        one_mul] at hv
      exact hv
  · intro hs
    let δ : ∀ p : OrientedFrameBundle o, Path p₀ p := fun p =>
      (OrientedFrameBundle.joined p₀ p).somePath
    refine ⟨fun p => q.toFun (δ p) * q'.toFun (δ p), by simp, fun p₁ p₂ γ =>
      ⟨p₁, p₂, γ, fun t => ⟨rfl, fun i => by rw [tangentMap_id]; rfl⟩, ?_⟩⟩
    have key := congrArg (fun σ : SpinStructureB o p₀ =>
      σ.1 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((δ p₁).trans (γ.trans (δ p₂).symm))))) hs
    simp only [spinStructure_apply, map_trans, map_symm] at key
    rw [show q.toFun (δ p₁) * q'.toFun (δ p₁) * q'.toFun γ * (q.toFun (δ p₂) * q'.toFun (δ p₂)) =
      q.toFun (δ p₁) * q.toFun (δ p₂) * (q'.toFun (δ p₁) * (q'.toFun γ * q'.toFun (δ p₂))) by
        ac_rfl, ← key, show q.toFun (δ p₁) * q.toFun (δ p₂) *
      (q.toFun (δ p₁) * (q.toFun γ * q.toFun (δ p₂))) =
      (q.toFun (δ p₁) * q.toFun (δ p₁)) * (q.toFun (δ p₂) * q.toFun (δ p₂)) * q.toFun γ by ac_rfl,
      Int.units_mul_self, Int.units_mul_self, one_mul, one_mul]

/-- Property.  The group `H¹(M; ℤ/2)` acts on the spin structures of structures in rigid form,
freely and transitively: exactly one class carries that of `q` to that of `q'`, and every class
carries that of `q` to that of a structure. -/
theorem existsUnique_twist_spinStructure (q q' : RigidSpinStructure o) :
    (∃! α, SpinStructureB.twist α (q.spinStructure p₀) = q'.spinStructure p₀) ∧
      ∀ α, ∃ r : RigidSpinStructure o,
        r.spinStructure p₀ = SpinStructureB.twist α (q.spinStructure p₀) :=
  ⟨SpinStructureB.existsUnique_twist _ _, fun _ => exists_spinStructure_eq _⟩

end Connected

end General

/-- The exponential map is no bijection of the line, but it preserves the orientation and so
pulls back the trivial transport to the trivial one. -/
theorem exists_isPullback_exp :
    ∃ q q' : RigidSpinStructure (Orientation.ofModel 𝓘(ℝ) (Module.finBasis ℝ ℝ).orientation),
      q.IsPullback Real.exp q' Set.univ := by
  let o : Orientation 𝓘(ℝ) ℝ := Orientation.ofModel 𝓘(ℝ) (Module.finBasis ℝ ℝ).orientation
  let q : RigidSpinStructure o :=
    { toFun := fun _ => 1
      map_homotopic := fun _ => rfl
      map_trans := fun _ _ => rfl
      map_rotationLoop := fun _ i j h =>
        absurd (Fin.ext (by have := i.isLt; have := j.isLt; simp only [finrank_self] at *; omega)) h }
  have hexp : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 Real.exp := Real.contDiff_exp.contMDiff
  have hframe : ∀ p : OrientedFrameBundle o, IsOrientedFrame o
      (Real.exp p.1.1, fun i => tangentMap 𝓘(ℝ) 𝓘(ℝ) Real.exp (p.1.2 i)) := by
    rintro ⟨⟨x, v⟩, b, hb, hv⟩
    let b₀ : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ := b
    have hne : IsUnit (Real.exp x) := isUnit_iff_ne_zero.2 (Real.exp_ne_zero x)
    refine ⟨b₀.isUnitSMul fun _ => hne, ?_, fun i => ?_⟩
    · refine Eq.trans ?_ hb
      refine ((Basis.orientation_eq_iff_det_pos b₀ _).2 ?_).symm
      rw [show (⇑(b₀.isUnitSMul fun _ => hne)) = fun i => Real.exp x • b₀ i from
        funext fun i => Basis.isUnitSMul_apply _ _, AlternatingMap.map_smul_univ, b₀.det_self]
      simp [Real.exp_pos]
    · show tangentMap 𝓘(ℝ) 𝓘(ℝ) Real.exp (v i) =
        TotalSpace.mk (Real.exp x) (b₀.isUnitSMul (fun _ => hne) i)
      rw [show v i = TotalSpace.mk x (b i) from hv i, tangentMap, Basis.isUnitSMul_apply]
      show TotalSpace.mk (Real.exp x) (mfderiv 𝓘(ℝ) 𝓘(ℝ) Real.exp x (b i)) = _
      rw [mfderiv_eq_fderiv, (Real.hasDerivAt_exp x).hasFDerivAt.fderiv]
      refine congrArg (TotalSpace.mk (Real.exp x)) ?_
      show (b₀ i) • Real.exp x = Real.exp x • b₀ i
      simp [mul_comm]
  refine ⟨q, q, 1, fun _ _ => rfl, fun p₁ p₂ γ => ⟨⟨_, hframe p₁⟩, ⟨_, hframe p₂⟩,
    (γ.map (f := fun p => (⟨_, hframe p⟩ : OrientedFrameBundle o))
      (Continuous.subtype_mk ((hexp.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_pi fun i => (hexp.continuous_tangentMap le_rfl).comp
          ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)))) _)),
    fun t => ⟨rfl, fun i => rfl⟩, rfl⟩⟩

/-- Value.  The three-sphere has, up to isomorphism, exactly one structure. -/
theorem existsUnique_sphere_three (p₀ : OrientedFrameBundle (sphereOrientation 3)) :
    (∃ _q : RigidSpinStructure (sphereOrientation 3), True) ∧
      ∀ q q' : RigidSpinStructure (sphereOrientation 3), q.IsPullback id q' ∅ := by
  have := connectedSpace_sphere 3
  obtain ⟨hsub, ⟨σ⟩⟩ :=
    Nat.card_eq_one_iff_unique.1 (SpinStructureB.natCard_sphere_three p₀)
  obtain ⟨q, -⟩ := exists_spinStructure_eq σ
  exact ⟨⟨q, trivial⟩, fun q q' => (isPullback_id_empty_iff q q').2 (hsub.elim _ _)⟩

/-- Example in dimension two.  The plane has a structure, whatever its orientation. -/
theorem nonempty_plane (o : Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
    (p₀ : OrientedFrameBundle o) : Nonempty (RigidSpinStructure o) := by
  obtain ⟨σ⟩ := SpinStructureB.nonempty_plane o p₀
  obtain ⟨q, -⟩ := exists_spinStructure_eq σ
  exact ⟨q⟩

/-- Values.  On the three-torus two structures give, on one loop of frames, the values `1` and
`-1` of their spin structures, which therefore differ; so the structures are not isomorphic. -/
theorem exists_spinStructure_values_torus :
    have : ConnectedSpace (FlatTorus 3) :=
      inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3)))
    ∃ (q q' : RigidSpinStructure (FlatTorus.orientation 3))
      (p : OrientedFrameBundle (FlatTorus.orientation 3)) (γ : Path p p),
      (q.spinStructure p).1 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 ∧
      (q'.spinStructure p).1 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = -1 ∧
      q.spinStructure p ≠ q'.spinStructure p ∧ ¬ q.IsPullback id q' ∅ := by
  have hc : ConnectedSpace (FlatTorus 3) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3)))
  obtain ⟨q, q', p, γ, h⟩ := FlatTorus.exists_rigidSpinStructure_three_loop_ne
  have ne : q.spinStructure p ≠ q'.spinStructure p := fun e => h
    (congrArg (fun σ : SpinStructureB (FlatTorus.orientation 3) p =>
      σ.1 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) e)
  rcases Int.units_eq_one_or (q.toFun γ) with e | e
  · have e' := (Int.units_ne_iff_eq_neg.1 h.symm).trans (congrArg Neg.neg e)
    exact ⟨q, q', p, γ, e, e', ne, fun hp => ne ((isPullback_id_empty_iff q q').1 hp)⟩
  · have e' := (Int.units_ne_iff_eq_neg.1 h.symm).trans (congrArg Neg.neg e)
    exact ⟨q', q, p, γ, e'.trans (neg_neg _), e, ne.symm,
      fun hp => ne ((isPullback_id_empty_iff q' q).1 hp).symm⟩

/-- Value.  On a closed surface, the flat two-torus, every spin structure is `-1` on the velocity
frames of a small round circle, a curve that bounds a disc. -/
theorem spinStructure_roundCircle_torus :
    have : ConnectedSpace (FlatTorus 2) :=
      inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))
    ∀ (q : RigidSpinStructure (FlatTorus.orientation 2))
      (p₀ : OrientedFrameBundle (FlatTorus.orientation 2)) (r : ℝ)
      (g : FundamentalGroup (OrientedFrameBundle (FlatTorus.orientation 2)) p₀),
      FundamentalGroup.RepresentsLoop g (FlatTorus.roundCircle r) →
        (q.spinStructure p₀).1 g = -1 := by
  intro _ q p₀ r g hg
  exact (q.spinStructure p₀).2 _ _ _ FlatTorus.firstIndex_ne_secondIndex g
    (hg.of_homotopic (FlatTorus.roundCircle_homotopic r))

/-- Values.  Along a coordinate circle of the flat two-torus, which bounds nothing, the constant
frames get `1` from one spin structure, that of the invariant framing, and `-1` from another. -/
theorem exists_spinStructure_values_coordinateCircle :
    have : ConnectedSpace (FlatTorus 2) :=
      inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))
    ∃ q q' : RigidSpinStructure (FlatTorus.orientation 2),
      (q.spinStructure (FlatTorus.coordinateCircle 1)).1
          (FundamentalGroup.circleClass FlatTorus.coordinateCircle) = 1 ∧
        (q'.spinStructure (FlatTorus.coordinateCircle 1)).1
          (FundamentalGroup.circleClass FlatTorus.coordinateCircle) = -1 := by
  intro _
  obtain ⟨q, q', h, h'⟩ := FlatTorus.exists_rigidSpinStructure_coordinateCircle
  exact ⟨q, q', h, h'⟩

/-- The source's case.  On the flat two-torus the spin structures of structures in rigid form are
exactly the homomorphisms to `{1, -1}` on the loops of frames that are `-1` on the turns in the
fibres, the classes in the first cohomology of the frame bundle that are non-trivial on each
fibre, and two structures give one class exactly when they are isomorphic. -/
theorem spinStructure_classes_torus :
    have : ConnectedSpace (FlatTorus 2) :=
      inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))
    ∀ (p₀ : OrientedFrameBundle (FlatTorus.orientation 2))
      (ξ : FundamentalGroup (OrientedFrameBundle (FlatTorus.orientation 2)) p₀ →* ℤˣ),
      ((∃ q : RigidSpinStructure (FlatTorus.orientation 2), (q.spinStructure p₀).1 = ξ) ↔
        ∀ (p : OrientedFrameBundle (FlatTorus.orientation 2))
          (i j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) (h : i ≠ j)
          (g : FundamentalGroup (OrientedFrameBundle (FlatTorus.orientation 2)) p₀),
          FundamentalGroup.RepresentsLoop g (OrientedFrameBundle.rotationLoop p i j h) →
            ξ g = -1) ∧
      ∀ q q' : RigidSpinStructure (FlatTorus.orientation 2),
        q.IsPullback id q' ∅ ↔ (q.spinStructure p₀).1 = (q'.spinStructure p₀).1 := by
  intro _ p₀ ξ
  refine ⟨⟨?_, fun h => ?_⟩, fun q q' => (isPullback_id_empty_iff q q').trans Subtype.ext_iff⟩
  · rintro ⟨q, rfl⟩
    exact (q.spinStructure p₀).2
  · obtain ⟨q, hq⟩ := exists_spinStructure_eq (p₀ := p₀) ⟨ξ, h⟩
    exact ⟨q, congrArg Subtype.val hq⟩

/-- The source's quadratic refinement, on the flat two-torus.  For coprime `v` the closed line of
direction `v` is a simple closed curve, and minus the value of the spin structure on its unit
velocity frames depends only on the class of `v` modulo two.  This function is a quadratic
refinement of the intersection form, every quadratic refinement occurs, and two structures have one
refinement exactly when they have one spin structure. -/
theorem exists_quadraticRefinement_torus :
    have : ConnectedSpace (FlatTorus 2) :=
      inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))
    ∀ p₀ : OrientedFrameBundle (FlatTorus.orientation 2),
      ∃ J : RigidSpinStructure (FlatTorus.orientation 2) → ZMod 2 × ZMod 2 → ℤˣ,
        (∀ (q : RigidSpinStructure (FlatTorus.orientation 2)) (v : ℤ × ℤ)
          (g : FundamentalGroup (OrientedFrameBundle (FlatTorus.orientation 2)) p₀),
          IsCoprime v.1 v.2 → FundamentalGroup.RepresentsLoop g (FlatTorus.velocityCircle v) →
            (q.spinStructure p₀).1 g = -J q (v.1, v.2)) ∧
        Set.range J =
          {Q | ∀ x y, Q (x + y) = Q x * Q y * (-1) ^ (x.1 * y.2 + x.2 * y.1 : ZMod 2).val} ∧
        ∀ q q', J q = J q' ↔ q.spinStructure p₀ = q'.spinStructure p₀ := by
  intro _ p₀
  obtain ⟨J, hJ, hr, hJ'⟩ := FlatTorus.exists_johnson
  exact ⟨J, fun q v g hv hg => (spinStructure_apply_of_representsLoop hg).trans (hJ q v hv), hr,
    fun q q' => (hJ' q q').trans ((isPullback_id_empty_iff q q').symm.trans
      (isPullback_id_empty_iff q q'))⟩

/-- A translation of the three-torus by a half period, which is not the identity, pulls back the
translation invariant structure to itself, and pulls back to it no structure that differs from it
on a loop, not even up to isomorphism. -/
theorem exists_isPullback_translation :
    ∃ (a : FlatTorus 3) (q q' : RigidSpinStructure (FlatTorus.orientation 3)),
      a ≠ 0 ∧ q.IsPullback (fun x => a + x) q Set.univ ∧
        ¬ q'.IsPullback (fun x => a + x) q ∅ := by
  obtain ⟨q, q', p, γ, hne, hinv⟩ := FlatTorus.exists_rigidSpinStructure_three_invariant_ne
  set v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 (1 / 2 : ℝ) with hv
  set a : FlatTorus 3 := FlatTorus.proj v with ha
  have ha0 : a ≠ 0 := by
    rw [ha, ← FlatTorus.proj_zero]
    intro e
    obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.1 e 1
    simp [hv] at hn
    rcases lt_trichotomy n 0 with h | h | h
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      linarith
    · subst h; norm_num at hn
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      linarith
  have hd : ∀ x, mfderiv (𝓡 3) (𝓡 3) (fun x => a + x) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := FlatTorus.mfderiv_addDiffeo a
  have hvec : ∀ (p p' : OrientedFrameBundle (FlatTorus.orientation 3)),
      OrientedFrameBundle.IsImageFrame (fun x => a + x) p p' →
        FlatTorus.positiveMatrix p' = FlatTorus.positiveMatrix p := fun p p' hp => by
    refine Subtype.ext ?_
    show FlatTorus.vectorsMatrix p' = FlatTorus.vectorsMatrix p
    unfold FlatTorus.vectorsMatrix
    congr 1
    funext k
    rw [hp.2 k]
    show mfderiv (𝓡 3) (𝓡 3) (fun x => a + x) (p.1.2 k).1 (p.1.2 k).2 = _
    rw [hd]
    rfl
  have hframe : ∀ p : OrientedFrameBundle (FlatTorus.orientation 3),
      IsOrientedFrame (FlatTorus.orientation 3)
        (a + p.1.1, fun i => tangentMap (𝓡 3) (𝓡 3) (fun x => a + x) (p.1.2 i)) := by
    rintro ⟨⟨x, w⟩, b, hb, hw⟩
    refine ⟨b, hb, fun i => ?_⟩
    show tangentMap (𝓡 3) (𝓡 3) (fun x => a + x) (w i) = TotalSpace.mk (a + x) (b i)
    rw [show w i = TotalSpace.mk x (b i) from hw i, tangentMap, hd]
    rfl
  have hsmooth : ContMDiff (𝓡 3) (𝓡 3) 1 (fun x => a + x) :=
    (FlatTorus.addDiffeo a).contMDiff_toFun.of_le (by simp)
  refine ⟨a, q, q', ha0, ⟨1, fun _ _ => rfl, fun p₁ p₂ δ => ?_⟩, ?_⟩
  · refine ⟨⟨_, hframe p₁⟩, ⟨_, hframe p₂⟩,
      δ.map (f := fun p => (⟨_, hframe p⟩ : OrientedFrameBundle (FlatTorus.orientation 3)))
        (Continuous.subtype_mk ((hsmooth.continuous.comp
          (continuous_fst.comp continuous_subtype_val)).prodMk
            (continuous_pi fun i => (hsmooth.continuous_tangentMap le_rfl).comp
              ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)))) _),
      fun t => ⟨rfl, fun i => rfl⟩, ?_⟩
    rw [Pi.one_apply, Pi.one_apply, one_mul, mul_one]
    exact (hinv δ _ fun t => hvec _ _ ⟨rfl, fun i => rfl⟩).symm
  · rintro ⟨h, -, hq⟩
    obtain ⟨p₁', p₂', γ', hi, hval⟩ := hq p p γ
    rw [hinv γ γ' fun t => hvec _ _ (hi t), mul_right_comm, Int.units_mul_self, one_mul] at hval
    exact hne hval.symm

end Manifold.RigidSpinStructure

end
