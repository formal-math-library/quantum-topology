import Canon.Other.Proofs.FiniteType.HomologySphere.Filtration
import Canon.Other.Proofs.Knot.Link.Sublink
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Knot.Linking.MeridianLoop
import Canon.Other.Proofs.Lemmas.Knot.NullHomologousLinking
import Canon.Other.Proofs.Lemmas.Knot.TorusClass
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoreFinger
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingFramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianExists
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists

/-!
# Tubes of a framed link with diagonal linking matrix

The tubes of an integral surgery can be chosen positively oriented, by conjugating the disc
factors. A longitude of a positive tube turned `k` times then links its component `k` times more.
So a framed link with diagonal linking matrix has tubes in the three-sphere that form an
algebraically split framed link, with the diagonal entries as framings, and integral surgery on it
is surgery on this framed link.

## Main results

* `Canon.Link.IsSurgeryGluing.exists_oriented`
* `Canon.Link.IsOpenTubeFamily.linkingNumber_turned`
* `Canon.Link.exists_orientedTubes`
* `Canon.Link.HasTubeFramings.isSplit_sphereTube`
* `Canon.SpatialFramedLink.exists_splitTubes`
-/

noncomputable section

open Set Topology ComplexConjugate
open scoped Manifold ContDiff Real

namespace Canon

private abbrev V3 := EuclideanSpace ℝ (Fin 3)

namespace Link

open IsOpenTubeFamily

variable {L : Link} {T : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

namespace IsOpenTubeFamily

/-- An open tube is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_apply (h : L.IsOpenTubeFamily T) (i : Fin L.numComponents)
    (p : ℝ × ℂ) : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T i) p := by
  refine isLocalDiffeomorphAt_of_injOn (U := {q : ℝ × ℂ | |q.1 - p.1| < 1 / 2})
    (isOpen_lt (by fun_prop) continuous_const) (h.smooth i).contMDiff.contMDiffOn
    (fun q hq q' hq' e => ?_) (fun q _ => ?_) (by simp)
  · obtain ⟨-, h2, k, hk⟩ := h.eq_imp i i q q' e
    have hq := abs_lt.1 (mem_ofPred.1 hq)
    have hq' := abs_lt.1 (mem_ofPred.1 hq')
    have : k = 0 := by
      have h1 : |(k : ℝ)| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    exact Prod.ext (by simp [hk, this]) h2
  · rw [mfderiv_eq_fderiv]
    exact h.deriv_bijective i q

/-- A tube read on the solid torus is a local diffeomorphism into the sphere. -/
theorem isLocalDiffeomorph_sphereTube (h : L.IsOpenTubeFamily T) (i : Fin L.numComponents) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (sphereTube T i) := fun p =>
  (isLocalDiffeomorph_onSolidTorus (h.periodic i) (h.isLocalDiffeomorphAt_apply i) p).comp _ _
    (CircleSurgery.isLocalDiffeomorphAt_toSphereThree _)

/-- Tubes about the components with some disc factors conjugated are again tubes. -/
theorem conjDiscs (h : L.IsOpenTubeFamily T) (r : Fin L.numComponents → Bool) :
    L.IsOpenTubeFamily fun i p => T i (p.1, if r i then conj p.2 else p.2) := by
  let A : Fin L.numComponents → (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ := fun i =>
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      (if r i then Complex.conjCLE else ContinuousLinearEquiv.refl ℝ ℂ)
  have hA : ∀ i, (fun p => T i (p.1, if r i then conj p.2 else p.2)) = T i ∘ A i :=
    fun i => funext fun p => by by_cases hr : r i <;> simp [A, hr]
  refine ⟨fun i => ?_, fun i t z => h.periodic i t _, fun i p => ?_, fun i j p q e => ?_,
    fun i t => by by_cases hr : r i <;> simp [hr, h.core]⟩
  · rw [hA]
    exact (h.smooth i).comp (A i).contDiff
  · rw [hA, (((h.smooth i).differentiable (by simp) _).hasFDerivAt.comp p
      (A i).hasFDerivAt).fderiv]
    exact (h.deriv_bijective i _).comp (A i).bijective
  · obtain ⟨rfl, h2, hk⟩ := h.eq_imp i j _ _ e
    refine ⟨rfl, ?_, hk⟩
    by_cases hr : r i
    · simp only [hr, if_true] at h2
      exact star_injective h2
    · simpa [hr] using h2

end IsOpenTubeFamily

namespace IsSurgeryGluing

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- A surgery gluing can be given along positively oriented tubes with the same framings. -/
theorem exists_oriented {f : Fin L.numComponents → ℤ} (g : L.IsSurgeryGluing o T ψ σ)
    (hT : L.HasTubeFramings T f) :
    ∃ T' σ', L.HasTubeFramings T' f ∧ L.IsSurgeryGluing o T' ψ σ' ∧
      IsFramedLinkTubes (ManifoldOrientation.sphere 3) (sphereTube T') := by
  classical
  let P : Fin L.numComponents → Prop := fun i =>
    IsOrientedTube (ManifoldOrientation.sphere 3) (coreCircle (sphereTube T i)) (sphereTube T i)
  let r : Fin L.numComponents → Bool := fun i => decide ¬P i
  let T' : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) :=
    fun i p => T i (p.1, if r i then conj p.2 else p.2)
  let s : Fin L.numComponents → ℝ → ℝ := fun i t => if r i then -t else t
  have hT' : L.IsOpenTubeFamily T' := hT.1.conjDiscs r
  refine ⟨T', fun i p => σ i (s i p.1, p.2), ⟨hT', fun i => ?_⟩,
    { tubes := hT'
      exterior_localDiffeomorph := g.exterior_localDiffeomorph
      exterior_injective := g.exterior_injective
      exterior_oriented := g.exterior_oriented
      solid_localDiffeomorph := fun i p => ?_
      solid_periodic := fun i t z => ?_
      gluing := fun i t u x hx => ?_
      core_eq_imp := fun i j a b e => ?_
      core_notMem := fun i t => g.core_notMem i _
      cover := fun x => ?_ },
    ⟨fun i => ?_, fun i j hij => disjoint_left.2 ?_, inferInstance⟩⟩
  · obtain ⟨h, hf⟩ := hT.2 i
    have e : (fun t => T' i (t, 1)) = fun t => T i (t, 1) :=
      funext fun t => by simp [T']
    rw [e]
    exact ⟨h, hf⟩
  · let B : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
      (if r i then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
        (ContinuousLinearEquiv.refl ℝ ℂ)
    have hB : (fun q : ℝ × ℂ => σ i (s i q.1, q.2)) = σ i ∘ B :=
      funext fun q => by by_cases hr : r i <;> simp [B, s, hr]
    rw [hB]
    exact (B.toDiffeomorph.isLocalDiffeomorph p).comp _ _ (g.solid_localDiffeomorph i _)
  · by_cases hr : r i
    · simp only [s, hr, if_true]
      have h := g.solid_periodic i (-(t + 1)) z
      rw [show -(t + 1) + 1 = -t by ring] at h
      exact h.symm
    · simpa [s, hr] using g.solid_periodic i t z
  · by_cases hr : r i
    · simp only [s, T', hr, if_true]
      rw [g.gluing i (-t) u x hx]
      refine congrArg (fun w => ψ (toSphereThree (T i (u, w)))) ?_
      rw [map_mul, Complex.conj_ofReal, unitPoint, unitPoint, mul_neg, Circle.exp_neg,
        Circle.coe_inv_eq_conj]
    · simpa [s, T', hr] using g.gluing i t u x hx
  · obtain ⟨rfl, k, hk⟩ := g.core_eq_imp i j _ _ e
    refine ⟨rfl, ?_⟩
    by_cases hr : r i
    · exact ⟨-k, by simp only [s, hr, if_true] at hk; push_cast; linarith⟩
    · exact ⟨k, by simpa [s, hr] using hk⟩
  · refine (g.cover x).imp id fun ⟨i, t, ht⟩ => ⟨i, s i t, ?_⟩
    by_cases hr : r i <;> simp [s, hr, ← ht]
  · by_cases hr : r i
    · have e : sphereTube T' i = sphereTube T i ∘ discConj :=
        funext fun q => by simp [sphereTube, onSolidTorus, T', hr]; rfl
      have ec : coreCircle (sphereTube T i ∘ discConj) = coreCircle (sphereTube T i) :=
        congrArg Set.range (funext fun z =>
          congrArg (sphereTube T i) (Prod.ext rfl (map_zero Complex.conjCLE)))
      rw [e, ec]
      exact (isOrientedTube_or_discConj (hT.1.isOpenEmbedding_sphereTube i)
        (hT.1.isLocalDiffeomorph_sphereTube i) rfl).resolve_left (of_decide_eq_true hr)
    · have e : sphereTube T' i = sphereTube T i :=
        funext fun q => by simp [sphereTube, onSolidTorus, T', hr]
      rw [e]
      exact not_not.1 (of_decide_eq_false (Bool.eq_false_iff.2 hr))
  · rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact hij (hT'.sphereTube_eq hq).1.symm

end IsSurgeryGluing

namespace IsOpenTubeFamily

/-- In the coordinates of a positively oriented tube about the parameter `0` space keeps its
orientation. -/
theorem det_pos_of_isOrientedTube (h : L.IsOpenTubeFamily T) (i : Fin L.numComponents)
    (ho : IsOrientedTube (ManifoldOrientation.sphere 3) (coreCircle (sphereTube T i))
      (sphereTube T i)) :
    0 < LinearMap.det (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) =>
      T i (Real.arctan (x 2) / (2 * π), ⟨x 0, (1 : ℝ) * x 1⟩)) 0).toLinearMap := by
  let a : ℝ := (2 * π)⁻¹
  let A : V3 →L[ℝ] ℝ × ℂ := (a • (EuclideanSpace.proj 0 : V3 →L[ℝ] ℝ)).prod
    ((EuclideanSpace.proj 1 : V3 →L[ℝ] ℝ).smulRight (1 : ℂ) +
      (EuclideanSpace.proj 2 : V3 →L[ℝ] ℝ).smulRight Complex.I)
  have hAv : ∀ v : V3, A v = (v 0 / (2 * π), (⟨v 1, v 2⟩ : ℂ)) := fun v => by
    refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [A, a, div_eq_inv_mul]
  have hg : sphereTube T i ∘ solidTorusCoord = toSphereThree ∘ (T i ∘ A) := funext fun v => by
    have e : solidTorusCoord v = tubeCover (v 0 / (2 * π), ⟨v 1, v 2⟩) := Prod.ext
      (congrArg Circle.exp (by field_simp)) rfl
    show toSphereThree (onSolidTorus (T i) (solidTorusCoord v)) = toSphereThree (T i (A v))
    rw [e, onSolidTorus_tubeCover (h.periodic i), hAv]
  have hd : HasFDerivAt (T i ∘ A) ((fderiv ℝ (T i) (A 0)).comp A) 0 :=
    ((h.smooth i).differentiable (by simp) _).hasFDerivAt.comp 0 A.hasFDerivAt
  have hp : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) (T i ∘ A) 0 :=
    PreservesOrientationAt.of_comp_left (preservesOrientationAt_toSphereThree _)
      (hg ▸ ho.preservesOrientationAt_coord 0) (contMDiff_toSphereThree.mdifferentiableAt (by simp))
      hd.differentiableAt.mdifferentiableAt
  have hdet : 0 < LinearMap.det ((fderiv ℝ (T i) (A 0)).comp A).toLinearMap := by
    unfold PreservesOrientationAt at hp
    rw [differential, mfderiv_eq_fderiv, hd.fderiv] at hp
    exact (preservesOrientation_self_iff_det_pos _ _).1 hp
  -- the coordinates of a meridian chart are those of the tube, permuted cyclically
  let R : V3 →L[ℝ] V3 :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![EuclideanSpace.proj 2, EuclideanSpace.proj 0, EuclideanSpace.proj 1])
  have hR : LinearMap.det R.toLinearMap = 1 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, R]
  let c : V3 → ℝ × ℂ := fun x => (Real.arctan (x 2) / (2 * π), ⟨x 0, (1 : ℝ) * x 1⟩)
  have hc : HasFDerivAt c (A.comp R) 0 := by
    have hp : ∀ k : Fin 3, HasFDerivAt (fun y : V3 => y k)
        (EuclideanSpace.proj k : V3 →L[ℝ] ℝ) 0 :=
      fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
    refine (((hp 2).arctan.mul_const a).prodMk (((hp 0).smul_const (1 : ℂ)).fun_add
      (((hp 1).const_mul (1 : ℝ)).smul_const Complex.I))).congr_fderiv ?_
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => Prod.ext
        (div_eq_mul_inv _ _) (Complex.ext (by simp [c]) (by simp [c])))
    ext v <;> simp [A, R, a, mul_comm]
  have h0 : c 0 = A 0 := by simp [c, Complex.ext_iff]
  have e := (((h.smooth i).differentiable (by simp) (c 0)).hasFDerivAt.comp 0 hc).fderiv
  rw [Function.comp_def] at e
  rw [e, h0]
  show 0 < LinearMap.det (((fderiv ℝ (T i) (A 0)).comp A).toLinearMap ∘ₗ R.toLinearMap)
  rw [LinearMap.det_comp, hR, mul_one]
  exact hdet

/-- The circle of a disc of a positively oriented tube is a positive meridian. -/
theorem exists_isMeridianLoop_of_isOrientedTube (h : L.IsOpenTubeFamily T)
    (i : Fin L.numComponents) (ho : IsOrientedTube (ManifoldOrientation.sphere 3)
      (coreCircle (sphereTube T i)) (sphereTube T i)) :
    ∃ γ : C(Circle, ↥L.imageᶜ),
      IsMeridianLoop (standardOrientation 3) L.image (L.curve i) univ γ ∧
        ∀ w : Circle, (γ w : EuclideanSpace ℝ (Fin 3)) = T i (0, (w : ℂ)) := by
  obtain ⟨γ, hγ, hw⟩ := h.isMeridianLoop_tube i one_ne_zero (h.det_pos_of_isOrientedTube i ho)
  exact ⟨γ, hγ, fun w => by simpa using hw w⟩

/-- Also beside a set that a positively oriented tube misses, the circle of its disc is a
positive meridian. -/
theorem exists_isMeridianLoop_union_of_isOrientedTube (h : L.IsOpenTubeFamily T)
    (i : Fin L.numComponents) (ho : IsOrientedTube (ManifoldOrientation.sphere 3)
      (coreCircle (sphereTube T i)) (sphereTube T i))
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : Disjoint (range (T i)) C) :
    ∃ γ : C(Circle, ↥(L.image ∪ C)ᶜ),
      IsMeridianLoop (standardOrientation 3) (L.image ∪ C) (L.curve i) univ γ ∧
        ∀ w : Circle, (γ w : EuclideanSpace ℝ (Fin 3)) = T i (0, (w : ℂ)) := by
  obtain ⟨hloc, hinj, hor, hmem, haxis⟩ :=
    h.axisChart_tube i one_ne_zero (h.det_pos_of_isOrientedTube i ho)
  have hoff : ∀ w : Circle, T i (0, (w : ℂ)) ∉ L.image ∪ C := fun w hm => by
    rcases hm with hm | hm
    · obtain ⟨j, t, e⟩ := mem_iUnion.1 hm
      exact Circle.coe_ne_zero w (h.eq_imp i j _ _ (e.symm.trans (h.core j t).symm)).2.1
    · exact disjoint_left.1 hC (mem_range_self _) hm
  refine ⟨⟨fun w => ⟨_, hoff w⟩, Continuous.subtype_mk ((h.smooth i).continuous.comp
      (by fun_prop)) _⟩,
    ⟨_, hloc, hinj, hor, fun x => ?_, ⟨fun z => Real.arctan z / (2 * π),
      Real.arctan_strictMono.div_const Real.two_pi_pos, by fun_prop,
      fun z => ⟨mem_univ _, haxis z⟩⟩, fun w => by simp⟩, fun w => rfl⟩
  rw [mem_union, or_iff_left fun hm => disjoint_left.1 hC (mem_range_self _) hm]
  exact hmem x

/-- A turned longitude of a tube misses the components. -/
theorem areDisjointLoops_turned (h : L.IsOpenTubeFamily T) (i j : Fin L.numComponents) (k : ℤ) :
    AreDisjointLoops (fun t => T i (t, unitPoint ((k : ℝ) * t))) (L.curve j) where
  contDiff_left := ((h.smooth i).comp (contDiff_id.prodMk
    (contDiff_unitPoint.comp (contDiff_const.mul contDiff_id)))).of_le (by simp)
  contDiff_right := (L.smooth j).of_le (by simp)
  periodic_left t := by
    show T i (t + 1, _) = _
    rw [h.periodic, show (k : ℝ) * (t + 1) = (k : ℝ) * t + k by ring, unitPoint_add,
      show unitPoint (k : ℝ) = 1 by
        rw [unitPoint, mul_comm, ← zsmul_eq_mul, Circle.exp_zsmul, Circle.exp_two_pi, one_zpow,
          Circle.coe_one],
      mul_one]
  periodic_right := L.periodic j
  apply_ne s u e := Circle.coe_ne_zero _
    (h.eq_imp i j _ _ (e.trans (h.core j u).symm)).2.1

/-- A longitude of a positively oriented tube turned `k` times links its component `k` times more
and the other components as before. -/
theorem linkingNumber_turned (h : L.IsOpenTubeFamily T) (i : Fin L.numComponents)
    (ho : IsOrientedTube (ManifoldOrientation.sphere 3) (coreCircle (sphereTube T i))
      (sphereTube T i)) (k : ℤ) (j : Fin L.numComponents)
    (hk : AreDisjointLoops (fun t => T i (t, unitPoint ((k : ℝ) * t))) (L.curve j))
    (hl : AreDisjointLoops (fun t => T i (t, 1)) (L.curve j)) :
    Canon.linkingNumber hk = Canon.linkingNumber hl + if j = i then k else 0 := by
  have hoff : ∀ (z : Circle) (w : Circle),
      onSolidTorus (T i) (z, (w : ℂ)) ∈ L.complement := fun z w hm => by
    obtain ⟨l, u, e⟩ := mem_iUnion.1 hm
    exact Circle.coe_ne_zero w (h.eq_imp i l _ _ (e.symm.trans (h.core l u).symm)).2.1
  let F : C(Torus, ↥L.complement) := ⟨fun p => ⟨onSolidTorus (T i) (p.1, (p.2 : ℂ)), hoff _ _⟩,
    ((continuous_onSolidTorus (h.periodic i) (h.smooth i).continuous).comp
      (by fun_prop)).subtype_mk _⟩
  let Φ : FundamentalGroup Torus 1 →* Multiplicative (Fin L.numComponents → ℤ) :=
    (L.angleHom (L.complementMap (F 1))).comp
      ((FundamentalGroup.map L.complementMap (F 1)).comp (FundamentalGroup.mapOfEq F rfl))
  have key : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (p q : ℤ),
      (∀ t : ℝ, T i ((q : ℝ) * t, unitPoint ((p : ℝ) * t)) = γ t) → ∀ (l : Fin L.numComponents)
      (hd : AreDisjointLoops γ (L.curve l)),
      (Φ (torusBaseClass p q)).toAdd l = Canon.linkingNumber hd := by
    intro γ p q hγ l hd
    let c : C(Circle, ↥L.complement) := F.comp (torusCurve p q)
    have hc : ∀ t : ℝ, (c (Circle.exp (2 * π * t)) : EuclideanSpace ℝ (Fin 3)) = γ t := fun t => by
      show onSolidTorus (T i) (Circle.exp (2 * π * t) ^ q,
        ((Circle.exp (2 * π * t) ^ p : Circle) : ℂ))
        = γ t
      rw [← hγ t, ← onSolidTorus_tubeCover (h.periodic i) ((q : ℝ) * t, _), tubeCover, unitPoint,
        ← Circle.exp_zsmul, ← Circle.exp_zsmul, zsmul_eq_mul, zsmul_eq_mul, mul_left_comm (q : ℝ),
        mul_left_comm (p : ℝ)]
    have hdis : ∀ m, AreDisjointLoops γ (L.curve m) := fun m =>
      { contDiff_left := hd.contDiff_left
        contDiff_right := (L.smooth m).of_le (by simp)
        periodic_left := hd.periodic_left
        periodic_right := L.periodic m
        apply_ne := fun s u e => (c (Circle.exp (2 * π * s))).2
          (mem_iUnion.2 ⟨m, u, ((hc s).trans e).symm⟩) }
    have hy : F 1 = c 1 := by
      simp only [c, ContinuousMap.comp_apply]
      exact congrArg F (by simp [torusCurve, Prod.ext_iff])
    have base : ∀ y (hy : F 1 = y) (a : FundamentalGroup Torus 1),
        L.angleHom (L.complementMap y) (FundamentalGroup.map L.complementMap y
          (FundamentalGroup.mapOfEq F hy a)) = Φ a := fun y hy a => by
      subst hy; rfl
    rw [← base _ hy, mapOfEq_torusBaseClass F c p q (fun _ => rfl) hy]
    exact L.angleHom_curveClass hdis c hc l
  obtain ⟨γ, hγ, hw⟩ := h.exists_isMeridianLoop_of_isOrientedTube i ho
  have hm : AreDisjointLoops
      (fun t => (γ (Circle.exp (2 * π * t)) : EuclideanSpace ℝ (Fin 3))) (L.curve j) :=
    { contDiff_left := by
        rw [show (fun t => (γ (Circle.exp (2 * π * t)) : EuclideanSpace ℝ (Fin 3))) =
          fun t => T i (0, unitPoint t) from funext fun t => hw _]
        exact ((h.smooth i).comp (contDiff_const.prodMk contDiff_unitPoint)).of_le (by simp)
      contDiff_right := (L.smooth j).of_le (by simp)
      periodic_left := fun t => by simp [mul_add, Circle.exp_add]
      periodic_right := L.periodic j
      apply_ne := fun s u e => (γ (Circle.exp (2 * π * s))).2 (mem_iUnion.2 ⟨j, u, e.symm⟩) }
  rw [← key _ k 1 (fun t => by simp) j hk, ← key _ 0 1 (fun t => by simp [unitPoint]) j hl,
    show torusBaseClass k 1 = torusBaseClass 0 1 * torusBaseClass 1 0 ^ k by
      rw [torusBaseClass_zpow, torusBaseClass_mul]; simp,
    map_mul, map_zpow, toAdd_mul, toAdd_zpow, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    key _ 1 0 (fun t => by
      show _ = (γ (Circle.exp (2 * π * t)) : EuclideanSpace ℝ (Fin 3))
      rw [hw]; simp [unitPoint]) j hm, linkingNumber_isMeridianLoop hγ j hm]
  split_ifs <;> simp

/-- A curve in space that links none of some components is null-homologous in the complement of
the cores of their tubes in the three-sphere. -/
theorem isNullHomologousCurve_of_linkingNumber (h : L.IsOpenTubeFamily T)
    (C : Finset (Fin L.numComponents)) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ j ∈ C, AreDisjointLoops γ (L.curve j))
    (h0 : ∀ j (hj : j ∈ C), Canon.linkingNumber (hγ j hj) = 0)
    (c : C(Circle, EuclideanSpace ℝ (Fin 3))) (hc : ∀ t : ℝ, c (Circle.exp (2 * π * t)) = γ t)
    (q : C(Circle, ↥(⋃ j ∈ C, coreCircle (sphereTube T j))ᶜ))
    (hq : ∀ z, (q z : SphereThree) = toSphereThree (c z)) : IsNullHomologousCurve q := by
  let K : Link := L.sublink C
  have himage : K.sphereImage = ⋃ j ∈ C, coreCircle (sphereTube T j) := by
    ext x
    simp only [sphereImage, mem_image, mem_iUnion, Link.image, coreCircle, mem_range]
    constructor
    · rintro ⟨_, ⟨a, t, rfl⟩, rfl⟩
      exact ⟨_, C.orderEmbOfFin_mem rfl a, (tubeCover (t, 0)).1, congrArg toSphereThree
        ((onSolidTorus_tubeCover (h.periodic _) (t, 0)).trans (h.core _ t))⟩
    · rintro ⟨j, hj, z, rfl⟩
      obtain ⟨a, rfl⟩ : j ∈ Set.range (C.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hj
      exact ⟨_, ⟨a, _, rfl⟩, congrArg toSphereThree (h.core _ _).symm⟩
  have hmem : ∀ z, c z ∈ K.complement := fun z hm => by
    refine (q z).2 ?_
    rw [hq, ← himage]
    exact ⟨_, hm, rfl⟩
  let q' : C(Circle, ↥K.complement) := ⟨fun z => ⟨c z, hmem z⟩, c.continuous.subtype_mk _⟩
  have hn : IsNullHomologousCurve (K.complementMap.comp q') :=
    (K.isNullHomologousCurve_complementMap_iff_linkingNumber
      (fun a => hγ _ (C.orderEmbOfFin_mem rfl a)) q' hc).2 fun a => h0 _ (C.orderEmbOfFin_mem rfl a)
  let ι : C(↥(K.sphereImage)ᶜ, ↥(⋃ j ∈ C, coreCircle (sphereTube T j))ᶜ) :=
    ⟨fun x => ⟨x, himage ▸ x.2⟩, continuous_subtype_val.subtype_mk _⟩
  have e : q = ι.comp (K.complementMap.comp q') :=
    ContinuousMap.ext fun z => Subtype.ext (hq z)
  exact e ▸ hn.comp ι

end IsOpenTubeFamily

/-- Every link has positively oriented tubes with any framings. -/
theorem exists_orientedTubes (L : Link) (f : Fin L.numComponents → ℤ) :
    ∃ T, L.HasTubeFramings T f ∧
      IsFramedLinkTubes (ManifoldOrientation.sphere 3) (sphereTube T) := by
  obtain ⟨v, hv, hf⟩ := SpatialFramedLink.exists_framingNumber_eq_apply L f
  obtain ⟨T₀, hT₀⟩ := (⟨L, v, hv⟩ : SpatialFramedLink).exists_hasTubeFramings
  obtain ⟨M, ψ, σ, g⟩ := hT₀.1.exists_isSurgeryGluing
  obtain ⟨T, _, hT, -, hl⟩ := g.exists_oriented hT₀
  exact ⟨T, ⟨hT.1, fun i => hf i ▸ hT.2 i⟩, hl⟩

variable {f : Fin L.numComponents → ℤ} (hT : L.HasTubeFramings T f)
  (hlk : ∀ i j (h : i ≠ j), L.linkingNumber h = 0)

include hT hlk

/-- In a link without linking, the core of a tube is null-homologous in the complement of any
other cores. -/
theorem HasTubeFramings.exists_null_off (C : Finset (Fin L.numComponents))
    {i : Fin L.numComponents} (hi : i ∉ C) :
    ∃ γ : C(Circle, ↥(⋃ j ∈ C, coreCircle (sphereTube T j))ᶜ),
      (∀ z, (γ z : SphereThree) = sphereTube T i (z, 0)) ∧ IsNullHomologousCurve γ := by
  let c : C(Circle, EuclideanSpace ℝ (Fin 3)) := ⟨fun z => onSolidTorus (T i) (z, 0),
    (continuous_onSolidTorus (hT.1.periodic i) (hT.1.smooth i).continuous).comp (by fun_prop)⟩
  have hne : ∀ z, toSphereThree (c z) ∈ (⋃ j ∈ C, coreCircle (sphereTube T j))ᶜ := fun z hm => by
    obtain ⟨j, hj, w, hw⟩ := mem_iUnion₂.1 hm
    exact hi ((hT.1.sphereTube_eq (i := i) (p := (z, 0)) hw.symm).1 ▸ hj)
  exact ⟨⟨fun z => ⟨_, hne z⟩, (continuous_toSphereThree.comp c.continuous).subtype_mk _⟩,
    fun z => rfl, hT.1.isNullHomologousCurve_of_linkingNumber C
      (fun j hj => L.areDisjointLoops fun e : i = j => hi (e ▸ hj))
      (fun j hj => hlk i j fun e => hi (e ▸ hj)) c
      (fun t => (onSolidTorus_tubeCover (hT.1.periodic i) (t, 0)).trans (hT.1.core i t)) _
      fun z => rfl⟩

/-- Positively oriented tubes about a link without linking form an algebraically split link, and
turned back by their framings they are Seifert framed. -/
theorem HasTubeFramings.isSplit_sphereTube
    (hl : IsFramedLinkTubes (ManifoldOrientation.sphere 3) (sphereTube T)) :
    IsAlgebraicallySplit (sphereTube T) ∧
      ∀ i, IsSeifertFramedTube (ManifoldOrientation.sphere 3) (coreCircle (sphereTube T i))
        fun p => sphereTube T i (p.1, p.2 * ((p.1 ^ (-f i) : Circle) : ℂ)) := by
  have hU : ∀ j, (⋃ l ∈ ({j} : Finset (Fin L.numComponents)), coreCircle (sphereTube T l))ᶜ =
      (coreCircle (sphereTube T j))ᶜ := fun j => by simp
  have key : ∀ {A B : Set SphereThree} (p : C(Circle, ↥A)) (q : C(Circle, ↥B)), A = B →
      (∀ z, (p z : SphereThree) = q z) → IsNullHomologousCurve p → IsNullHomologousCurve q := by
    rintro A _ p q rfl e hp
    rwa [show q = p from ContinuousMap.ext fun z => Subtype.ext (e z).symm]
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · obtain ⟨γ, hγ, hn⟩ := hT.exists_null_off hlk {j} (Finset.notMem_singleton.2 hij)
    let γ' : C(Circle, ↥(coreCircle (sphereTube T j))ᶜ) :=
      ⟨fun z => ⟨γ z, hU j ▸ (γ z).2⟩, (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
    exact ⟨γ', hγ, key γ γ' (hU j) (fun _ => rfl) hn⟩
  · have e : (fun p : Circle × ℂ => sphereTube T i (p.1, p.2 * ((p.1 ^ (-f i) : Circle) : ℂ))) =
        sphereTube T i ∘ discTwist (-f i) := funext fun p => by
      rw [Function.comp_apply, discTwist_apply, mul_comm]
    rw [e]
    have ht := (hl.tube i).comp_discTwist (-f i)
    refine ⟨ht, ?_⟩
    let c : C(Circle, EuclideanSpace ℝ (Fin 3)) :=
      ⟨fun z => onSolidTorus (T i) (z, ((z ^ (-f i) : Circle) : ℂ)),
        (continuous_onSolidTorus (hT.1.periodic i) (hT.1.smooth i).continuous).comp
          (continuous_id.prodMk (continuous_subtype_val.comp (continuous_id.zpow (-f i))))⟩
    have hq : ∀ z, sphereTube T i (discTwist (-f i) (z, 1)) = toSphereThree (c z) := fun z => by
      rw [discTwist_apply, mul_one]
      rfl
    let q : C(Circle, ↥(⋃ l ∈ ({i} : Finset (Fin L.numComponents)),
        coreCircle (sphereTube T l))ᶜ) :=
      ⟨fun z => ⟨ht.longitude z, (hU i).symm ▸ (ht.longitude z).2⟩,
        (continuous_subtype_val.comp ht.longitude.continuous).subtype_mk _⟩
    have hd : ∀ j ∈ ({i} : Finset (Fin L.numComponents)),
        AreDisjointLoops (fun t => T i (t, unitPoint (((-f i : ℤ) : ℝ) * t))) (L.curve j) :=
      fun j _ => hT.1.areDisjointLoops_turned i j _
    refine key q _ (hU i) (fun _ => rfl) (hT.1.isNullHomologousCurve_of_linkingNumber {i} hd
      (fun j hj => ?_) c (fun t => ?_) q hq)
    · obtain rfl := Finset.mem_singleton.1 hj
      obtain ⟨hd, hf⟩ := hT.2 j
      rw [hT.1.linkingNumber_turned j (hl.tube j) _ j _ hd.symm, linkingNumber_comm hd, hf,
        if_pos rfl, add_neg_cancel]
    · show onSolidTorus (T i) (Circle.exp (2 * π * t),
        ((Circle.exp (2 * π * t) ^ (-f i) : Circle) : ℂ)) = _
      rw [← onSolidTorus_tubeCover (hT.1.periodic i) (t, _), tubeCover, unitPoint,
        ← Circle.exp_zsmul, zsmul_eq_mul, mul_left_comm]

end Link

namespace SpatialFramedLink

open Link.IsOpenTubeFamily

variable {F : SpatialFramedLink}

/-- Integral surgery on a framed link with diagonal linking matrix is surgery on an algebraically
split framed link in the three-sphere, whose framings are the diagonal entries. -/
theorem exists_splitTubes {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : ManifoldOrientation (𝓡 3) M} (h : F.toLink.IsIntegralSurgery F.framingNumber o)
    {g : Fin F.numComponents → ℤ} (hg : F.linkingMatrix = Matrix.diagonal g) :
    ∃ τ : Fin F.numComponents → Circle × ℂ → SphereThree,
      IsFramedLinkTubes (ManifoldOrientation.sphere 3) τ ∧ IsAlgebraicallySplit τ ∧
      (∀ i, IsSeifertFramedTube (ManifoldOrientation.sphere 3) (coreCircle (τ i))
        fun p => τ i (p.1, p.2 * ((p.1 ^ (-g i) : Circle) : ℂ))) ∧
      IsFramedSurgery (ManifoldOrientation.sphere 3) o τ := by
  obtain ⟨T₀, ψ, σ₀, hT₀, g₀⟩ := h
  obtain ⟨T, σ, hT, gT, hl⟩ := g₀.exists_oriented hT₀
  obtain ⟨hs, hu⟩ := hT.isSplit_sphereTube (fun i j hij => by
    have h := congrFun (congrFun hg i) j
    rwa [linkingMatrix, dif_neg hij, Matrix.diagonal_apply_ne _ hij] at h) hl
  have hgi : ∀ i, F.framingNumber i = g i := fun i => by
    have h := congrFun (congrFun hg i) i
    rwa [linkingMatrix, dif_pos rfl, Matrix.diagonal_apply_eq] at h
  exact ⟨_, hl, hs, fun i => hgi i ▸ hu i, gT.isFramedSurgery hl⟩

end SpatialFramedLink

end Canon

end
