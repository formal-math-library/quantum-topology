/-
Differences of Euler structures of the result of a surgery, for the provider of the torsor.
-/
import Canon.Bridge.Proofs.EulerStructure.CopyQuotient
import Canon.Bridge.Proofs.Export.CGP.TubeSign
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.Surgery.Tube
import Canon.Lemmas.EulerStructure.CanonicalModelChange
import Canon.Lemmas.EulerStructure.DifferenceClass.Proofs.Localisation
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.ClosedModel
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.LinkPieceReading
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.PieceLinking
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.SmoothAdapted
import Canon.Lemmas.SingularHomology.LoopClassCongr

/-!
# Differences of Euler structures of the result of a surgery

For a bijection `δ` of the Euler structures with first homology as in
`SmoothEulerStructure.exists_torsor_halfSpace`, differences are local, lie in the image of every
open piece which carries the change of the field, and are combinations of the meridians with the
halved differences of the charges.  The classes of the piece of the link go to the combinations of
the meridians with their linking numbers.

## Main results

* `SeibergWitten.TorsionSide.exists_isMeridianLoop_toSphere`: meridians of a positive tube.
* `SeibergWitten.TorsionSide.sub_eq_sub_of_eqOn_fundamental`: differences are local.
* `SeibergWitten.TorsionSide.exists_sub_eq_map_of_eqOn`: differences on an open piece.
* `SeibergWitten.TorsionSide.congr_map_linkPiece_eq_sum`: the classes of the piece.
* `SeibergWitten.TorsionSide.exists_sub_eq_sum_of_hasCharge`: differences from charges.
-/

universe u

open Set Function Knot AlgebraicTopology SingularHomology SpinorCocycle
open Topology Topology.CWComplex
open scoped Manifold ContDiff Topology
open Metric (sphere)

noncomputable section

private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev o3 : Manifold.Orientation (𝓡 3) S3 := Manifold.sphereOrientation 3

namespace SeibergWitten.TorsionSide

/-- **Meridians of a positive tube.**  The circle of a disc of a tube of period one which respects
the orientation of the sphere is a positive meridian. -/
theorem exists_isMeridianLoop_toSphere {F : Canon.Link}
    {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (h : F.IsOpenTubeFamily τ)
    (hT : (Tube.ofPeriodOne h (Equiv.refl _)).toSphere.PreservesOrientation o3)
    (i : Fin F.numComponents) :
    ∃ γ : C(Circle, ↥F.imageᶜ),
      Canon.IsMeridianLoop (Canon.standardOrientation 3) F.image (F.curve i) univ γ ∧
      ∀ z : Circle, Canon.toSphereThree (γ z) =
        (Tube.ofPeriodOne h (Equiv.refl _)).toSphere i (0, (z : ℂ)) := by
  have hs : Canon.tubeSign (τ i) = 1 :=
    Export.tubeSign_eq_one_of_stereoInv_eq (j := i) hT h le_rfl fun t z => by
      show Knot.stereoInv (τ i (t, z)) =
        Knot.stereoInv (τ i ((2 * Real.pi)⁻¹ * (2 * Real.pi * t), Knot.radialShrink 0 z))
      rw [inv_mul_cancel_left₀ (by positivity)]
      simp [Knot.radialShrink]
  obtain ⟨γ, hγ, hγτ⟩ := h.exists_isMeridianLoop_tubeSign i
  refine ⟨γ, hγ, fun z => ?_⟩
  show Canon.toSphereThree (γ z : EuclideanSpace ℝ (Fin 3)) =
    Knot.stereoInv (τ i ((2 * Real.pi)⁻¹ * 0, (z : ℂ)))
  rw [hγτ, hs, one_mul, mul_zero, Knot.toSphereThree_eq_stereoInv]

section Local

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {M : Type u} [TopologicalSpace M] {Φ : N ≃ₜ M} {o : Manifold.Orientation (𝓡 3) N}
  {ζ : singularChain N 3} (hζ : Manifold.IsFundamentalCycle o ζ)
  {D : SmoothEulerStructure (𝓡 3) N → ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)} {m : ℤ}
  (hm : Bijective (fun h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M) => m • h))
  (hD : ∀ (v v' : ∀ x : N, TangentSpace (𝓡 3) x)
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
    (hv' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v')
    (w : (singularChainComplexB ℤ M).cycles 1),
    ((singularChainComplexB ℤ M).iCycles 1).hom w = singularChainTransfer Φ 1
      (capChain 1 2 3 (cochain (fieldMap he v hv)) ζ -
        capChain 1 2 3 (cochain (fieldMap he v' hv')) ζ) →
    ((singularChainComplexB ℤ M).homologyπ 1).hom w =
      m • (D (SmoothEulerStructure.mk v hv) - D (SmoothEulerStructure.mk v' hv')))

include hζ hm hD

/-- **Differences are local.**  If two fields agree outside a closed part of an open set, as do
two others, and the first two agree with the others on the open set, the differences agree. -/
theorem sub_eq_sub_of_eqOn_fundamental (W K : Set N) (hW : IsOpen W) (hK : IsClosed K)
    (hKW : K ⊆ W) {a a' b b' : (q : N) → TangentSpace (𝓡 3) q}
    (ha : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) a)
    (ha' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) a')
    (hb : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) b)
    (hb' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) b')
    (heq : ∀ q ∉ K, a q = a' q) (heq' : ∀ q ∉ K, b q = b' q) (hab : EqOn a b W)
    (hab' : EqOn a' b' W) :
    D (SmoothEulerStructure.mk a ha) - D (SmoothEulerStructure.mk a' ha') =
      D (SmoothEulerStructure.mk b hb) - D (SmoothEulerStructure.mk b' hb') :=
  SmoothEulerStructure.sub_eq_sub_of_eqOn hζ.boundary_eq_zero hm hD hW hK hKW heq heq' hab hab'

/-- **Differences on an open piece.**  Two fields which agree outside a closed set in the image of
an open piece differ by the image of a class of the piece. -/
theorem exists_sub_eq_map_of_eqOn [T2Space N] [CompactSpace N] {Y : Type} [TopologicalSpace Y]
    (f : C(Y, N)) (hf : IsOpenEmbedding f) (K : Set N) (hK : IsClosed K) (hKf : K ⊆ range f)
    {a a' : (q : N) → TangentSpace (𝓡 3) q}
    (ha : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) a)
    (ha' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) a')
    (heq : ∀ q ∉ K, a q = a' q) :
    ∃ c : integralH1 Y, D (SmoothEulerStructure.mk a ha) - D (SmoothEulerStructure.mk a' ha') =
      (singularHomologyCongr ℤ Φ 1).toLinearMap.toAddMonoidHom (integralH1.map f c) := by
  have hfin := Manifold.finite_homology_one_of_compact (𝓡 3) (M := N)
  have : AddGroup.FG (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) := by
    have : AddGroup.FG (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) :=
      Module.Finite.iff_addGroup_fg.1 (by
        convert hfin using 1
        exact Subsingleton.elim _ _)
    let J : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) →+
        (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) :=
      (singularHomologyCongr ℤ Φ 1).toLinearMap.toAddMonoidHom
    exact AddGroup.fg_of_surjective (f := J) (singularHomologyCongr ℤ Φ 1).surjective
  obtain ⟨g, hg⟩ := SmoothEulerStructure.sub_mem_range_of_eqOn hζ.boundary_eq_zero hm hD
    hf.isOpen_range hK hKf
    (hv := ha) (hv' := ha') heq
  let h : Y ≃ₜ ↥(range f) := hf.isEmbedding.toHomeomorph
  refine ⟨integralH1.map (h.symm : C(↥(range f), Y)) g, hg.symm.trans ?_⟩
  show singularHomologyCongr ℤ Φ 1 (integralH1.map _ g) = singularHomologyCongr ℤ Φ 1 _
  rw [← integralH1.map_comp_apply]
  refine congrArg (fun k => singularHomologyCongr ℤ Φ 1 (integralH1.map k g))
    (ContinuousMap.ext fun q => ?_)
  exact (congrArg Subtype.val (h.apply_symm_apply q)).symm

end Local

section Charges

variable {X : Type} [TopologicalSpace X] {M : Type u} [TopologicalSpace M] (h : X ≃ₜ M)
  {F : Canon.Link} {K : Link (𝓡 3) S3 F.numComponents} (T : Tube K)
  {γ : Fin F.numComponents → C(Circle, X)} {ψ : Canon.SphereThree → X}
  (hγ : ∀ i (z : Circle), γ i z = ψ (T i (0, (z : ℂ))))
  {μ : Fin F.numComponents → ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
  (hμ : ∀ i, singularHomologyCongr ℤ h 1 (integralH1.map (γ i) integralH1.circleGenerator) = μ i)
  {π : (linkPiece T o3).H →+ Fin F.numComponents → ℤ}
  (hπ : ∀ i, π (T.pieceMeridian i) = Pi.single i 1)

include hγ hμ hπ

/-- **The classes of the piece in the manifold** are the combinations of the meridians with their
coordinates. -/
theorem congr_map_linkPiece_eq_sum (j : C((linkPiece T o3).carrier, X))
    (hj : ∀ x : K.complement, j x = ψ x.1) (x : integralH1 (linkPiece T o3).carrier) :
    (singularHomologyCongr ℤ h 1).toLinearMap.toAddMonoidHom (integralH1.map j x) =
      ∑ i, π ((linkPiece T o3).classMap x) i • μ i := by
  refine (linkPiece_h1_apply_eq_sum hπ
    ((singularHomologyCongr ℤ h 1).toLinearMap.toAddMonoidHom.comp
      (integralH1.map j).toAddMonoidHom) x).trans (Finset.sum_congr rfl fun i _ => ?_)
  refine congrArg _ (Eq.trans ?_ (hμ i))
  show singularHomologyCongr ℤ h 1 (integralH1.map j (pieceMeridianH1 T i)) = _
  rw [pieceMeridianH1, ← integralH1.map_comp_apply, ← integralH1.map_comp_apply]
  refine congrArg (fun k => singularHomologyCongr ℤ h 1 (integralH1.map k _))
    (ContinuousMap.ext fun z => ?_)
  refine (hj _).trans (Eq.trans (congrArg ψ ?_) (hγ i z).symm)
  show punctMap T i (((1 : Circle), z), 0) = T i (0, (z : ℂ))
  simp [punctMap]

/-- **The class of every meridian.** -/
theorem eq_loopClass_of_isMeridianLoop
    (hψ : Continuous fun x : K.complement => ψ x.1)
    (hK : ∀ i t, K i t = Canon.toSphereThree (F.curve i ((2 * Real.pi)⁻¹ * t)))
    (hmer : ∀ i, ∃ δ : C(Circle, ↥F.imageᶜ),
      Canon.IsMeridianLoop (Canon.standardOrientation 3) F.image (F.curve i) univ δ ∧
      ∀ z : Circle, Canon.toSphereThree (δ z) = T i (0, (z : ℂ)))
    (i : Fin F.numComponents) {δ : C(Circle, ↥F.imageᶜ)} {δ' : C(Circle, X)}
    (hδ : Canon.IsMeridianLoop (Canon.standardOrientation 3) F.image (F.curve i) univ δ)
    (hδ' : ∀ z, δ' z = ψ (Canon.toSphereThree (δ z))) :
    μ i = Hurewicz.loopClass (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ) _ (Additive.ofMul
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (FundamentalGroup.circleLoop ((h : C(X, M)).comp δ'))))) := by
  classical
  have hmem : ∀ z, Canon.toSphereThree (δ z) ∈ K.complement := fun z => by
    refine (K.mem_complement _).2 fun j t e => (δ z).2 ?_
    rw [hK] at e
    exact mem_iUnion.2 ⟨j, _, Canon.toSphereThree_injective e⟩
  let δ₀ : C(Circle, (linkPiece T o3).carrier) :=
    ⟨fun z => ⟨Canon.toSphereThree (δ z), hmem z⟩, (Canon.continuous_toSphereThree.comp
      (continuous_subtype_val.comp δ.continuous)).subtype_mk _⟩
  have hj := congr_map_linkPiece_eq_sum h T hγ hμ hπ ⟨fun x : K.complement => ψ x.1, hψ⟩
    (fun _ => rfl) (integralH1.map δ₀ integralH1.circleGenerator)
  -- the simplex of one turn
  let s : C(stdSimplex ℝ (Fin 2), (linkPiece T o3).carrier) :=
    ⟨fun q => δ₀ (Circle.exp (2 * Real.pi * q.1 1)), δ₀.continuous.comp
      (Circle.exp.continuous.comp
        (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)))⟩
  have hs : s (stdSimplex.vertex 1) = s (stdSimplex.vertex 0) := by
    refine congrArg δ₀ ?_
    simp
  have hcls : integralH1.map δ₀ integralH1.circleGenerator = cycleClass ℤ
      (singularChainComplexB ℤ (linkPiece T o3).carrier) 1
      (singularChainComplexB.ofSimplex ℤ 1 s) := by
    rw [integralH1.map_circleGenerator, cycleClass_ofSimplex_one ℤ s hs]
    have key : ∀ {a b : (linkPiece T o3).carrier} (p : Path a a) (q : Path b b),
        (∀ t, p t = q t) →
        Hurewicz.loopClass (coeffEquiv.{0} ℤ) a
            (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) =
          Hurewicz.loopClass (coeffEquiv.{0} ℤ) b
            (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))) := by
      intro a b p q hpq
      obtain rfl : a = b := p.source.symm.trans ((hpq 0).trans q.source)
      rw [Path.ext (funext hpq)]
    refine key (FundamentalGroup.circleLoop δ₀) _ fun t => ?_
    show δ₀ _ = δ₀ _
    congr 3
  have hπs : ∀ j, π ((linkPiece T o3).classMap
      (integralH1.map δ₀ integralH1.circleGenerator)) j = if j = i then 1 else 0 := fun j => by
    rw [hcls, linkPiece_hom_loop_eq_linkingNumber T hK hmer π hπ
      (fun t => (δ (Circle.exp (2 * Real.pi * t)) : EuclideanSpace ℝ (Fin 3)))
      (F.areDisjointLoops_of_isMeridianLoop hδ) s (fun q => rfl) j]
    exact Canon.Link.linkingNumber_isMeridianLoop hδ j _
  simp only [hπs, ite_smul, one_zsmul, zero_zsmul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at hj
  refine hj.symm.trans ?_
  refine Eq.trans (congrArg (singularHomologyCongr ℤ h 1) ?_)
    (singularHomologyCongr_map_circleGenerator h δ')
  let δ₁ : C(Circle, ↥K.complement) := δ₀
  let ψ₁ : C(↥K.complement, X) := ⟨fun x => ψ x.1, hψ⟩
  show integralH1.map ψ₁ (integralH1.map δ₁ integralH1.circleGenerator) = _
  rw [← integralH1.map_comp_apply,
    show ψ₁.comp δ₁ = δ' from ContinuousMap.ext fun z => (hδ' z).symm]

end Charges

/-- **Differences from charges.**  If every structure `S` is canonical for the translate by `δ S`
of one combinatorial structure, two fields on the model with charges `k₁` and `k₂` of a surgery
have `k₁ = k₂ + 2 m` and differ by the combination of the meridians with the coefficients `m`. -/
theorem exists_sub_eq_sum_of_hasCharge {M : Type u} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [BoundarylessManifold (𝓡∂ 3) M] {T : TriangulationB M}
    [CWComplex (univ : Set M)] [CWComplex.Finite (univ : Set M)] {e₀ : EulerStructure M}
    {δ : SmoothEulerStructure (𝓡∂ 3) M ≃ ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
    (hcan : ∀ S, SmoothEulerStructure.IsCanonical (𝓡∂ 3) T (δ S +ᵥ e₀) S)
    (X : Canon.ClosedOrientedManifold 3) [ConnectedSpace X.carrier]
    (e : X.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ M)
    {Ψ : SmoothEulerStructure (𝓡∂ 3) M ≃ SmoothEulerStructure (𝓡 3) X.carrier}
    (hΨ : ∀ v (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) v),
      Ψ (SmoothEulerStructure.mk v hv) = SmoothEulerStructure.mk _
        (SmoothEulerStructure.IsRelativeVectorField.pullback_diffeomorph (F := e) hv))
    (L : Canon.SpatialFramedLink)
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {ψ : Canon.SphereThree → X.carrier} {σ : Fin L.numComponents → ℝ × ℂ → X.carrier}
    (hg : L.toLink.IsSurgeryGluing X.orientation τ ψ σ)
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (hT : (Tube.ofPeriodOne hg.tubes (Equiv.refl _)).toSphere.PreservesOrientation o3)
    {γ : Fin L.numComponents → C(Circle, X.carrier)}
    (hγ : ∀ i (z : Circle),
      γ i z = ψ ((Tube.ofPeriodOne hg.tubes (Equiv.refl _)).toSphere i (0, (z : ℂ))))
    {μ : Fin L.numComponents → ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
    (hμ : ∀ i, singularHomologyCongr ℤ e.toHomeomorph 1
      (integralH1.map (γ i) integralH1.circleGenerator) = μ i)
    (G₁ G₂ : Canon.NonsingularVectorField 3 X.carrier) (k₁ k₂ : Fin L.numComponents → ℤ)
    (hk₁ : L.toLink.HasCharge X.orientation τ ψ σ G₁ k₁)
    (hk₂ : L.toLink.HasCharge X.orientation τ ψ σ G₂ k₂) :
    ∃ m : Fin L.numComponents → ℤ, (∀ j, k₁ j = k₂ j + 2 * m j) ∧
      δ (Ψ.symm (SmoothEulerStructure.mk G₁.toFun (isRelativeVectorField_nonsingular G₁))) -
        δ (Ψ.symm (SmoothEulerStructure.mk G₂.toFun (isRelativeVectorField_nonsingular G₂))) =
          ∑ j, m j • μ j := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M :=
    inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Manifold.OverEuclidean 3 M))
  have : IsManifold (𝓡 3) ∞ M :=
    inferInstanceAs (IsManifold (𝓡 3) ∞ (Manifold.OverEuclidean 3 M))
  have h₁ : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  let d : M ≃ₘ^∞⟮𝓡∂ 3, 𝓡 3⟯ M := Manifold.OverEuclidean.diffeomorph 3 M ∞
  have h : ContMDiff (𝓡∂ 3) (𝓡 3) 1 (id : M → M) := d.contMDiff.of_le (by simp)
  have h' : ContMDiff (𝓡 3) (𝓡∂ 3) 1 (id : M → M) := d.symm.contMDiff.of_le (by simp)
  let e₁ : X.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M := e.trans d
  -- the meridians
  obtain ⟨π, hπ⟩ := (Tube.ofPeriodOne hg.tubes (Equiv.refl _)).toSphere.exists_hom_pieceMeridian
    fun i => (Pi.single i 1 : Fin L.numComponents → ℤ)
  have hK : ∀ i t, (Link.ofPeriodOne L.toLink (Equiv.refl _)).toSphere i t =
      Canon.toSphereThree (L.curve i ((2 * Real.pi)⁻¹ * t)) := fun i t => by
    rw [Knot.toSphereThree_eq_stereoInv]
    rfl
  have hψ : Continuous fun x : (Link.ofPeriodOne L.toLink (Equiv.refl _)).toSphere.complement =>
      ψ x.1 := continuous_iff_continuousAt.2 fun x =>
    (hg.exterior_localDiffeomorph _ fun hx => by
      obtain ⟨y, hy, hxy⟩ := hx
      obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hy
      refine ((Link.ofPeriodOne L.toLink (Equiv.refl _)).toSphere.mem_complement _).1 x.2 j
        (2 * Real.pi * t) ?_
      rw [hK, inv_mul_cancel_left₀ (by positivity), hxy]).contMDiffAt.continuousAt.comp
        continuous_subtype_val.continuousAt
  have hμ' := fun i (ε : C(Circle, ↥L.toLink.imageᶜ)) (ε' : C(Circle, X.carrier))
      (hε : Canon.IsMeridianLoop (Canon.standardOrientation 3) L.toLink.image (L.curve i)
        Set.univ ε) (hε' : ∀ z, ε' z = ψ (Canon.toSphereThree (ε z))) =>
    eq_loopClass_of_isMeridianLoop e.toHomeomorph _ hγ hμ hπ hψ hK
      (exists_isMeridianLoop_toSphere hg.tubes hT) i hε hε'
  -- the fields over the half space
  have hread : ∀ G : Canon.NonsingularVectorField 3 X.carrier,
      ∃ (v : ∀ x : M, TangentSpace (𝓡∂ 3) x)
        (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) v),
        SmoothEulerStructure.mk v hv = Ψ.symm (SmoothEulerStructure.mk G.toFun
          (isRelativeVectorField_nonsingular G)) ∧
        SmoothEulerStructure.pullField e₁ _ (hv.changeModel h h') = G := fun G => by
    have hv := SmoothEulerStructure.IsRelativeVectorField.pullback_diffeomorph (F := e.symm)
      (isRelativeVectorField_nonsingular G)
    have hcancel : ∀ x : X.carrier, (mfderiv (𝓡∂ 3) (𝓡 3) e.symm (e x)
        (mfderiv (𝓡 3) (𝓡∂ 3) e (e.symm (e x)) (G.toFun (e.symm (e x)))) :
          EuclideanSpace ℝ (Fin 3)) = G.toFun x :=
      fun x => SmoothEulerStructure.pullback_diffeomorph_cancel e.symm G.toFun x
    refine ⟨_, hv, ?_, ?_⟩
    · refine (Equiv.eq_symm_apply _).2 ((hΨ _ hv).trans ?_)
      congr 1
      funext x
      exact hcancel x
    · obtain ⟨f, hfc, hf0⟩ := G
      simp only [SmoothEulerStructure.pullField]
      congr 1
      funext x
      refine Eq.trans ?_ (hcancel x)
      exact (DFunLike.congr_fun (mfderiv_comp (e x) (e₁.symm.mdifferentiable (by simp) (e x))
        (h.mdifferentiableAt one_ne_zero (x := e x))) _).symm
  obtain ⟨v₁, hv₁, hS₁, hG₁⟩ := hread G₁
  obtain ⟨v₂, hv₂, hS₂, hG₂⟩ := hread G₂
  obtain ⟨m, hm, heq⟩ := SmoothEulerStructure.IsCanonical.exists_vadd_eq_of_hasCharge
    (SmoothEulerStructure.IsCanonical.changeModel (hv := hv₁) h h' (hcan _))
    (SmoothEulerStructure.IsCanonical.changeModel (hv := hv₂) h h' (hcan _)) X e₁ L τ ψ σ hτ
    _ _ rfl _ _ rfl (hG₁.symm ▸ hk₁) (hG₂.symm ▸ hk₂) μ hμ'
  refine ⟨m, hm, ?_⟩
  rw [← hS₁, ← hS₂, sub_eq_iff_eq_add]
  refine (EulerStructure.existsUnique_vadd_eq e₀ _).unique rfl ?_
  rw [add_vadd]
  exact heq.symm

end SeibergWitten.TorsionSide

end
