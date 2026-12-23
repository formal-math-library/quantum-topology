/-
The invariant of a closed oriented 3-manifold with a coloured framed link.
-/
import Canon.Bridge.Proofs.Surgery.AlongSpace
import Canon.Bridge.Proofs.TensorCat.RibbonFusion
import Canon.Bridge.Proofs.WRT.LinkTracePresentation
import Canon.Lemmas.Inertia.ToQuadraticForm
import Canon.Lemmas.Kirby.TraceManifold
import Canon.Lemmas.Links3.Proofs.ReshetikhinTuraev.ColourEvaluation
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Pair.PairInvariance

/-!
# Closed 3-manifolds with coloured framed links

The proofs give a closed oriented 3-manifold with framed loops, each with a combination of simple
objects, a number through a surgery link in space.  For the radii of a tube this is the official
invariant of the manifold with the framed link given by the tube, in the dual colours.

## Main results

* `Published3.Links.ColouredLink.hasPairValue_of_isColouredLinkValue`: the official invariant is a
  value in the sense of the proofs.
* `Published3.Links.ColouredLink.hasPairValue_iff`: the two agree when the Gauss sums are not zero.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set
open Canon (SimpleClass SpatialFramedLink HasScalarEnd_o RibbonCategory IsFusionCategory
  ClosedOrientedManifold gaussSum gaussSumInv)
open Canon.GrothendieckRing (dualClass)
open HandleCalculus (HasPairValue)
open TensorCat (otherTwist otherSimpleClassEquiv)
open scoped Manifold ContDiff

namespace Published3.Links.ColouredLink

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C] [Fintype (SimpleClass C)]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]

omit [IsAlgClosed k] in
/-- The normalisation by the two unknots is the factor of a link in space with the same linking
matrix. -/
private theorem stabilisedEvaluation_eq {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {F₀ : SpatialFramedLink} (e : Fin m ≃ Fin F₀.numComponents)
    (hmat : L.toLink.linkingMatrix L.framing = F₀.linkingMatrix.submatrix e e) (Z : k) :
    ReshetikhinTuraev.stabilisedEvaluation k (otherTwist C) L Z =
      Z / Canon.RibbonValue.surgeryFactor k C F₀ := by
  have hP : TensorCat.IsPremodular k (otherTwist C) :=
    ⟨TensorCat.IsFusion.of_otherFusionCategory k C, TensorCat.isRibbon_otherTwist C⟩
  have hp := TensorCat.otherGaussSum_eq k (TensorCat.isRibbon_otherTwist C) hP
  have hn := TensorCat.otherGaussSumInv_eq k (TensorCat.isRibbon_otherTwist C) hP
  rw [TensorCat.toOtherRibbonCategory_otherTwist] at hp hn
  obtain ⟨h1, h2⟩ := Matrix.posInertia_eq_sigPos_toQuadraticForm
    (F₀.linkingMatrix.map (Int.cast : ℤ → ℝ)) (F₀.isSymm_linkingMatrix.map _)
  rw [ReshetikhinTuraev.stabilisedEvaluation, hmat, ← Matrix.submatrix_map,
    Matrix.posInertia_submatrix_equiv, Matrix.negInertia_submatrix_equiv, ← hp, ← hn]
  exact congrArg₂ (fun a b => Z / (gaussSum k C ^ a * gaussSumInv k C ^ b)) h1 h2

/-- The first components of a link have the linking matrix of the tube in space around them. -/
private theorem linkingMatrix_sublink {m l : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + l)}
    {Ks : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + l)} (S : Knot.Tube Ks)
    (hiso : L.toLink.IsotopicB Ks.toSphere)
    (hfr : ∀ i, (S.corePair i).linkingNumber 0 1 = L.framing i) :
    (L.toLink.sublink (Fin.castAddEmb l)).linkingMatrix (fun i => L.framing (i.castAdd l)) =
      (S.sublink (Fin.castAddEmb l)).toSpatial.linkingMatrix := by
  have hnum := (S.sublink (Fin.castAddEmb l)).framingNumber_toSpatial
  have hs : (L.toLink.sublink (Fin.castAddEmb l)).IsotopicB
      (Knot.Link.ofPeriodOne (S.sublink (Fin.castAddEmb l)).toSpatial.toLink
        (Equiv.refl (Fin m))).toSphere := by
    rw [show Knot.Link.ofPeriodOne (S.sublink (Fin.castAddEmb l)).toSpatial.toLink
      (Equiv.refl (Fin m)) = Ks.sublink (Fin.castAddEmb l) from Knot.Link.ofPeriodOne_toPeriodOne _]
    exact hiso.sublink _
  refine Eq.trans ?_ ((Knot.Link.linkingMatrix_toSphere_ofPeriodOne
    (S.sublink (Fin.castAddEmb l)).toSpatial (Equiv.refl (Fin m))).trans
      (Matrix.submatrix_id_id _))
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp only [Knot.Link.linkingMatrix, Matrix.of_apply]
    simp only [if_true]
    exact (hfr _).symm.trans (hnum i).symm
  · simp only [Knot.Link.linkingMatrix, Matrix.of_apply, if_neg hij]
    exact hs.sphereLinkingNumber_eq i j

variable {Y : ClosedOrientedManifold 3} {l : ℕ} {K : Knot.Link (𝓡 3) Y.carrier l}
  {TK : Knot.Tube K} {x : Fin l → TensorCat.SimpleClass C → k} {z : k}

/-- The official invariant is a value in the sense of the proofs. -/
theorem hasPairValue_of_isColouredLinkValue
    (h : Published3.ReshetikhinTuraev.IsColouredLinkValue k (otherTwist C)
      (Manifold.Orientation.ofOther Y.orientation) TK x z) :
    HasPairValue Y TK.radiusBand (fun j s => x j (otherSimpleClassEquiv (dualClass k s))) z := by
  obtain ⟨m, L, T, g, F, hex, hlk, hTK, hF, rfl⟩ := h
  obtain ⟨hlk', ⟨h, hg⟩, hsm, hor⟩ := hex
  have hb := Kirby.Trace.connectedSpace_boundary_attachingMap (T.sublink (Fin.castAddEmb l))
  have : ConnectedSpace Y.carrier := h.symm.surjective.connectedSpace h.symm.continuous
  have : SecondCountableTopology Y.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y.carrier
  obtain ⟨Ks, hiso⟩ := L.toLink.exists_isotopic_toSphere
  have hal : WRT.IsSurgeryAlong (T.sublink (Fin.castAddEmb l))
      (Manifold.Orientation.ofOther Y.orientation) g := ⟨h, hg, hsm, hor⟩
  obtain ⟨S, ψ, σ, hS, hglu, hband⟩ := hal.exists_spaceGluing hTK hiso
  have hfr : ∀ i, (S.corePair i).linkingNumber 0 1 = L.framing i := fun i => by
    refine (hS i).trans ?_
    induction i using Fin.addCases with
    | left i => exact hlk' i
    | right j => exact hlk j
  rw [Manifold.Orientation.toOther_ofOther] at hglu
  refine ⟨(S.sublink (Fin.castAddEmb l)).toSpatial, (S.sublink (Fin.natAddEmb m)).toSpatial,
    Equiv.refl (Fin l), ⟨?_, (S.sublink (Fin.castAddEmb l)).toPeriodOne, ψ, σ, ?_, hglu, ?_⟩, ?_⟩
  · refine disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨j, u, hu⟩ := Canon.FramedLink.mem_image.1 hy
    obtain ⟨i, v, hv⟩ := Canon.FramedLink.mem_image.1 hy'
    exact isApart_sublink S j i u v (hu.trans hv.symm)
  · exact ((S.sublink (Fin.castAddEmb l)).hasTubeFramings_toPeriodOne_iff _).2 fun i =>
      ((S.sublink (Fin.castAddEmb l)).framingNumber_toSpatial i).symm
  · exact fun j t => (congrArg _ (congrFun ((S.sublink
      (Fin.natAddEmb m)).radiusBand_eq_toSpatial j) t).symm).trans (hband j t).symm
  · have hv := stabilisedEvaluation_eq (C := C)
      (L := ⟨L.toLink.sublink (Fin.castAddEmb l), fun i => L.framing (i.castAdd l)⟩)
      (F₀ := (S.sublink (Fin.castAddEmb l)).toSpatial) (Equiv.refl (Fin m))
      ((linkingMatrix_sublink S hiso hfr).trans (Matrix.submatrix_id_id _).symm) F
    refine hv.trans (congrArg (· / _) ((isColourEvaluation_iff.1 hF).trans
      ((linkSum_eq_pairSum S hiso hfr x).trans ?_)))
    exact congrFun (congrArg (fun i => @HandleCalculus.pairSum k _ C _ _ _ _ _ _ _ _ i _ _)
      (Subsingleton.elim _ _)) _

/-- A manifold with a value in the sense of the proofs has an official invariant. -/
private theorem exists_isColouredLinkValue {W : Fin l → SimpleClass C → k}
    (h : HasPairValue Y TK.radiusBand W z) :
    ∃ z', Published3.ReshetikhinTuraev.IsColouredLinkValue k (otherTwist C)
      (Manifold.Orientation.ofOther Y.orientation) TK x z' := by
  obtain ⟨F, K', e, ⟨hdisj, τ, ψ, σ, -, g, hT⟩, -⟩ := h
  obtain ⟨m, L, T, f, ⟨h, hg, hsm, hor⟩, hf⟩ := WRT.exists_isSurgeryAlong_carrying g TK
      fun j t => by
    refine ⟨(K'.toFramedLink.band (e j) ((2 * Real.pi)⁻¹ * t)).proj, fun hm => disjoint_left.1 hdisj
      (K'.toFramedLink.proj_band_mem_image _ _) (F.toFramedLink_image_eq.symm ▸ hm), ?_⟩
    refine (congrArg Bundle.TotalSpace.proj (hT j _)).trans ((TK.core j _).trans ?_)
    rw [mul_inv_cancel_left₀ (by positivity)]
  exact ⟨_, m, ⟨L, fun i => (T.corePair i).sphereLinkingNumber 0 1⟩, T, f, _,
    ⟨fun _ => rfl, ⟨h, hg⟩, hsm, hor⟩, fun _ => rfl, hf, isColourEvaluation_iff.2 rfl, rfl⟩

/-- **The value of a closed oriented 3-manifold with a coloured framed link** in the sense of the
proofs, the loops being the radii of a tube, is the official invariant in the dual colours. -/
theorem hasPairValue_iff (hp : gaussSum k C ≠ 0) (hq : gaussSumInv k C ≠ 0) :
    HasPairValue Y TK.radiusBand (fun j s => x j (otherSimpleClassEquiv (dualClass k s))) z ↔
      Published3.ReshetikhinTuraev.IsColouredLinkValue k (otherTwist C)
        (Manifold.Orientation.ofOther Y.orientation) TK x z := by
  refine ⟨fun h => ?_, hasPairValue_of_isColouredLinkValue⟩
  obtain ⟨z', hz⟩ := exists_isColouredLinkValue (x := x) h
  exact h.eq hp hq (hasPairValue_of_isColouredLinkValue hz) ▸ hz

end Published3.Links.ColouredLink

end
