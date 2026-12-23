import Canon.ClassicalLanglands.Picard.Degree
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.StepLabelSums
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ReducedChains
import Canon.Lemmas.MainEquivalence.Parabolic.DetectedPoles

/-!
# Poles of chains with a lift of their last bundle

The first bundle of a chain on the curve by which one colour acts is a modification of the last one.
The orders of its poles at the points of the colour are seen after injective changes of parameters.
If the chain comes from one of the first group, then the degrees of both bundles differ by a number.

## Main definitions

* `MainEquivalence.firstBundle`: the first bundle of a chain with a lift of its last one.
* `MainEquivalence.ChainPolesLE`: bounds for its poles.
* `MainEquivalence.LiftsWithDegree`: chains that lift to one whose bundles have given degrees.

## Main results

* `MainEquivalence.ChainPolesLE.of_injective`: injective changes of parameters.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  LanglandsTheory.Hecke SatakeTheory.Tori

namespace MainEquivalence

/-- The sources of inverse images of a modification. -/
theorem nonempty_hom_of_isPush {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    [IsSeparated X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {I : Type u} [Fintype I]
    {R A B : Type u} [CommRing R] [Algebra k R] [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] {x : I → (testScheme (.of k R) ⟶ X)}
    {P : SchemeTorsor G (MonoidalCategoryStruct.tensorObj X (testScheme (.of k R)))}
    {M : Modification A x P} {M' : Modification B x P} {g : A →ₐ[k] B} (h : M.IsPush g M') :
    Nonempty ((⟨.of k A, M.source⟩ : BunPoint X G) ⟶ ⟨.of k B, M'.source⟩) :=
  let ⟨_, t, _⟩ := h
  ⟨{ map := CommAlgCat.ofHom g, torsor := t }⟩

section Chains

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ))} {ρ : ModuleOperation.{u + 1}}

/-- The slices of a map of chains. -/
theorem outerSlice_naturality {σ : ModuleOperation.{u + 1}} {o : ρ ⟶ σ}
    {a b : (curveLifts i o).obj} (n : a ⟶ b) : (outerSlice a).2 ≫
      (curveTransport X (hopfGroup k H₂) o).map ((toRootedTarget o).map n.fst).fst =
        (forgetCurveRoots L₂ σ).map ((curveFibreMap i σ).map n.snd) ≫ (outerSlice b).2 := by
  have h₁ : (rootedCurveTransport L₂ o).map n.fst ≫ b.iso.hom =
    a.iso.hom ≫ (curveFibreMap i σ).map n.snd := n.w
  have h₂ : a.iso.inv ≫ (rootedCurveTransport L₂ o).map n.fst =
      (curveFibreMap i σ).map n.snd ≫ b.iso.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, h₁]
  have h₃ := (Iso.inv_comp_eq ((toRootedTarget o).obj a.fst).iso).2
    ((Iso.eq_comp_inv ((toRootedTarget o).obj b.fst).iso).2
      ((toRootedTarget o).map n.fst).w |>.trans (Category.assoc _ _ _))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₃).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (· ≫ _) ?_
  exact ((forgetCurveRoots L₂ σ).map_comp _ _).symm.trans
    ((congrArg (forgetCurveRoots L₂ σ).map h₂).trans ((forgetCurveRoots L₂ σ).map_comp _ _))

/-- The first and the last bundle of a chain have the same parameters. -/
theorem isIso_stepParam_outerSlice (b : (curveLifts i (toLastPart ρ)).obj) :
    IsIso (stepParam (outerSlice b)) := by
  have h₁ : IsIso (outerSlice b).2 := @IsIso.comp_isIso _ _ _ _ _ _ _
    (Functor.map_isIso (forgetCurveRoots L₂ _).toFunctor b.iso.inv)
    (Iso.isIso_inv ((toRootedTarget (toLastPart ρ)).obj b.fst).iso)
  have h₂ : IsIso (GlobalChain.Hom.map (stepTarget (outerSlice b)).1) :=
    Functor.map_isIso (curveFibre X (hopfGroup k H₂) (lastPart ρ)).p (outerSlice b).2
  infer_instance

/-- The first bundle of a chain with a lift of its last one. -/
abbrev firstBundle (b : (curveLifts i (toLastPart ρ)).obj) : BunPoint X (hopfGroup k H₂) :=
  (cutFunctor (GlobalCut.start _)).obj ((forgetCurveRoots L₂ _).obj b.fst)

/-- The chain comes, over a field, from a chain of the first group with the given last bundle. The
first bundle of the latter has degree `w` more than the last one, along the lines of the character
`g`. -/
def LiftsWithDegree (g : H₁) (w : ℤ) (b : (curveLifts i (toLastPart ρ)).obj) : Prop :=
  ∃ y : (rootedCurveFibre L₁ ρ).obj, IsField ((rootedCurveFibre L₁ ρ).p.obj y) ∧
    Nonempty (b ⟶ (toCurveLifts i (toLastPart ρ)).obj y) ∧
    ∀ {U : FDComod.{u, u} k H₁} (_ : Module.finrank k U = 1)
      (_ : ∀ v : U, U.coact v = v ⊗ₜ[k] g) {q : ℤ},
      HasFibreDegree ((lastLift b).torsor.associatedBundle U) q →
        HasFibreDegree (((cutFunctor (GlobalCut.start ρ)).obj
          ((forgetCurveRoots L₁ ρ).obj y)).torsor.associatedBundle U) (q + w)

variable [IsAlgClosed k]

/-- The first bundle of a chain has poles of order at most `p t` at the points `t`, as a
modification of the last one. -/
def ChainPolesLE (p : Fin (lastPart ρ).tgt.size → ℤ) {m : ℕ} (c : Fin m → Fin m → H₂)
    (b : (curveLifts i (toLastPart ρ)).obj) : Prop :=
  HasPolesLE (fun s ↦ p (stepLabel (reachedNode ρ)
    ((forgetCurveRoots L₂ _).obj ((curveFibreMap i _).obj b.snd)) s)) c (liftedModification b).off

/-- **The poles of chains are seen after injective changes of parameters.** -/
theorem ChainPolesLE.of_injective {a b : (curveLifts i (toLastPart ρ)).obj} (n : a ⟶ b)
    (hn : Function.Injective ((curveLifts i (toLastPart ρ)).p.map n).hom) {m : ℕ}
    {c : Fin m → Fin m → H₂} (hc : FDComod.IsComatrix (k := k) c)
    {p : Fin (lastPart ρ).tgt.size → ℤ} (h : ChainPolesLE p c b) : ChainPolesLE p c a := by
  let ν := (forgetCurveRoots L₂ _).map ((curveFibreMap i _).map n.snd)
  have h₁ := hasPolesLE_stepModification (N := reachedNode ρ) rfl
    (isLeastOverStart_reachedNode ρ).start_le ν (outerSlice b) hc h
  let y : (sliceTotal (curveTransport X (hopfGroup k H₂) (toLastPart ρ))
    ((forgetCurveRoots L₂ _).obj ((curveFibreMap i _).obj a.snd))).obj :=
      ⟨(outerSlice b).1, ν ≫ (outerSlice b).2⟩
  let f : outerSlice a ⟶ y := CategoryOfElements.homMk _ _ ((toRootedTarget _).map n.fst).fst
    (outerSlice_naturality n)
  exact HasPolesLE.of_injective h₁ (isPush_stepModification rfl
    (isLeastOverStart_reachedNode ρ).start_le f) hn

end Chains

end MainEquivalence
