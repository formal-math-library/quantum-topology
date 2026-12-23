import Canon.Lemmas.MicrolocalSheaf.Manifold.LineEquivalence
import Canon.Lemmas.MicrolocalSheaf.Strata.ConstantSheaves
import Canon.Lemmas.MicrolocalSheaf.Strata.Sheaves

/-!
# Sheaves whose micro-support lies in the zero section

If the micro-support of a bounded object has no nonzero covectors over an open set, its cohomology
is locally constant there. On a normed space this follows from propagation along lines by induction
over the dimension.

## Main results

* `MicrolocalSheaf.isLocallyConstantOn_homology`.
-/

universe w u

open CategoryTheory TopologicalSpace Set DerivedCategory TopCat.Sheaf.Microlocal
open scoped Manifold ContDiff

noncomputable section

namespace MicrolocalSheaf

attribute [local instance] pullback_preservesFiniteLimits pullback_additive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {k : Type u} [Field k]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]

/-- The cohomology of an inverse image. -/
def derivedPullbackHomologyIso {X Y : TopCat.{u}} (f : X ⟶ Y) (i : ℤ) (F : SheafDerived k Y) :
    (homologyFunctor _ i).obj ((derivedPullback k f).obj F) ≅
      (TopCat.Sheaf.pullback (ModuleCat.{u} k) f).obj ((homologyFunctor _ i).obj F) :=
  ((TopCat.Sheaf.pullback (ModuleCat.{u} k) f).mapDerivedHomologyIso i).app F

/-- On a normed space, an object with micro-support in the zero section has constant cohomology. -/
theorem isConstant_homology (n : ℕ) : ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V], Module.finrank ℝ V = n → ∀ F : SheafDerived k (TopCat.of V),
      microClass 𝓘(ℝ, V) ∅ F → ∀ i, ((homologyFunctor _ i).obj F).IsConstant
        (Opens.grothendieckTopology (TopCat.of V)) := by
  induction n with
  | zero =>
    intro V _ _ _ hV F _ i
    have : Subsingleton (TopCat.of V) := Module.finrank_zero_iff.1 hV
    exact isConstant_of_subsingleton _
  | succ n ih =>
    intro V _ _ _ hV F hF i
    let V' := EuclideanSpace ℝ (ULift.{u} (Fin n))
    let L : (V' × ℝ) ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq (by simp [V', hV])
    let g : TopCat.of (V' × ℝ) ⟶ TopCat.of V := TopCat.ofHom ⟨L, L.continuous⟩
    let g' : TopCat.of V ⟶ TopCat.of (V' × ℝ) := TopCat.ofHom ⟨L.symm, L.symm.continuous⟩
    have hg : IsSmoothOpenEmbedding (𝓘(ℝ, V').prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) g :=
      .of_inverse (h := L.symm)
        (L.contDiff.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd))
        ((contDiff_fst.comp L.symm.contDiff).contMDiff.prodMk
          (contDiff_snd.comp L.symm.contDiff).contMDiff)
        L.symm_apply_apply L.apply_symm_apply
    have h := hg.microClass_derivedPullback hF
    rw [show restrictCovectors (𝓘(ℝ, V').prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) g ∅ = lineLift ∅ from
      (eq_empty_of_forall_notMem fun _ h ↦ h.choose_spec.1).trans
        (eq_empty_of_forall_notMem fun _ h ↦ h.2).symm] at h
    obtain ⟨F', hF', ⟨e⟩⟩ := (isEquivalenceOn_projMap ∅).exists_obj _ h
    exact isConstant_of_iso (isConstant_pullback_of_comp g' (h := 𝟙 _)
      (TopCat.hom_ext (ContinuousMap.ext L.apply_symm_apply))
        (isConstant_of_iso (isConstant_pullback (projMap V') (ih V' (by simp [V']) F' hF' i))
          ((derivedPullbackHomologyIso (projMap V') i F').symm ≪≫
            (homologyFunctor _ i).mapIso e ≪≫ derivedPullbackHomologyIso g i F)))
      ((pullbackIdentityIso _).app _)

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- An object with micro-support in the zero section has locally constant cohomology. -/
theorem isLocallyConstant_homology [IsManifold I 1 M] {F : SheafDerived k (TopCat.of M)}
    (hF : microClass I ∅ F) (i : ℤ) : ((homologyFunctor _ i).obj F).IsLocallyConstant := by
  intro x
  let V := EuclideanSpace ℝ (ULift.{u} (Fin (Module.finrank ℝ E)))
  obtain ⟨g, r, hg, hgs, hr, hrg, hx⟩ := exists_chartEmbedding (I := I)
    (ContinuousLinearEquiv.ofFinrankEq (by simp [V]) : V ≃L[ℝ] E) x
  let G : TopCat.of V ⟶ TopCat.of M := TopCat.ofHom g
  have h := IsSmoothOpenEmbedding.microClass_derivedPullback (I := 𝓘(ℝ, V)) (f := G)
    ⟨hg, hgs, fun _ ↦ ⟨r, hr, hrg⟩⟩ hF
  rw [show restrictCovectors 𝓘(ℝ, V) I G ∅ = ∅ from
    eq_empty_of_forall_notMem fun _ h ↦ h.choose_spec.1] at h
  let U : Opens (TopCat.of M) := ⟨range g, hg.isOpen_range⟩
  let s : TopCat.of U ⟶ TopCat.of V := TopCat.ofHom ⟨fun y ↦ r y, hr.continuousOn.domRestrict⟩
  refine ⟨U, hx, isConstant_of_iso (isConstant_pullback_of_comp s (h := U.inclusion') ?_
      (isConstant_of_iso (isConstant_homology _ V rfl _ h i) (derivedPullbackHomologyIso G i F)))
    ((U.isOpenEmbedding.sheafPullbackIso (ModuleCat.{u} k)).app _)⟩
  ext ⟨_, v, rfl⟩
  exact congrArg g (hrg v)

/-- An object without nonzero covectors over an open set in its micro-support has locally constant
cohomology there. -/
theorem isLocallyConstantOn_homology [IsManifold I ∞ M] {W : Set M} (hW : IsOpen W)
    {F : SheafDerived k (TopCat.of M)} (hF : HasBoundedStalks F)
    (h : ∀ q ∈ microSupport I F, q.proj ∈ W → q.2 = 0) (i : ℤ) :
    IsLocallyConstantOn (X := TopCat.of M) W ((homologyFunctor _ i).obj F) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let U : Opens M := ⟨W, hW⟩
  let j : TopCat.of U ⟶ TopCat.of M := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hj : IsSmoothOpenEmbedding I I j := .subtypeVal U
  refine (TopCat.Sheaf.locallyConstant (TopCat.of U) k).prop_of_iso
    (derivedPullbackHomologyIso j i F) (isLocallyConstant_homology (I := I)
      ⟨hF.derivedPullback j, fun p hp ↦ .inr ?_⟩ i)
  rw [hj.microSupport_derivedPullback] at hp
  obtain ⟨q, hq, h₁, h₂⟩ := hp
  rw [show (q.2 : E →L[ℝ] ℝ) = 0 from h q hq (h₁ ▸ p.proj.2)] at h₂
  exact h₂.trans (ContinuousLinearMap.zero_comp _)

end MicrolocalSheaf
