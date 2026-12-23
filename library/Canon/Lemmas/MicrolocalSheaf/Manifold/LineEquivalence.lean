import Canon.Lemmas.MicrolocalSheaf.Assembly.Transport
import Canon.Lemmas.MicrolocalSheaf.Derived.ImageIdentities
import Canon.Lemmas.MicrolocalSheaf.LocalModel
import Canon.Lemmas.MicrolocalSheaf.Manifold.MicroSupportProjection
import Canon.Lemmas.MicrolocalSheaf.Manifold.Propagation

/-!
# Propagation as an equivalence of classes

For a set `Γ` of covectors of `N` let `lineLift Γ` be the covectors of `N × ℝ` that vanish along
the line and whose part along `N` is in `Γ`. Inverse image along the graph of a continuous time
function is an equivalence from the class of `lineLift Γ` to that of `Γ`, with inverse the inverse
image along the projection.

## Main results

* `MicrolocalSheaf.isEquivalenceOn_lineGraph`.
-/

universe w u

open CategoryTheory Limits TopologicalSpace Set
open TopCat.Sheaf.Microlocal
open scoped Manifold

noncomputable section

namespace MicrolocalSheaf

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable {k : Type u} [Ring k]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type u} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]

/-- The covectors of `N × ℝ` vanishing along the line with part along `N` in `Γ`. -/
def lineLift (Γ : Set (Manifold.CotangentBundle I N)) :
    Set (Manifold.CotangentBundle (I.prod 𝓘(ℝ, ℝ)) (N × ℝ)) :=
  {q | (q.2 : E × ℝ →L[ℝ] ℝ) (0, 1) = 0 ∧ lineBasePart q ∈ Γ}

/-- The graph of a time function. -/
abbrev lineGraph (s : C(N, ℝ)) : TopCat.of N ⟶ TopCat.of (N × ℝ) :=
  TopCat.ofHom ⟨fun x => (x, s x), by fun_prop⟩

omit [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 1 N] in
/-- A covector that vanishes along both factors is zero. -/
theorem eq_zero_of_lineBasePart {q : Manifold.CotangentBundle (I.prod 𝓘(ℝ, ℝ)) (N × ℝ)}
    (hτ : (q.2 : E × ℝ →L[ℝ] ℝ) (0, 1) = 0) (h : (lineBasePart q).2 = 0) : q.2 = 0 := by
  have key : ∀ η : E × ℝ →L[ℝ] ℝ, η (0, 1) = 0 → η.comp (ContinuousLinearMap.inl ℝ E ℝ) = 0 →
      η = 0 := fun η h₁ h₂ => ContinuousLinearMap.ext fun v => by
    have h₃ : η (v.1, 0) = 0 := DFunLike.congr_fun h₂ v.1
    rw [show v = (v.1, 0) + v.2 • ((0 : E), (1 : ℝ)) by simp, map_add, map_smul, h₁, h₃]
    simp
  exact key q.2 hτ h

omit [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 1 N] in
/-- Over a covector of `N` and a time there is one of `N × ℝ` vanishing along the line. -/
theorem exists_lineBasePart_eq (p : Manifold.CotangentBundle I N) (t : ℝ) :
    ∃ q : Manifold.CotangentBundle (I.prod 𝓘(ℝ, ℝ)) (N × ℝ),
      (q.2 : E × ℝ →L[ℝ] ℝ) (0, 1) = 0 ∧ lineBasePart q = p := by
  refine ⟨⟨(p.proj, t), (p.2 : E →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ E ℝ)⟩,
    (p.2 : E →L[ℝ] ℝ).map_zero, cotangent_ext rfl ?_⟩
  exact ContinuousLinearMap.ext fun _ => rfl

variable [T2Space N] [LocallyCompactSpace N] [SecondCountableTopology N]

/-- Inverse image along the projection is an equivalence onto the class of the lift. -/
theorem isEquivalenceOn_projMap (Γ : Set (Manifold.CotangentBundle I N)) :
    (derivedPullback k (projMap N)).IsEquivalenceOn (microClass I Γ)
      (microClass (I.prod 𝓘(ℝ, ℝ)) (lineLift Γ)) where
  mapsTo F hF := by
    obtain ⟨a, b, hab⟩ := hF.1
    refine ⟨hF.1.derivedPullback _, fun q hq => ?_⟩
    obtain ⟨hτ, hb⟩ := (mem_microSupport_derivedInverseImage_projMap_iff
      (isGE_of_forall_isZero_stalk F fun x i hi => hab x i (Or.inl hi)) q).1 hq
    rcases hF.2 hb with h | h
    exacts [Or.inl ⟨hτ, h⟩, Or.inr (eq_zero_of_lineBasePart hτ h)]
  isHomBijective X Y _ hY m := by
    obtain ⟨a, b, hab⟩ := hY.1
    exact derivedInverseImage_projMap_map_bijective _
      (isGE_of_forall_isZero_stalk Y fun x i hi => hab x i (Or.inl hi))
  exists_obj G hG := by
    obtain ⟨a, b, hab⟩ := hG.1
    have hτ : ∀ q ∈ microSupport (I.prod 𝓘(ℝ, ℝ)) G, (q.2 : E × ℝ →L[ℝ] ℝ) (0, 1) = 0 := by
      intro q hq
      rcases hG.2 hq with h | h
      · exact h.1
      · rw [show (q.2 : E × ℝ →L[ℝ] ℝ) = 0 from h]
        rfl
    obtain ⟨F, c, hF, ⟨e⟩⟩ := exists_derivedInverseImage_projMap_iso
      (isGE_of_forall_isZero_stalk G fun x i hi => hab x i (Or.inl hi)) hτ
    refine ⟨F, ⟨⟨a, b, fun x i hi => ?_⟩, fun p hp => ?_⟩, ⟨e⟩⟩
    · exact (hab (x, 0) i hi).of_iso
        ((derivedPullbackHomologyStalkIso (projMap N) (x, (0 : ℝ)) i F).symm ≪≫
          (moduleStalk k (X := TopCat.of (N × ℝ)) (x, (0 : ℝ))).mapIso
            ((DerivedCategory.homologyFunctor _ i).mapIso e))
    · obtain ⟨q, hq₀, hqp⟩ := exists_lineBasePart_eq p 0
      have hq : q ∈ microSupport (I.prod 𝓘(ℝ, ℝ)) G := by
        rw [← microSupport_congr e]
        exact (mem_microSupport_derivedInverseImage_projMap_iff hF q).2 ⟨hq₀, hqp ▸ hp⟩
      rcases hG.2 hq with h | h
      · exact Or.inl (hqp ▸ h.2)
      · refine Or.inr ?_
        rw [← hqp]
        exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun
          (show (q.2 : E × ℝ →L[ℝ] ℝ) = 0 from h) (v, 0)

/-- Inverse image along a graph after that along the projection is the identity. -/
def lineGraphProjIso (s : C(N, ℝ)) :
    derivedPullback k (projMap N) ⋙ derivedPullback k (lineGraph s) ≅
      𝟭 (SheafDerived k (TopCat.of N)) :=
  derivedPullbackCompIso (lineGraph s) (projMap N) ≪≫
    NatIso.mapDerived (eqToIso (congrArg (TopCat.Sheaf.pullback (ModuleCat.{u} k))
      (rfl : lineGraph s ≫ projMap N = 𝟙 _)) ≪≫ pullbackIdentityIso _) ≪≫ Functor.mapDerivedId

/-- **Propagation.** Inverse image along the graph of a time function is an equivalence from the
class of the lift. -/
theorem isEquivalenceOn_lineGraph (s : C(N, ℝ)) (Γ : Set (Manifold.CotangentBundle I N)) :
    (derivedPullback k (lineGraph s)).IsEquivalenceOn
      (microClass (I.prod 𝓘(ℝ, ℝ)) (lineLift Γ)) (microClass I Γ) := by
  refine (isEquivalenceOn_projMap Γ).of_comp_right (Functor.IsEquivalenceOn.congr
    (F := 𝟭 (SheafDerived k (TopCat.of N))) ⟨fun _ h => h, fun _ _ _ _ _ => ?_,
      fun Y hY => ⟨Y, hY, ⟨Iso.refl _⟩⟩⟩ (lineGraphProjIso s).symm)
  exact Function.bijective_id

end MicrolocalSheaf
