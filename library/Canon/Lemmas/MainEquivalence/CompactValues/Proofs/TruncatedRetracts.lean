import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.BoundedTargets
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.CoherentSteps
import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.PerfectApproximation
import Canon.Lemmas.MainEquivalence.Truncation.Proofs.BundleTower

/-!
# Coherent sheaves are retracts of values of truncated crystals

Let `c` be an exact functor from half-twisted crystals to sheaves on the stack of local systems,
with adjoints `e ⊣ c ⊣ r` and `e` fully faithful, which is exact up to a shift and bijective on the
maps to compact crystals.  For a coherent sheaf `M` the crystal `r M` need not be compact.  But
`M = c (r M)` is a retract of the value of the truncation of `r M` to a quasi-compact open part.

## Main results

* `SatakeTheory.MainEquivalence.exists_retract_truncLE_of_coherent`
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated Triangulated AlgebraicGeometry Simplicial Opposite SSet
  InfinityCat DerivedGeometry DerivedGeometry.ClassicalPrestack ClassicalLanglands
  LanglandsStatement LanglandsSpectral
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open DerivedGeometry.Prestack (connectiveSheaves isStableCategory_qcoh supportedCoherent)
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H Hd : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [CommRing Hd] [HopfAlgebra k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]

/-- **A coherent sheaf is a retract of the value of a truncation** of its image by the right
adjoint. -/
theorem exists_retract_truncLE_of_coherent (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
    (hη : IsClassifyingStack k Hd η)
    {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}
    {T : TStructure (StableHomotopy (isStableCategory_qcoh (localSystems X BG)))}
    (hT : ∀ E, T.le 0 E ↔ E.as.as ∈ connectiveSheaves (localSystems X BG))
    {c : StableHomotopy (isStableCategory_halfTwisted L) ⥤
      StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    [c.CommShift ℤ] [c.IsTriangulated] [∀ J : Type u, PreservesColimitsOfShape (Discrete J) c]
    {e r : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)}
    (adj : e ⊣ c) (adj' : c ⊣ r) [IsIso adj.unit]
    (hff : ∀ F, factorsFiniteSums.{u} _ F → ∀ G, Function.Bijective (c.map : (G ⟶ F) → _))
    {n : ℤ} (hle : ∀ m F, (halfTwistedTStructure hG L).le m F → T.le (m + n) (c.obj F))
    (hge : ∀ m F, (halfTwistedTStructure hG L).ge m F → T.ge (m - n) (c.obj F))
    {N d : ℕ} {U : ℕ → ObjectProperty (squareRootGerbe L).obj}
    (hU : (squareRootGerbe L).IsSplitTower N d U)
    {τ : ℕ → TStructure (StableHomotopy (isStableCategory_halfTwisted L))}
    (hτ : ∀ m n F, (τ m).ge n F ↔ ZeroOver {a | U m a} ((ofHalfTwisted L).obj F))
    {M : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (hM : M.as.as ∈ (supportedCoherent (localSystems X BG) ⊤).obj (op ⦋0⦌))
    (hM₀ : T.ge 0 M) : ∃ m, Nonempty (Retract M (c.obj (((τ m).truncLE 0).obj (r.obj M)))) := by
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_halfTwisted L)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_halfTwisted L)
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh (localSystems X BG))) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (Prestack.isCocomplete_qcoh _)
  have : IsIso adj'.counit := (Adjunction.Triple.isIso_unit_iff_isIso_counit ⟨adj, adj'⟩).1 ‹_›
  let t := halfTwistedTStructure hG L
  choose 𝒞 h₁ h₂ h₃ using fun m => (hU.isSplitStep m).exists_charts
  obtain ⟨b, hb⟩ := exists_forall_isZero_step_rightAdjoint hGd hη hT adj adj' hff
    (isReadOn_halfTwistedTStructure hG L) hle (exists_smoothChart hG) haveSmoothCoproduct_chart
    (fun x w _ hw => CoarseFunctor.exists_smooth_coproduct_of_lifting hG L hw x) hU.isOpenPart
    (fun m => (hU.isSplitStep m).le) hτ (fun m c hc => (h₁ m c hc).1) h₂
    fun m c hc F j => exists_hom_ne_zero_of_stepHomology hG L (hU.isOpenPart m)
      (hU.isOpenPart (m + 1)) (hU.isPrincipalStep m) (h₁ m) (h₂ m) (h₃ m) (hτ m) hc
  let b' := min (-n) (b + 2 - N)
  let i := asIso (adj'.counit.app M)
  obtain ⟨P, Q, p, q, δ, h, hP, hQ⟩ := exists_triangle_of_mem_supportedCoherent hGd hη hT
    ((coherentSheaves ⊤).prop_of_iso i.symm hM) (b' - n - 2)
  obtain ⟨m, -, ⟨ρ⟩⟩ := exists_retract_truncLE (ge_eq_of_splitTower hτ) (ge_le_of_splitTower hτ hU)
    (isReadOn_halfTwistedTStructure hG L) (exists_forall_isZero_chartHomology hτ hU)
    (b := b') (t.ge_antitone (min_le_left _ _) _ (zero_sub n ▸ t.ge_rightAdjoint T adj' hle hM₀))
    (fun m Q h₁ h₂ h₃ => t.ge_antitone (by lia) _ (ge_of_splitTower hG hU hτ h₁ h₂
      (hb M hM hM₀ m Q h₁ h₃)))
    c (T := T) (a := b' - n - 2) (fun F hF => by
      have := hge _ F hF
      rwa [show b' - n - 2 + 2 = b' - n by ring]) h hP hQ
  exact ⟨m, ⟨(Retract.ofIso i.symm).trans ρ⟩⟩

end SatakeTheory.MainEquivalence
