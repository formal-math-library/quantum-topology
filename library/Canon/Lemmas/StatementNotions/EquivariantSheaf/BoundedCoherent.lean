/-
Operations on bounded coherent objects over smooth varieties.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Convolution
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CoherentDerived.CoherentAbelian
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PushCoherent
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SmoothCoherent
import Canon.Lemmas.StatementNotions.EquivariantSheaf.ChartCover.Instances
import Canon.Lemmas.StatementNotions.EquivariantSheaf.ProjectiveRatios

/-!
# Operations on bounded coherent objects over smooth varieties

On smooth varieties with an action of the torus, given by finite stable affine covers, derived
pullbacks and derived tensor products keep bounded coherent cohomology, and so does the derived
pushforward from `X × Y` to `Y` if `X` is projective.  So Fourier–Mukai transforms and convolutions
of bounded coherent objects are bounded and coherent.

## Main results

* `FurtherTheory.EquivariantSheaf.isBoundedCoherent_derivedPullback`
* `FurtherTheory.EquivariantSheaf.isBoundedCoherent_derivedTensor`
* `FurtherTheory.EquivariantSheaf.isBoundedCoherent_derivedPushforwardSnd`
* `FurtherTheory.EquivariantSheaf.isBoundedCoherent_fourierMukai`
* `FurtherTheory.EquivariantSheaf.isBoundedCoherent_convolution`
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

/-- The cover of a smooth variety has finitely generated rings and localising restrictions. -/
instance isLocalizing_of_isSmoothVariety [hX : IsSmoothVariety X] : IsLocalizing X where
  finiteType U :=
    have := hX.smooth U
    inferInstance
  exists_away {U V} h := by
    obtain ⟨g, hg⟩ := hX.exists_function h
    have hV : IsLUB {V, U} V :=
      ⟨by rintro x (rfl | rfl); exacts [le_rfl, h], fun x hx => hx (Set.mem_insert _ _)⟩
    have := hg le_rfl h hV
    rw [X.res_self] at this
    exact ⟨g, this⟩

/-- Coherent sheaves on a smooth variety are closed under kernels.  With this instance, whose
arguments are variables, the abelian category of coherent sheaves is the same expression in all
declarations. -/
instance [IsSmoothVariety X] : (isCoherent X).IsClosedUnderKernels :=
  inferInstance

/-- **Derived pullback keeps bounded coherent objects.** -/
theorem isBoundedCoherent_derivedPullback [IsSmoothVariety X] [hY : IsSmoothVariety Y]
    (φ : Map X Y) {A : DerivedCategory Y.Modules} (hA : isBoundedCoherent Y A) :
    isBoundedCoherent X ((derivedPullback φ).obj A) :=
  have := hY.finite
  isBoundedCoherent_derivedPullback_of_smooth φ hY.smooth hA

/-- **The derived tensor product keeps bounded coherent objects.** -/
theorem isBoundedCoherent_derivedTensor [hX : IsSmoothVariety X] {A B : DerivedCategory X.Modules}
    (hA : isBoundedCoherent X A) (hB : isBoundedCoherent X B) :
    isBoundedCoherent X (((derivedTensor X).obj A).obj B) :=
  have := hX.finite
  isBoundedCoherent_derivedTensor_of_smooth hX.smooth hA hB

section Projective

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι]
  {V : GradedRingDiagram {s : Finset ι // s.Nonempty}} [IsSmoothProjective V]

/-- **Derived pushforward along a projective factor keeps bounded coherent objects.** -/
theorem isBoundedCoherent_derivedPushforwardSnd [IsSmoothVariety Y]
    {A : DerivedCategory (V.prod Y).Modules} (hA : isBoundedCoherent (V.prod Y) A) :
    isBoundedCoherent Y ((derivedPushforwardSnd V Y).obj A) :=
  isBoundedCoherent_descend_totalOn_sndSystem nonempty_chartRatios hA

/-- **Fourier–Mukai transforms with bounded coherent kernels keep bounded coherent objects.** -/
theorem isBoundedCoherent_fourierMukai [IsSmoothVariety Y]
    {K : DerivedCategory (V.prod Y).Modules} (hK : isBoundedCoherent (V.prod Y) K)
    {A : DerivedCategory V.Modules} (hA : isBoundedCoherent V A) :
    isBoundedCoherent Y (((fourierMukai V Y).obj K).obj A) :=
  isBoundedCoherent_derivedPushforwardSnd
    (isBoundedCoherent_derivedTensor (isBoundedCoherent_derivedPullback (Map.fst V Y) hA) hK)

/-- **Convolutions of bounded coherent kernels are bounded and coherent.** -/
theorem isBoundedCoherent_convolution [IsSmoothVariety X] [IsSmoothVariety Y]
    {K : DerivedCategory (V.prod Y).Modules} (hK : isBoundedCoherent (V.prod Y) K)
    {L : DerivedCategory (X.prod V).Modules} (hL : isBoundedCoherent (X.prod V) L) :
    isBoundedCoherent (X.prod Y) (((convolution X V Y).obj K).obj L) :=
  isBoundedCoherent_derivedPushforwardSnd
    (isBoundedCoherent_derivedTensor (isBoundedCoherent_derivedPullback (Map.proj₁₂ X V Y) hL)
      (isBoundedCoherent_derivedPullback (Map.proj₂₃ X V Y) hK))

end Projective

end FurtherTheory.EquivariantSheaf
