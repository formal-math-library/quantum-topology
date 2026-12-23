import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SheafFunctor
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.HighestLosses
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LinearActionKernels
import Canon.Lemmas.MainEquivalence.Parabolic.LargerPoles
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LabelColours
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.SummedClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.ColourPowers

/-!
# Kernels of words

A word of labels has a colour at several points, and this colour acts on bundles.  If the values of
the labels are the sheaves of irreducible representations of the dual group, the kernel of this
action is that of their exterior product.  So it has small poles, and for a group with a character
it vanishes off the chains that lose the sum of the degrees.

## Main results

* `MainEquivalence.LabelWord.isHighestKernel_colour`: the kernel of a word.
* `MainEquivalence.LabelWord.hasKernelPoles_colour`: its poles.
* `MainEquivalence.LabelWord.losesDegree_of_not_vanishesAt`: the chains where it does not vanish.
-/

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra DerivedGeometry Opposite InfinityCat
  MonoidalCategory LanglandsStatement LanglandsSpectral LanglandsTheory SSet SatakeTheory
  SatakeTheory.MainEquivalence SatakeTheory.CoarseFunctor ClassicalLanglands Limits
open DerivedGeometry.Prestack (isStableCategory_qcoh toPoint point schemeDeRham)
open LanglandsTheory.RanTuples (Labels)

namespace MainEquivalence

/-- Products of tuples with a zero entry are zero. -/
theorem isZero_tensorTuple {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] {n : ℕ} {A : Fin n → C} {j : Fin n} (h : IsZero (A j)) :
    IsZero (tensorTuple A) := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    induction j using Fin.cases with
    | zero => exact (MonoidalCategory.tensorRight _).map_isZero h
    | succ j => exact (MonoidalCategory.tensorLeft _).map_isZero (ih h)

attribute [local instance] additiveColours

variable {k H A Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [ConnectedSpace (PrimeSpectrum A)]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : point k ⟶ schemeDeRham X}
  {L : StackLine (bunStack X (hopfGroup k H))} {B : Prestack k} {P : Pinning k H Λ}
  {Pd : Pinning k A (Module.Dual ℤ Λ)} (hH : IsReductive k H) (hA : IsReductive k A)
  (hdual : P.IsDual Pd) {η : classifyingPoints k A ⟶ B.obj} (hη : IsClassifyingStack k A η)
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {S : representationFamily X B ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {hp : S ≫ automorphicFamily.proj k H X = representationFamily.proj X B}
  {G : _} (hR : IsRealisation η G)

namespace LabelWord

variable {𝒱 : Type*} [Category* 𝒱] {V : 𝒱ᵒᵖ ⥤ sheafColours B} (a : LabelWord x 𝒱) {s : ℕ}
  {e : Fin (a.length + 1) → Fin s} {𝒦 : sheafColours (spreadPrestack X B (Labels.{u} a.length)) ⥤
    StableHomotopy (isStableCategory_qcoh (labelsActionFibre L e).deRham)}
  (h𝒦 : IsActionKernel hp hG e 𝒦)

section

variable {ν : Fin (a.length + 1) → Module.Dual ℤ Λ}
  (h₀ : ∃ U, Simple U ∧ Pd.IsHighestWeight U (ν 0) ∧
    Nonempty (V.obj (op a.labels.1) ≅ hR.sheaves.obj U))
  (h : ∀ j, ∃ U, Simple U ∧ Pd.IsHighestWeight U (ν j.succ) ∧
    Nonempty (V.obj (op (a.labels.2 j)) ≅ hR.sheaves.obj U))

include hL h𝒦 h₀ h

omit [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k A] [ConnectedSpace (PrimeSpectrum A)]
  in
/-- **The kernel of a word with irreducible labels** is that of an exterior product. -/
theorem isHighestKernel_colour : IsHighestKernel Pd.toBorelTorus η S hG e ν
    (toSkeleton ((toSheafColours _).obj (𝒦.obj (a.colour V)))) := by
  have hc {j : sheafColours B} {U : FDComod.{u, u} k A} (i : Nonempty (j ≅ hR.sheaves.obj U)) :
      IsRepresentationClass η (degreeZero U) (toSkeleton j) :=
    Prestack.toSkeleton_eq_toSkeleton_iff.2 i ▸ hR.isRepresentationClass_sheaves U
  refine ⟨Fin.cons (toSkeleton (V.obj (op a.labels.1)))
    fun j => toSkeleton (V.obj (op (a.labels.2 j))),
    Fin.cases (h₀.imp fun _ h => ⟨h.1, h.2.1, hc h.2.2⟩) fun j =>
      (h j).imp fun _ h => ⟨h.1, h.2.1, hc h.2.2⟩, ?_⟩
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, ← Tori.toSkeleton_colourPullback,
    ← toSkeleton_tensorTuple, ← Skeleton.toSkeleton_tensorObj]
  exact h𝒦.isActionKernelClass hL _

end

section

variable {d : Fin (a.length + 1) → ℤ} {ξ : Λ}

include hH hA hdual hη hL hS h𝒦

/-- **The kernel of a word with irreducible labels has small poles**: in an irreducible
representation with the highest weight `ξ` they are at most the values at `ξ` of the highest weights
of the labels. -/
theorem hasKernelPoles_colour {W : FDComod.{u, u} k H} [Simple W]
    (hW : P.toBorelTorus.IsHighestWeight W ξ) {m : ℕ} (b : Module.Basis (Fin m) k W)
    (h₀ : ∃ U ν, Simple U ∧ Pd.IsHighestWeight U ν ∧ ν ξ ≤ d 0 ∧
      Nonempty (V.obj (op a.labels.1) ≅ hR.sheaves.obj U))
    (h : ∀ j, ∃ U ν, Simple U ∧ Pd.IsHighestWeight U ν ∧ ν ξ ≤ d j.succ ∧
      Nonempty (V.obj (op (a.labels.2 j)) ≅ hR.sheaves.obj U)) :
    HasKernelPoles (fun j => ∑ i with e i = j, d i) (FDComod.coeff W b)
      (toSkeleton ((toSheafColours _).obj (𝒦.obj (a.colour V)))) := by
  obtain ⟨U₀, ν₀, h₀, hν₀, hd₀, i₀⟩ := h₀
  choose U ν h hν hd i using h
  have hk := a.isHighestKernel_colour hL hR h𝒦 (ν := Fin.cons ν₀ ν) ⟨U₀, h₀, hν₀, i₀⟩
    fun j => ⟨U j, h j, hν j, i j⟩
  exact fun Y hY hf v y hy => (hk.hasKernelPoles hH hA hdual hη hS hW
    (FDComod.isComatrix_coeff W b) (fun a c => ⟨b.coord a, b c, rfl⟩) hY hf hy).mono fun _ =>
      Finset.sum_le_sum fun j _ => Fin.cases hd₀ hd j

/-- **The kernel of a word for a group with a character** vanishes at the chains that do not lose
the degree of the word, if the labels are irreducible or zero. -/
theorem losesDegree_of_not_vanishesAt {W : FDComod.{u, u} k H} (hW : Module.finrank k W = 1)
    (hW' : FDComod.weightSpace P.torus W ξ = ⊤)
    (h₀ : ∃ U, Nonempty (V.obj (op a.labels.1) ≅ hR.sheaves.obj U) ∧
      ((∃ ν, Simple U ∧ Pd.IsHighestWeight U ν ∧ ν ξ = d 0) ∨ Subsingleton U))
    (h : ∀ j, ∃ U, Nonempty (V.obj (op (a.labels.2 j)) ≅ hR.sheaves.obj U) ∧
      ((∃ ν, Simple U ∧ Pd.IsHighestWeight U ν ∧ ν ξ = d j.succ) ∨ Subsingleton U))
    {q : (labelsActionFibre L e).obj} (hq : IsField ((labelsActionFibre L e).p.obj q))
    (hf : ¬ VanishesAt (toSkeleton ((toSheafColours _).obj (𝒦.obj (a.colour V)))) q) :
    losesDegree L e W (∑ j, d j) q := by
  have := hR.additive_sheaves
  have := h𝒦.additive hH hS.1
  have := monoidalPreadditive_colours (spreadPrestack X B (Labels.{u} a.length))
  have key : ¬ IsZero (a.colour V) := fun h => hf <| vanishesAt_of_sum hq (n := 0)
    (N := fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
    ((𝒦.map_isZero h).eq_of_src _ _) fun j => j.elim0
  have hz {Y : Prestack k} (v : Y ⟶ B) {j : sheafColours B} {U : FDComod.{u, u} k A}
      (i : Nonempty (j ≅ hR.sheaves.obj U)) (hU : Subsingleton U) :
      IsZero ((colourPullback v).obj j) :=
    have := additive_colourPullback v
    (colourPullback v).map_isZero ((hR.sheaves.map_isZero (FDComod.isZero_of_finrank_eq_zero U
      Module.finrank_zero_of_subsingleton)).of_iso i.some)
  obtain ⟨U₀, i₀, h₀⟩ := h₀
  choose U i h using h
  have hU₀ : ¬ Subsingleton U₀ := fun hU =>
    key ((MonoidalCategory.tensorRight _).map_isZero (hz _ i₀ hU))
  have hU j : ¬ Subsingleton (U j) := fun hU =>
    key ((MonoidalCategory.tensorLeft _).map_isZero (isZero_tensorTuple (hz _ (i j) hU)))
  obtain ⟨ν₀, h₀, hν₀, hd₀⟩ := h₀.resolve_right hU₀
  choose ν h hν hd using fun j => (h j).resolve_right (hU j)
  have hk := a.isHighestKernel_colour hL hR h𝒦 (ν := Fin.cons ν₀ ν) ⟨U₀, h₀, hν₀, i₀⟩
    fun j => ⟨U j, h j, hν j, i j⟩
  have hs : ∑ j, (Fin.cons ν₀ ν : Fin (a.length + 1) → Module.Dual ℤ Λ) j ξ = ∑ j, d j :=
    Finset.sum_congr rfl fun j _ => Fin.cases hd₀ hd j
  exact hs ▸ hk.losesDegree_sum hH hA hdual hη hW hq hW' hS hf

end

end LabelWord

end MainEquivalence
