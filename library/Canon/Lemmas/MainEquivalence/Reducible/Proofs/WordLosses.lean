import Canon.Lemmas.MainEquivalence.Exchange.Proofs.GradedWords
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.WeightLosses
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.DeepWordValues
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordProjections

/-!
# Losses of graded words

The colour of a word of representations of a Levi subgroup acts on bundles with a kernel.  If the
representations have degrees, with the sum `w`, then the kernel lives where the degree of the bundle
drops by `w`: the weights of the representations pair with the character of the degree to their own
degrees.

## Main results

* `SatakeTheory.MainEquivalence.losesDegree_of_hasDegree`: words of highest parts.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry FDComod HopfAlgebra
  LanglandsSpectral LanglandsStatement SSet _root_.MainEquivalence
open DerivedGeometry.Prestack (point)
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

variable {k H Λ A B : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  [Algebra.FiniteType k B] [ConnectedSpace (PrimeSpectrum B)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : point k ⟶ schemeDeRham X} (hH : IsReductive k H)
  (hB : IsReductive k B) {P : Pinning k H Λ} {Pd : Pinning k B (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) {BM : Prestack k} {η : classifyingPoints k B ⟶ BM.obj}
  (hη : IsClassifyingStack k B η)
  {S : representationFamily X BM ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S) {G : _} (hR : IsRealisation η G)
  -- highest parts
  {φ : A →ₐc[k] AddMonoidAlgebra k (Module.Dual ℤ Λ)} {j : A →ₐc[k] B} (hφ : Pd.torus.comp j = φ)
  {l : Module.Dual ℤ Λ →+ ℤ} (D₀ : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) j)
  {V : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    φ)).FullSubcategoryᵒᵖ ⥤ sheafColours BM} [V.Monoidal]
  (hV : DualPairing (D₀.functor ⋙ hR.sheaves) V)
  -- the degrees of chains
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hL : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {W : FDComod.{u, u} k H}
  (hW : Module.finrank k W = 1) {ω : Λ} (hW' : FDComod.weightSpace P.torus W ω = ⊤)
  (hω : ∀ ν : Module.Dual ℤ Λ, ν ω = -l ν)

include hH hB hdual hη hS hφ hV hW hW' hω in
/-- **The colours of words of highest parts** act by chains that lose the degree of the word. -/
theorem losesDegree_of_hasDegree {a : LabelWord x _} {w : ℤ} (ha : HasDegree a w) {s : ℕ}
    {e : Fin (a.length + 1) → Fin s} {f}
    (hf : IsActionKernelClass S hL e (toSkeleton (a.colour V)) f) {c : (labelsActionFibre L e).obj}
    (hc : IsField ((labelsActionFibre L e).p.obj c)) (h : ¬ VanishesAt f c) :
    losesDegree L e W w c := by
  obtain ⟨b, d, hb, hd, rfl⟩ := ha
  choose U' hU' hU'' using hV.exists_isRepresentationClass
  rw [toSkeleton_wordColour] at hf
  let r (j : Labels.{u} a.length) : ℤ := Fin.cons (α := fun _ => ℤ) b d j.down
  have hr : ∑ j, r j = b + ∑ j, d j :=
    (Equiv.ulift.sum_comp (Fin.cons (α := fun _ => ℤ) b d)).trans (Fin.sum_univ_succ _)
  rw [← hr]
  refine hf.losesDegree_sum hH hB hdual hη hS hW hW' (fun _ => hU'' _) (fun j κ hκ => ?_) hc h
  have p := (hU' (wordLabel a j)).some
  have := BraidedCategory.exactPairing_swap (D₀.functor.obj (wordLabel a j)) (U' (wordLabel a j))
  have h₁ := FDComod.weightSpace_neg_ne_bot Pd.torus (V' := D₀.functor.obj (wordLabel a j)) hκ
  have h₂ {U} {m : ℤ} (hU : HasWeight (degreeCocharacter k A) m U.obj)
      (h : weightSpace Pd.torus (D₀.functor.obj U) (-κ) ≠ ⊥) : κ ω = m := by
    rw [hω, ← map_neg, D₀.apply_eq_of_weightSpace_ne_bot hφ hU h]
  obtain ⟨j⟩ := j
  induction j using Fin.cases with
  | zero => exact h₂ hb h₁
  | succ j => exact h₂ (hd j) h₁

end SatakeTheory.MainEquivalence

end
