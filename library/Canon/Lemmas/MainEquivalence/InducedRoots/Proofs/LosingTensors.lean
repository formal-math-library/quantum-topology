import Canon.Lemmas.MainEquivalence.Hecke.Proofs.KernelProducts
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingComparisons
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingProducts

/-!
# Products of maps of kernels on the chains that lose given degrees

Maps between the kernels of sheaves are comparisons of the sheaves, as colours, and so they have
products.  If the factors are isomorphisms on the chains that lose given degrees, then the product
is one on the chains that lose their sum.

## Main result

* `SatakeTheory.MainEquivalence.ColourComparison.isIso_hoPull_tensor`
-/

noncomputable section

universe v₂ u₂ u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory Opposite
  SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre SatakeTheory.Tori SatakeTheory.MainEquivalence
  SatakeTheory.CoarseFunctor LanglandsStatement.HeckeActionOperad InfinityCat MonoidalCategory
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.MainEquivalence.ColourComparison

open LetterKernels _root_.MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂]
  [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {L R : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X φ))}
  {χ : RatioFamily.{u, u + 1} L₂} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L}
  {hχ' : IsDetRatio χ'} (hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂] {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}}
  {R₁ : ColourReadings (InducedPair.exists_isHomLift (i := i) hG hM)
    (InducedPair.existsUnique_factor (i := i) hG hM) P₁}
  {R₂ : ColourReadings (InducedPair.exists_isHomLift (i := i) hG hM)
    (InducedPair.existsUnique_factor (i := i) hG hM) P₂}

omit [IsAlgClosed k] in
/-- A comparison may be tested at the number of its labels. -/
theorem isIsoLosing_of_letter {K₁ : 𝒳₁} {K₂ : 𝒳₂} {κ : ColourComparison R₁ R₂ K₁ K₂}
    {W : FDComod.{u, u} k H₁} {w : ℤ} {n : ℕ} {h₁ : P₁.obj K₁ = (heckeObject n).points}
    {h₂ : P₂.obj K₂ = (heckeObject n).points}
    (h : IsIso ((restrictImaged (restrictPairsι i hG hM (losesStep L n W w) losesStep.of_hom)).map
      (κ.letter h₁ h₂))) : κ.IsIsoLosing hG hM W w := by
  intro m k₁ k₂
  have e := eq_of_heckeObject_eq (h₁.symm.trans k₁)
  subst e
  exact h

variable (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ), IsNodeBijective o →
    (pullImaged (hlift := InducedPair.exists_isHomLift (i := i) hG hM)
      (hfac := InducedPair.existsUnique_factor (i := i) hG hM)
        (ModuleOperation.toOperation.map o)).IsEquivalence)
  (hR₁ : R₁.IsRead) (hR₂ : R₂.IsRead) (hP : R₁.HasProducts) (hP₁ : SplitsColours P₁)
  (hP₂ : SplitsColours P₂)
  {W₁ W₂ : Prestack k} {𝒜 : Prestack k → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  {K₁ : SheafColours P₁ F (labelledSpreads X W₁) (firstLabels X W₁) (secondLabels X W₁)}
  {K₂ : SheafColours P₂ F (labelledSpreads X W₂) (firstLabels X W₂) (secondLabels X W₂)} {n : ℕ}
  {𝒦₁ : 𝒜 ((labelledSpreads X W₁).obj (op ⟨n, Fin.elim0⟩)) ⥤ StableHomotopy
    (isStableCategory_qcoh (labelsActionFibre L (id : Fin (n + 1) → Fin (n + 1))).deRham)}
  {𝒦₂ : 𝒜 ((labelledSpreads X W₂).obj (op ⟨n, Fin.elim0⟩)) ⥤ StableHomotopy
    (isStableCategory_qcoh (labelsActionFibre L (id : Fin (n + 1) → Fin (n + 1))).deRham)}
  (l₁ : LetterKernels R₁ (K₁.colour ⟨n, Fin.elim0⟩) 𝒦₁ (kernelSheaves i hG hM n))
  (l₂ : LetterKernels R₂ (K₂.colour ⟨n, Fin.elim0⟩) 𝒦₂ (kernelSheaves i hG hM n))
  {A₁ B₁ : 𝒜 ((labelledSpreads X W₁).obj (op ⟨n, Fin.elim0⟩))}
  {A₂ B₂ : 𝒜 ((labelledSpreads X W₂).obj (op ⟨n, Fin.elim0⟩))} {W : FDComod.{u, u} k H₁} {v w : ℤ}

include hE hR₁ hR₂ hP hP₁ hP₂ in
/-- **Products of maps of kernels that are isomorphisms where given degrees are lost** are
isomorphisms where the sum of the degrees is lost. -/
theorem isIso_hoPull_tensor {f : 𝒦₁.obj A₁ ⟶ 𝒦₂.obj A₂} {g : 𝒦₁.obj B₁ ⟶ 𝒦₂.obj B₂}
    {t : 𝒦₁.obj (A₁ ⊗ B₁) ⟶ 𝒦₂.obj (A₂ ⊗ B₂)}
    (ht : ∀ {c : SheafComparison R₁ R₂ K₁ K₂ A₁ A₂} {c' : SheafComparison R₁ R₂ K₁ K₂ B₁ B₂} {d},
      IsProduct c c' d → kernelMap (isKernelFunctor_kernelSheaves i hG hM n) l₁ l₂ c = f →
        kernelMap (isKernelFunctor_kernelSheaves i hG hM n) l₁ l₂ c' = g →
          t = kernelMap (isKernelFunctor_kernelSheaves i hG hM n) l₁ l₂ d)
    (u₁ : ∀ {T} {a : T ⟶ (K₁.colour ⟨n, Fin.elim0⟩).obj A₁}
      {b : T ⟶ (K₁.colour ⟨n, Fin.elim0⟩).obj B₁} {t : T ⟶ (K₁.colour _).obj (A₁ ⊗ B₁)} (hT hK)
      (_ : P₁.IsStronglyCocartesian (keepFirst n n) a)
      (_ : P₁.IsStronglyCocartesian (actFirstMap n n).points b)
      (ht : P₁.IsStronglyCocartesian (pairJoin (sameLabels n) (surjective_sameLabels n)) t),
      R₁.IsUniversalLosing hG hM _ (surjective_sameLabels n) W v w hT hK ht.toIsHomLift)
    (u₂ : ∀ {T} {a : T ⟶ (K₂.colour ⟨n, Fin.elim0⟩).obj A₂}
      {b : T ⟶ (K₂.colour ⟨n, Fin.elim0⟩).obj B₂} {t : T ⟶ (K₂.colour _).obj (A₂ ⊗ B₂)} (hT hK)
      (_ : P₂.IsStronglyCocartesian (keepFirst n n) a)
      (_ : P₂.IsStronglyCocartesian (actFirstMap n n).points b)
      (ht : P₂.IsStronglyCocartesian (pairJoin (sameLabels n) (surjective_sameLabels n)) t),
      R₂.IsUniversalLosing hG hM _ (surjective_sameLabels n) W v w hT hK ht.toIsHomLift)
    (hf : IsIso ((hoPull (deRhamMap (losesDegreeι L id W v))).map f))
    (hg : IsIso ((hoPull (deRhamMap (losesDegreeι L id W w))).map g)) :
    IsIso ((hoPull (deRhamMap (losesDegreeι L id W (v + w)))).map t) := by
  have hs {A B} := (bijective_kernelMap hE hR₁ hR₂ (isKernelFunctor_kernelSheaves i hG hM n) l₁ l₂
    A B).2
  obtain ⟨c, rfl⟩ := hs f
  obtain ⟨c', rfl⟩ := hs g
  obtain ⟨d, hd, -⟩ := existsUnique_isProduct hE hR₁ hR₂ hP₁ hP₂ hP c c'
  have hc : c.IsIsoLosing hG hM W v := fun {_} =>
    isIsoLosing_of_letter hG hM ((isIso_hoPull_kernelMap_iff i hG hM l₁ l₂ W v c).1 hf)
  have hc' : c'.IsIsoLosing hG hM W w := fun {_} =>
    isIsoLosing_of_letter hG hM ((isIso_hoPull_kernelMap_iff i hG hM l₁ l₂ W w c').1 hg)
  have key : d.IsIsoLosing hG hM W (v + w) :=
    IsProduct.isIsoLosing hG hM hE hR₁ hR₂ hP₁ hP₂ hd hc hc' u₁ u₂
  rw [ht hd rfl rfl]
  exact (isIso_hoPull_kernelMap_iff i hG hM l₁ l₂ W (v + w) d).2 (key _ _)

end SatakeTheory.MainEquivalence.ColourComparison

end
