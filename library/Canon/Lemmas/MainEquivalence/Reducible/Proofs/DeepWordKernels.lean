import Canon.Lemmas.MainEquivalence.DeepCoweights.ProportionalWeights
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.DeepKernels
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.PowerLosses
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.WeightLosses
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordProjections
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FactorKernels
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.DeepWordValues

/-!
# Kernels of deep words

The colour of a word of representations of the dual group acts on bundles with a kernel on chains of
modifications.  For a deep word, the weights of the representations leave room between two deep
types `N` and `N + d`: modifications within this room respect the reductions of deep bundles to a
parabolic subgroup.

So let the last bundle of a chain come from a bundle of type `N` for the Levi subgroup, and take a
crystal that vanishes below the type `N + d`.  The chain counts only if it comes from a chain for
the Levi subgroup that loses the degree of the word.

## Main results

* `SatakeTheory.MainEquivalence.eq_of_hasDegree`: the degree of a word whose kernel does not vanish.
* `SatakeTheory.MainEquivalence.eventually_vanishesAt_pointsOff`: the other chains do not count.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands CurveField DerivedGeometry Filter
  HopfAlgebra InfinityCat LanglandsSpectral LanglandsStatement MonoidalCategory Opposite Simplicial
  SSet TensorProduct _root_.MainEquivalence
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open DerivedGeometry.Prestack (point sheafClass toPoint)
open LanglandsTheory (leftFibrations_chains)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.ModuleFibre SatakeTheory.Parabolic SatakeTheory.Tori

namespace SatakeTheory.MainEquivalence

/-- **The class of a half-twisted crystal** vanishes at tuples over the bundles where it does. -/
theorem vanishesAt_tupleCrystal {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
    {X : Over (Spec (CommRingCat.of k))} {L : StackLine (bunStack X (hopfGroup k H))} {s : ℕ}
    {U : ObjectProperty (bunStack X (hopfGroup k H)).obj}
    (hU : ∀ {a b : (bunStack X (hopfGroup k H)).obj}, (a ⟶ b) → U a → U b)
    {T : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}) _⦋0⦌}
    (hT : vanishingHalfTwistedProd L U _ (hoObj T)) {a : (rootedTuples L s).obj}
    (ha : IsField ((rootedTuples L s).p.obj a)) (h : U a.fst.point) :
    VanishesAt (sheafClass (tupleCrystal (k := k) T)) a :=
  vanishesAt_sheafClass ha (_root_.MainEquivalence.vanishesAt_iff_zeroOver.2 fun y ⟨f⟩ =>
    hT y (hU f.fst.point h))

section Factor

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))} {B : Prestack k}

/-- **The kernel of a colour with a shift** is the shift of the kernel of the colour. -/
theorem exists_isActionKernelClass_of_withFactor (hH : IsReductive k H)
    {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    {hL : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
    {S : representationFamily X B ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : PreservesValuesAndColimits (representationFamily.proj X B)
      (automorphicFamily.proj k H X) S) {n s : ℕ} {e : Fin (n + 1) → Fin s}
    {E : sheafColours (point k)} {w : ℤ}
    (hE : ∀ (Y : Prestack k) (M N : Prestack.qcohHo.obj (op Y)),
      IsShift (Prestack.QCoh Y : SSet.{u + 1}) w M.as.as N.as.as →
        Nonempty ((toSheafColours Y).obj M ⊗ (colourPullback (toPoint Y)).obj E ≅
          (toSheafColours Y).obj N)) {M : sheafColours (spreadPrestack X B (Labels.{u} n))} {f}
    (h : IsActionKernelClass S hL e (toSkeleton (LabelWord.withFactor E M)) f) :
    ∃ f₀, IsActionKernelClass S hL e (toSkeleton M) f₀ ∧
      f = f₀ * Prestack.pullbackClass (toPoint _) (toSkeleton E) := by
  have hG := (leftFibrations_chains (X := X) hH).1
  obtain ⟨𝒦, h𝒦⟩ := exists_isActionKernel hS.choose hL e hG
  exact ⟨_, h𝒦.isActionKernelClass hG M, (h.unique hS.choose hG (h𝒦.isActionKernelClass hG _)).trans
    (h𝒦.toSkeleton_withFactor hH hS hE M)⟩

end Factor

section Degrees

variable {k H Λ A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [ConnectedSpace (PrimeSpectrum A)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : point k ⟶ schemeDeRham X} (hH : IsReductive k H)
  (hA : IsReductive k A) {P : Pinning k H Λ} {Pd : Pinning k A (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) {B : Prestack k} {η : classifyingPoints k A ⟶ B.obj}
  (hη : IsClassifyingStack k A η)
  {S : representationFamily X B ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S) {G : _} (hR : IsRealisation η G)
  {φ : A →ₐc[k] AddMonoidAlgebra k ℤ}
  {V : (levelRepresentations φ).FullSubcategoryᵒᵖ ⥤ sheafColours B} [V.Monoidal]
  (hV : DualPairing (levelValues φ ⋙ hR.sheaves) V)
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hL : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}

include hH hA hdual hη hS hV in
/-- **The degree of a word** is unique if its kernel does not vanish. -/
theorem eq_of_hasDegree {a : LabelWord x (levelRepresentations φ).FullSubcategory} {w w' : ℤ}
    (h : HasDegree a w) (h' : HasDegree a w') {s : ℕ} {e : Fin (a.length + 1) → Fin s} {f}
    (hf : IsActionKernelClass S hL e (toSkeleton (a.colour V)) f) {c : (labelsActionFibre L e).obj}
    (hc : IsField ((labelsActionFibre L e).p.obj c)) (hc' : ¬ VanishesAt f c) : w = w' := by
  obtain ⟨b, d, hb, hd, rfl⟩ := h
  obtain ⟨b', d', hb', hd', rfl⟩ := h'
  choose U' hU' hU'' using hV.exists_isRepresentationClass
  rw [toSkeleton_wordColour] at hf
  let r (b : ℤ) (d : Fin a.length → ℤ) (j : Labels.{u} a.length) : ℤ :=
    Fin.cons (α := fun _ => ℤ) b d j.down
  have hr (b d) : ∑ j, r b d j = b + ∑ j, d j :=
    (Equiv.ulift.sum_comp (Fin.cons (α := fun _ => ℤ) b d)).trans (Fin.sum_univ_succ _)
  have hW : FDComod.weightSpace P.torus (FDComod.unitObj k H) 0 = ⊤ :=
    Submodule.eq_top_iff'.2 fun c => FDComod.mem_weightSpace_unitObj P.torus c
  have key := hf.losesDegree_sum hH hA hdual hη hS (Module.finrank_self k) hW (fun _ => hU'' _)
    (w := r b d - r b' d') (fun j κ hκ => ?_) hc hc'
  · have h₀ := hf.losesDegree_sum hH hA hdual hη hS (Module.finrank_self k) hW (fun _ => hU'' _)
      (w := 0) (fun j κ hκ => map_zero κ) hc hc'
    have := eq_of_losesDegree (Module.finrank_self k) hc key h₀
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hr, Pi.zero_apply,
      Finset.sum_const_zero] at this
    exact sub_eq_zero.1 this
  have p := (hU' (wordLabel a j)).some
  have := BraidedCategory.exactPairing_swap ((levelValues φ).obj (wordLabel a j))
    (U' (wordLabel a j))
  obtain ⟨v, -, hv⟩ := (Submodule.ne_bot_iff _).1 (FDComod.weightSpace_neg_ne_bot Pd.torus
    (V' := (levelValues φ).obj (wordLabel a j)) hκ)
  have h₂ {m m' : ℤ} (hm : HasWeight (degreeCocharacter k A) m (wordLabel a j).obj)
      (hm' : HasWeight (degreeCocharacter k A) m' (wordLabel a j).obj) : m = m' :=
    hm'.eq_of_weightSpace_ne_bot ((Submodule.ne_bot_iff _).2
      ⟨v, FDComod.mem_weightSpace.2 (hm v), hv⟩)
  rw [map_zero]
  refine (sub_eq_zero.2 ?_).symm
  obtain ⟨j⟩ := j
  induction j using Fin.cases with
  | zero => exact h₂ hb hb'
  | succ j => exact h₂ (hd j) (hd' j)

end Degrees

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)] (hG : HopfAlgebra.IsReductive k H)
  {P : HopfAlgebra.Pinning k H Λ} (hGd : HopfAlgebra.IsReductive k Hd)
  {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd) {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S) {x : point k ⟶ schemeDeRham X}
  {G : _} (hR : IsRealisation η G) {φ : Hd →ₐc[k] AddMonoidAlgebra k ℤ}
  {V' : (levelRepresentations φ).FullSubcategoryᵒᵖ ⥤ sheafColours BG} [V'.Monoidal]
  (hV' : DualPairing (levelValues φ ⋙ hR.sheaves) V')
  -- the Levi subgroup
  {μ : Module.Dual ℤ Λ} (hμ : P.IsDominant μ.toAddMonoidHom) {l : Module.Dual ℤ Λ →+ ℤ}
  (hl : Pd.IsDominant l) (hlr : Pd.toBorelTorus.radicalCoroots l = l)
  (hlμ : ∀ α ∈ Pd.positiveRoots, ∀ c, Pd.IsCoroot α c → (l α = 0 ↔ c μ = 0))
  -- deep types
  {I F : Type u} [Finite I] {C₀ : CellDatum k H I Λ (Λ →+ ℤ)} [C₀.P.IsReduced] {b : C₀.P.Base}
  {n : b.support → ℕ} {V : ∀ i : b.support, C₀.FundamentalRep b i (n i)} [Field F] [Algebra k F]
  [IsCurveField k F] {C : TwoChartCover X.hom} {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F}
  (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
  (R : RootDecomposition P.torus C₀.P) (hC₀ : C₀.torus = P.torus) {j₀ : b.support}
  (hj₀ : μ (C₀.P.root j₀) < 0) (hj₀' : ∀ j ∈ b.support, j ≠ j₀ → μ (C₀.P.root j) = 0)
  {q : Λ →+ ℤ} (β : CellDatum.DeepTypes V q μ.toAddMonoidHom j₀)
  -- the lines
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R' : StackLine (bunStack X (hopfGroup k
    (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom)))}
  (i : StackLine.Iso (L'.tensor (R'.tensor R')) (L.pullback (bunHopfMap X
    (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction P.torus) μ.toAddMonoidHom)))))
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hL : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  -- the character of the Levi subgroup
  {W : FDComod.{u, u} k (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom)}
  (hW : Module.finrank k W = 1) {ω : Λ}
  (hW' : FDComod.weightSpace (leviPinning hG P hμ).torus W ω = ⊤)
  (hω : ∀ ν : Module.Dual ℤ Λ, ν ω = -l ν) {m : ℤ} (hm : l μ = m)

include hG hGd hdual hη hS hV' hl hlr hlμ hψ hδ R hC₀ hj₀ hj₀' hW hW' hω hm in
/-- **The colours of deep words act within the Levi subgroup**: on crystals that vanish below a deep
stratum, the other chains with their last bundle in the part of the Levi subgroup do not count. -/
theorem eventually_vanishesAt_pointsOff :
    ∀ᶠ N in atTop, ∀ {d a}, IsDeepWord (x := x) Pd β m N d a → ∀ {w : ℤ}, HasDegree a w →
      ∀ {E : sheafColours (point k)} {r : ℤ}
        (_ : ∀ (Y : Prestack k) (M N : Prestack.qcohHo.obj (op Y)),
          IsShift (Prestack.QCoh Y : SSet.{u + 1}) r M.as.as N.as.as →
            Nonempty ((toSheafColours Y).obj M ⊗ (colourPullback (toPoint Y)).obj E ≅
              (toSheafColours Y).obj N))
        {s : ℕ} {e : Fin (a.length + 1) → Fin s} {f}
        (_ : IsActionKernelClass S hL e (toSkeleton (LabelWord.withFactor E (a.colour V'))) f)
        {T : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}) _⦋0⦌}
        (_ : vanishingHalfTwistedProd L (β.below C δ (genus k F) (N + d)) _ (hoObj T)),
        ∀ z ∈ pointsOff ((losesDegreeι L' e W w).comp (twistedLifts i _)),
          IsField ((curveLifts i (toLastPart _)).p.obj z) →
            β.leviPart C δ (genus k F) N hC₀ (lastLift z) → VanishesAt f z.fst ∨
              VanishesAt (sheafClass (tupleCrystal (k := k) T)) ((labelsFirst L e).obj z.fst) := by
  have hω' : ∃ a b : ℕ, a ≠ 0 ∧ a • ω = b • (V j₀).weight 0 := by
    obtain ⟨p, r, hp, hr, h⟩ :=
      (V j₀).exists_mul_apply_weight_eq hG hGd hdual hμ hl hlr hlμ R hj₀ hj₀'
    lift p to ℕ using hp.le
    lift r to ℕ using hr.le
    refine ⟨r, p, by omega, sub_eq_zero.1 <|
      (Module.forall_dual_apply_eq_zero_iff ℤ _).1 fun ν => ?_⟩
    have := h ν
    simp only [map_sub, map_nsmul, hω, nsmul_eq_mul]
    linarith
  have key := eventually_vanishesAt_of_mem_pointsOff hG hGd hdual hη hS hψ hδ R hC₀ hC₀ hj₀ hj₀' β i
    hW (P' := (leviPinning hG P hμ).toBorelTorus) rfl hW' hω' hL
  choose U' hU' hU'' using hV'.exists_isRepresentationClass
  refine key.mono fun N hN d a ha w hw E r hE s e f hf T hT z hz hz' hz'' => ?_
  obtain ⟨f₀, hf₀, rfl⟩ := exists_isActionKernelClass_of_withFactor hG hS.1 hE hf
  by_cases h₀ : VanishesAt f₀ z.fst
  · exact .inl (h₀.mul _)
  obtain rfl := eq_of_hasDegree hG hGd hdual hη hS hR hV' hw ha.1 hf₀ hz' h₀
  obtain ⟨-, ⟨p, p', hp, hp', hpq⟩, -⟩ := ha
  rw [toSkeleton_wordColour] at hf₀
  let r (i : b.support) (j : Labels.{u} a.length) : ℤ :=
    Fin.cons (α := fun _ => ℤ) (p i) (fun j => p' j i) j.down
  have hr (i : b.support) : ∑ j, r i j = p i + ∑ j, p' j i :=
    (Equiv.ulift.sum_comp (Fin.cons (α := fun _ => ℤ) (p i) fun j => p' j i)).trans
      (Fin.sum_univ_succ _)
  refine (hN (U := fun j => U' (wordLabel a j)) (fun _ => hU'' _) hf₀ (p := r) (fun i j => ?_)
    (fun i => (hr i).symm ▸ hpq i) (fun y hy h => vanishesAt_tupleCrystal
      (β.isOpenPart_below C δ (genus k F) (N + d)).of_hom hT hy h) z ?_ hz' hz'').imp_left (·.mul _)
  · refine hasWeightsLE_of_exactPairing (hU' _).some ?_
    obtain ⟨j⟩ := j
    induction j using Fin.cases with
    | zero => exact hp i
    | succ j => exact hp' j i
  · have h : -(d * μ ω) = d * m := by rw [hω, hm]; ring
    exact h ▸ hz

end SatakeTheory.MainEquivalence

end
