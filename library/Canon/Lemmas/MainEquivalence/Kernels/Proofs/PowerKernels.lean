import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.PowerClasses
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.MapsFromUnit

/-!
# Maps from the unit kernel and representations of a power

A Satake functor takes the representations of a power of the dual group to Hecke colours with
several labels.  The irreducible ones are exterior products.  So the kernel of the unit has no maps
to the kernel of an irreducible representation that is not trivial.

## Main results

* `MainEquivalence.exists_exteriorProduct_iso_of_simple`: irreducible representations of a power.
* `MainEquivalence.eq_zero_of_isActionKernelClass_power`: maps out of the unit kernel.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits ClassicalLanglands SSet MonoidalCategory
  LanglandsStatement DerivedGeometry SatakeTheory SatakeTheory.MainEquivalence
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (animatedPointsMap classifyingHom)
open DerivedGeometry.Prestack (isStableCategory_qcoh SheafClasses pullbackClass sheafClass)

noncomputable section

namespace MainEquivalence

section Power

variable {k A K : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [CommRing K] [HopfAlgebra k K]

/-- Exterior products of trivial representations are trivial. -/
theorem nonempty_exteriorProduct_iso_unit {n : ℕ} (p : Fin n → (A →ₐc[k] K))
    {V : Fin n → FDComod.{u, u} k A} (hV : ∀ i, Nonempty (V i ≅ 𝟙_ _)) :
    Nonempty (exteriorProduct p V ≅ 𝟙_ _) := by
  induction n with
  | zero => exact ⟨Iso.refl _⟩
  | succ n ih =>
    obtain ⟨i⟩ := ih (fun a => p a.succ) fun a => hV a.succ
    rw [exteriorProduct, List.ofFn_succ]
    exact ⟨(((FDComod.corestrict (p 0).toCoalgHom).mapIso (hV 0).some ≪≫
      (Functor.Monoidal.εIso (FDComod.corestrict (p 0).toCoalgHom)).symm) ⊗ᵢ i) ≪≫ λ_ _⟩

/-- **Irreducible representations of a power** are exterior products of irreducible
representations. -/
theorem exists_exteriorProduct_iso_of_simple [IsAlgClosed k] [CharZero k]
    [ConnectedSpace (PrimeSpectrum A)] (hA : HopfAlgebra.IsReductive k A) {n : ℕ}
    (e : affineGroupFunctor k K ≅ powerGroup k A (n + 1)) {p : Fin (n + 1) → (A →ₐc[k] K)}
    (hp : ∀ (R : CommAlgCat.{u} k) (g : HopfAlgebra.Points k K R) i,
      (e.hom.app R).hom g i = pointsPrecomp (p i) R g) (U : FDComod.{u, u} k K) [Simple U] :
    ∃ V : Fin (n + 1) → FDComod.{u, u} k A, (∀ i, Simple (V i)) ∧
      Nonempty (U ≅ exteriorProduct p V) := by
  obtain ⟨-, h⟩ := exists_sum_exterior hA e hp
  obtain ⟨m, S, b, V, ⟨hb⟩, ⟨i⟩, hV, hS⟩ := h U
  obtain ⟨a, ha⟩ : ∃ a, b.ι a ≠ 0 := by
    by_contra! h
    refine id_nonzero U (i.inv_hom_id.symm.trans ?_)
    rw [← Category.id_comp i.hom, ← IsBilimit.total hb, Finset.sum_eq_zero fun a _ => by
      rw [h, comp_zero], zero_comp, comp_zero]
  have : Mono (b.ι a ≫ i.hom) := inferInstance
  have : IsIso (b.ι a ≫ i.hom) := isIso_of_mono_of_nonzero fun h => ha
    ((cancel_mono i.hom).1 (h.trans zero_comp.symm))
  exact ⟨V a, hV a, ⟨(asIso (b.ι a ≫ i.hom)).symm ≪≫ (hS a).some⟩⟩

end Power

section PowerKernels

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.Pinning k H Λ} {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (θ : CanonicalSquareRoot X.hom) (hHd : HopfAlgebra.IsReductive k Hd) (hdual : P.IsDual Pd)
  (hη : IsClassifyingStack k Hd η) (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {n s : ℕ} {e : Fin (n + 1) → Fin s} (he : Function.Injective e)
  {K : Type u} [CommRing K] [HopfAlgebra k K] {b : affineGroupFunctor k K ≅ powerGroup k Hd (n + 1)}
  {p : Fin (n + 1) → (Hd →ₐc[k] K)} (hp : ∀ (R : CommAlgCat.{u} k) (g : HopfAlgebra.Points k K R) i,
    (b.hom.app R).hom g i = pointsPrecomp (p i) R g)

include hL hH θ hHd hdual hη hS he hp

/-- **No maps from the unit kernel to the kernel of an irreducible representation** of the power of
the dual group, but for the trivial one. -/
theorem eq_zero_of_isActionKernelClass_power {W : FDComod.{u, u} k K} [Simple W]
    (hW : IsEmpty (W ≅ 𝟙_ _)) {f : SheafClasses (prestackPower BG (n + 1))}
    (hf : IsRepresentationClass (Z := prestackPower BG (n + 1))
      (animatedPointsMap (classifyingHom b.hom) ≫ powerClassifyingMap η (n + 1)) (degreeZero W) f)
    {M N : StableHomotopy (isStableCategory_qcoh (labelsActionFibre L e).deRham)}
    (hM : IsActionKernelClass S hG e 1 (sheafClass M.as.as))
    (hN : IsActionKernelClass S hG e (pullbackClass (spreadValues X BG n) f) (sheafClass N.as.as))
    (g : M ⟶ N) : g = 0 := by
  obtain ⟨V, hV, ⟨i⟩⟩ := exists_exteriorProduct_iso_of_simple hHd b hp W
  obtain ⟨j, hj⟩ : ∃ j, IsEmpty (V j ≅ 𝟙_ _) := by
    by_contra! h
    exact hW.false (i ≪≫ (nonempty_exteriorProduct_iso_unit p fun a => h a).some)
  obtain ⟨c, hc, -⟩ := exists_isRepresentationClass hη
  have hK := isClassifyingStack_power hη b
  obtain ⟨c', hc', -⟩ := exists_isRepresentationClass hK
  rw [eq_of_isRepresentationClass hK i hf (hc' _),
    pullbackClass_spreadValues hη hp (fun a => hc (degreeZero (V a))) (hc' _) X,
    ← Equiv.ulift.{u}.prod_comp] at hN
  have (a : Labels.{u} n) : Simple (V a.down) := hV _
  exact eq_zero_of_isActionKernelClass hL hH θ hHd hdual hη hS (V := fun a => V a.down)
    (i₀ := ⟨j⟩) hj (fun a => hc _) he hM hN g

end PowerKernels

end MainEquivalence

end
