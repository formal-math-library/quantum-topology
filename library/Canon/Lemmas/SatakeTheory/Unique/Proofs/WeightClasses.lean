import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.WeightLine
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.GeneratingLineBundle
import Canon.Lemmas.SatakeTheory.Unique.Proofs.ClassifyingSheaves
import Canon.Lemmas.SatakeTheory.Unique.Proofs.RepresentationSheaf

/-!
# Characters of a diagonalisable group as classes of sheaves

The sheaves of the characters of a diagonalisable group on its classifying stack multiply like the
characters, and restriction along a homomorphism restricts the characters.

## Main results

* `SatakeTheory.exists_weightClass`: the classes.
* `SatakeTheory.pullbackClass_weightClass`: restriction along homomorphisms.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack
open scoped TensorProduct

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k} {X : Type} [AddCommGroup X]
  {η : classifyingPoints k (AddMonoidAlgebra k X) ⟶ Z.obj}

/-- **Characters give classes of sheaves**, multiplicatively. -/
theorem exists_weightClass (hη : IsClassifyingStack k (AddMonoidAlgebra k X) η) :
    ∃ E : Multiplicative X →* SheafClasses Z, ∀ (χ : X) (M : ComoduleComplex k _),
      M.IsWeightLine χ → IsRepresentationClass η M (E (.ofAdd χ)) := by
  obtain ⟨c, hc, hone, hmul⟩ := exists_isRepresentationClass hη
  choose N hN using ComoduleComplex.exists_isWeightLine (k := k) (X := X)
  have key : ∀ {n : ℕ} {M : Fin n → ComoduleComplex k (AddMonoidAlgebra k X)} {χ : Fin n → X}
      {T : ComoduleComplex k (AddMonoidAlgebra k X)}, (∀ i, (M i).IsWeightLine (χ i)) →
      T.IsWeightLine (∑ i, χ i) →
        Nonempty (ComoduleTuple.tensorPoint M ≅ ComoduleTuple.point T) := by
    intro n M χ T hM hT
    have h := ComoduleComplex.IsWeightLine.tensor (S := Finset.univ) fun i _ => hM i
    rw [← LanglandsStatement.fibre_fold_eq_univ n] at h
    exact h.nonempty_point_iso (by rwa [LanglandsStatement.fibre_fold_eq_univ n])
  have hzero : c (N 0) = 1 := hone _ (key (χ := ![]) (fun i => i.elim0) (by simpa using hN 0))
  have hadd : ∀ {χ ψ : X} {M M' T : ComoduleComplex k (AddMonoidAlgebra k X)}, M.IsWeightLine χ →
      M'.IsWeightLine ψ → T.IsWeightLine (χ + ψ) → c T = c M * c M' := fun {χ ψ} {M M' T} h h' hT =>
    hmul _ _ _ (key (χ := ![χ, ψ]) (fun i => by fin_cases i; exacts [h, h']) (by simpa using hT))
  refine ⟨⟨⟨fun χ => c (N χ.toAdd), hzero⟩, fun χ ψ => hadd (hN _) (hN _) (hN _)⟩,
    fun χ M hM => ?_⟩
  have h := hadd (hN χ) (hN 0) (T := M) (by rwa [add_zero])
  rw [hzero, mul_one] at h
  exact (congrArg (IsRepresentationClass η M) h).mp (hc M)

variable {Z' : Prestack k} {X' : Type} [AddCommGroup X']
  {η' : classifyingPoints k (AddMonoidAlgebra k X') ⟶ Z'.obj}

omit [CharZero k] in
/-- A weight line restricts to that of the image of its weight. -/
theorem isWeightLine_restrict (φ : X →+ X') {χ : X} {M : ComoduleComplex k (AddMonoidAlgebra k X)}
    (h : M.IsWeightLine χ) :
    (M.restrict (AddMonoidAlgebra.mapDomainBialgHom k φ)).IsWeightLine (φ χ) := by
  obtain ⟨hd, v, hv, hv₀, hs, hc⟩ := h
  refine ⟨hd, v, hv, hv₀, hs, ?_⟩
  refine (congrArg ((AddMonoidAlgebra.mapDomainBialgHom k φ :
    AddMonoidAlgebra k X →ₗ[k] AddMonoidAlgebra k X').lTensor M.toComod.carrier) hc).trans ?_
  exact congrArg (v ⊗ₜ[k] ·) (AddMonoidAlgebra.mapDomain_single (f := φ) (a := χ) (r := (1 : k)))

/-- **Restriction along a homomorphism restricts the characters.** -/
theorem pullbackClass_weightClass (φ : X →+ X') {f : Z' ⟶ Z}
    (hη' : IsClassifyingStack k (AddMonoidAlgebra k X') η')
    (hf : IsInducedClassifyingMap (AddMonoidAlgebra.mapDomainBialgHom k φ) η' η f) {χ : X}
    {c : SheafClasses Z} {c' : SheafClasses Z'}
    (hc : ∀ M : ComoduleComplex k _, M.IsWeightLine χ → IsRepresentationClass η M c)
    (hc' : ∀ M : ComoduleComplex k _, M.IsWeightLine (φ χ) → IsRepresentationClass η' M c') :
    pullbackClass f c = c' := by
  obtain ⟨M, hM⟩ := ComoduleComplex.exists_isWeightLine (k := k) χ
  exact ((hc M hM).pullbackClass hf).unique hη' (hc' _ (isWeightLine_restrict φ hM))

end SatakeTheory

end
