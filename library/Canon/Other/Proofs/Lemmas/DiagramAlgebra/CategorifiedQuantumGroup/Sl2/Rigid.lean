import Canon.Other.Proofs.Lemmas.Category.RigidFamily.K0
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.GrassmannianModel.TorsionFree
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Sl2.Classification
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Sl2.HomBound
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Sl2Generation

/-!
# The rigid family of canonical 1-morphisms for `sl₂`

Over a domain the shifts of the canonical products of two divided powers form a rigid family, and
every 1-morphism is a retract of a finite sum of them.

## Main results

* `Canon.CategorifiedQuantumGroup.isRigidFamily_canonicalMorphism`
* `Canon.CategorifiedQuantumGroup.isRetractSpanning_canonicalMorphism`
-/

noncomputable section

open CategoryTheory

namespace Canon.CategorifiedQuantumGroup

open TwoPresentation

variable {k : Type*} [CommRing k] {P : KLRParameters (CartanDatum.typeA 1) k} {n m : ℤ}

variable [P.IsCyclic] [IsDomain k]

/-- The shifts of the products `E^(a) F^(b) 1_n` form a rigid family when `n + m ≤ 0`. -/
theorem isRigidFamily_divEF (hnm : n + m ≤ 0) :
    IsRigidFamily k (fun p : Sl2Exponents n m × ℤ =>
      (divEF P p.1.1.1 p.1.1.2 p.1.2).shiftBy p.2)
        Prod.snd :=
  isRigidFamily_shift (fun p : Sl2Exponents n m =>
      divEF P p.1.1 p.1.2 p.2)
    (fun p => divEF_end_eq_smul p.2 (by have := p.2; omega))
    (fun p c hc => eq_zero_of_smul_id_divEF p.2 hc)
    (fun p q t hne ht => divEF_hom_eq_zero p.2 q.2 (by have := p.2; omega)
      (hne.imp_left fun hh he => hh (Subtype.ext he)) ht)

/-- The shifts of the products `F^(b) E^(a) 1_n` form a rigid family when `0 ≤ n + m`. -/
theorem isRigidFamily_divFE (hnm : 0 ≤ n + m) :
    IsRigidFamily k (fun p : Sl2Exponents n m × ℤ =>
      (divFE P p.1.1.1 p.1.1.2 p.1.2).shiftBy p.2)
        Prod.snd :=
  isRigidFamily_shift (fun p : Sl2Exponents n m =>
      divFE P p.1.1 p.1.2 p.2)
    (fun p => divFE_end_eq_smul p.2 (by have := p.2; omega))
    (fun p c hc => eq_zero_of_smul_id_divFE p.2 hc)
    (fun p q t hne ht => divFE_hom_eq_zero p.2 q.2 (by have := p.2; omega)
      (hne.imp_left fun hh he => hh (Subtype.ext he)) ht)

/-- The shifts of the canonical 1-morphisms form a rigid family. -/
theorem isRigidFamily_canonicalMorphism :
    IsRigidFamily k (fun p : Sl2Exponents n m × ℤ =>
      (canonicalMorphism P p.1).shiftBy p.2) Prod.snd := by
  rcases le_or_gt (n + m) 0 with hnm | hnm
  · convert isRigidFamily_divEF (P := P) hnm using 2 with p
    exact congrArg (Completion.shiftBy p.2)
      (canonicalMorphism_of_le p.1.2 (by have := p.1.2; omega))
  · convert isRigidFamily_divFE (P := P) hnm.le using 2 with p
    exact congrArg (Completion.shiftBy p.2)
      (canonicalMorphism_of_lt p.1.2 (by have := p.1.2; omega))

omit [P.IsCyclic] [IsDomain k] in
/-- Every 1-morphism is a retract of a finite sum of shifts of canonical 1-morphisms. -/
theorem isRetractSpanning_canonicalMorphism :
    IsRetractSpanning (fun p : Sl2Exponents n m × ℤ =>
      (canonicalMorphism P p.1).shiftBy p.2) := fun M => by
  have key : ∃ (ι : Type) (_ : Fintype ι)
      (Y : ι → Completion (presentation sl2RootDatum P) n m)
      (u : ∀ i, M ⟶ Y i) (v : ∀ i, Y i ⟶ M),
      (∀ i, ∃ p : Sl2Exponents n m × ℤ,
        Nonempty (Y i ≅ (canonicalMorphism P p.1).shiftBy p.2)) ∧
        ∑ i, u i ≫ v i = 𝟙 M := by
    rcases le_or_gt (n + m) 0 with hnm | hnm
    · obtain ⟨ι, hι, Y, u, v, hY, h⟩ := isSummandOfSum_divEF M
      refine ⟨ι, hι, Y, u, v, fun i => ?_, h⟩
      obtain ⟨a, b, hab, t, e⟩ := hY i
      exact ⟨(⟨(a, b), hab⟩, t), by rwa [canonicalMorphism_of_le hab (by omega)]⟩
    · obtain ⟨ι, hι, Y, u, v, hY, h⟩ := isSummandOfSum_divFE M
      refine ⟨ι, hι, Y, u, v, fun i => ?_, h⟩
      obtain ⟨a, b, hab, t, e⟩ := hY i
      exact ⟨(⟨(a, b), hab⟩, t), by rwa [canonicalMorphism_of_lt hab (by omega)]⟩
  obtain ⟨ι, hι, Y, u, v, hY, h⟩ := key
  choose p e using hY
  exact ⟨ι, hι, p, fun i => u i ≫ (e i).some.hom, fun i => (e i).some.inv ≫ v i,
    by simpa using h⟩

end Canon.CategorifiedQuantumGroup

end
