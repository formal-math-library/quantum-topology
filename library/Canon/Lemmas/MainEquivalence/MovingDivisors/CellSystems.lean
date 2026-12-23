import Canon.Lemmas.ClassicalLanglands.BunUnipotent.RadicalPoints
import Canon.Lemmas.MainEquivalence.MovingDivisors.TripleFrames
import Canon.Lemmas.MainEquivalence.Zeros.LineFunctions
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup

/-!
# Functions that describe a double coset of a Borel subgroup

Let `λ` be a cocharacter that contracts a Borel subgroup `B` of `G`.  The points `b λ (s) h` of `G`
over the fractions of a ring, for points `b` of `B` and `h` of `G` over the ring, are described by
finitely many representations: after multiplication by a power of `s` the entries of their matrices
lie in the ring, and the first rows generate it.

## Main definitions

* `MainEquivalence.IsCellSystem`: matrices with this property.
* `MainEquivalence.HasPositionFunctions`, `MainEquivalence.IsDegeneratePoint`: the two conditions
  for the positions of frames.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands HopfAlgebra LanglandsStatement LanglandsTheory.BunPicard
open AlgebraicGeometry.SchemeTorsor (MapOver)
open scoped MonObj

namespace MainEquivalence

/-- The points where no function of a family is invertible. -/
def commonZeros {k : Type u} [CommRing k] {Z : Over (Spec (CommRingCat.of k))} {I : Type*}
    (h : I → (Z ⟶ lineMonoid k)) : Set Z.left :=
  {t | ∀ q, t ∉ Z.left.basicOpen (coordinateOfMap (h q))}

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)
  {r : ℕ} {d : Fin r → ℕ} (C : ∀ i, Fin (d i + 1) → Fin (d i + 1) → H) (n : Fin r → ℕ)

/-- **Matrices that describe the points `b λ (s) h`**: their entries are, up to powers of `s`,
functions of `b`, `s` and `h` whose first rows generate the unit ideal, and points with such entries
are locally of this form. -/
structure IsCellSystem (c : Contraction P.borelGroup) : Prop where
  isComatrix (i) : FDComod.IsComatrix (k := k) (C i)
  mem_borel (i q) (hq : q ≠ 0) : C i 0 q ∈ P.borel
  exists_function (i) : ∃ Φ : Fin (d i + 1) → Fin (d i + 1) →
      ((P.borelGroup ⊗ lineMonoid k) ⊗ hopfGroup k H ⟶ lineMonoid k),
    (∀ p q {W : Over (Spec (CommRingCat.of k))} (b : W ⟶ P.borelGroup) (u : W ⟶ lineUnits k)
      (h : W ⟶ hopfGroup k H), lift (lift b (u ≫ lineUnitsInclusion k)) h ≫ Φ p q =
        (u ≫ lineUnitsInclusion k) ^ n i * (((b ≫ P.borelInclusion) *
          (u ≫ c.cocharacter ≫ P.borelInclusion) * h) ≫ lineMonoidEquiv.symm (C i p q))) ∧
    Ideal.span (Set.range fun q => coordinateOfMap (Φ 0 q)) = ⊤
  exists_frames {R : CommAlgCat.{u} k} {s : R} (hs : s ∈ nonZeroDivisors R)
    (δ : (algSpec (.of k)).obj (op (.of k (Localization.Away s))) ⟶ hopfGroup k H)
    (f : ∀ i, Fin (d i + 1) → Fin (d i + 1) → R)
    (hf : ∀ i p q, algebraMap R (Localization.Away s) (f i p q) =
      algebraMap R _ s ^ n i * lineMonoidEquiv (δ ≫ lineMonoidEquiv.symm (C i p q)))
    (hf' : ∀ i, Ideal.span (Set.range (f i 0)) = ⊤) (p : PrimeSpectrum R) :
    ∃ a ∉ p.asIdeal, ∃ (b : (algSpec (.of k)).obj (op (.of k (Localization.Away a))) ⟶ P.borelGroup)
      (h : (algSpec (.of k)).obj (op (.of k (Localization.Away a))) ⟶ hopfGroup k H),
      ∀ {W : Over (Spec (CommRingCat.of k))}
        (x : W ⟶ (algSpec (.of k)).obj (op (.of k (Localization.Away a))))
        (y : W ⟶ (algSpec (.of k)).obj (op (.of k (Localization.Away s)))) (u : W ⟶ lineUnits k),
        x ≫ (algSpec (.of k)).map (CommAlgCat.ofHom (Algebra.algHom k R _)).op =
          y ≫ (algSpec (.of k)).map (CommAlgCat.ofHom (Algebra.algHom k R _)).op →
        u ≫ lineUnitsInclusion k =
          y ≫ (algSpec (.of k)).map (CommAlgCat.ofHom (Algebra.algHom k R _)).op ≫ lineFunction s →
        y ≫ δ = (x ≫ b ≫ P.borelInclusion) * (u ≫ c.cocharacter ≫ P.borelInclusion) * (x ≫ h)

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable {P} [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  {A₀ S A : CommAlgCat.{u} k} {F : SchemeTorsor P.borelGroup (X ⊗ (algSpec (.of k)).obj (op A₀))}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {g : A₀ ⟶ S}
  {f : S ⟶ A} {E : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op A))}
  {s : SectionOfLine ℓ}
  (θ : MapOver (s.partMap f ≫ X ◁ (algSpec (.of k)).map (g ≫ f).op)
    (E.pullback (s.partMap f)) (inducedAlong P.borelInclusion F))

/-- All entries of the matrices at the position of frames extend, up to powers of the section. -/
def HasPositionFunctions : Prop :=
  ∀ i p q, ∃ h, IsPositionFunction θ (n i) (lineMonoidEquiv.symm (C i p q)) h

/-- A point of the base over which the first row of one of the matrices has a common zero. -/
def IsDegeneratePoint (x : PrimeSpectrum A) : Prop :=
  ∃ (i : Fin r) (t : (tripleFrames F ℓ g f E).tot.left),
    (∀ q h, IsPositionFunction θ (n i) (lineMonoidEquiv.symm (C i 0 q)) h →
      t ∉ (tripleFrames F ℓ g f E).tot.left.basicOpen (coordinateOfMap h)) ∧
    ((tripleFrames F ℓ g f E).proj ≫ snd X _).left t = x

end MainEquivalence
