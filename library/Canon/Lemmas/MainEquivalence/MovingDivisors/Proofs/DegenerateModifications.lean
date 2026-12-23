import Canon.Lemmas.MainEquivalence.LocallyClosed.ResiduePoints
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.DegeneratePoints
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ModificationPositions
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PositionEquations

/-!
# Degenerate modifications

Let matrices describe a double coset of a Borel subgroup of `G`, and consider the modifications of a
bundle for `G` that is induced from one for the Borel subgroup.  Those at which the entries of the
matrices extend, up to powers of the section, are a closed part.  Those among them that avoid the
degenerate ones, at which the first row of a matrix has common zeros, are an open part of it.

## Main definitions

* `MainEquivalence.extendedEntries`, `MainEquivalence.degenerateEntries`: the two conditions.

## Main results

* `MainEquivalence.cutOut_extendedEntries`, `MainEquivalence.cutOut_degenerateEntries`: their
  equations.
* `MainEquivalence.mem_avoiding_iff_isDegeneratePoint`: modifications that avoid the degenerate
  ones.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement HopfAlgebra
open DerivedGeometry.ClassicalPrestack (restrictPoints exists_residuePoint)
open LanglandsTheory.BunPicard (inducedFunctor)
open LanglandsTheory.Kashiwara (CutOut avoiding cutOut_avoiding cutOut_avoiding_of_isReduced)
open scoped MonObj

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} {X : Over (Spec (CommRingCat.of k))}
  {S : CommAlgCat.{u} k} {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))}
  {s : SectionOfLine ℓ}

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable {E₀ : BunPoint X P.borelGroup} {g : E₀.algebra ⟶ S} {r : ℕ} {d : Fin r → ℕ}
  (C : ∀ i, Fin (d i + 1) → Fin (d i + 1) → H) (n : Fin r → ℕ)

variable (s g) in
/-- The modifications at which the entries of the matrices extend, up to powers of the section. -/
def extendedEntries : ObjectProperty
    (s.modifications ((inducedFunctor X P.borelInclusion).obj E₀) g).obj :=
  fun a => HasPositionFunctions (F := E₀.torsor) C n (modificationMap a)

variable {C n} {a b : (s.modifications ((inducedFunctor X P.borelInclusion).obj E₀) g).obj}

theorem extendedEntries_of_hom (m : a ⟶ b) (ha : extendedEntries s g C n a) :
    extendedEntries s g C n b := by
  intro i p q
  obtain ⟨h, hh⟩ := ha i p q
  exact ⟨_, IsPositionFunction.comp_tripleMap (modificationBase_comp m) m.fst.fst.torsor
    (isFramePosition_comp_map m) hh⟩

variable (s g C n) in
/-- The modifications with extended entries all of whose points are degenerate. -/
def degenerateEntries :
    Set (restrictPoints _ (extendedEntries s g C n) extendedEntries_of_hom).obj :=
  {b | ∀ x, IsDegeneratePoint (F := E₀.torsor) C n (modificationMap b.obj) x}

variable [IsSmoothProjectiveCurve X.hom] {m : ℕ} (hs : s.HasDegree m)

include hs

/-- **The modifications with extended entries are a closed part.** -/
theorem cutOut_extendedEntries : CutOut _ {a | extendedEntries s g C n a}
    (avoiding _ {a | extendedEntries s g C n a}) := by
  classical
  refine cutOut_avoiding fun a => ?_
  choose t ht using fun i p q => hs.exists_finset_positionFunction (F := E₀.torsor)
    (θ := modificationMap a) (n i) (lineMonoidEquiv.symm (C i p q))
  let T : Finset a.fst.fst.algebra :=
    Finset.univ.biUnion fun i => Finset.univ.biUnion fun p => Finset.univ.biUnion (t i p)
  have hT (x) : x ∈ T ↔ ∃ i p q, x ∈ t i p q := by simp [T]
  refine ⟨T, fun b m => ?_⟩
  have h : extendedEntries s g C n b ↔ ∀ i p q, ∀ x ∈ t i p q, m.fst.fst.map.hom x = 0 :=
    forall_congr' fun i => forall_congr' fun p => forall_congr' fun q =>
      ht i p q (modificationBase_comp m) m.fst.fst.torsor (isFramePosition_comp_map m)
  exact h.trans ⟨fun h x hx => let ⟨i, p, q, hx⟩ := (hT x).1 hx; h i p q x hx,
    fun h i p q x hx => h x ((hT x).2 ⟨i, p, q, hx⟩)⟩

/-- The degenerate points under maps of modifications. -/
theorem isDegeneratePoint_of_hom (m : a ⟶ b) (ha : extendedEntries s g C n a)
    (x : PrimeSpectrum b.fst.fst.algebra) :
    IsDegeneratePoint (F := E₀.torsor) C n (modificationMap b) x ↔
      IsDegeneratePoint (F := E₀.torsor) C n (modificationMap a)
        (x.comap m.fst.fst.map.hom.toRingHom) :=
  hs.isDegeneratePoint_comap ha (modificationBase_comp m) m.fst.fst.torsor
    (isFramePosition_comp_map m) x

theorem degenerateEntries_of_hom
    {a b : (restrictPoints _ (extendedEntries s g C n) extendedEntries_of_hom).obj} (m : a ⟶ b)
    (ha : a ∈ degenerateEntries s g C n) : b ∈ degenerateEntries s g C n :=
  fun x => (isDegeneratePoint_of_hom hs m.hom a.property x).2 (ha _)

/-- **The degenerate modifications are a closed part** of those with extended entries. -/
theorem cutOut_degenerateEntries {c : Contraction P.borelGroup} (hC : IsCellSystem P C n c) :
    CutOut _ (degenerateEntries s g C n) (avoiding _ (degenerateEntries s g C n)) := by
  refine cutOut_avoiding_of_isReduced (degenerateEntries_of_hom hs) fun a _ => ?_
  obtain ⟨t, ht⟩ := hs.exists_finset_isDegeneratePoint hC a.property
  refine ⟨t, fun b m hb => ⟨fun h x hx => ?_, fun h x => ?_⟩⟩
  · refine (nilpotent_iff_mem_prime.2 fun J hJ => ?_).eq_zero
    exact (ht _).1 ((isDegeneratePoint_of_hom hs m.hom a.property ⟨J, hJ⟩).1 (h ⟨J, hJ⟩)) x hx
  · refine (isDegeneratePoint_of_hom hs m.hom a.property x).2 ((ht _).2 fun y hy => ?_)
    have h' : m.hom.fst.fst.map.hom y = 0 := h y hy
    show m.hom.fst.fst.map.hom y ∈ x.asIdeal
    rw [h']
    exact zero_mem _

/-- **The modifications that avoid the degenerate ones** are those without degenerate points. -/
theorem mem_avoiding_iff_isDegeneratePoint (ha : extendedEntries s g C n a) :
    a ∈ avoiding _ ((extendedEntries s g C n).ι.obj '' degenerateEntries s g C n) ↔
      ∀ x, ¬ IsDegeneratePoint (F := E₀.torsor) C n (modificationMap a) x := by
  constructor
  · intro h x hx
    obtain ⟨b, m, hb, hm⟩ := exists_residuePoint
      (W := s.modifications ((inducedFunctor X P.borelInclusion).obj E₀) g) a x
    refine h b m hb ⟨⟨b, extendedEntries_of_hom m ha⟩, fun y => ?_, rfl⟩
    refine (isDegeneratePoint_of_hom hs m ha y).2 ?_
    have hy : y.comap m.fst.fst.map.hom.toRingHom = x := hm y
    rwa [hy]
  · rintro h _ m hb ⟨b, hb', rfl⟩
    obtain ⟨y⟩ : Nonempty (PrimeSpectrum b.obj.fst.fst.algebra) :=
      PrimeSpectrum.nonempty_iff_nontrivial.2 hb
    exact h _ ((isDegeneratePoint_of_hom hs m ha y).1 (hb' y))

end MainEquivalence
