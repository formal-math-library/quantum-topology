import Canon.AlgebraicTopology.MilnorTorsion
import Canon.Lemmas.GroupRing.Expansion.LevelMatch
import Canon.Lemmas.SeibergWitten.Chambers.Conjugate
import Canon.Lemmas.SeibergWitten.Chambers.HalfChernUnique
import Canon.Lemmas.SeibergWitten.Chambers.HarmonicLine

/-!
# Finiteness of the counts, and the torsion for first Betti number one

Counts of spin-c structures whose non-zero terms are finite below a level of their half Chern
classes have finite sums over the classes, and finitely many non-zero terms if charge conjugation
preserves them.  For first Betti number one a class of value one generates the homology modulo
torsion, so an equation of the series of the sums with a fraction in `T = t^{1/2}` makes them the
coefficients of the expansion of that fraction.

* `SeibergWitten.TorsionSide.finite_support_of_finite_below`: finitely many non-zero counts.
* `SeibergWitten.TorsionSide.isFiniteBelow_classSum`: the sums are finite below.
* `SeibergWitten.TorsionSide.exists_milnorTorsion_expansion_of_doubledSeries`: the expansion.
-/

universe u

open scoped Manifold ContDiff algebraMap
open AlgebraicTopology Set Module GroupRing

namespace AddCommGroup

/-- In a group of rank at most one the kernel of a homomorphism to `ℤ` with value one is
torsion. -/
theorem isOfFinAddOrder_of_apply_eq_zero_of_rank_le_one {A : Type u} [AddCommGroup A]
    [inst : Module ℤ A] (h : Module.rank ℤ A ≤ 1) {α : A →+ ℤ} {c : A} (hc : α c = 1) {z : A}
    (hz : α z = 0) : IsOfFinAddOrder z := by
  by_contra hne
  have := congrArg (fun γ : A →+ ℤ => γ c)
    (Manifold.FrameHodge.eq_zero_of_apply_eq_zero_of_rank_le_one h hne hz)
  simp [hc] at this

end AddCommGroup

namespace SeibergWitten.TorsionSide

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {SW : SmoothEulerStructure (𝓡∂ 3) M → ℤ}

omit [ConnectedSpace M] in
/-- **Finitely many non-zero counts**: conjugation negates the class, so finiteness below one
level is finiteness on both sides. -/
theorem finite_support_of_finite_below (hconj : ∀ S, SW S.conj = SW S)
    (hcls : ∀ S, ∃ c, IsHalfChernClass o S c)
    (φ : ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) →+ ℤ)
    (hfin : {S | SW S ≠ 0 ∧ ∃ c, IsHalfChernClass o S c ∧ φ c ≤ 0}.Finite) :
    (Function.support SW).Finite := by
  have : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡∂ 3) M
  refine (hfin.union (hfin.image SmoothEulerStructure.conj)).subset fun S hS => ?_
  obtain ⟨c, hc⟩ := hcls S
  rcases le_total (φ c) 0 with h | h
  · exact .inl ⟨hS, c, hc, h⟩
  · refine .inr ⟨S.conj, ⟨(hconj S).symm ▸ hS, -c, hc.conjugate, ?_⟩,
      SmoothEulerStructure.conj_conj_of_boundaryless S⟩
    rw [map_neg]
    omega

omit [SecondCountableTopology M] [ConnectedSpace M] [BoundarylessManifold (𝓡∂ 3) M]
  [MeasurableSpace M] [BorelSpace M] in
/-- **The sums over the classes are finite below** if the non-zero counts are. -/
theorem isFiniteBelow_classSum
    (φ : ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) →+ ℤ)
    (hfin : ∀ k : ℤ, {S | SW S ≠ 0 ∧ ∃ c, IsHalfChernClass o S c ∧ φ c ≤ k}.Finite) :
    IsFiniteBelow φ fun c =>
      ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M) (_ : IsHalfChernClass o S c), SW S := fun k => by
  classical
  refine ((hfin k).biUnion fun S _ => (?_ : {c | IsHalfChernClass o S c}.Finite)).subset ?_
  · exact Set.Subsingleton.finite fun c hc c' hc' => hc.eq hc'
  · rintro c ⟨hc, hk⟩
    obtain ⟨S, hS⟩ : ∃ S, IsHalfChernClass o S c ∧ SW S ≠ 0 := by
      by_contra hno
      push Not at hno
      exact hc (finsum_eq_zero_of_forall_eq_zero fun S => by
        rw [finsum_eq_if]
        split_ifs with hS
        exacts [hno S hS, rfl])
    exact Set.mem_biUnion (x := S) ⟨hS.2, c, hS.1, hk⟩ hS.1

variable [Topology.CWComplex (Set.univ : Set M)] [Topology.CWComplex.Finite (Set.univ : Set M)]

omit [SecondCountableTopology M] [BoundarylessManifold (𝓡∂ 3) M] [MeasurableSpace M]
  [BorelSpace M] in
/-- **The sums are the coefficients of the expanded torsion.**  For first Betti number one, if
in `T = t^{1/2}` the series of the sums times the denominator of a Milnor torsion `τ = x / s`
is, after multiplication by a non-zero series, a signed power of `T` times the numerator, the
sums are the coefficients of the expansion of `τ` up to a sign and a shift. -/
theorem exists_milnorTorsion_expansion_of_doubledSeries (hb : bettiNumber 1 M = 1)
    (α : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ)
    {c₀ : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)} (hc₀ : α c₀ = 1)
    (β : ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) →+ ℤ)
    (hβ : ∀ g, β (QuotientAddGroup.mk g) = α g)
    (hfin : IsFiniteBelow (AddMonoidHom.id ℤ) fun j : ℤ =>
      ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M)
        (_ : IsHalfChernClass o S (QuotientAddGroup.mk (j • c₀))), SW S)
    {τ : FractionRing (MonoidAlgebra ℤ (Multiplicative
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))))}
    (hτ : Topology.CWComplex.IsMilnorTorsion (X := M) τ)
    {s x : MonoidAlgebra ℤ (Multiplicative
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))))}
    (hs : s ∈ expansionDenominators _) (hτs : τ * algebraMap _ _ s = algebraMap _ _ x)
    {P : LaurentSeries ℤ} (hP : P ≠ 0) {k : ℤ} {σ : ℤˣ}
    (h : P * (doubleHom (AddMonoidAlgebra.mapDomain β
          ((AddMonoidAlgebra.toMultiplicative ℤ _).symm s)) *
        doubledSeries fun j : ℤ => ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M)
          (_ : IsHalfChernClass o S (QuotientAddGroup.mk (j • c₀))), SW S) =
      HahnSeries.single k (σ : ℤ) * (P * doubleHom (AddMonoidAlgebra.mapDomain β
          ((AddMonoidAlgebra.toMultiplicative ℤ _).symm x)))) :
    ∃ (a : GroupRing.expansionSubalgebra (Multiplicative
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))))) (ε : ℤˣ) (m : ℤ),
      Topology.CWComplex.IsMilnorTorsion (X := M) (a : FractionRing _) ∧
      ∀ j : ℤ, ((∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M)
          (_ : IsHalfChernClass o S (QuotientAddGroup.mk (j • c₀))), SW S : ℤ) : ℚ) =
        ε * GroupRing.tExpansion (Multiplicative.ofAdd (QuotientAddGroup.mk c₀)) a
          (Multiplicative.ofAdd (QuotientAddGroup.mk ((j - m) • c₀))) := by
  have hrank : Module.rank ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ≤ 1 := by
    rw [← bettiNumber_eq_rank 1 M, hb]
  have hinj : Function.Injective β := (injective_iff_map_eq_zero β).2 fun q hq => by
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact (QuotientAddGroup.eq_zero_iff g).2
      (AddCommGroup.isOfFinAddOrder_of_apply_eq_zero_of_rank_le_one hrank hc₀ (hβ g ▸ hq))
  have : Subsingleton (CommGroup.torsion (Multiplicative
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))))) :=
    ⟨fun y y' => Subtype.ext (by
      rw [(isOfFinOrder_iff_eq_one _).1 y.2, (isOfFinOrder_iff_eq_one _).1 y'.2])⟩
  let a : GroupRing.expansionSubalgebra _ :=
    ⟨τ, mem_expansionSubalgebra_iff.2 ⟨s, hs, x, hτs⟩⟩
  obtain ⟨ε, m, hm⟩ := exists_eq_tExpansion_of_doubledSeries β hinj (t := QuotientAddGroup.mk c₀)
    ((hβ c₀).trans hc₀) hfin a hs (Subtype.ext hτs) hP h
  exact ⟨a, ε, m, hτ, fun j => by rw [hm j, QuotientAddGroup.mk_zsmul]⟩

end SeibergWitten.TorsionSide
