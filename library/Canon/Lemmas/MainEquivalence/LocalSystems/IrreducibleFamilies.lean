import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ParabolicReduction
import Canon.Lemmas.MainEquivalence.Connected.OpenIrreducible
import Canon.Lemmas.MainEquivalence.LocalSystems.SpreadingOut

/-!
# Irreducible local systems spread out

An irreducible member over a field of a family of local systems is a member of an open part all of
whose members are irreducible.  So an irreducible local system over a field comes from a family of
irreducible ones over an algebra of finite type, and a reducible one from a family over a domain all
of whose members over fields are reducible.

## Main results

* `ClassicalLanglands.LocalSystemPoint.exists_isIrreducible_hom`: open parts.
* `ClassicalLanglands.LocalSystemPoint.exists_finiteType_of_isIrreducible`: irreducible families.
* `ClassicalLanglands.LocalSystemPoint.exists_isDomain_hom`: reducible families.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsSpectral

namespace ClassicalLanglands.LocalSystemPoint

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
  (hA : IsField A.toBunPoint.algebra)

include hH hA

/-- **An irreducible member over a field** of a family is a member of an open part with irreducible
members. -/
theorem exists_isIrreducible_hom {C : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    [hC : Algebra.FiniteType k C.toBunPoint.algebra] (m : C ⟶ A) (h : A.IsIrreducible) :
    ∃ C' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))),
      Algebra.FiniteType k C'.toBunPoint.algebra ∧ C'.IsIrreducible ∧ Nonempty (C ⟶ C') ∧
        Nonempty (C' ⟶ A) := by
  obtain ⟨U, hU⟩ := exists_opens_isIrreducible hH C
  have := hA.isDomain
  obtain ⟨_, ⟨f, rfl⟩, hf, hfU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open ((hU A m).2 hA h ⊥) U.2
  have hf' : IsUnit (m.toBunHom.map.hom f) := by
    obtain ⟨y, hy⟩ := hA.mul_inv_cancel (show m.toBunHom.map.hom f ≠ 0 from hf)
    exact .of_mul_eq_one _ hy
  let γ : C.toBunPoint.algebra ⟶ CommAlgCat.of k (Localization.Away f) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k C.toBunPoint.algebra _)
  obtain ⟨c, n, hn⟩ := exists_baseChange_hom C γ
  let μ : CommAlgCat.of k (Localization.Away f) ⟶ A.toBunPoint.algebra :=
    CommAlgCat.ofHom (IsLocalization.liftAlgHom (M := .powers f) (f := m.toBunHom.map.hom)
      fun y ↦ by obtain ⟨_, i, rfl⟩ := y; rw [map_pow]; exact hf'.pow i)
  refine ⟨_, .trans hC (IsLocalization.finiteType_of_monoid_fg (.powers f) (Localization.Away f)),
    (hU _ n).1 fun p ↦ hfU ?_, ⟨n⟩, ⟨(existsUnique_factor n m μ ?_).choose⟩⟩
  · rw [hn]
    exact fun h ↦ p.2.ne_top (Ideal.eq_top_of_isUnit_mem _ h
      (IsLocalization.map_units (M := .powers f) (Localization.Away f) ⟨f, 1, pow_one f⟩))
  · change n.toBunHom.map ≫ μ = m.toBunHom.map
    rw [hn]
    ext x
    exact IsLocalization.lift_eq _ x

variable [Algebra.FiniteType k H]

/-- **Irreducible local systems over a field** come from families of irreducible local systems over
algebras of finite type. -/
theorem exists_finiteType_of_isIrreducible (h : A.IsIrreducible) :
    ∃ C : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))),
      Algebra.FiniteType k C.toBunPoint.algebra ∧ C.IsIrreducible ∧ Nonempty (C ⟶ A) := by
  obtain ⟨C, hC, ⟨m⟩⟩ := exists_finiteType_hom hH A hA
  obtain ⟨C', hC', h', -, hm⟩ := exists_isIrreducible_hom hH hA m h
  exact ⟨C', hC', h', hm⟩

/-- **Reducible local systems over a field** come from families over domains of finite type whose
members over fields are all reducible. -/
theorem exists_isDomain_hom (h : ¬ A.IsIrreducible) :
    ∃ C : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))),
      IsDomain C.toBunPoint.algebra ∧ Algebra.FiniteType k C.toBunPoint.algebra ∧
        Nonempty (C ⟶ A) ∧ ∀ B : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))),
          IsField B.toBunPoint.algebra → Nonempty (C ⟶ B) → ¬ B.IsIrreducible := by
  obtain ⟨C, hC, ⟨m⟩⟩ := exists_finiteType_hom hH A hA
  obtain ⟨U, hU⟩ := exists_opens_isIrreducible hH C
  have := hA.isDomain
  let I := RingHom.ker m.toBunHom.map.hom
  have : I.IsPrime := RingHom.ker_isPrime _
  let γ : C.toBunPoint.algebra ⟶ CommAlgCat.of k (C.toBunPoint.algebra ⧸ I) :=
    CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)
  obtain ⟨c, n, hn⟩ := exists_baseChange_hom C γ
  let μ : CommAlgCat.of k (C.toBunPoint.algebra ⧸ I) ⟶ A.toBunPoint.algebra :=
    CommAlgCat.ofHom (Ideal.Quotient.liftₐ I m.toBunHom.map.hom fun _ h ↦ h)
  refine ⟨_, Ideal.Quotient.isDomain I, .of_surjective (Ideal.Quotient.mkₐ k I)
    Ideal.Quotient.mk_surjective, ⟨(existsUnique_factor n m μ ?_).choose⟩, fun B hB ⟨b⟩ hB' ↦ h ?_⟩
  · change n.toBunHom.map ≫ μ = m.toBunHom.map
    rw [hn]
    rfl
  · have hB₀ := hB.isDomain
    refine (hU A m).1 fun p ↦ Specializes.mem_open (x := PrimeSpectrum.comap _ p)
      ((PrimeSpectrum.le_iff_specializes _ _).1 ?_) U.2 ((hU B (n ≫ b)).2 hB hB' ⊥)
    intro x (hx : m.toBunHom.map.hom x ∈ p.asIdeal)
    have hx' : m.toBunHom.map.hom x = 0 := by
      by_contra h₀
      obtain ⟨y, hy⟩ := hA.mul_inv_cancel h₀
      exact p.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hx (.of_mul_eq_one _ hy))
    change (n.toBunHom.map ≫ b.toBunHom.map).hom x = 0
    rw [hn]
    exact (congrArg b.toBunHom.map.hom (Ideal.Quotient.eq_zero_iff_mem.2 hx')).trans (map_zero _)

end ClassicalLanglands.LocalSystemPoint

end
