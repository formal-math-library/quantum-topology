import Canon.LanglandsStatement.LocalSystem.NilpotentSupport
import Canon.Lemmas.LanglandsSpectral.LS.NilpotentReduction
import Canon.Lemmas.MainEquivalence.NilpotentCone.NilpotentCocharacter
import Canon.Lemmas.SatakeTheory.Parabolic.Standard

/-!
# Reduction of a nilpotent horizontal section to the attractor of a cocharacter

A nilpotent horizontal section of the coadjoint bundle of a bundle with connection on a curve, over
an algebraically closed field, has a reduction to the attractor of a cocharacter of a maximal torus
on which it kills the Lie algebra of the attractor.  This attractor is a parabolic subgroup.

## Main results

* `LanglandsSpectral.exists_attractor_reduction`: the reduction.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands Module SatakeTheory.Parabolic
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstSnd)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

namespace LanglandsSpectral

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]

omit [IsAlgClosed k] [CharZero k] in
/-- The characters of a closed torus are finitely generated. -/
theorem finite_characters {X₀ : Type u} [AddCommGroup X₀] {φ : H →ₐc[k] AddMonoidAlgebra k X₀}
    (hφ : Function.Surjective φ) : Module.Finite ℤ X₀ :=
  Module.Finite.iff_addGroup_fg.2 (AddMonoidAlgebra.finiteType_iff_group_fg.1
    (Algebra.FiniteType.of_surjective (φ : H →ₐ[k] AddMonoidAlgebra k X₀) hφ))

/-- The attractor of a cocharacter of a torus with a root decomposition is a parabolic subgroup. -/
theorem isParabolic_of_rootDecomposition [ConnectedSpace (PrimeSpectrum H)] {X₀ ι Y₀ : Type u}
    [AddCommGroup X₀] [Module.Free ℤ X₀] [AddCommGroup Y₀] [Finite ι]
    {φ : H →ₐc[k] AddMonoidAlgebra k X₀} {R : RootDatum ι X₀ Y₀} [R.IsReduced]
    (F : RootDecomposition φ R) (l : X₀ →+ ℤ) :
    IsParabolic (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction φ) l)) := by
  obtain ⟨b, hb⟩ := exists_base_nonneg (R := R) l
  exact ⟨Ideal.Quotient.mk_surjective, F.borelIdeal b, F.isBorel b, fun a ha ↦
    (attractorIdeal_le_borelIdeal_iff F l b).2 hb (Ideal.Quotient.eq_zero_iff_mem.1 ha)⟩

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
  (hA : IsField A.toBunPoint.algebra)
  (hcl : ∀ p : Polynomial A.toBunPoint.algebra, p.Monic → Irreducible p → ∃ x, p.eval x = 0)
  (s : A.horizontalSections (coadjointComodule k H)) (hs : A.IsNilpotentSection s)

include hA hcl hs in
/-- **A nilpotent horizontal section has a reduction to the attractor of a cocharacter on which it
kills the Lie algebra**, with a connection that the inclusion carries to that of the bundle. -/
theorem exists_attractor_reduction [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) :
    ∃ (X₀ : Type u) (_ : AddCommGroup X₀) (_ : Module.Free ℤ X₀)
      (φ : H →ₐc[k] AddMonoidAlgebra k X₀) (l : X₀ →+ ℤ)
      (_ : IsParabolic (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction φ) l)))
      (Q : SchemeTorsor ((Spec (.of (H ⧸ attractorIdeal (innerAction φ) l))).asOver
          (Spec (CommRingCat.of k))) (X ⊗ (algSpec (CommRingCat.of k)).obj
            (op A.toBunPoint.algebra)))
      (C : Q.ConnectionAlongFst) (j : Q.tot ⟶ A.toBunPoint.torsor.tot)
      (hj : j ≫ A.toBunPoint.torsor.proj = Q.proj),
      Q.act ≫ j = lift (fst _ _ ≫ j) (snd _ _ ≫ algHomEquivSpec
        (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction φ) l))) ≫ A.toBunPoint.torsor.act ∧
      (∀ {T : Over (Spec (CommRingCat.of k))} (c : T ⟶ firstOver X ⊗ _) (p : T ⟶ Q.tot)
        (hp : p ≫ Q.proj = c ≫ firstSnd X ▷ _), pointAlong C.iso c p hp ≫ j =
          pointAlong A.connection.iso c (p ≫ j) (by rw [Category.assoc, hj, hp])) ∧
      ∀ {B : Type u} [CommRing B] [Algebra k B]
        (x : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Q.tot),
        ∀ ξ ∈ idealLie k (attractorIdeal (innerAction φ) l),
          pointValue (horizontalVector A s) (x ≫ j) ξ = 0 := by
  obtain ⟨X₀, _, hfree, φ, ι₀, _, R, _, F, M, hnd⟩ := exists_orbit_data hH
  have := finite_characters F.surjective
  obtain ⟨E, hE, hEJM, hcover⟩ := exists_finite_orbit_representatives hnd F hH
  obtain ⟨e, heE, hcharts⟩ := exists_isSolutionChart_cover hnd F hE
    (fun e he => ⟨(hEJM e he).1, (hEJM e he).2.elim fun f h => ⟨f, h.elim fun _ h => h.1⟩⟩)
    hcover A hA hcl s hs
  obtain ⟨he, f, x, hf, hxf⟩ := hEJM e heE
  obtain ⟨l, hl, hlie⟩ := exists_attractorIdeal_eq_span F hnd he hf hxf
  let π := Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction φ) l)
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker (π : H →ₐ[k] H ⧸ attractorIdeal (innerAction φ) l) =
      attractorIdeal (innerAction φ) l := Ideal.mk_ker
  set l₀ := LieModule.traceForm k (PointDerivation k H) M e
  have horth : ∀ η ∈ (LieModule.traceForm k (PointDerivation k H) M).orthogonal
      (weightAtLeast k ⁅e, f⁆ 2), π (orbitFunction k H l₀ η) = 0 := fun η hη =>
    RingHom.mem_ker.1 (hker.ge (hl.ge (Ideal.subset_span (Set.mem_image_of_mem _ hη))))
  obtain ⟨Q, j, _, hj, hact, hkill, hlift⟩ := exists_solutionTorsor π
    (hcharts _ π hπ (le_antisymm (hker.le.trans (hl.le.trans (Ideal.span_mono
      (Set.image_mono horth)))) (Ideal.span_le.2 (Set.image_subset_iff.2 fun η hη =>
        RingHom.mem_ker.2 hη))))
    hπ s.1.2 fun χ hχ u ξ hξ => lift_map_coact_eq_zero π l₀ hχ u hξ
  obtain ⟨D, hD⟩ := exists_connection_comm hj hact A.connection
    (fun c p => (exists_lift_pointAlong A s hkill hlift c p).1)
    fun c p => (exists_lift_pointAlong A s hkill hlift c p).2
  refine ⟨X₀, _, hfree, φ, l, isParabolic_of_rootDecomposition F l, Q, D, j, hj, hact, hD,
    fun z ξ hξ => hkill z ξ (horth ξ ?_)⟩
  intro v hv
  rw [← map_weightAtLeast_zero_eq _ traceForm_lie_left hnd
    (LieModule.traceForm_isSymm k (PointDerivation k H) M).isRefl hf
      (isNilpotent_ad_of_mem_nilpotentCone he)] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  rw [LieAlgebra.ad_apply, traceForm_lie_left, LieModule.traceForm_comm]
  refine apply_eq_zero_of_mem_weightAtLeast_zero _ traceForm_lie_left hf ?_
  simpa using lie_mem_weightAtLeast ⁅e, f⁆ hw (hlie ξ hξ)

end LanglandsSpectral
