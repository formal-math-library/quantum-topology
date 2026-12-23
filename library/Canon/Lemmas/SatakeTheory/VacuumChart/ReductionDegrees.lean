import Canon.Lemmas.SatakeTheory.VacuumChart.CharacterRows
import Canon.Lemmas.SatakeTheory.VacuumChart.TorusDegree
import Canon.Lemmas.SatakeTheory.VacuumChart.WeightLift
import Canon.Lemmas.SatakeTheory.VacuumChart.WordMaps

/-!
# Families of torsors that meet reductions of given degree

A family of torsors of a group, induced from a split torus, is twisted by exponentials. Let another
family meet the members where the parameters of all weights vanish on which a cocharacter is not
zero. If a twist of its bundle of a representation with an isolated weight has no first cohomology,
then so has the twist of a line bundle with the degree of this weight.

## Main definitions

* `SatakeTheory.CoarseFunctor.acyclicDegrees`: the Euler characteristics of line bundles over fields
  without first cohomology after a twist.
* `SatakeTheory.CoarseFunctor.HasReductionDegrees`: the members of a family of torsors on a closed
  subspace are like torsors with the degrees of a torsor of the torus.

## Main result

* `SatakeTheory.CoarseFunctor.hasReductionDegrees_twist`
-/

noncomputable section

open CategoryTheory TensorProduct RightComodule
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.Picard.TwoChartCurve (Bundle)
open LanglandsSpectral (ChartFamily FamilyAlong)

universe u

namespace SatakeTheory.CoarseFunctor

/-- The Euler characteristics of the line bundles over fields whose twist by `m` has no first
cohomology. -/
def acyclicDegrees {k : Type u} [Field k] (C : TwoChartCurve k) (m : ℤ) : Set ℤ :=
  {e | ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (L : C.Bundle K), L.euler = e ∧
    Function.Surjective (L.rescale 1 (C.coord K ^ m)).cech}

section Locus

variable {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  {C : TwoChartCurve k} {π : H →ₐc[k] AddMonoidAlgebra k Λ} {l : Λ →+ ℤ}
  {U₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) C k}

variable (π l U₀) in
/-- Let a family of torsors meet the zero locus of an ideal. The bundle of a representation with an
isolated weight has no first cohomology after a twist only if line bundles with the degree of this
weight on a given torsor of the torus have none. -/
def HasReductionDegrees {w : ChartFamily H C} (I : Ideal w.base) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃c : Fin n → Fin n → H⦄ ⦃ψ : Λ⦄ ⦃ε f : Fin n → k⦄, IsIsolatedWeight π l c ψ ε f →
    ∀ ⦃y : ChartFamily H C⦄ (g : w ⟶ y) (m : ℤ), I.map g.base.hom ≠ ⊤ →
      Function.Surjective (y.family.cech (fun i j ↦ antipode k (c j i)) m) →
        (characterBundle U₀ (-ψ)).euler ∈ acyclicDegrees C m

/-- Maps of families carry loci with reductions to such loci. -/
theorem HasReductionDegrees.map {w w' : ChartFamily H C} {I : Ideal w.base}
    (h : HasReductionDegrees π l U₀ I) (g : w ⟶ w') {I' : Ideal w'.base}
    (hI : I.map g.base.hom ≤ I') : HasReductionDegrees π l U₀ I' :=
  fun _ _ _ _ _ hψ _ g' m hg' hy ↦ h hψ (g ≫ g') m (fun h₁ ↦ hg' (top_unique (h₁.ge.trans
    ((Ideal.map_map g.base.hom.toRingHom g'.base.hom.toRingHom).ge.trans (Ideal.map_mono hI))))) hy

end Locus

variable {k H Λ B : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommGroup Λ] [IsAddTorsionFree Λ] [CommRing B] [Algebra k B]
  [ConnectedSpace (PrimeSpectrum B)] {C : TwoChartCurve k} {π : H →ₐc[k] AddMonoidAlgebra k Λ}

/-- **Families twisted by exponentials** have the degrees of the torus where the parameters of the
weights vanish on which the cocharacter is not zero. -/
theorem hasReductionDegrees_twist {n : ℕ} {b : Module.Basis (Fin n) k (PointDerivation k H)}
    {d : Fin n → Fin n → H} (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
    {T : TwoChartTorsor H C B} {U : TwoChartTorsor (AddMonoidAlgebra k Λ) C B}
    (r : FamilyAlong π T U) {U₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) C k} {z : B →ₐ[k] k}
    (u : TwoChartTorsor.Hom z U U₀) {s : ℕ} {χ : Fin s → Λ} (hχ : ∀ i, χ i ≠ 0)
    {v : Fin s → T.P.rows fun i j ↦ antipode k (d j i)} (hv : ∀ i, v i ∈ weightRows r.hom _ (χ i))
    {E : TwoChartTorsor H C (MvPolynomial (Fin s) B)}
    (i : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k B (MvPolynomial (Fin s) B)) T E)
    {ξ : Fin s → nilpotentDerivations E.P}
    (hξ : ∀ l a, (ξ l).1 (i.map a) = i.map ((weightDerivation r hd (hχ l) (hv l)).1 a))
    (l : Λ →+ ℤ) : HasReductionDegrees π l U₀ (w := ⟨.of k (MvPolynomial (Fin s) B),
      E.twist (paramWord (List.ofFn fun i ↦ (.X i, ξ i)))⟩)
        (Ideal.span (MvPolynomial.X '' {i | l (χ i) ≠ 0})) := by
  intro N c ψ ε f hψ y g m hg hY
  obtain ⟨M, hM, hgM⟩ := Ideal.exists_le_maximal _ hg
  let _ := Ideal.Quotient.field M
  let K := y.base ⧸ M
  let q : y.base →ₐ[k] K := Ideal.Quotient.mkₐ k M
  let Φ : MvPolynomial (Fin s) B →ₐ[k] K := q.comp g.base.hom
  let φ : B →ₐ[k] K := Φ.comp (IsScalarTower.toAlgHom k B (MvPolynomial (Fin s) B))
  have hΦ (j : Fin s) (hj : l (χ j) ≠ 0) : Φ (.X j) = 0 := Ideal.Quotient.eq_zero_iff_mem.2
    (hgM (Ideal.mem_map_of_mem g.base.hom (Ideal.subset_span ⟨j, hj, rfl⟩)))
  -- the family at the point
  obtain ⟨Y', ⟨hY'⟩⟩ := y.family.exists_hom q
  obtain ⟨T', ⟨p⟩⟩ := T.exists_hom φ
  obtain ⟨U', ⟨u'⟩⟩ := U.exists_hom φ
  obtain ⟨r', hr'⟩ := r.exists_familyAlong_hom p u'
  obtain ⟨e, he⟩ := i.exists_factor (χ := Φ) rfl p
  simp only [TwoChartTorsor.Hom.maps, Prod.mk.injEq] at he
  have hv' (j) : p.homOverlap.mapRows (v j) ∈ weightRows r'.hom _ (χ j) :=
    map_mem_weightRows (u := u'.homOverlap) hr'.comp (hv j)
  let η (j) := weightDerivation r' hd (hχ j) (hv' j)
  have hη (j) (a : E.P) : e.map ((ξ j).1 a) = (η j).1 (e.map a) :=
    apply_verticalDerivation i.homOverlap e.homOverlap (ξ j).2.1 (η j).2.1 (fun a ↦ by
      refine (congrArg e.map (hξ j a)).trans ((DFunLike.congr_fun he.2.2 _).trans ?_)
      refine (apply_adjointDerivation hd p.homOverlap _ a).trans ?_
      exact congrArg (η j).1 (DFunLike.congr_fun he.2.2 a).symm) a
  let e' := e.mapTwist (map_paramWord_ofFn (s := 0) e (x' := fun j ↦ Φ (.X j)) (η' := η)
    (fun _ ↦ rfl) (fun j ↦ j.elim0) hη)
  obtain ⟨e'', -⟩ := (hY'.comp g.map).exists_factor (χ := AlgHom.id k K) (χ' := Φ) rfl e'
  have hc := hψ.isComatrix.transpose_antipode
  refine ⟨K, inferInstance, inferInstance, characterBundle U' (-ψ), ?_,
    surjective_cech_characterBundle r' hd hχ hv' hΦ hψ
      (e''.surjective_cech hc (hY'.surjective_cech hc hY))⟩
  obtain ⟨l, hl, -⟩ := exists_degree U
  rw [hl K φ U' ⟨u'⟩, hl k z U₀ ⟨u⟩, Bundle.euler_trivial, Bundle.euler_trivial]

end SatakeTheory.CoarseFunctor
