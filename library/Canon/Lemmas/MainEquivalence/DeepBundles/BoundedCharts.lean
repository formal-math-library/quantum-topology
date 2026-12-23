import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCoproducts.Bundles
import Canon.Lemmas.MainEquivalence.CurveBundle.BundleParts
import Canon.Lemmas.MainEquivalence.DeepBundles.CentralCocharacters
import Canon.Lemmas.MainEquivalence.DeepBundles.TwistEquivalence
import Canon.Lemmas.MainEquivalence.DeepCoweights.TwistedTypes
import Canon.Lemmas.MainEquivalence.HighestParts.InverseMatrix
import Canon.Lemmas.MainEquivalence.Parabolic.SmoothBundle
import Canon.Lemmas.MainEquivalence.Reduced.FiniteDegrees
import Canon.Lemmas.MainEquivalence.Reduced.TwistedDegrees
import Canon.Lemmas.MainEquivalence.Truncation.BoundedParts

/-!
# One bound for the charts of all types

Bundles under a Levi subgroup on a curve with finitely many degrees are a bounded part of the stack
of these bundles.  Twists by central cocharacters carry the bundles of one type to those of another
one, so that in a deep sequence with finitely many types up to twists one bound serves all types.

## Main results

* `HopfAlgebra.CellDatum.exists_isBoundedPart_degreePart`: finitely many degrees.
* `HopfAlgebra.CellDatum.isBoundedPart_degreePart_twist`: twists.
* `MainEquivalence.DeepSequence.exists_isBoundedPart`: one bound for all types.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry CurveField HopfAlgebra TensorProduct DerivedGeometry
  ClassicalLanglands ClassicalLanglands.BunG MainEquivalence SatakeTheory.Parabolic
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation

variable {k H Λ Y : Type u} {ι : Type*} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ]
  [AddCommGroup Y] [Finite ι] [Module.Free ℤ Λ] {D : CellDatum k H ι Λ Y}
  (R : RootDecomposition D.torus D.P) {b : D.P.Base} {F : Type u} [Field F] [Algebra k F]
  [IsCurveField k F] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom} {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F}
  (hψ : TwoChartCurve.IsFunctionField ψ) {n : b.support → ℕ}
  (V : ∀ i : b.support, D.FundamentalRep b i (n i)) {r : ℕ} {χ : Fin r → Λ} {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))

include R

namespace HopfAlgebra.CellDatum

variable [D.P.IsReduced] in
include hψ in
/-- **Bundles with finitely many degrees** under a Levi subgroup are a bounded part. -/
theorem exists_isBoundedPart_degreePart (hH : IsReductive k H) (l : Λ →+ ℤ) {S : Set (Λ →+ ℤ)}
    (hS : S.Finite) : ∃ r : ℕ, (bunStack X (leviGroup (innerAction D.torus) l)).IsBoundedPart r
      (D.degreePart b (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal _ l)) C ψ S) := by
  let L := H ⧸ fixedIdeal (innerAction D.torus) l
  let π : H →ₐc[k] L := Bialgebra.Quotient.mkBialgHom (R := k) _
  obtain ⟨⟨n, c, σ, hc, hσ, hdet, htop⟩, -⟩ := hH.exists_representation
  obtain ⟨m, hm⟩ := exists_forall_surjective_cech (D := D) (b := b) hψ hc htop hS
  have hc' : FDComod.IsComatrix (k := k) fun i j ↦ π (c i j) := FDComod.IsComatrix.map hc
  have hσ' : IsSelfPairing (fun i j ↦ π (c i j)) σ := fun i j ↦ by
    rw [← map_one π, ← map_zero π, ← apply_ite π, ← hσ i j, map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ (map_mul π _ _).symm
  have hdet' : (Matrix.of fun i j ↦ π (c i j)).det = 1 :=
    (AlgHom.map_det (π : H →ₐ[k] L) (Matrix.of c)).symm.trans ((congrArg π hdet).trans (map_one π))
  have htop' : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ π (c p.1 p.2)) = ⊤ := by
    have h := congrArg (Subalgebra.map (π : H →ₐ[k] L)) htop
    rw [AlgHom.map_adjoin, ← Set.range_comp, Algebra.map_top] at h
    exact h.trans ((AlgHom.range_eq_top _).2 Ideal.Quotient.mk_surjective)
  obtain ⟨r, s, a, ha, hy, hx⟩ := (isQuasiCompactPart_cohomologyLE (isReductive_fixed R l) C hc' hσ'
    hdet' htop' m).exists_isBoundedPart fun a b ↦ by
      obtain ⟨c, p, q, h, hft⟩ := BunPoint.exists_coproduct a b
      exact ⟨c, p, q, h, fun (_ : Algebra.FiniteType (CommRingCat.of k) a.algebra)
        (_ : Algebra.FiniteType (CommRingCat.of k) b.algebra) ↦
          BunPoint.finiteType_of_productMap hft⟩
  exact ⟨r, s, a, ha, hy, fun x h ⟨W, μ, hμ, hW, ⟨f⟩⟩ ↦ hx x h
    (((TwoChartTorsor.cohomologyLE_zero_iff hc' _ _).2 (hm π W μ hμ hW)).of_hom hc' m f)⟩

include hδ in
/-- **Twists by central cocharacters** carry the bundles of one type to those of another one. -/
theorem isBoundedPart_degreePart_twist {J : Set b.support} {l : Λ →+ ℤ}
    (hl : ∀ j ∈ J, l (D.P.root j) < 0) (hl' : ∀ j ∉ J, l (D.P.root j) = 0) {θ : b.support → ℤ}
    {d : Fin r → ℤ} (hθ : ∀ i, 0 ≤ ∑ j, weightMatrix V i j * θ j) {ν : Λ →+ ℤ}
    (hν : ∀ j ∉ J, ν (D.P.root j) = 0) {g r' : ℕ}
    (h : (bunStack X (leviGroup (innerAction D.torus) l)).IsBoundedPart r'
      (D.degreePart b (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal _ l)) C ψ
        (D.degreeSet V χ g J θ d))) :
    (bunStack X (leviGroup (innerAction D.torus) l)).IsBoundedPart r'
      (D.degreePart b (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal _ l)) C ψ
        (D.degreeSet V χ g J (fun i ↦ θ i + δ * ν ((V i).weight 0))
          fun a ↦ d a + δ * ν (χ a))) := by
  have hroot (v) (hv : v ∈ AddSubmonoid.closure (D.P.root '' b.support)) :
      l v ≤ 0 ∧ (l v = 0 → ν v = 0) := by
    induction hv using AddSubmonoid.closure_induction with
    | zero => simp
    | mem v hv =>
      obtain ⟨j, hj, rfl⟩ := hv
      by_cases h : (⟨j, hj⟩ : b.support) ∈ J
      · exact ⟨(hl _ h).le, fun h' ↦ absurd h' (hl _ h).ne⟩
      · exact ⟨(hl' _ h).le, fun _ ↦ hν _ h⟩
    | add v w _ _ hv hw =>
      rw [map_add, map_add]
      exact ⟨by lia, fun h ↦ by rw [hv.2 (by lia), hw.2 (by lia), add_zero]⟩
  have hz := isCentralPoint_torusPoint (ν := -ν) R (fun i hi ↦ by
    obtain h | h := b.root_mem_or_neg_mem i
    · rw [AddMonoidHom.neg_apply, (hroot _ h).2 hi, neg_zero]
    · rw [AddMonoidHom.neg_apply, ← map_neg]
      exact (hroot _ h).2 (by rw [map_neg, hi, neg_zero])) k
  let ρ := C.toTwoChartCurve.coordinatePowers
  obtain ⟨Θ, e, h'⟩ := exists_centralTwist (X := X) (C := C) hz ρ
  obtain ⟨s, a, ha, hy, hx⟩ := ClassicalPrestack.IsBoundedPart.of_equivalence
    (X := bunStack X (leviGroup (innerAction D.torus) l))
    (Y := bunStack X (leviGroup (innerAction D.torus) l)) Θ e h
  refine ⟨s, a, ha, hy, fun x hxk ⟨W, μ, hμ, hW, ⟨f⟩⟩ ↦ hx x hxk
    ⟨_, μ + δ • -ν, ?_, hW.twist hδ hz rfl, ?_⟩⟩
  · rw [smul_neg, ← sub_eq_add_neg]
    exact sub_mem_degreeSet V hθ hν hμ
  · obtain ⟨q⟩ := h' x
    let f' := ((familyTwist hz ρ).map (X := ⟨.of k k, W⟩) (Y := (restriction C x).obj)
      ⟨CommAlgCat.ofHom (Algebra.ofId k x.algebra), f⟩).map
    exact Subsingleton.elim ((e.inv.app x).hom.comp (Algebra.ofId k x.algebra))
      (Algebra.ofId k _) ▸ ⟨q.comp f'⟩

end HopfAlgebra.CellDatum

variable [Module.Finite ℤ Λ] [D.P.IsReduced] in
include hψ hδ in
/-- **One bound for the charts of all types** in a deep sequence with finitely many types up to
twists. -/
theorem MainEquivalence.DeepSequence.exists_isBoundedPart (hH : IsReductive k H)
    (hχ : ∀ x : Λ, ∃ N : ℕ, 0 < N ∧
      N • x ∈ AddSubgroup.closure (Set.range D.P.root ∪ Set.range χ)) {N : ℚ} (hN : 0 ≤ N)
    (q : DeepSequence (CellDatum.weightMatrix V) N r) (hq : q.HasFiniteTypes V δ χ)
    {l : Set b.support → Λ →+ ℤ}
    (hl : ∀ J : Set b.support, (∀ j ∈ J, l J (D.P.root j) < 0) ∧ ∀ j ∉ J, l J (D.P.root j) = 0) :
    ∃ r' : ℕ, ∀ m ∈ q.S, (bunStack X (leviGroup (innerAction D.torus) (l (q.J m)))).IsBoundedPart r'
      (D.degreePart b (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal _ (l (q.J m)))) C ψ
        (D.degreeSet V χ (genus k F) (q.J m) (q.θ m) (q.d m))) := by
  choose r' hr' using fun m ↦ CellDatum.exists_isBoundedPart_degreePart (X := X) (C := C) (b := b) R
    hψ hH (l (q.J m)) (S := D.degreeSet V χ (genus k F) (q.J m) (q.θ m) (q.d m))
      ((CellDatum.finite_degrees V hχ (genus k F) (q.θ m) (q.d m)).subset
        fun μ hμ ↦ ⟨hμ.1, hμ.2.1, hμ.2.2.2⟩)
  obtain ⟨E, hE⟩ := hq
  refine ⟨E.sup r', fun m hm ↦ ?_⟩
  obtain ⟨m₀, hm₀, hm₀', hJ, ν, hν, -, hθ, hd⟩ := hE m hm
  obtain ⟨s, a, ha, hy, hx⟩ := hr' m₀
  rw [hJ] at hν ⊢
  rw [funext hθ, funext hd]
  refine CellDatum.isBoundedPart_degreePart_twist R V hδ (hl _).1 (hl _).2
    (fun i ↦ hN.trans (q.deep m₀ hm₀' i)) hν ⟨s, a, ha, fun i j ↦ ?_, hx⟩
  obtain ⟨y, p, t, hy₁, hy₂, hy₃⟩ := hy i j
  exact ⟨y, p, t, hy₁, hy₂.trans (by exact_mod_cast E.le_sup hm₀), hy₃⟩

end
