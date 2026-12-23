import Canon.Lemmas.MainEquivalence.GenusOne.FlatReduction
import Canon.Lemmas.MainEquivalence.GenusOne.IrreducibleSections
import Canon.Lemmas.MainEquivalence.LocalSystems.SpreadingOut
import Canon.Lemmas.MainEquivalence.Parabolic.LeviNormal
import Canon.Lemmas.MainEquivalence.Parabolic.ReductiveLevi
import Canon.Lemmas.MainEquivalence.Slice.LeviFamilies
import Canon.Lemmas.MainEquivalence.Slice.UniversalMember

/-!
# Classes of bundles from Levi subgroups in genus one

On a curve of genus one a bundle with connection for a proper Levi subgroup gives sections of the
adjoint bundles of all members of its class. The adjoint bundle of an irreducible local system has
none, so its class is another one.

## Main results

* `SatakeTheory.MainEquivalence.exists_leviFamily`: the induced bundle on two charts.
* `SatakeTheory.MainEquivalence.not_sameClass_leviBundle`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory HopfAlgebra PositiveGradedBialgebra TensorProduct
open ClassicalLanglands ClassicalLanglands.BunG LanglandsSpectral SatakeTheory.Parabolic
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)

namespace SatakeTheory.MainEquivalence

open _root_.MainEquivalence

section Models

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}

/-- A bundle over the ground field is of one class with each model of its family. -/
theorem sameClass_model
    {b : BunPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
    (hb : Function.Bijective (algebraMap k b.algebra)) {W : Restriction C b}
    {T : TwoChartTorsor H C.toTwoChartCurve k} {f : k →ₐ[k] b.algebra}
    (h : TwoChartTorsor.Hom f T W.family) (M : Model T) :
    BunPoint.SameClass ⟨.of k k, M.E⟩ b := by
  let W' : Restriction C (⟨.of k k, M.E⟩ : BunPoint X _) := ⟨T, M.q₀, M.q₁, M.isRealisation⟩
  obtain ⟨t, -⟩ := W'.exists_hom_eq W (f := CommAlgCat.ofHom f) h
  exact (BunPoint.joined_of_hom Function.bijective_id hb ⟨_, t⟩).sameClass

end Models

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {Λ : Type u} [AddCommGroup Λ]

/-- The normal representation of the centraliser of a cocharacter is not zero if the cocharacter
does not vanish on some root. -/
theorem ne_zero_of_isNormalMatrix [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
    {α : Λ} (hα : P.weightSpace α ≠ ⊥) {l : Λ →+ ℤ} (hl : l α ≠ 0) {n m : ℕ}
    {b : Module.Basis (Fin n) k (PointDerivation k H)} {a : Fin n → Fin n → H}
    {d : Fin m → Fin m → H ⧸ fixedIdeal (innerAction P.torus) l}
    {R : Matrix (Fin n) (Fin m) k}
    (hR : IsNormalMatrix (Bialgebra.Quotient.mkBialgHom (R := k) _) b a d R) : m ≠ 0 := by
  rintro rfl
  obtain ⟨ξ, hξ, hξ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα
  have h {x : Λ} (hx : l x ≠ 0) {f : H} (hf : f ∈ (innerAction P.torus).grading x) :
      PointDerivation.toForm k H ξ f = 0 := by
    obtain ⟨c, hc⟩ := hR.exists_eq_mulVec f
      (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨x, hx, hf⟩))
    rw [Matrix.mulVec_eq_sum, Finset.univ_eq_empty, Finset.sum_empty] at hc
    exact LinearMap.congr_fun (b.ext (f₂ := 0) (congrFun hc) :
      (LinearMap.applyₗ f : (H →ₗ[k] k) →ₗ[k] k) ∘ₗ PointDerivation.toForm k H = 0) ξ
  refine hξ0 (PointDerivation.ext fun f ↦ LinearMap.congr_fun (linearMap_ext_grading
    (innerAction P.torus) (g := PointDerivation.toForm k H 0) fun x f hf ↦ ?_) f)
  rw [map_zero, LinearMap.zero_apply]
  by_cases hx : l x = 0
  · exact toForm_eq_zero_of_weight (P.mem_weightSpace_iff_forall_lie.1 hξ)
      (by rintro rfl; exact hl hx) hf
  · exact h hx hf

variable [ConnectedSpace (PrimeSpectrum H)]

/-- The bundle that a local system of a Levi subgroup induces, on two charts. -/
theorem exists_leviFamily (hG : IsReductive k H) {T : CharacterAction k H Λ} {l : Λ →+ ℤ}
    {σ : LocalSystemPoint X (leviGroup T l)}
    (hσ : Function.Bijective (algebraMap k σ.toBunPoint.algebra)) {C : TwoChartCover X.hom}
    (E : C.toTwoChartCurve.CoordinateFields) :
    ∃ (U : TwoChartTorsor (H ⧸ fixedIdeal T l) C.toTwoChartCurve k)
      (F : TwoChartTorsor H C.toTwoChartCurve k) (M : Model F),
      Nonempty (TwoChartTorsor.FamilyConnection E U) ∧
        Nonempty (FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal T l)) F U) ∧
          BunPoint.SameClass ⟨.of k k, M.E⟩ (leviBundle σ.toBunPoint) := by
  have : Algebra.FiniteType k (H ⧸ fixedIdeal T l) := .of_surjective (Ideal.Quotient.mkₐ k _)
    (Ideal.Quotient.mkₐ_surjective k _)
  have : Algebra.FinitePresentation k (H ⧸ fixedIdeal T l) :=
    Algebra.FinitePresentation.of_finiteType.1 this
  obtain ⟨N, -⟩ := exists_isConnectionOf E (restriction C σ.toBunPoint) σ.connection
  obtain ⟨U, f, f', ⟨u⟩, -⟩ := BunPoint.exists_family_of_bijective C hσ
  obtain ⟨N', -⟩ := u.exists_isHorizontal N
  have : Algebra.Smooth k H := hG.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨n, c, s, hc, hs, -, htop⟩ := HopfAlgebra.exists_isSelfPairing_det_eq_one k H
  obtain ⟨F, ⟨r⟩⟩ := exists_familyAlong (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal T l)) hs
    hc hμ htop U
  obtain ⟨W, ⟨v⟩⟩ := exists_hom_leviBundle hσ u r
  obtain ⟨M⟩ := nonempty_model F
  exact ⟨U, F, M, ⟨N'⟩, ⟨r⟩, sameClass_model (b := leviBundle σ.toBunPoint) hσ v M⟩

variable {A B : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}

/-- The adjoint bundle of an irreducible local system in genus one has no sections, as a family over
the ground field. -/
theorem eq_zero_of_curveGenus_eq_one_of_hom (hG : IsReductive k H)
    [LieAlgebra.IsKilling k (PointDerivation k H)] (hX : curveGenus X = 1)
    (hA : Function.Bijective (algebraMap k A.toBunPoint.algebra)) (hA' : A.IsIrreducible)
    {C : TwoChartCover X.hom} {E : C.toTwoChartCurve.CoordinateFields}
    {y₀ : C.toTwoChartCurve.A₀} {y₁ : C.toTwoChartCurve.A₁} (hy₀ : E.D₀ y₀ = 1)
    (hy₁ : E.D₁ y₁ = 1) {W : Restriction C A.toBunPoint} {T : TwoChartTorsor H C.toTwoChartCurve k}
    {f : k →ₐ[k] A.toBunPoint.algebra} (t : TwoChartTorsor.Hom f T W.family) {d : ℕ}
    {e : Module.Basis (Fin d) k (adjointComodule k H)}
    {s : T.P₀.rows (adjointCoeff e) × T.P₁.rows (adjointCoeff e)}
    (hs : T.scaledCech (adjointCoeff e) 1 s = 0) : s = 0 := by
  have h0 := eq_zero_of_curveGenus_eq_one hG hX hA hA' hy₀ hy₁ W (e := e) (s := t.mapPair s)
    (by rw [TwoChartTorsor.Hom.scaledCech_mapPair, hs, map_zero])
  have hf : Function.Injective f := by
    have : Nontrivial A.toBunPoint.algebra := hA.1.nontrivial
    exact f.toRingHom.injective
  have hf' (S : Type u) [CommRing S] [Algebra k S] :
      Function.Injective (Algebra.TensorProduct.map f (AlgHom.id k S)) :=
    Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap hf
  have hc := (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  exact Prod.ext
    (t.hom₀.mapRows_injective hc (hf' _) ((congrArg Prod.fst h0).trans (map_zero _).symm))
    (t.hom₁.mapRows_injective hc (hf' _) ((congrArg Prod.snd h0).trans (map_zero _).symm))

/-- In genus one no irreducible local system is of one class with the bundle of a local system of a
proper Levi subgroup. -/
theorem not_sameClass_leviBundle [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hG : IsReductive k H)
    [LieAlgebra.IsKilling k (PointDerivation k H)] (hX : curveGenus X = 1)
    (hA : Function.Bijective (algebraMap k A.toBunPoint.algebra)) (hA' : A.IsIrreducible)
    {P : BorelTorus k H Λ} {α : Λ} (hα : P.weightSpace α ≠ ⊥) {l : Λ →+ ℤ} (hl : l α ≠ 0)
    {σ : LocalSystemPoint X (leviGroup (innerAction P.torus) l)}
    (hσ : Function.Bijective (algebraMap k σ.toBunPoint.algebra)) :
    ¬ A.toBunPoint.SameClass (leviBundle σ.toBunPoint) := by
  intro h
  have : Algebra.FiniteType k (H ⧸ fixedIdeal (innerAction P.torus) l) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  have : Algebra.FinitePresentation k (H ⧸ fixedIdeal (innerAction P.torus) l) :=
    Algebra.FinitePresentation.of_finiteType.1 this
  obtain ⟨C, E, hE⟩ := exists_cover_isDual X
  obtain ⟨φ₀, -, hy₀⟩ := hE.exists₀
  obtain ⟨φ₁, -, hy₁⟩ := hE.exists₁
  obtain ⟨U, F, M, ⟨N⟩, ⟨r⟩, hM⟩ := exists_leviFamily hG hσ E
  obtain ⟨T, -, e', -, ⟨t⟩⟩ := BunPoint.exists_family_of_bijective C hA
  obtain ⟨M'⟩ := nonempty_model T
  have : FiniteDimensional k (PointDerivation k H) := (adjointComodule k H).isFinite
  let e : Module.Basis (Fin (Module.finrank k (PointDerivation k H))) k (adjointComodule k H) :=
    Module.finBasis k (PointDerivation k H)
  obtain ⟨n, m, b, a, d, R, ζ, z, hR, hζ, hζd, hz, hz'⟩ :=
    exists_isNormalMatrix_levi (φ := P.torus) l e
  obtain ⟨s, hs0, hs⟩ := TwoChartTorsor.exists_section_ne_zero_of_sameClass (c := adjointCoeff e) hG
    (isReductive_levi hG P l) hX M' M ((sameClass_model hA t M').trans (h.trans hM.symm))
    Ideal.Quotient.mk_surjective r hy₀ hy₁ N hR hζ hζd
    (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
    (fun h0 ↦ ne_zero_of_isNormalMatrix hα hl hR (hz h0)) hz'
  exact hs0 (eq_zero_of_curveGenus_eq_one_of_hom hG hX hA hA' hy₀ hy₁ t hs)

end SatakeTheory.MainEquivalence

end
