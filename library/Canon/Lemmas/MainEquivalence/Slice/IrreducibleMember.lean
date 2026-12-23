import Canon.Lemmas.LanglandsSpectral.LS.Nilp.CompatibleDerivations
import Canon.Lemmas.MainEquivalence.Separated.HorizontalReduction
import Canon.Lemmas.MainEquivalence.Separated.ProperAttractor
import Canon.Lemmas.MainEquivalence.Slice.GenericField
import Canon.Lemmas.MainEquivalence.Slice.GenericMember
import Canon.Lemmas.MainEquivalence.Slice.MemberAtPoint
import Canon.Lemmas.MainEquivalence.Slice.ParabolicConjugates
import Canon.Lemmas.MainEquivalence.Slice.ReductionPoints
import Canon.MainEquivalence.IrreducibleLocalSystem

/-!
# The general member of a slice is irreducible

A member `∇ + A + t B` of a slice with a transcendental parameter `t` has no horizontal reduction to
a proper parabolic subgroup: it would be given by a rational point, where the connection lies in the
attractor of a cocharacter that is not central.

## Main result

* `MainEquivalence.SliceBundle.Member.isIrreducible_of_transcendental`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry ClassicalLanglands ClassicalLanglands.BunG HopfAlgebra
  PositiveGradedBialgebra SatakeTheory.Parabolic TensorProduct TrivSqZeroExt LanglandsSpectral
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open SatakeTheory.CoarseFunctor.Krichever (restriction₁)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

universe u

namespace MainEquivalence.SliceBundle

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {n : ℕ} {F : Type u} [Field F] [Algebra k F]
  {D : Derivation k F F} {V : WeightRep P.torus n} {l : Λ →+ ℤ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom} {E : C.toTwoChartCurve.CoordinateFields}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} {S : SliceBundle E ψ D V l}
  {ρ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}

/-- **The general member is irreducible.** -/
theorem Member.isIrreducible_of_transcendental (hH : IsReductive k H)
    (hP : ∀ α ∈ P.simpleRoots, ∃ l, P.IsFundamental α l) {α : Λ} (hl : P.IsFundamental α l)
    (hψ : TwoChartCurve.IsFunctionField ψ) (hD : ∀ a, D (ψ (1 ⊗ₜ a)) = ψ (1 ⊗ₜ E.D a))
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    (hρ : IsField ρ.toBunPoint.algebra) (x : S.Member ρ) (h : x.pos = 1)
    (h' : Transcendental k x.neg) : ρ.IsIrreducible := by
  intro B hB m H' _ _ π hπ Q c' w hw
  by_contra hinj
  obtain ⟨β, hβ, hg₀⟩ := exists_simpleRoot_of_isParabolic hH P hπ hinj
  obtain ⟨l', hl'⟩ := hP β hβ
  obtain ⟨g₀, hg₀⟩ := hg₀ l' hl'
  let _ := hB.toField
  let y := x.map m
  have hy : y.pos = 1 := (congrArg m.toBunHom.map.hom h).trans (map_one _)
  have hm : Function.Injective m.toBunHom.map.hom :=
    let _ := hρ.toField
    (m.toBunHom.map.hom : ρ.toBunPoint.algebra →+* B.toBunPoint.algebra).injective
  have hy' : Transcendental k y.neg := fun h0 => h' ((isAlgebraic_algHom_iff _ hm).1 h0)
  -- the connection at the rational point
  let W := restriction C B.toBunPoint
  obtain ⟨K, hK⟩ := exists_isConnectionOf E W B.connection
  obtain ⟨c, hc, hc'⟩ := (isMember_iff hψ.injective hD).1 (y.isMember K hK)
  let χ : C.toTwoChartCurve.A →ₐ[k] F := ψ.comp Algebra.TensorProduct.includeRight
  have hχ (z : F) : ∃ a b, z = χ a / χ b := by
    obtain ⟨a, b, rfl⟩ := hψ.exists_eq_div z
    have h1 (a : k ⊗[k] C.toTwoChartCurve.A) : ψ a = χ (TensorProduct.lid k _ a) :=
      congrArg ψ ((TensorProduct.lid k _).symm_apply_apply a).symm
    exact ⟨_, _, by rw [h1, h1]⟩
  obtain ⟨L, _, _, i, D', hi, hD', hdiv⟩ := exists_genericField B.toBunPoint.algebra hχ D
  have hcL := (hc.comp_left i hD').comp_right (f := W.family.ι₁.toAlgHom) (δ' := K.conn₁)
    (hρ' := W.family.P₁.isAlgebraCoaction) W.family.ι₁.isEquivariant fun t =>
      ((K.isRestriction₁ t).trans (by rw [map_one, one_mul])).symm
  -- the reduction on the second chart
  have : Algebra.FinitePresentation k H' := Algebra.FinitePresentation.of_finiteType.1
    (.of_surjective (π : H →ₐ[k] H') hπ.1)
  let W' := restriction C (⟨B.toBunPoint.algebra, Q⟩ : BunPoint X _)
  obtain ⟨K', hK'⟩ := exists_isConnectionOf E W' c'
  obtain ⟨f, -, hf⟩ := exists_homAlong_of_isCompatible (r := restriction₁ (model W))
    (r' := restriction₁ (model W')) K.isConnection₁ K'.isConnection₁ hK.hasDerivation₁
    hK'.hasDerivation₁ hw
  obtain ⟨g, hg⟩ := exists_gauge_attractor hg₀ f K.isConnection₁ K'.isConnection₁ hf hcL
  have hc₀ : pointsMap k H (fstHom k L L) (pointsMap k H (DualNumber.mapAlgHom i 1) c) = 1 := by
    refine Units.ext (WithConv.ext (AlgHom.ext fun a => ?_))
    change fst (DualNumber.mapAlgHom i 1 (pointHom c a)) = pointHom (1 : Points k H L) a
    rw [DualNumber.fst_mapAlgHom, hc.fst_eq W.family.P.isTorsor, pointHom_one, AlgHom.commutes]
  have h1 := S.isSliceDatum.fixedIdeal_eq_bot_of_transcendental hH hV hl hi
    (fun z => let ⟨_, _, h⟩ := hdiv z; ⟨_, _, h⟩) hD' hy' hc₀ (fun p q => by
      change snd (DualNumber.mapAlgHom i 1 (pointHom c (V.c p q))) = _
      rw [DualNumber.snd_mapAlgHom, mul_one, hc', hy]
      rfl) hg
  obtain ⟨ι, _, R, -, _, ⟨Φ⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun ξ hξ =>
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus hξ
  obtain ⟨b, -, hb⟩ := Φ.exists_hasBasedRootDatum
  obtain ⟨j, -, rfl⟩ := hb.image_support.ge hβ
  have h2 := apply_root_eq_zero Φ (le_bot_iff.1 ((attractorIdeal_le_fixedIdeal _ l').trans h1.le)) j
  exact zero_ne_one (h2.symm.trans hl'.2.1)

end MainEquivalence.SliceBundle

end
