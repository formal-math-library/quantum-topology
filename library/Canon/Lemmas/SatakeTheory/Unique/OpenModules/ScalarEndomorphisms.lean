/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Pinning.DeltaSocle
import Canon.Lemmas.LanglandsStatement.Semipurity.DeRhamCount
import Canon.Lemmas.LanglandsStatement.Semipurity.HorizontalConstants

/-!
# Endomorphisms of intermediate extensions

Near a point of an irreducible smooth subvariety the intermediate extension of its structure sheaf
is the delta module of a coordinate subspace. An endomorphism multiplies the generator by a function
on the subspace that all coordinate derivations kill, so by a constant over an algebraically closed
field. As the intermediate extension is simple the endomorphism is this constant everywhere.

## Main results

* `SatakeTheory.exists_eq_smul_id_of_isIntermediateExtension`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite TopologicalSpace ClassicalLanglands
  LanglandsSatake Semipurity

namespace SatakeTheory

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom]

/-- An endomorphism of the delta module of an integral coordinate subspace multiplies a non-zero
element, the generator, by a scalar. -/
theorem exists_smul_eq_of_deltaEquiv {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) {S : Set (Fin n)}
    (hI : (Ideal.span (c.coord '' S)).IsPrime) {L : Type u} [AddCommGroup L]
    [Module (differentialOperatorsOn X U) L]
    (E : (differentialOperatorsOn X U ⧸ deltaRelations hU c S) ≃ₗ[differentialOperatorsOn X U] L)
    (ψ : L →ₗ[differentialOperatorsOn X U] L) :
    ∃ (r : k) (ε : L), ε ≠ 0 ∧ ψ ε = algebraMap k (differentialOperatorsOn X U) r • ε := by
  classical
  obtain ⟨m, e, rfl⟩ : ∃ (m : ℕ) (e : Fin m ↪ Fin n), Set.range e = S :=
    ⟨_, (Fintype.equivFin S).symm.toEmbedding.trans (Function.Embedding.subtype _), by
      rw [Function.Embedding.coe_trans, Set.range_comp]; simp⟩
  obtain ⟨ε, -, -, -, hann, hks, hop⟩ := exists_deltaSocle hU c E
  rw [← Set.range_comp] at hI hann
  obtain ⟨a, ha⟩ := hks (ψ ε) fun i ⟨l, hl⟩ => by
    rw [← map_smul, (hann _).2 (Ideal.subset_span ⟨l, congrArg c.coord hl⟩), map_zero]
  have hderiv : ∀ i, i ∉ Set.range e →
      c.deriv i a ∈ Ideal.span (Set.range fun j => c.coord (e j)) := fun i hi => by
    refine (hann _).1 ?_
    have h := hop i hi 1
    rw [map_one, one_smul, Derivation.map_one_eq_zero, map_zero, zero_smul] at h
    rw [← hop i hi, ← ha, ← map_smul, h, map_zero]
  have : (Ideal.span (Set.range fun j => c.coord (e j))).IsPrime := hI
  have : Algebra.FiniteType k Γ(X.left, U) := finiteType_sections hU
  obtain ⟨r, hr⟩ := exists_algebraMap_eq_of_D_eq_zero (kaehler_mk_eq_zero c e hderiv)
  refine ⟨r, ε, fun h => hI.ne_top ((Ideal.eq_top_iff_one _).2 ((hann 1).1 ?_)), ?_⟩
  · rw [h, smul_zero]
  · rw [ha, ← ClassicalLanglands.mulOn_algebraMap, ← sub_eq_zero, ← sub_smul, ← map_sub]
    exact (hann _).2 (Ideal.Quotient.eq.1 hr.symm)

variable {Y : Set X.left} {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- **The endomorphisms of an intermediate extension are the scalars.** -/
theorem exists_eq_smul_id_of_isIntermediateExtension (hY : IsLocallyClosed Y)
    (hirr : IsIrreducible Y) (hM : IsIntermediateExtensionOfStructure X Y M) (f : M ⟶ M) :
    ∃ r : k, f = r • 𝟙 M := by
  obtain ⟨hMq, _⟩ := hM.isSimpleDModule hY hirr
  obtain ⟨x, hx⟩ := hirr.nonempty
  obtain ⟨U, hU, n, c, S, hxU, hS, ⟨E⟩⟩ := hM.2.2.2 x hx
  obtain ⟨Z, j, _, _, _, rfl⟩ := exists_irreducible_smooth_immersion hY hirr hM
  have hUW : U ≤ j.left.coborderRange := fun y hy h => h.2 ((hS y hy).2 fun i hi hyi => by
    obtain ⟨z, hz, hzY⟩ := mem_closure_iff.1 h.1
      (X.left.basicOpen (c.coord i) : Set X.left) (X.left.basicOpen _).isOpen hyi
    exact (hS z (X.left.basicOpen_le _ hz)).1 hzY i hi hz)
  obtain ⟨-, -, -, hker, -⟩ := exists_deltaEquiv_pushforward hU c j hUW hS
  have : IsReduced Z.left := isReduced_of_smooth Z.hom
  have : IsIntegral Z.left := isIntegral_of_irreducibleSpace_of_isReduced _
  obtain ⟨z, rfl⟩ := hx
  have : Nonempty (j.left ⁻¹ᵁ U) := ⟨⟨z, hxU⟩⟩
  obtain ⟨r, ε, hε, h⟩ := exists_smul_eq_of_deltaEquiv hU c (hker ▸ RingHom.ker_isPrime _) E
    (f.val.app (op U)).hom
  refine ⟨r, by_contra fun hne => ?_⟩
  let g : (⟨M, hMq⟩ : DModule X) ⟶ ⟨M, hMq⟩ := ObjectProperty.homMk (f - r • 𝟙 M)
  have : IsIso g := isIso_of_hom_simple fun h => hne (sub_eq_zero.1 (congrArg (fun q => q.hom) h))
  have h0 : (f - r • 𝟙 M).val.app (op U) ε = 0 := sub_eq_zero.2 h
  exact hε ((congr(($(IsIso.hom_inv_id g)).hom.val.app (op U) ε)).symm.trans
    ((congrArg ((inv g).hom.val.app (op U)) h0).trans (map_zero _)))

end SatakeTheory
