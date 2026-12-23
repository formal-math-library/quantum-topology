/-
The character variety of the torus is normal.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.Translate
import Canon.Lemmas.StatementNotions.CommutingPairs.CharacterVariety
import Canon.Lemmas.StatementNotions.GenusOne.CommutingFractions
import Canon.Lemmas.StatementNotions.GenusOne.Discriminant
import Canon.Lemmas.StatementNotions.GenusOne.NormaliserAverage
import Canon.Lemmas.StatementNotions.GenusOne.RegularTranslate
import Canon.Lemmas.StatementNotions.GenusOne.TorusCosets
import Canon.Lemmas.StatementNotions.GenusOne.TorusPairs

/-!
# The character variety of the torus is normal

Let `f` and `g` be functions on the character variety of the torus, for a connected reductive group,
and let the fraction `g / f` be integral over the functions of the commuting pairs.  On the pairs of
a point of a maximal torus and one of its normaliser the fraction is a function.  Its average over
the normaliser is the restriction of a function of all pairs with a regular first member, and the
average of that over the group is the fraction: the pairs with a regular first member are dense.

## Main results

* `StatementNotions.GenusOne.exists_mul_eq_of_eval_scaleRoots`: integral fractions are functions.
-/

noncomputable section

open AffineGroup ChainFactorization.ClassicalCharacterVariety StatementNotions.CommutingPairs
open TensorProduct Polynomial SatakeCategory
open HopfAlgebra hiding Points pointMatrix pointMatrix_mul

namespace StatementNotions.GenusOne

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H]

/-- The functions of the commuting pairs come from those of two points. -/
theorem surjective_productMap_repPoint : Function.Surjective (Algebra.TensorProduct.productMap
    (repPoint H 1 (.inl 0)).hom (repPoint H 1 (.inr 0)).hom) := fun z => by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
  let u : Points ℂ H (H ⊗[ℂ] H) := .of Algebra.TensorProduct.includeLeft
  let v : Points ℂ H (H ⊗[ℂ] H) := .of Algebra.TensorProduct.includeRight
  let ψ : FramedRing H 1 →ₐ[ℂ] RepRing H 1 :=
    (Algebra.TensorProduct.productMap (repPoint H 1 (.inl 0)).hom (repPoint H 1 (.inr 0)).hom).comp
      (framedLift (Sum.elim (fun _ ↦ u) fun _ ↦ v))
  have h0 (i : Loops 1) : Points.map ψ (universalPoint H 1 i) = repPoint H 1 i := by
    rw [Points.map_comp, map_framedLift_universalPoint]
    obtain i | i := i <;> obtain rfl := Subsingleton.elim 0 i <;>
      exact Points.ext fun c ↦ by simp [u, v]
  have h1 : ψ = RepRing.mk H 1 := PiTensorProduct.algHom_ext fun i ↦ congrArg Points.hom (h0 i)
  exact ⟨_, DFunLike.congr_fun h1 w⟩

/-- The representation of a commuting pair. -/
theorem exists_representation {x y : Points ℂ H ℂ} (hxy : Commute x y) :
    ∃ ρ : Representation H 1, ρ.1 (.inl 0) = x ∧ ρ.1 (.inr 0) = y :=
  ⟨⟨Sum.elim (fun _ ↦ x) fun _ ↦ y, by
    simpa [commutatorProduct, commutatorElement_eq_one_iff_commute] using hxy⟩, rfl, rfl⟩

/-- The two points of a representation commute. -/
theorem commute_representation (ρ : Representation H 1) :
    Commute (ρ.1 (.inl 0)) (ρ.1 (.inr 0)) := by
  simpa [commutatorProduct, commutatorElement_eq_one_iff_commute] using ρ.2

/-- The value of a function of two points at a representation. -/
theorem eval_productMap_repPoint (ρ : Representation H 1) (F : H ⊗[ℂ] H) :
    ρ.eval (Algebra.TensorProduct.productMap (repPoint H 1 (.inl 0)).hom
      (repPoint H 1 (.inr 0)).hom F) =
      Algebra.TensorProduct.productMap (ρ.1 (.inl 0)).hom (ρ.1 (.inr 0)).hom F := by
  have h (i : Loops 1) : Points.map ρ.eval (repPoint H 1 i) = ρ.1 i :=
    map_framedLift_universalPoint ρ.1 i
  rw [apply_productMap, h, h]

/-- Functions on the character variety have the same value at conjugate representations. -/
theorem eval_conj {f : RepRing H 1} (hf : f ∈ CoordinateRing H 1) (h : Points ℂ H ℂ)
    (ρ : Representation H 1) : (Representation.conj h ρ).eval f = ρ.eval f := by
  have h1 := ShortProofs.GoodLocus.eval_comp_point h⁻¹ ρ
  rw [inv_inv] at h1
  rw [← h1, AlgHom.comp_apply, RightComodule.IsAlgebraCoaction.point_apply,
    RightComodule.reynolds_point_of_mem_invariants _ _
      (ShortProofs.GoodLocus.mem_invariants_iff.2 hf)]

variable [Algebra.FiniteType ℂ H] [ConnectedSpace (PrimeSpectrum H)] {Λ Y ι : Type} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [AddCommGroup Y] [Finite ι] {R : RootDatum ι Λ Y}
  [R.IsReduced] {φ₀ : H →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}

/-- **The character variety of the torus is normal**: its functions contain the fractions that are
integral over the functions of commuting pairs. -/
theorem exists_mul_eq_of_eval_scaleRoots (F : RootDecomposition φ₀ R) (hH : IsReductive ℂ H)
    {μ : H →ₗ[ℂ] ℂ} (hμ : RightComodule.IsNormalizedIntegral μ) {f g : RepRing H 1}
    (hf : f ∈ CoordinateRing H 1) (hg : g ∈ CoordinateRing H 1) {p : (RepRing H 1)[X]}
    (hp : p.Monic) (h : (p.scaleRoots f).eval g = 0) : ∃ c ∈ CoordinateRing H 1, f * c = g := by
  obtain ⟨s, hs, hs'⟩ := exists_finset_torusNormaliser F
  obtain ⟨ω, hω1, hω0, hω⟩ := exists_average hs hs'
  obtain ⟨D, hD, hDr, hDs⟩ := exists_discriminant F hH
  let π := Algebra.TensorProduct.productMap (repPoint H 1 (.inl 0)).hom (repPoint H 1 (.inr 0)).hom
  have hπ : Function.Surjective π := surjective_productMap_repPoint
  obtain ⟨f₀, rfl⟩ := hπ f
  obtain ⟨g₀, rfl⟩ := hπ g
  obtain ⟨p₀, rfl, -, hp₀⟩ := lifts_and_natDegree_eq_and_monic
    (f := (π : H ⊗[ℂ] H →+* RepRing H 1)) (p := p)
    ((lifts_iff_coeff_lifts _).2 fun n => hπ _) hp
  have hinv {F₀ : H ⊗[ℂ] H} (hF : π F₀ ∈ CoordinateRing H 1) (h x y : Points ℂ H ℂ)
      (hxy : Commute x y) :
      Algebra.TensorProduct.productMap (h * x * h⁻¹).hom (h * y * h⁻¹).hom F₀ =
        Algebra.TensorProduct.productMap x.hom y.hom F₀ := by
    obtain ⟨ρ, rfl, rfl⟩ := exists_representation hxy
    have h1 := eval_conj hF h ρ
    rw [eval_productMap_repPoint, eval_productMap_repPoint] at h1
    exact h1
  obtain ⟨e, he⟩ := exists_mul_productMap_eq F.surjective hs hs' hp₀ (f := f₀) (g := g₀)
    fun x y hxy => by
      obtain ⟨ρ, rfl, rfl⟩ := exists_representation hxy
      have : Nontrivial (RepRing H 1) := ρ.eval.toRingHom.domain_nontrivial
      rw [← eval_productMap_repPoint]
      refine (congrArg ρ.eval ?_).trans (map_zero _)
      have h1 := map_scaleRoots p₀ f₀ (π : H ⊗[ℂ] H →+* RepRing H 1)
        (by simp [hp₀.leadingCoeff])
      refine (eval₂_at_apply (π : H ⊗[ℂ] H →+* RepRing H 1) g₀).symm.trans ?_
      rw [← eval_map, h1]
      exact h
  obtain ⟨e', he'⟩ := exists_productMap_eq F hω1 hω0 hω hD (fun τ h => (hDr τ).1 h) hDs
    (hinv hf) (hinv hg) he
  have hμ' := (ShortProofs.GoodLocus.repComodule H 1).reynolds_mem_invariants hμ (π e')
  have hc := ShortProofs.GoodLocus.mem_invariants_iff.1 hμ'
  refine ⟨_, hc, sub_eq_zero.1 (eq_zero_of_mem_coordinateRing hH one_pos (P := {x | x.hom D ≠ 0})
    (fun s t hst hs ht X _ _ _ φ hφ => ?_) hμ (sub_mem (mul_mem hf hc) hg) fun ρ hρ => ?_)⟩
  · obtain ⟨τ₀, hτ₀⟩ := exists_forall_exists_regular F hH hst ht hφ
    refine ⟨τ₀, fun τ ⟨m, hm, _, hτ⟩ => ?_⟩
    obtain ⟨h, σ, hσ, hσ'⟩ := hτ₀ τ ⟨m, hm, hτ⟩
    rw [Set.mem_ofPred_eq, hσ', hom_conj_of_mem_classFunctions hD]
    exact (hDr σ).2 hσ
  · let P := ShortProofs.GoodLocus.repComodule H 1
    have hP : P.IsAlgebraCoaction := ShortProofs.GoodLocus.isAlgebraCoaction_repComodule
    have h1 : π f₀ * P.reynolds μ (π e') - π g₀ = P.reynolds μ (π (f₀ * e' - g₀)) := by
      rw [map_sub, map_sub, map_mul, P.reynolds_of_mem hμ
        (ShortProofs.GoodLocus.mem_invariants_iff.2 hg),
        hP.reynolds_mul μ (ShortProofs.GoodLocus.mem_invariants_iff.2 hf)]
    have h2 : P.orbitForm ρ.eval.toLinearMap (π (f₀ * e' - g₀)) = 0 :=
      eq_zero_of_forall_point (k := ℂ) fun z => by
        refine (P.apply_reynolds (μ := z.toLinearMap) ρ.eval.toLinearMap _).symm.trans ?_
        have h3 := DFunLike.congr_fun (ShortProofs.GoodLocus.eval_comp_point (.of z) ρ)
          (π (f₀ * e' - g₀))
        rw [eval_productMap_repPoint, AlgHom.comp_apply, hP.point_apply] at h3
        refine h3.trans (he' _ _ (commute_representation _) ?_)
        change ((Points.of z)⁻¹ * ρ.1 (.inl 0) * (Points.of z)⁻¹⁻¹).hom D ≠ 0
        rwa [hom_conj_of_mem_classFunctions hD]
    refine (congrArg ρ.eval h1).trans ((P.apply_reynolds ρ.eval.toLinearMap _).trans ?_)
    rw [h2, map_zero]

end StatementNotions.GenusOne

end
