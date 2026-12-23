import Canon.Lemmas.LanglandsStatement.Whittaker.CharacterTransition
import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Canon.Lemmas.SatakeTheory.VacuumChart.RootAtlas

/-!
# The regular bundle

An affine space is an atlas of the bundles with a fixed torus bundle, with a coordinate for each
class of the lines of the positive roots.  If these lines have one class for each simple root and
none for the other ones, then there is a bundle with all coordinates one.

## Main results

* `SatakeTheory.CoarseFunctor.IsRootAtlas.exists_regularPoint`: the regular bundle.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SplitTorus HopfAlgebra BunUnipotent
open LanglandsStatement DerivedGeometry DerivedGeometry.ClassicalPrestack ClassicalLanglands.BunG
open ClassicalLanglands.CurveBridge
open ClassicalLanglands.Picard (TwoChartCover)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (hG : IsReductive k H) {P : Pinning k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.toBorelTorus.torusGroup X}
  {D : TwoChartCover X.hom}
  {c : TwoCharts Λ X F (chartAlg X.hom D.U₀) (chartAlg X.hom D.U₁) (chartAlg X.hom (D.U₀ ⊓ D.U₁))
    (chartAlgRes X.hom inf_le_left) (chartAlgRes X.hom inf_le_right)}
  (hc₀ : c.chart₀ = chartι D.isAffineOpen₀) (hc₁ : c.chart₁ = chartι D.isAffineOpen₁)

include hG hc₀ hc₁

/-- **The regular bundle**: if the line of a simple root has one class and those of the other
positive roots have none, the coordinates of the atlas belong to the simple roots, and there is a
bundle with all coordinates one. -/
theorem IsRootAtlas.exists_regularPoint {r N : ℕ} {a₀ : BunUnipotentPoint P.toBorelTorus X F}
    {x : Fin r → a₀.borel.algebra} {α : Fin r → Λ} (h : IsRootAtlas D c N x α)
    (hcoord : ∀ α : P.simpleRoots, ∃ (ψ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.affineLine k).toBasedCategory) (l : _),
        HasRootFunctionals c ψ l ∧ l α ≠ 0 ∧ ∀ β ≠ α, l β = 0)
    (hsimple : ∀ β ∈ P.simpleRoots, Module.finrank k (D.toTwoChartCurve.A ⧸ LinearMap.range
      (lineDifference (CommAlgCat.ofHom D.toTwoChartCurve.i₀)
        (CommAlgCat.ofHom D.toTwoChartCurve.i₁) (overlapPoint D c (Multiplicative.ofAdd β)))) = 1)
    (hhigh : ∀ β ∈ P.positiveRoots, β ∉ P.simpleRoots → LinearMap.range (lineDifference
      (CommAlgCat.ofHom D.toTwoChartCurve.i₀) (CommAlgCat.ofHom D.toTwoChartCurve.i₁)
        (overlapPoint D c (Multiplicative.ofAdd β))) = ⊤) :
    ∃ e : Fin r ≃ P.simpleRoots, (∀ j, (e j).1 = α j) ∧
      (∀ j, ∃ ψ l, HasRootFunctionals c ψ l ∧ (∀ β ≠ e j, l β = 0) ∧
        ∃ v : k, v ≠ 0 ∧ lineValue ψ a₀ = v • x j) ∧
      (∀ ψ, IsRootCharacter P F ψ →
        ∃ v : Fin r → k, (∀ j, v j ≠ 0) ∧ lineValue ψ a₀ = ∑ j, v j • x j) ∧
      ∃ (b : BunUnipotentPoint P.toBorelTorus X F) (z : a₀ ⟶ b),
        Function.Bijective (algebraMap k b.borel.algebra) ∧ ∀ j, z.borel.map.hom (x j) = 1 := by
  have hα (j) : α j ∈ P.simpleRoots := by
    by_contra hj
    have h1 := h.card_eq_finrank _ (h.mem_positiveRoots j)
    rw [hhigh _ (h.mem_positiveRoots j) hj, Module.finrank_zero_of_subsingleton] at h1
    have : Nonempty {i // α i = α j} := ⟨⟨j, rfl⟩⟩
    exact Nat.card_pos.ne' h1
  have he : Function.Bijective fun j => (⟨α j, hα j⟩ : P.simpleRoots) := by
    refine (Function.bijective_iff_existsUnique _).2 fun β => ?_
    have h1 := (h.card_eq_finrank _ (P.simpleRoots_subset β.2)).trans (hsimple _ β.2)
    obtain ⟨hs, ⟨j⟩⟩ := Nat.card_eq_one_iff_unique.1 h1
    exact ⟨j.1, Subtype.ext j.2, fun i hi => congrArg Subtype.val
      (Subsingleton.elim (⟨i, congrArg Subtype.val hi⟩ : {j // α j = β.1}) j)⟩
  let e := Equiv.ofBijective _ he
  refine ⟨e, fun _ => rfl, fun j => ?_, fun ψ hψ => ?_, ?_⟩
  · obtain ⟨ψ, l, hl, hj, h0⟩ := hcoord (e j)
    obtain ⟨v, hv, hv', hψ⟩ := h.lineValue_eq hl
    have h1 (i) (hi : v i ≠ 0) : i = j := by
      obtain ⟨_, hl'⟩ := hv i hi
      exact e.injective (by_contra fun h2 => hl' (h0 _ h2))
    obtain ⟨i, -, hi⟩ := hv' _ hj
    obtain rfl := h1 i hi
    refine ⟨ψ, l, hl, h0, v i, hi, hψ.trans (Finset.sum_eq_single i (fun b _ hb => ?_) (by simp))⟩
    exact (congrArg (· • x b) (not_not.1 (mt (h1 b) hb))).trans (zero_smul k _)
  · obtain ⟨l, hl, h0⟩ := hψ.exists_hasRootFunctionals hG c hc₀ hc₁
    obtain ⟨v, -, hv, hψ⟩ := h.lineValue_eq hl
    refine ⟨v, fun j => ?_, hψ⟩
    obtain ⟨i, hi, h1⟩ := hv (e j) (h0 _)
    obtain rfl : i = j := e.injective (Subtype.ext hi)
    exact h1
  · let ε := AlgEquiv.ofBijective _ h.bijective_aeval
    let φ : a₀.borel.algebra →ₐ[k] k := (MvPolynomial.aeval fun _ => 1).comp ε.symm.toAlgHom
    have hφ (j) : φ (x j) = 1 := by
      have h1 : ε.symm (x j) = MvPolynomial.X j :=
        (AlgEquiv.symm_apply_eq _).2 (MvPolynomial.aeval_X x j).symm
      exact (congrArg _ h1).trans (MvPolynomial.aeval_X _ j)
    obtain ⟨b, m, i, hm⟩ := exists_lift_iso (X := bunUnipotentStack P.toBorelTorus X F) a₀
      (S := CommAlgCat.of k k) (CommAlgCat.ofHom φ)
    refine ⟨b, m, ?_, fun j => ?_⟩
    · have h1 : ⇑(algebraMap k b.borel.algebra) = i.hom.hom :=
        funext fun r => (i.hom.hom.commutes r).symm
      rw [h1]
      exact ConcreteCategory.bijective_of_isIso i.hom
    · exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hm) (x j)).trans
        ((congrArg i.hom.hom (hφ j)).trans (map_one i.hom.hom))

end SatakeTheory.CoarseFunctor

end
