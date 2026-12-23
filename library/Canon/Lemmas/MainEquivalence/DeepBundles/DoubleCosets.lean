import Canon.Lemmas.ClassicalLanglands.BunUnipotent.RadicalPresented

/-!
# Double cosets of the unipotent radical without automorphisms

On a two-chart covering, twisted by a point of the torus, let the lines of all positive roots have
no sections.  Then every layer of the unipotent radical contributes only a vector space of classes,
so the double cosets are an affine space: their atlas has fibres of dimension zero.

## Main results

* `BunUnipotent.exists_hasAtlas_chartCospan`: one layer.
* `HopfAlgebra.BorelTorus.exists_hasAtlas_radicalCospan`: the radical.
-/

noncomputable section

open CategoryTheory TensorProduct BunUnipotent

universe u w u'

namespace BunUnipotent

variable {k : Type u} [Field k] {n : ℕ} {R R₀ R₁ : CommAlgCat.{u} k}

/-- An atlas with fibres of dimension zero climbs one layer of the unipotent group if the lines of
the layer have no sections. -/
theorem exists_hasAtlas_chartCospan {N N' : GroupFunctor k} (e : VectorExtension N N' (Fin n → k))
    (a₀ : R₀ ⟶ R) (a₁ : R₁ ⟶ R) (τ : chartFunctor R ⋙ N ⟶ chartFunctor R ⋙ N)
    (τ' : chartFunctor R ⋙ N' ⟶ chartFunctor R ⋙ N')
    (hτ : ∀ A g, e.proj.app _ (τ.app A g) = τ'.app A (e.proj.app _ g)) (t : Fin n → R)
    (ht : ∀ (A : CommAlgCat.{u} k) (y : Fin n → R ⊗[k] A),
      τ.app A (e.inclCoord (A := (chartFunctor R).obj A) y) =
        e.inclCoord (A := (chartFunctor R).obj A) fun i ↦ (t i ⊗ₜ[k] (1 : A)) * y i)
    (hker : ∀ i, LinearMap.ker (lineDifference a₀ a₁ (t i)) = ⊥)
    [∀ i, FiniteDimensional k (R ⧸ LinearMap.range (lineDifference a₀ a₁ (t i)))]
    (H : ∃ r, (chartCospan N' a₀ a₁ τ').HasAtlas r 0) :
    ∃ r, (chartCospan N a₀ a₁ τ).HasAtlas r 0 := by
  obtain ⟨r, H⟩ := H
  have : ∀ i, FiniteDimensional k (LinearMap.ker (lineDifference a₀ a₁ (t i))) := fun i ↦ by
    rw [hker i]
    infer_instance
  obtain ⟨hk, hq, ek, -⟩ := finrank_layer a₀ a₁ t
  let E := chartExtension e a₀ a₁ τ τ' hτ t ht
  have : FiniteDimensional k (LinearMap.ker E.difference) := hk
  have : FiniteDimensional k ((Fin n → R) ⧸ LinearMap.range E.difference) := hq
  obtain ⟨S⟩ := exists_linearSolver E.difference
  have h0 : Module.finrank k (LinearMap.ker E.difference) = 0 := by
    refine Eq.trans ek (Finset.sum_eq_zero fun i _ ↦ ?_)
    rw [hker i, finrank_bot]
  have h := E.hasAtlas S H
  rw [h0] at h
  exact ⟨_, h⟩

end BunUnipotent

namespace PositiveGradedBialgebra.Generators

open HopfAlgebra

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type w} [AddCommGroup X] [DecidableEq X] {deg : X →+ ℤ} {𝒜 : X → Submodule k H}
  [GradedAlgebra 𝒜] {I : Type u'} [Finite I] (G : Generators (k := k) 𝒜 I)
  (hA : IsPositiveGrading deg 𝒜) {R R₀ R₁ : CommAlgCat.{u} k} (t : Multiplicative X →* R)
  (a₀ : R₀ ⟶ R) (a₁ : R₁ ⟶ R)

/-- The double cosets of every truncation have an atlas with fibres of dimension zero if the lines
of the generators have no sections. -/
theorem exists_hasAtlas_truncation
    (hker : ∀ i, LinearMap.ker (lineDifference a₀ a₁
      (t (Multiplicative.ofAdd (G.degree i)))) = ⊥)
    [∀ i, FiniteDimensional k (R ⧸ LinearMap.range (lineDifference a₀ a₁
      (t (Multiplicative.ofAdd (G.degree i)))))] (m : ℕ) :
    ∃ r, (chartCospan (G.truncation hA m) a₀ a₁ (G.twist hA t m)).HasAtlas r 0 := by
  induction m with
  | zero =>
    let d := chartCospan (G.truncation hA 0) a₀ a₁ (G.twist hA t 0)
    have : ∀ A, Subsingleton (d.L.obj A) := fun _ ↦ G.subsingleton_truncation_zero hA _
    have : ∀ A, Subsingleton (d.R.obj A) := fun _ ↦ G.subsingleton_truncation_zero hA _
    have : ∀ A, Subsingleton (d.M.obj A) := fun _ ↦ G.subsingleton_truncation_zero hA _
    exact ⟨0, d.hasAtlas_of_subsingleton⟩
  | succ m ih =>
    refine exists_hasAtlas_chartCospan (G.truncationExtension hA m) a₀ a₁ (G.twist hA t (m + 1))
      (G.twist hA t m) (fun A g ↦ ?_)
      (fun j ↦ t (Multiplicative.ofAdd (G.degree ((layerIndex deg G m).symm j).1)))
      (fun A y ↦ ?_) (fun j ↦ hker _) ih
    · induction g using QuotientGroup.induction_on with
      | H g => rfl
    · rw [G.inclCoord_truncationExtension, G.inclCoord_truncationExtension, G.twist_toTruncation,
        G.toTruncation_eq_iff]
      intro i _
      rw [G.coord_scale]
      by_cases h : deg (G.degree i) = (m : ℤ) + 1
      · rw [G.coord_layerPoint hA _ h, G.coord_layerPoint hA _ h]
        simp [chartCharacter]
      · rw [G.coord_layerPoint_of_ne hA _ h, G.coord_layerPoint_of_ne hA _ h, mul_zero]

end PositiveGradedBialgebra.Generators

namespace HopfAlgebra.BorelTorus

open PositiveGradedBialgebra

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (P : BorelTorus k H X) [P.radical.IsHopfIdeal k] (hH : IsReductive k H)

include hH in
/-- **The double cosets of the radical on two charts are an affine space** if the lines of the
positive roots have no sections. -/
theorem exists_hasAtlas_radicalCospan {R₀ R₁ R : CommAlgCat.{u} k} (a₀ : R₀ ⟶ R) (a₁ : R₁ ⟶ R)
    (t : Multiplicative X →* R)
    (hker : ∀ α ∈ P.positiveRoots,
      LinearMap.ker (lineDifference a₀ a₁ (t (Multiplicative.ofAdd α))) = ⊥)
    (hcoker : ∀ α ∈ P.positiveRoots, FiniteDimensional k
      (R ⧸ LinearMap.range (lineDifference a₀ a₁ (t (Multiplicative.ofAdd α))))) :
    ∃ r, (P.radicalCospan a₀ a₁ t).HasAtlas r 0 := by
  classical
  obtain ⟨deg, I, _, G, hA, hmem⟩ := P.exists_generators_radical hH
  have := fun i => hcoker _ (hmem i)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ i, deg (G.degree i) ≤ (m : ℤ) :=
    ⟨Finset.univ.sup fun i => (deg (G.degree i)).toNat, fun i =>
      (Int.self_le_toNat _).trans (Int.ofNat_le.mpr
        (Finset.le_sup (f := fun i => (deg (G.degree i)).toNat) (Finset.mem_univ i)))⟩
  have : ∀ i : Fin 0, FiniteDimensional k
      (R ⧸ LinearMap.range (lineDifference a₀ a₁ ((0 : Fin 0 → R) i))) := fun i => i.elim0
  refine exists_hasAtlas_chartCospan (G.topExtension hA m hm) a₀ a₁ (P.radicalTwist t)
    (G.twist hA t m) (fun A g => ?_) 0 (fun _ _ => map_one _) (fun i => i.elim0)
    (G.exists_hasAtlas_truncation hA t a₀ a₁ (fun i => hker _ (hmem i)) m)
  refine Eq.trans ?_ (G.twist_toTruncation hA t m A g).symm
  exact congrArg (G.toTruncation hA m _)
    ((CharacterAction.conjugation P.isNormalised_radical).act_eq_scale G hA
      (chartCharacter t A) g)

end HopfAlgebra.BorelTorus
