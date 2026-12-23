/-
A manifold with a marked Heegaard splitting is a rational homology sphere.
-/
import Canon.Casson.Heegaard
import Canon.Lemmas.Casson.MarkingOfChart
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.SurfaceGenerates
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Walker.HomologySphere

/-!
# Markings and rational homology spheres

The homology matrix of a marking of a Heegaard splitting is invertible over the rational numbers.
So a homomorphism from the group of the manifold to the integers is trivial, and the first homology
group is finite.

## Main results

* `ComparisonTheorems.Walker.eq_one_of_isPositiveBasis`: homomorphisms to the integers.
* `ComparisonTheorems.Walker.isRationalHomologySphere_of_isMarking`
-/

open Casson.IsCassonOrientation FarTopology.SkeinFloer.Splitting
open scoped Manifold ContDiff

universe u

namespace ComparisonTheorems.Walker

/-- If a surface has a basis that is positively related to bases of the two handlebodies,
homomorphisms from the groups of the handlebodies to the integers that agree on the surface are
trivial. -/
theorem eq_one_of_isPositiveBasis {g : ℕ} {F G₁ G₂ : Type*} [Group F] [Group G₁] [Group G₂]
    {c : Fin (2 * g) → F} {x₁ : FreeGroupBasis (Fin g) G₁} {x₂ : FreeGroupBasis (Fin g) G₂}
    {j₁ : F →* G₁} {j₂ : F →* G₂} (h : IsPositiveBasis c x₁ x₂ j₁ j₂)
    {f₁ : G₁ →* Multiplicative ℤ} {f₂ : G₂ →* Multiplicative ℤ}
    (hf : ∀ z, f₁ (j₁ z) = f₂ (j₂ z)) : f₁ = 1 := by
  have e₁ := Casson.toAdd_lift_eq_sum x₁ fun i => (f₁ (x₁ i)).toAdd
  have e₂ := Casson.toAdd_lift_eq_sum x₂ fun i => (f₂ (x₂ i)).toAdd
  simp only [ofAdd_toAdd] at e₁ e₂
  rw [show x₁.lift (fun i => f₁ (x₁ i)) = f₁ from x₁.lift.apply_symm_apply f₁] at e₁
  rw [show x₂.lift (fun i => f₂ (x₂ i)) = f₂ from x₂.lift.apply_symm_apply f₂] at e₂
  let v : Fin (2 * g) → ℤ := fun q =>
    if hq : (q : ℕ) < g then (f₁ (x₁ ⟨q, hq⟩)).toAdd else -(f₂ (x₂ ⟨q - g, by omega⟩)).toAdd
  have hv : v = 0 := Matrix.eq_zero_of_vecMul_eq_zero (ne_of_gt h) <| funext fun s => by
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    rw [← (finCongr (two_mul g).symm).sum_comp, Fin.sum_univ_add]
    have := congrArg Multiplicative.toAdd (hf (c s))
    rw [e₁, e₂] at this
    simp [v, homologyMatrix, this]
  refine x₁.ext_hom _ _ fun i => Multiplicative.toAdd.injective ?_
  simpa [v] using congrFun hv ⟨i, by omega⟩

/-- A finitely generated group without homomorphisms to the integers has a finite abelianisation. -/
theorem finite_abelianization_of_forall_eq_one {G : Type*} [Group G] [Group.FG G]
    (h : ∀ f : G →* Multiplicative ℤ, f = 1) : Finite (Additive (Abelianization G)) := by
  let A := Additive (Abelianization G)
  have : Group.FG (Abelianization G) := Group.fg_of_surjective (f := Abelianization.of)
    QuotientGroup.mk_surjective
  have : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.2 AddGroup.fg_of_group_fg
  refine Module.finite_of_fg_torsion A fun {a} => ?_
  let b := Module.Free.chooseBasis ℤ (A ⧸ Submodule.torsion ℤ A)
  have ha : Submodule.mkQ (Submodule.torsion ℤ A) a = 0 := b.ext_elem fun i => by
    rw [map_zero, Finsupp.zero_apply]
    let q := ((b.coord i).comp (Submodule.mkQ _)).toAddMonoidHom
    obtain ⟨z, rfl⟩ : ∃ z, Additive.ofMul (Abelianization.of z) = a := QuotientGroup.mk_surjective a
    exact congrArg Multiplicative.toAdd
      (DFunLike.congr_fun (h (q.toMultiplicativeRight.comp Abelianization.of)) z)
  exact (Submodule.Quotient.mk_eq_zero _).1 ha

/-- **A manifold with a marked Heegaard splitting is a rational homology sphere.** -/
theorem isRationalHomologySphere_of_isMarking {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} {W₁ W₂ : Set M} {x₀ : M} {hx₀ : x₀ ∈ W₁ ∩ W₂}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} {hψ : x₀ ∈ puncturedSurface W₁ W₂ ψ}
    {ℓ : C(Circle, ↥(puncturedSurface W₁ W₂ ψ))}
    {c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface W₁ W₂ ψ) ⟨x₀, hψ⟩)}
    {x₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥W₁ ⟨x₀, hx₀.1⟩)}
    {x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥W₂ ⟨x₀, hx₀.2⟩)}
    (hs : Manifold3.IsHeegaardSplitting g W₁ W₂) (hm : IsMarking o W₁ W₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂) :
    Manifold3.IsRationalHomologySphere (𝓡 3) M := by
  have := hs.connectedSpace
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  let i₁ := FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(W₁, M)) ⟨x₀, hx₀.1⟩
  let i₂ := FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(W₂, M)) ⟨x₀, hx₀.2⟩
  have hi : Function.Surjective i₁ := surjective_map_fst hs ⟨x₀, hx₀.1⟩
  have : Group.FG (FundamentalGroup M x₀) :=
    Group.fg_of_surjective (f := i₁.comp x₁.repr.symm.toMonoidHom)
      (hi.comp x₁.repr.symm.surjective)
  have := finite_abelianization_of_forall_eq_one (G := FundamentalGroup M x₀) fun f =>
    (MonoidHom.cancel_right hi).1 <|
      eq_one_of_isPositiveBasis hm.2.2.2 (f₁ := f.comp i₁) (f₂ := f.comp i₂) fun z => by
        induction z using Path.Homotopic.Quotient.ind with | mk γ => rfl
  have e := Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) ULift.moduleEquiv x₀
  exact isRationalHomologySphere_of_isHeegaardSplitting hs
    ((Nat.card_congr e.toEquiv).symm.trans_ne Nat.card_pos.ne')

end ComparisonTheorems.Walker
