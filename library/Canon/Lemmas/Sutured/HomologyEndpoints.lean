/-
Sutured Floer complexes without generators and without circles.
-/
import Canon.Sutured.Floer
import Mathlib.Topology.Separation.Lemmas

/-!
# The two ends of the non-vanishing argument

A balanced diagram whose lower circles in some set meet only upper circles in a smaller set has no
generator, so its homology is zero: this is how a sutured manifold that is not taut gets zero
homology.  A balanced diagram without circles, that of a product, is admissible, has one
generator and no disk of Maslov index one, so its homology modulo two is one-dimensional.

## Main results

* `Sutured.BalancedDiagram.isEmpty_generator_of_card_lt`
* `Sutured.BalancedDiagram.subsingleton_homologyModTwo_of_isEmpty`
* `Sutured.BalancedDiagram.isAdmissible_of_size_eq_zero`
* `Sutured.BalancedDiagram.nonempty_homologyModTwo_equiv_of_size_eq_zero`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Sutured

/-- In dimension zero every disk has Maslov index zero. -/
theorem eq_zero_of_hasMaslovIndex_dim_zero {d : ℕ} (hd : d = 0) {S X : Type*}
    [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    {q : (Fin d → S) → X} {a b : Fin d → Set S} {x y : X}
    {u : C(Metric.closedBall (0 : ℂ) 1, X)} {μ : ℤ}
    (h : HeegaardFloer.HasMaslovIndex q a b x y u μ) : μ = 0 := by
  subst hd
  obtain ⟨Ψ, ϑα, ϑβ, Θx, Θy, -, hα, hβ, ⟨_, _, _, -, -, rfl⟩, ⟨_, _, _, -, -, rfl⟩, h⟩ := h
  have key : ∀ {c : Fin 0 → Set S} {t₀ t₁ : ℝ} {ϑ : ℝ → ℝ}, t₀ ≤ t₁ →
      HeegaardFloer.IsBoundaryAngle q c u Ψ t₀ t₁ ϑ → ϑ t₁ = ϑ t₀ := by
    rintro c t₀ t₁ ϑ ht ⟨hc, P, τ, D, hD⟩
    have hr : ϑ '' Icc t₀ t₁ ⊆ range fun n : ℤ => (n : ℝ) * (2 * Real.pi) := by
      rintro - ⟨t, htI, rfl⟩
      obtain ⟨-, -, hd, -, hsq⟩ := hD t htI
      rw [Matrix.det_isEmpty] at hd
      rw [hd] at hsq
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1
        (show Complex.exp (ϑ t * Complex.I) = 1 by simpa using hsq.symm)
      refine ⟨n, ?_⟩
      have := congrArg Complex.im hn
      simp at this
      linarith
    exact (Set.Countable.isTotallyDisconnected ((countable_range _).mono hr) _ subset_rfl
      (isPreconnected_Icc.image _ hc)) ⟨t₁, right_mem_Icc.2 ht, rfl⟩ ⟨t₀, left_mem_Icc.2 ht, rfl⟩
  rw [key (by linarith [Real.pi_pos]) hα, key (by linarith [Real.pi_pos]) hβ] at h
  simpa [Real.pi_ne_zero] using h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

namespace BalancedDiagram

variable (D : BalancedDiagram γ)

/-- If the lower circles in `A` meet no upper circle outside `B`, and `B` has fewer circles than
`A`, then the diagram has no generator. -/
theorem isEmpty_generator_of_card_lt (A B : Finset (Fin D.size)) (hcard : B.card < A.card)
    (h : ∀ i ∈ A, ∀ j ∉ B, Disjoint (range (D.lower i)) (range (D.upper j))) :
    IsEmpty D.Generator := by
  classical
  refine ⟨fun x => ?_⟩
  obtain ⟨p, hp, hpx⟩ := x.2.1
  obtain ⟨q, hq, hqx⟩ := x.2.2
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff p q).1 (hpx.trans hqx.symm)
  have hsub : A.image σ.symm ⊆ B := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    by_contra hjB
    refine (h i hi _ hjB).ne_of_mem (hp i) (hq _) ?_
    rw [congrFun hσ (σ.symm i), Function.comp_apply, Equiv.apply_symm_apply]
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ σ.symm.injective] at hle
  omega

variable [Nonempty D.Surface]
  (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper))

/-- Without generators the homology modulo two is zero. -/
theorem subsingleton_homologyModTwo_of_isEmpty (J : T.Path) [IsEmpty D.Generator] :
    Subsingleton (D.homologyModTwo T J) := by
  unfold homologyModTwo HeegaardFloer.differentialHomology
  exact (Submodule.mkQ_surjective _).subsingleton

/-- Without generators the homology over the integers is zero. -/
theorem subsingleton_homology_of_isEmpty (J : T.Path) (or : T.Orientations)
    (G : Set D.Generator) [IsEmpty D.Generator] : Subsingleton (T.homology J or G) := by
  unfold SurfaceFloerData.homology HeegaardFloer.CoherentOrientation.signedHomology
  exact (Submodule.mkQ_surjective _).subsingleton

omit [Nonempty D.Surface] in
/-- A diagram without circles is admissible: each component of the surface reaches the boundary. -/
theorem isAdmissible_of_size_eq_zero (hD : D.size = 0) : D.IsAdmissible := by
  have : IsEmpty (Fin D.size) := by rw [hD]; infer_instance
  have hu : Manifold3.circleSet D.upper = ∅ := iUnion_of_empty _
  intro φ hφ _ y hy
  refine hφ.2.1 y ⟨hy.2, ?_⟩
  rw [hu, union_empty] at hy ⊢
  exact D.lower_reaches y hy.2

omit [Nonempty D.Surface] in
/-- A diagram without circles has exactly one generator. -/
theorem nonempty_unique_generator_of_size_eq_zero (hD : D.size = 0) :
    Nonempty (Unique D.Generator) := by
  have : IsEmpty (Fin D.size) := by rw [hD]; infer_instance
  have : Subsingleton D.SymProduct :=
    ⟨fun a b => by
      obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective a
      obtain ⟨q, rfl⟩ := SymmetricProductSpace.mk_surjective b
      rw [Subsingleton.elim p q]⟩
  exact ⟨⟨⟨⟨SymmetricProductSpace.mk isEmptyElim,
    ⟨isEmptyElim, fun k => isEmptyElim k, rfl⟩, ⟨isEmptyElim, fun k => isEmptyElim k, rfl⟩⟩⟩,
    fun x => Subtype.ext (Subsingleton.elim _ _)⟩⟩

/-- A diagram without circles counts no disk. -/
theorem not_isCounted_of_size_eq_zero (hD : D.size = 0) (x y : D.Generator) (φ) :
    ¬ D.IsCounted x y φ := by
  intro h
  obtain ⟨u, -, -, hu⟩ := (h.1 1).2 rfl
  exact one_ne_zero (eq_zero_of_hasMaslovIndex_dim_zero hD hu)

/-- The homology modulo two of a diagram without circles is a line. -/
theorem nonempty_homologyModTwo_equiv_of_size_eq_zero (hD : D.size = 0) (J : T.Path) :
    Nonempty (D.homologyModTwo T J ≃ₗ[ZMod 2] ZMod 2) := by
  obtain ⟨hu⟩ := D.nonempty_unique_generator_of_size_eq_zero hD
  have h : (fun x : D.Generator => ∑ᶠ y : D.Generator, Finsupp.single y
      (HeegaardFloer.diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J.1
        (x : D.SymProduct) (y : D.SymProduct) (D.IsCounted x y))) = 0 := by
    funext x
    have : ∀ y : D.Generator, HeegaardFloer.diskCount SymmetricProductSpace.mk
        (range ∘ D.lower) (range ∘ D.upper) J.1 (x : D.SymProduct)
          (y : D.SymProduct) (D.IsCounted x y) = 0 := fun y =>
      finsum_eq_zero_of_forall_eq_zero fun φ =>
        if_neg fun hφ => D.not_isCounted_of_size_eq_zero hD x y φ hφ.2
    simp [this]
  unfold homologyModTwo HeegaardFloer.differentialHomology
  rw [h, Finsupp.linearCombination_zero]
  have hb : (LinearMap.range (0 : (D.Generator →₀ ZMod 2) →ₗ[ZMod 2]
      (D.Generator →₀ ZMod 2))).comap
        (LinearMap.ker (0 : (D.Generator →₀ ZMod 2) →ₗ[ZMod 2]
          (D.Generator →₀ ZMod 2))).subtype = ⊥ := by
    simp [LinearMap.range_zero, Submodule.comap_bot]
  exact ⟨((Submodule.quotEquivOfEqBot _ hb).trans
    ((LinearEquiv.ofEq _ _ LinearMap.ker_zero).trans Submodule.topEquiv)).trans
      (Finsupp.uniqueLinearEquiv (ZMod 2) (ZMod 2) (default : D.Generator))⟩

/-- The homology modulo two of a diagram without circles is not zero. -/
theorem nontrivial_homologyModTwo_of_size_eq_zero (hD : D.size = 0) (J : T.Path) :
    Nontrivial (D.homologyModTwo T J) := by
  obtain ⟨e⟩ := D.nonempty_homologyModTwo_equiv_of_size_eq_zero T hD J
  exact e.toEquiv.nontrivial

end BalancedDiagram

end Sutured
