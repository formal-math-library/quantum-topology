/-
The oriented model of flux zero gives positive forms on lowest weight modules of weight zero.
-/
import Canon.PlanarAlgebra.AnnularTL.LowestWeight
import Canon.Lemmas.PlanarAlgebra.Annular.Oriented.Representation
import Canon.Lemmas.PlanarAlgebra.Annular.Representation.InvariantOfRep

/-!
# Weight zero below the square of the loop value

In the oriented model every closed curve around the hole counts two, whatever the loop value is.
So for every loop value `δ > 2` the lowest weight module of `(0, 4)` carries a positive form,
although `4 < δ ^ 2`.

## Main results

* `AnnularTL.Oriented.carriesPositiveForm_loop_of_vector`: a unit vector at `0⁺` on which the
  double loop acts by `t` gives a positive form on the lowest weight module of `(0, t)`.
* `AnnularTL.Oriented.carriesPositiveForm_loop_four`: that of `(0, 4)` at every `δ > 2`.
-/

namespace AnnularTL.Oriented

/-- A unit vector at `0⁺` that the double loop multiplies by `t` gives a positive form on the
lowest weight module of `(0, t)`. -/
theorem carriesPositiveForm_loop_of_vector {δ t : ℝ} (V : ShadedRep.{0} δ)
    (ξ : V.space (.empty false)) (hξ : ‖ξ‖ = 1)
    (ht : V.map (ShadedDiagram.doubleLoop false) ξ = (t : ℂ) • ξ) :
    (Invariant.loop t).CarriesPositiveForm δ := by
  let Φ : ∀ x, (ShadedDiagram (.empty false) x →₀ ℂ) →ₗ[ℂ] V.space x :=
    fun x => Finsupp.linearCombination ℂ fun D => V.map D ξ
  have hker : ∀ x, (Invariant.loop t).relations x ≤ LinearMap.ker (Φ x) := by
    intro x
    refine Submodule.span_le.2 ?_
    rintro v (⟨D, D', h, rfl⟩ | ⟨D, D', h, rfl⟩)
    · exact HilbertRep.linearCombination_sub_eq_zero
        (congrArg (fun T : V.space _ →L[ℂ] V.space x => T ξ)
          (V.map_eq_of_looselyEquivalent D D' h).symm)
    · refine HilbertRep.linearCombination_sub_smul_single (b := .empty false) (ξ := ξ) ?_
      rw [← V.map_comp_map h.symm (Diagram.comp_concentric D.1 2).2.2,
        ContinuousLinearMap.comp_apply, ht, map_smul]
  let Ψ : ∀ x, (Invariant.loop t).LowestWeightModule x →ₗ[ℂ] V.space x :=
    fun x => ((Invariant.loop t).relations x).liftQ (Φ x) (hker x)
  have hΨ : ∀ {x} (D : ShadedDiagram (Invariant.loop t).base x),
      Ψ x ((Invariant.loop t).classOf D) = V.map D ξ := fun {x} D => by
    show ((Invariant.loop t).relations x).liftQ (Φ x) (hker x)
      (Submodule.Quotient.mk (Finsupp.single D 1)) = V.map D ξ
    exact (Submodule.liftQ_apply _ _ _).trans
      ((Finsupp.linearCombination_single ℂ (1 : ℂ) D).trans (one_smul ℂ _))
  refine ⟨fun x => ((innerₛₗ ℂ).comp (Ψ x)).compl₂ (Ψ x), ?_, fun x v => ?_, ?_⟩
  · intro x y T D D' TD T'D' hTD hT'D'
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, innerₛₗ_apply_apply, hΨ]
    have h₁ : V.map T (V.map D ξ) = (δ : ℂ) ^ T.1.circles D.1 • V.map TD ξ := by
      have h' : V.map T (V.map D ξ) =
          (δ : ℂ) ^ T.1.circles D.1 • V.map ⟨T.1.comp D.1, T.2.comp D.2⟩ ξ :=
        DFunLike.congr_fun (V.map_comp T D (T.2.comp D.2)) ξ
      rwa [show (⟨T.1.comp D.1, T.2.comp D.2⟩ : ShadedDiagram _ y) = TD from
        Subtype.ext hTD.symm] at h'
    have h₂ : V.map (⟨T.1.adjoint, T.2.adjoint⟩ : ShadedDiagram y x) (V.map D' ξ) =
        (δ : ℂ) ^ T.1.adjoint.circles D'.1 • V.map T'D' ξ := by
      have h' : V.map (⟨T.1.adjoint, T.2.adjoint⟩ : ShadedDiagram y x) (V.map D' ξ) =
          (δ : ℂ) ^ T.1.adjoint.circles D'.1 •
            V.map ⟨T.1.adjoint.comp D'.1, T.2.adjoint.comp D'.2⟩ ξ :=
        DFunLike.congr_fun (V.map_comp _ D' (T.2.adjoint.comp D'.2)) ξ
      rwa [show (⟨T.1.adjoint.comp D'.1, T.2.adjoint.comp D'.2⟩ : ShadedDiagram _ x) = T'D' from
        Subtype.ext hT'D'.symm] at h'
    have h := V.inner_map T T.2.adjoint (V.map D ξ) (V.map D' ξ)
    rw [h₁, h₂, inner_smul_left, inner_smul_right, map_pow, Complex.conj_ofReal] at h
    exact h
  · simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, innerₛₗ_apply_apply]
    exact ⟨inner_self_nonneg (𝕜 := ℂ), inner_self_im (𝕜 := ℂ) _⟩
  · simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, innerₛₗ_apply_apply, hΨ]
    show inner ℂ (V.map ⟨Diagram.id _, Diagram.isShaded_id _⟩ ξ)
      (V.map ⟨Diagram.id _, Diagram.isShaded_id _⟩ ξ) = (1 : ℂ)
    rw [V.map_id]
    simp [inner_self_eq_norm_sq_to_K, hξ]

/-- The oriented model of flux zero as a representation of the shaded category. -/
noncomputable def fluxZero (r : ℝ) (hr : 0 < r) : ShadedRep.{0} (loopValue r) where
  space x := (rep r hr 0).space x.weight
  map {x y} D := (rep r hr 0).map (x := x.weight) (y := y.weight) ⟨D.1, trivial⟩
  map_eq_of_looselyEquivalent {x y} D D' h :=
    (rep r hr 0).map_eq_of_looselyEquivalent (x := x.weight) (y := y.weight) ⟨D.1, trivial⟩
      ⟨D'.1, trivial⟩ h
  map_id x _ := (rep r hr 0).map_id x.weight trivial
  map_comp {x y z} E D _ :=
    (rep r hr 0).map_comp (x := x.weight) (y := y.weight) (z := z.weight) ⟨E.1, trivial⟩
      ⟨D.1, trivial⟩ trivial
  inner_map {x y} D _ v w :=
    (rep r hr 0).inner_map (x := x.weight) (y := y.weight) ⟨D.1, trivial⟩ trivial v w

/-- At every loop value above two the lowest weight module of `(0, 4)` carries a positive form. -/
theorem carriesPositiveForm_loop_four {δ : ℝ} (hδ : 2 < δ) :
    (Invariant.loop 4).CarriesPositiveForm δ := by
  obtain ⟨r, hr₁, rfl⟩ := exists_loopValue_eq hδ
  have hr : 0 < r := by linarith
  have := state_subsingleton 0
  obtain ⟨f⟩ := (inferInstance : Nonempty (State 0 0))
  refine carriesPositiveForm_loop_of_vector (fluxZero r hr)
    (EuclideanSpace.single f (1 : ℂ) : EuclideanSpace ℂ (State 0 0))
    (by exact (EuclideanSpace.norm_single f (1 : ℂ)).trans norm_one) ?_
  have h4 : stateMatrix r 0 (a := 0) (b := 0) (Diagram.concentric 2) = (4 : ℂ) • 1 := by
    ext g e
    rw [Subsingleton.elim g e]
    simp [stateMatrix, op, turn, Consistent, Diagram.concentric]
    norm_num
  show Matrix.toEuclideanLin (stateMatrix r 0 (a := 0) (b := 0) (Diagram.concentric 2))
      (EuclideanSpace.single f (1 : ℂ)) = ((4 : ℝ) : ℂ) • _
  rw [h4, map_smul, LinearMap.smul_apply]
  simp

end AnnularTL.Oriented
