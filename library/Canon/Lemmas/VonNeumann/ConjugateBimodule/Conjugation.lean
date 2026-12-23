import Canon.Lemmas.VonNeumann.AdjunctionPullback
import Canon.Lemmas.VonNeumann.ConjugateBimodule.Standard
import Canon.Lemmas.VonNeumann.TransposeBimodule.Basic

/-!
# The conjugate bimodule is adjoint

A bimodule with an index expectation has its conjugate, written on its own space, as an adjoint
as soon as the commutant of the right action has a cyclic separating vector. Neither action needs
to be faithful: the right one factors through that commutant, carried to itself by the modular
conjugation of the vector.

## Main results

* `VonNeumannAlgebra.Bimodule.IndexExpectation.nonempty_adjunction_conjugate_standard`: on a
  standard right module.
* `VonNeumannAlgebra.Bimodule.IndexExpectation.nonempty_adjunction_conjugate`: in general.
-/

universe u

open TomitaTakesaki
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra.Bimodule

namespace IndexExpectation

section standard

variable {H K : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {X : Bimodule M N}
  (D : X.IndexExpectation) (S : StandardForm M)

include D in
/-- On a standard right module the conjugate bimodule is an adjoint. -/
theorem nonempty_adjunction_conjugate_standard [TopologicalSpace.SeparableSpace H]
    {T : StandardForm N} (U : T.space ≃ₗᵢ[ℂ] X.space)
    (hU : ∀ y v, U ((T.right y).unop v) = (X.right y).unop (U v))
    (j : X.space ≃ₗᵢ⋆[ℂ] X.space) (hj : ∀ v, j (j v) = v) :
    Nonempty (Adjunction S T X (X.conjugate j hj)) := by
  obtain ⟨a⟩ := D.nonempty_adjunction_standard S U hU
  refine a.nonempty_congr ((T.J.trans U).trans j) (fun n (v : T.space) => ?_)
    fun m (v : T.space) => ?_
  · show j (U (T.J (T.rep n v))) = (X.conjugate j hj).left n (j (U (T.J v)))
    refine Eq.trans ?_ (X.conjugate_left_apply j hj n (j (U (T.J v)))).symm
    rw [hj, ← hU, T.right_apply, star_star, T.J_J]
  · show j (U (T.J ((T.right (T.unitaryHom U hU m)).unop v))) =
      ((X.conjugate j hj).right m).unop (j (U (T.J v)))
    refine Eq.trans ?_ (X.conjugate_right_apply j hj m (j (U (T.J v)))).symm
    rw [hj, T.right_apply, T.J_J]
    refine congrArg j ?_
    rw [← map_star (T.unitaryHom U hU).toStarAlgHom]
    exact T.rep_unitaryHom U hU (star m) (T.J v)

end standard

end IndexExpectation

variable {H K : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {X : Bimodule M N}
  {Ω : X.space} (hΩ : IsCyclicSeparating X.rightCommutant Ω)

/-- A bimodule seen over the commutant of its right action, standard on the space itself. -/
abbrev overRightCommutant : Bimodule M X.rightCommutant where
  space := X.space
  left := X.left
  right := hΩ.rightAction
  left_normal := X.left_normal
  right_normal := hΩ.standardForm.right_normal
  left_right_comm x y :=
    (hΩ.standardForm.mem_commutant ((hΩ.rightAction y).unop)).2 ⟨y, rfl⟩ (X.left x)
      ⟨⟨X.left x, X.leftImage_le_rightCommutant (IsNormalMap.mem_range.2 ⟨x, rfl⟩)⟩, rfl⟩

/-- The right action factors through the commutant of the right action, onto it. -/
theorem exists_surjective_rightCommutant :
    ∃ σ : NormalStarAlgHom N X.rightCommutant, Function.Surjective σ ∧
      ∀ y, (hΩ.rightAction (σ y)).unop = (X.right y).unop := by
  obtain ⟨J, hJ, hJr⟩ : ∃ (J : X.space ≃ₗᵢ⋆[ℂ] X.space) (_ : ∀ v, J (J v) = v),
      ∀ q, transpose J (hΩ.rightAction q).unop = (q : X.space →L[ℂ] X.space) :=
    ⟨_, hΩ.subspace.J_J, fun q => hΩ.standardForm.transpose_right q⟩
  have hcomm : ∀ {a}, a ∈ X.rightCommutant.commutant ↔ ∃ q, (hΩ.rightAction q).unop = a :=
    fun {a} => ⟨fun ha => (hΩ.standardForm.mem_commutant a).1 fun g ⟨q, hq⟩ => by
      rw [← hq]
      exact mem_commutant_iff.1 ha _ q.2,
      fun ⟨q, hq⟩ => mem_commutant_iff.2 fun g hg =>
        (hΩ.standardForm.mem_commutant a).2 ⟨q, hq⟩ g ⟨⟨g, hg⟩, rfl⟩⟩
  have hmem : ∀ y, (X.conjugate J hJ).left y ∈ X.rightCommutant := fun y => by
    obtain ⟨q, hq⟩ := hcomm.1 <| mem_commutant_iff.2 fun g hg => mem_rightCommutant.1 hg y
    rw [X.conjugate_left J hJ, ← hq]
    exact (congrArg (· ∈ X.rightCommutant) (hJr q)).mpr q.2
  refine ⟨NormalStarAlgHom.ofRep (X.conjugate J hJ).left (X.conjugate J hJ).left_normal hmem,
    fun q => ?_, fun y => ?_⟩
  · have hq : (q : X.space →L[ℂ] X.space) ∈ Set.centralizer (Set.centralizer
        (Set.range (X.conjugate J hJ).left)) := fun (g : X.space →L[ℂ] X.space) hg => by
      have hg' : transpose J g ∈ X.rightCommutant := mem_rightCommutant.2 fun y => by
        have h := transpose_comm hJ (hg _ ⟨y, rfl⟩)
        rw [X.conjugate_left J hJ, transpose_transpose hJ] at h
        exact h.symm
      have h := transpose_comm hJ (mem_commutant_iff.1 (hcomm.2 ⟨q, rfl⟩) (transpose J g) hg')
      rw [transpose_transpose hJ, hJr] at h
      exact h
    obtain ⟨y, hy⟩ := (IsNormalMap.centralizer_centralizer_range (X.conjugate J hJ).left
      (X.conjugate J hJ).left_normal).subset hq
    exact ⟨y, Subtype.ext hy⟩
  · obtain ⟨q, hq⟩ := hcomm.1 <| mem_commutant_iff.2 fun g hg => mem_rightCommutant.1 hg y
    rw [← hq]
    refine congrArg (fun p => (hΩ.rightAction p).unop) (Subtype.ext ?_)
    exact (congrArg (transpose J) hq.symm).trans (hJr q)

/-- The new commutant of the right action is the old one. -/
theorem rightCommutant_overRightCommutant {σ : NormalStarAlgHom N X.rightCommutant}
    (hσ : ∀ y, (hΩ.rightAction (σ y)).unop = (X.right y).unop) :
    (overRightCommutant hΩ).rightCommutant = X.rightCommutant := SetLike.ext fun a => by
  refine ⟨fun ha => mem_rightCommutant.2 fun y => ?_, fun ha => mem_rightCommutant.2 fun q => ?_⟩
  · rw [← hσ y]
    exact mem_rightCommutant.1 ha (σ y)
  · exact (hΩ.standardForm.mem_commutant _).2 ⟨q, rfl⟩ a ⟨⟨a, ha⟩, rfl⟩

/-- A bimodule is determined by its space and its two actions. -/
theorem eq_of_right {r : N.toStarSubalgebra →⋆ₐ[ℂ] (X.space →L[ℂ] X.space)ᵐᵒᵖ}
    (h₁ : IsNormalMap fun y => (r y).unop)
    (h₂ : ∀ x y, X.left x * (r y).unop = (r y).unop * X.left x) (e : r = X.right) :
    ({ X with right := r, right_normal := h₁, left_right_comm := h₂ } : Bimodule M N) = X := by
  subst e
  rfl

/-- The bimodule is the one over the commutant, pulled back. -/
theorem pullRight_overRightCommutant {σ : NormalStarAlgHom N X.rightCommutant}
    (hσ : ∀ y, (hΩ.rightAction (σ y)).unop = (X.right y).unop) :
    (overRightCommutant hΩ).pullRight σ = X :=
  eq_of_right _ _ (StarAlgHom.ext fun y => MulOpposite.unop_injective (hσ y))

namespace IndexExpectation

include hΩ in
/-- **The conjugate bimodule is an adjoint.** -/
theorem nonempty_adjunction_conjugate [TopologicalSpace.SeparableSpace H]
    (D : X.IndexExpectation) (S : StandardForm M) (T : StandardForm N)
    (j : X.space ≃ₗᵢ⋆[ℂ] X.space) (hj : ∀ v, j (j v) = v) :
    Nonempty (Adjunction S T X (X.conjugate j hj)) := by
  obtain ⟨σ, hσs, hσ⟩ := exists_surjective_rightCommutant hΩ
  have hcomm := rightCommutant_overRightCommutant hΩ hσ
  let D₀ : (overRightCommutant hΩ).IndexExpectation :=
    { toFun := D.toFun
      const := D.const
      const_pos := D.const_pos
      isExpectation := hcomm.symm ▸ D.isExpectation
      isNormalMap := hcomm.symm ▸ D.isNormalMap
      bound := fun n a ha => D.bound n a fun i => hcomm ▸ ha i }
  obtain ⟨a₀⟩ := D₀.nonempty_adjunction_conjugate_standard S (T := hΩ.standardForm)
    (LinearIsometryEquiv.refl ℂ X.space) (fun _ _ => rfl) j hj
  obtain ⟨a⟩ := a₀.nonempty_pullback T σ hσs
  have h : ∀ n v, transpose j (hΩ.rightAction (σ n)).unop v = transpose j (X.right n).unop v :=
    fun n v => by rw [hσ]
  obtain ⟨a'⟩ := a.nonempty_congr (Y' := X.conjugate j hj) (LinearIsometryEquiv.refl ℂ X.space)
    (fun n v => h n v) fun m v => rfl
  exact ⟨cast (congrArg (fun Z => Adjunction S T Z (X.conjugate j hj))
    (pullRight_overRightCommutant hΩ hσ)) a'⟩

end IndexExpectation

end VonNeumannAlgebra.Bimodule
