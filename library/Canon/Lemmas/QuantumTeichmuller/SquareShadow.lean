/-
Representations on a line of the square and of the torus with one puncture, with their cusp maps.
-/
import Canon.Lemmas.FareySet.Polygon
import Canon.Lemmas.FareySet.SquareSymmetry
import Canon.Lemmas.Hyperbolic.CrossRatioExchange
import Canon.Lemmas.QuantumTeichmuller.RankOneFamily
import Canon.QuantumTeichmuller.CoreRepresentation
import Canon.QuantumTeichmuller.CuspElements

/-!
# Representations on a line with known shadows

The vertices `∞, -1, 0, x` give the diagonal of the square the cross-ratio `x` and the other
diagonal `x⁻¹`; they give representations of the square on a line with any value `y ≠ 0, -1`.
The inclusion of the cusps in the sphere at infinity gives a representation of the torus with one
puncture on a line whose values along the Farey triangulation, and whose values at the elements of
the puncture and of the surface along every triangulation, are `1`.

## Main results

* `FareySet.Polygon.exists_squareRep`, `FareySet.Modular.exists_torusRep`.
* `FareySet.CoreRepresentation.exists_comp_algHom`: the image of a representation under a map of
  endomorphism algebras.
-/

open Hyperbolic Skein.QuantumTorus
open scoped MatrixGroups

noncomputable section

namespace FareySet

open CentralFractionEval IdealTriangulation

namespace CoreRepresentation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*}
  [CommRing R] [IsDomain R] {κ : Rˣ} {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W]
  [Module R W]

/-- An algebra map of the endomorphisms of `V` to those of `W` carries the representations on `V`
to representations on `W`. -/
theorem exists_comp_algHom (ρ : CoreRepresentation G p cusp ι κ V)
    (f : Module.End R V →ₐ[R] Module.End R W) :
    ∃ τ : CoreRepresentation G p cusp ι κ W, ∀ T, τ.hom T = f.comp (ρ.hom T) := by
  obtain ⟨Θ, hΘ, h⟩ := ρ.compatible
  refine ⟨⟨fun T => f.comp (ρ.hom T), Θ, hΘ, fun T T' i hi => ?_⟩, fun T => rfl⟩
  obtain ⟨P, Q, hQ0, hQ, hPQ, hval⟩ := h T T' i hi
  refine ⟨P, Q, hQ0, hQ.map f, hPQ, ?_⟩
  obtain ⟨u, hu⟩ := hQ
  simp only [AlgHom.comp_apply, hval, map_mul, ← hu, Ring.inverse_unit]
  exact congrArg _ ((Ring.inverse_unit (Units.map f.toMonoidHom u)).symm)

end CoreRepresentation

namespace Polygon

attribute [local instance] sbtwDecidable

/-- The vertices `∞, -1, 0, x`. -/
def diagonalPoints (x : ℂ) : Fin 4 → OnePoint ℂ :=
  ![OnePoint.infty, ((-1 : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ), (x : OnePoint ℂ)]

/-- The four vertices are distinct when `x` is neither `0` nor `-1`. -/
theorem diagonalPoints_injective {x : ℂ} (h0 : x ≠ 0) (h1 : x ≠ -1) :
    Function.Injective (diagonalPoints x) := by
  intro a b
  fin_cases a <;> fin_cases b <;> simp [diagonalPoints, h0, h1, h0.symm, h1.symm]

/-- The trivial homomorphism makes every cusp map of the square equivariant. -/
theorem square_equivariant (z : Fin 4 → OnePoint ℂ) (g : (⊥ : Subgroup (Equiv.Perm (Fin 4))))
    (c : Fin 4) : z (g • c) = pslBoundary
      ((1 : (⊥ : Subgroup (Equiv.Perm (Fin 4))) →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) g)
      (z c) := by
  rw [bot_smul_eq, MonoidHom.one_apply, map_one, Equiv.Perm.one_apply]

/-- The only inner edge of the square is the diagonal. -/
theorem square_isInnerEdge_iff (d : Bool) (i : Fin 5) : (square d).IsInnerEdge i ↔ i = 4 := by
  simp only [IsInnerEdge, square_label]
  revert d i
  decide

/-- The square with one diagonal is the lifted square of its vertices. -/
theorem square_isLiftedSquare : (square true).IsLiftedSquare 3 0 1 2 := by
  simp only [IsLiftedSquare, IsEdge, square_label]
  decide

/-- The square with the other diagonal is the lifted square of its vertices. -/
theorem square_false_isLiftedSquare : (square false).IsLiftedSquare 0 1 2 3 := by
  simp only [IsLiftedSquare, IsEdge, square_label]
  decide

/-- The cross-ratio of the four vertices at the diagonal is `x`. -/
theorem diagonalPoints_ratio (x : ℂ) :
    shearBendRatio (diagonalPoints x 0) (diagonalPoints x 2) (diagonalPoints x 3)
        (diagonalPoints x 1) = x := by
  change shearBendRatio OnePoint.infty ((0 : ℂ) : OnePoint ℂ) (x : OnePoint ℂ)
    ((-1 : ℂ) : OnePoint ℂ) = x
  simp [shearBendRatio, idealBracket, homogeneousCoord]

/-- Along a lifted square of any triangulation of the square with vertices `∞, -1, 0, x` the
cross-ratio is `x` or `x⁻¹`, by the same rule for every `x`. -/
theorem diagonalPoints_ratio_cases {T : IdealTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 4)))
      (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5))
      (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5)) (Fin 5)}
    {v₁ v₂ v₃ v₄ : Fin 4} (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) :
    (∀ x, shearBendRatio (diagonalPoints x v₂) (diagonalPoints x v₄)
        (diagonalPoints x v₁) (diagonalPoints x v₃) = x) ∨
      ∀ x, shearBendRatio (diagonalPoints x v₂) (diagonalPoints x v₄)
          (diagonalPoints x v₁) (diagonalPoints x v₃) =
        x⁻¹ := by
  obtain ⟨h1, h2, -⟩ := hq
  have hv : v₂ = 1 + v₁ ∧ v₃ = 2 + v₁ ∧ v₄ = 3 + v₁ := by
    revert v₁ v₂ v₃ v₄
    decide
  obtain ⟨rfl, rfl, rfl⟩ := hv
  fin_cases v₁
  · refine Or.inr fun x => ?_
    change shearBendRatio (diagonalPoints x 1) (diagonalPoints x 3)
        (diagonalPoints x 0) (diagonalPoints x 2) = x⁻¹
    rw [shearBendRatio_exchange_diagonal, diagonalPoints_ratio]
  · refine Or.inl fun x => ?_
    change shearBendRatio (diagonalPoints x 2) (diagonalPoints x 0)
        (diagonalPoints x 1) (diagonalPoints x 3) = x
    rw [shearBendRatio_half_turn, diagonalPoints_ratio]
  · refine Or.inr fun x => ?_
    change shearBendRatio (diagonalPoints x 3) (diagonalPoints x 1)
        (diagonalPoints x 2) (diagonalPoints x 0) = x⁻¹
    rw [shearBendRatio_half_turn, shearBendRatio_exchange_diagonal, diagonalPoints_ratio]
  · exact Or.inl diagonalPoints_ratio

/-- A map that separates the ends of the edges of both triangulations of the square is injective:
every pair of vertices is an edge of one of them. -/
theorem injective_of_forall_isEdge {z : Fin 4 → OnePoint ℂ}
    (h : ∀ d, ∀ a b, (square d).IsEdge s(a, b) → z a ≠ z b) : Function.Injective z := by
  intro a b e
  by_contra hab
  have : (square true).IsEdge s(a, b) ∨ (square false).IsEdge s(a, b) := by
    simp only [IsEdge, square_label]
    clear e h
    revert a b
    decide
  exact this.elim (fun hd => h true a b hd e) fun hd => h false a b hd e

/-- A representation of the square on a line with value `y` on the first diagonal, `y⁻¹` on the
other, all of whose values are `y` or `y⁻¹`. -/
theorem exists_squareRep {y : ℂ} (h0 : y ≠ 0) (h1 : y ≠ -1) :
    ∃ ρ : CoreRepresentation (⊥ : Subgroup (Equiv.Perm (Fin 4)))
      (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5))
      (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5)) (Fin 5) (1 : ℂˣ) ℂ,
      ρ.IsIrreducible ∧ ∀ T i (hi : T.IsInnerEdge i) v₁ v₂ v₃ v₄,
        T.IsLiftedSquare v₁ v₂ v₃ v₄ → T.label s(v₂, v₄) = some i →
          ρ.hom T (InnerChekhovFock.gen 1 T i hi) = shearBendRatio (diagonalPoints y v₂)
            (diagonalPoints y v₄) (diagonalPoints y v₁) (diagonalPoints y v₃) • 1 := by
  obtain ⟨X, Θ, hom, hΘ, hX, -, hρ, hc⟩ :=
    exists_rankOne_family (square true) (square_equivariant _) (diagonalPoints_injective h0 h1)
  refine ⟨⟨hom, Θ, hΘ, hc⟩, ⟨inferInstance, fun U _ => eq_bot_or_eq_top U⟩,
    fun T i hi v₁ v₂ v₃ v₄ hq hl => ?_⟩
  change hom T _ = _
  rw [hρ, hX T i v₁ v₂ v₃ v₄ hq hl]

end Polygon

namespace Modular

/-- **The torus with one puncture.**  The inclusion of the cusps in the sphere at infinity gives a
representation on a line with values `1` along the Farey triangulation, whose elements of the
puncture and of the surface act by `1` along every triangulation. -/
theorem exists_torusRep :
    ∃ (ρ : CoreRepresentation torusGroup (modelProj torusGroup Cusp (Fin 3))
        (modelCusp torusGroup Cusp (Fin 3)) (Fin 3) (1 : ℂˣ) ℂ)
      (z : Cusp → OnePoint ℂ)
      (r : torusGroup →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
      (∀ g : torusGroup, r g = QuotientGroup.mk
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) (g : SL(2, ℤ)))) ∧
      Function.Injective z ∧ (∀ g c, z (g • c) = pslBoundary (r g) (z c)) ∧
      (∀ i hi, ρ.hom puncturedTorus (InnerChekhovFock.gen 1 puncturedTorus i hi) = 1) ∧
      (∀ T i (hi : T.IsInnerEdge i) v₁ v₂ v₃ v₄, T.IsLiftedSquare v₁ v₂ v₃ v₄ →
        T.label s(v₂, v₄) = some i → ρ.hom T (InnerChekhovFock.gen 1 T i hi) =
          shearBendRatio (z v₂) (z v₄) (z v₁) (z v₃) • 1) ∧
      ∀ T, (∀ c, ρ.hom T (T.cuspElement 1 c) = 1) ∧ ρ.hom T (T.surfaceElement 1) = 1 := by
  classical
  obtain ⟨z, r, hinj, hz, hzi, hzq, hr⟩ := exists_cuspMap torusGroup
  have hin : ∀ (T : ModelTriangulation torusGroup Cusp (Fin 3)) i, T.IsInnerEdge i :=
    fun T i _ _ hab => exists_sbtw_of_ne (T.isEdge_of_label_eq_some hab).ne
  obtain ⟨Θ, hΘ⟩ := IdealTriangulation.exists_isCoordinateChange torusGroup
    (modelProj torusGroup Cusp (Fin 3)) (modelCusp torusGroup Cusp (Fin 3)) (Fin 3) ℂ (1 : ℂˣ)
  obtain ⟨X, hX, hX0, hflip, hre⟩ :=
    exists_squareRatio_family (p := modelProj torusGroup Cusp (Fin 3))
      (cusp := modelCusp torusGroup Cusp (Fin 3)) (ι := Fin 3)
      (shearBendRatio_smul_of_equivariant hz) hinj
  have hone : ∀ i, X puncturedTorus i = 1 := by
    have key : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    intro i
    rcases key i with rfl | rfl | rfl
    · rw [hX _ _ _ _ _ _ isLiftedSquare_puncturedTorus_zero
        ((torusLabel_symm _ _).trans torusLabel_infty_zero), hzi, hzq, hzq, hzq]
      norm_num [shearBendRatio, idealBracket, homogeneousCoord]
    · rw [hX _ _ _ _ _ _ isLiftedSquare_puncturedTorus_one torusLabel_zero_one, hzi, hzq, hzq,
        hzq]
      norm_num [shearBendRatio, idealBracket, homogeneousCoord]
    · rw [hX _ _ _ _ _ _ isLiftedSquare_puncturedTorus_two
        ((torusLabel_symm _ _).trans torusLabel_infty_one), hzi, hzq, hzq, hzq]
      norm_num [shearBendRatio, idealBracket, homogeneousCoord]
  have : Fintype {i : Fin 3 // puncturedTorus.IsInnerEdge i} := Fintype.ofFinite _
  obtain ⟨ρ₀, hρ₀⟩ := exists_algHom_single (1 : ℂˣ) puncturedTorus.edgeFormInner
    (fun a b => puncturedTorus.edgeFormInner_swap a b)
    (fun _ => (1 : (Module.End ℂ ℂ)ˣ)) (fun i j => by simp)
  have hρ₁ : ∀ i hi, ρ₀ (InnerChekhovFock.gen 1 puncturedTorus i hi) = 1 := fun i hi =>
    hρ₀ ⟨i, hi⟩
  obtain ⟨hom, h0, hgood, hcomp, -⟩ := hΘ.exists_compatible_family (N := 1) (k := ℂ) (V := ℂ)
    (by simp) (by simp) odd_one X hX0 hflip hre puncturedTorus ρ₀
    (fun U _ => eq_bot_or_eq_top U) (fun i hi => by rw [hρ₁ i hi, one_pow, hone, one_smul])
  refine ⟨⟨hom, Θ, hΘ, fun T T' i hi => ?_⟩, z, r, hr, hinj, hz, ?_, ?_, fun T => ?_⟩
  · obtain ⟨a, c, -, hu, hx, hM⟩ := hcomp T T' (InnerChekhovFock.gen 1 T' i hi)
    have hc : c ≠ 0 := by
      rintro rfl
      exact not_isUnit_zero (map_zero (hom T) ▸ hu)
    have hc' : toFractionField 1 T.edgeFormInner c ≠ 0 := fun e =>
      hc (toFractionField_injective (e.trans (map_zero _).symm))
    refine ⟨a, c, hc, hu, ?_, ?_⟩
    · exact (mul_inv_cancel_right₀ hc' _).symm.trans (congrArg (· * _) hx)
    · rw [← hM, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
  · intro i hi
    change hom puncturedTorus _ = 1
    rw [h0, hρ₁]
  · intro T i hi v₁ v₂ v₃ v₄ hq hl
    change hom T _ = _
    rw [← hX T i v₁ v₂ v₃ v₄ hq hl, ← pow_one (hom T _)]
    exact (hgood T).2 i hi
  have hH : ∀ T, hom T (T.surfaceElement 1) = 1 := fun T => by
    change hom T (e (1 : ℂˣ) T.edgeFormInner 1) = 1
    rw [hΘ.map_one_weight_eq hcomp hin puncturedTorus T, h0]
    exact apply_e_eq_one puncturedTorus ρ₀ (fun i => hρ₁ i.1 i.2) _
  refine ⟨fun c => ?_, hH T⟩
  change hom T (T.cuspElement 1 c) = 1
  have hK : ∀ i, T.cuspEndCount c i = 2 := fun i => by
    obtain ⟨s, hs⟩ := T.exists_label_eq i
    induction s using Sym2.ind with
    | _ a b =>
      rw [T.cuspEndCount_eq c hs,
        if_pos (MulAction.mem_orbit_iff.2 (MulAction.exists_smul_eq torusGroup c a)),
        if_pos (MulAction.mem_orbit_iff.2 (MulAction.exists_smul_eq torusGroup c b))]
  have he : T.cuspElement (1 : ℂˣ) c = T.surfaceElement 1 * T.surfaceElement 1 := by
    rw [IdealTriangulation.surfaceElement, e_mul_e, one_zpow, Units.val_one, one_smul]
    exact congrArg (e _ _) (funext fun i => by simp [hK i.1])
  rw [he, map_mul, hH, one_mul]

end Modular

end FareySet

end
