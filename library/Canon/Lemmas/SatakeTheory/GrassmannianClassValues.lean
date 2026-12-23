import Canon.Lemmas.LanglandsSatake.Fibre.AmbientFundamentalClass
import Canon.Lemmas.LanglandsSatake.TrivialReductive
import Canon.Lemmas.LanglandsStatement.TrivialGroup
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Values

/-!
# Values for the trivial group

The affine Grassmannian of the trivial group is a point in every lattice model, although the ambient
varieties of a model may have several components.

## Main results

* `SatakeTheory.finrank_trivial_part`
* `SatakeTheory.exists_ambient_two_dimensions`
-/

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
open ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation

namespace SatakeTheory

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt
  HasDerivedCategory.standard

/-- **Some lattice model of the trivial group has an ambient variety with components of the
dimensions zero and one.** -/
theorem exists_ambient_two_dimensions (k : Type u) [Field k] :
    ∃ (ρ : MatrixRealisation k k) (x y : (ρ.latticeAmbient 1 k).left),
      x ∈ dimensionLocus (ρ.latticeAmbient 1 k) 0 ∧
        y ∈ dimensionLocus (ρ.latticeAmbient 1 k) 1 := by
  let ρ : MatrixRealisation k k :=
    ⟨1, fun _ => 1, fun _ _ _ => 1,
      fun _ => ⟨fun _ _ => by simp,
        fun i j => by simp [Subsingleton.elim i j]⟩,
      Subsingleton.elim _ _⟩
  have hcard : Fintype.card (ρ.Slots (0 : Fin 1) 1) = 2 := by simp [ρ]
  have hchart : ∀ d : Fin (Fintype.card (ρ.Slots (0 : Fin 1) 1) + 1),
      ∃ x, x ∈ dimensionLocus (ρ.latticeAmbient 1 k) ((d : ℕ) * (2 - d)) := by
    intro d
    let D : ρ.AmbientDim 1 := fun j => Fin.cast (by rw [Subsingleton.elim j 0]) d
    let J : ∀ j, Fin (D j) → ρ.Slots j 1 := fun j a =>
      (Fintype.equivFin (ρ.Slots j 1)).symm (Fin.castLE (by omega) a)
    have hJ : ∀ j, Function.Injective (J j) := fun j =>
      (Equiv.injective _).comp (Fin.castLE_injective _)
    have h := ρ.mem_dimensionLocus_of_mem_standardChart 1 hJ
      (x := ρ.standardChart 1 k hJ (MvPolynomial.pointToPoint (k := k) (K := k) 0)) ⟨_, rfl⟩
    refine ⟨ρ.standardChart 1 k hJ (MvPolynomial.pointToPoint (k := k) (K := k) 0), ?_⟩
    simpa [D, hcard] using h
  obtain ⟨x, hx⟩ := hchart 0
  obtain ⟨y, hy⟩ := hchart ⟨1, by omega⟩
  exact ⟨ρ, x, y, by simpa using hx, by simpa using hy⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (ρ : MatrixRealisation k k) (a : ℕ)

omit [CharZero k] in
/-- The Iwahori orbit of the only translation is a point. -/
theorem iwahoriDim_trivial (l : PUnit.{u + 1} →+ ℤ) :
    iwahoriDim (TrivialGroup.borelTorus k) l = 0 := by
  rw [show l = 0 from AddMonoidHom.ext fun _ => map_zero l]
  simp [iwahoriDim]

/-- Each level of the trivial group has one class, of degree zero. -/
theorem finrank_trivial_part (n : ℕ) : Module.finrank k
    (closedCohomology (ρ.latticeAmbient n k) (isClosed_grassmannianPart ρ n) a) =
      if a = 0 then 1 else 0 := by
  have : Subsingleton (LoopGroup k k k) :=
    ⟨fun g g' => Units.ext (WithConv.ofConv_injective (Subsingleton.elim _ _))⟩
  have hb : ∀ l, ρ.IsBounded n ((TrivialGroup.borelTorus k).loopPoint l) := fun l => by
    rw [Subsingleton.elim ((TrivialGroup.borelTorus k).loopPoint l) 1]
    exact LanglandsSatake.isBounded_one ρ n
  rw [(finrank_closedCohomology_part (LanglandsSatake.isReductive_field k)
    (TrivialGroup.borelTorus k) n).2]
  simp only [iwahoriDim_trivial, hb, mul_zero, Nat.cast_eq_zero, true_and]
  split_ifs with ha
  · simp [ha, Set.ncard_univ]
  · simp [ha]

end SatakeTheory

end
