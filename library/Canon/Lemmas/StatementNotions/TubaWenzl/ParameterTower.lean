/-
The tower of a self-dual object whose braiding has given parameters.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.CategoryTower
import Canon.Lemmas.StatementNotions.TubaWenzl.TowerSymmetry

/-!
# The tower of an object with given parameters

* `StatementNotions.exists_tower_of_crossingData`: the tensor powers of a self-dual object whose
  braiding has the parameters `P` carry a power tower with these parameters.
* `StatementNotions.isNondegenerate_of_comp`: if its generators reach every level, the endomorphisms
  of the unit object are the scalars and composition pairs opposite morphism spaces without kernel,
  then the tower is nondegenerate.
-/

namespace StatementNotions

open CategoryTheory MonoidalCategory TubaWenzl KazhdanWenzl SelfDual

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {X : C} [p : ExactPairing X X]
  {P : Param k}

/-- The tensor powers of a self-dual object whose braiding has the parameters `P` carry a power
tower with these parameters, with the partial closures as conditional expectations. -/
theorem exists_tower_of_crossingData [BraidedCategory C]
    (h : CrossingData X (P.q : k) (-(P.q : k)⁻¹) (P.r : k)⁻¹ P.d) :
    ∃ T : Tower P fun n => End (lpow X n), T.IsPowerTower p 1 ∧
      ∀ n x, T.cond n x = partialTrace k (η_ X X) (ε_ X X) (lpow X n) x := by
  have hγ : ((1 : kˣ) : k) ^ 2 = -((P.q : k) * -(P.q : k)⁻¹) := by simp
  have hP : h.param P.d_ne hγ = P := by
    obtain ⟨q, r, d, hd, hs⟩ := P
    simp only [CrossingData.param, Param.mk.injEq]
    exact ⟨Units.ext (by simp), Units.ext (by simp [CrossingData.coe_rParam]), by simp⟩
  suffices ∀ Q : Param k, Q = P → ∀ T : Tower Q fun n => End (lpow X n), T.IsPowerTower p 1 →
      (∀ n x, T.cond n x = partialTrace k (η_ X X) (ε_ X X) (lpow X n) x) →
      ∃ T' : Tower P fun n => End (lpow X n), T'.IsPowerTower p 1 ∧
        ∀ n x, T'.cond n x = partialTrace k (η_ X X) (ε_ X X) (lpow X n) x from
    this _ hP (h.tower P.d_ne hγ) (by simpa using h.isPowerTower_tower P.d_ne hγ) fun n x => by
      simp [CrossingData.tower]
  rintro Q rfl T hT hc
  exact ⟨T, hT, hc⟩

/-- When composition pairs opposite morphism spaces without kernel, the partial closure kills no
nonzero right ideal. -/
theorem exists_partialTrace_ne_zero
    (hcomp : ∀ {Y Z : C} (f : Y ⟶ Z), f ≠ 0 → ∃ g : Z ⟶ Y, g ≫ f ≠ 0) (Y : C)
    {a : Y ⊗ X ⟶ Y ⊗ X} (ha : a ≠ 0) :
    ∃ w : Y ⊗ X ⟶ Y ⊗ X, partialTrace k (η_ X X) (ε_ X X) Y (w ≫ a) ≠ 0 := by
  have hm : (tensorRightHomEquiv (Y ⊗ X) X X Y).symm a ≠ 0 := by
    intro h0
    apply ha
    rw [← (tensorRightHomEquiv (Y ⊗ X) X X Y).apply_symm_apply a, h0]
    simp [tensorRightHomEquiv]
  obtain ⟨g, hg⟩ := hcomp _ hm
  exact ⟨(tensorRightHomEquiv Y X X (Y ⊗ X)).symm g, by
    rwa [partialTrace_comp_eq, Equiv.apply_symm_apply]⟩

/-- **Nondegeneracy.** A tower on the tensor powers of an object, with the partial closures as
conditional expectations, is nondegenerate if its generators reach every level, the endomorphisms
of the unit object are the scalars and composition pairs opposite morphism spaces without
kernel. -/
theorem isNondegenerate_of_comp {T : Tower P fun n => End (lpow X n)}
    (hc : ∀ n x, T.cond n x = partialTrace k (η_ X X) (ε_ X X) (lpow X n) x)
    (hgen : ∀ n, Function.Surjective (T.genHom n))
    (h0 : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hcomp : ∀ {Y Z : C} (f : Y ⟶ Z), f ≠ 0 → ∃ g : Z ⟶ Y, g ≫ f ≠ 0) : T.IsNondegenerate := by
  refine ⟨h0, trace_mul_comm_of_surjective T h0 hgen, fun n => ?_⟩
  induction n with
  | zero => exact fun x hx => by simpa using (show x * 1 = 0 from hx 1)
  | succ n ih =>
    intro x hx
    by_contra hne
    obtain ⟨w, hw⟩ := exists_partialTrace_ne_zero (k := k) hcomp (lpow X n) hne
    rw [← hc] at hw
    refine hw (ih (T.cond n (x * End.of w)) fun y => ?_)
    rw [← T.cond_mul_right, mul_assoc]
    exact hx _

end StatementNotions
