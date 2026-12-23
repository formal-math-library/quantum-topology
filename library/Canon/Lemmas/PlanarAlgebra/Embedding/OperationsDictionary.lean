/-
A subfactor planar algebra read in its calculus.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.BoxAlgebra
import Canon.Lemmas.PlanarAlgebra.Embedding.Ideal
import Canon.Lemmas.PlanarAlgebra.Embedding.MatrixRepresentation
import Canon.Lemmas.PlanarAlgebra.Embedding.Vertices
import Canon.Lemmas.PlanarAlgebra.Embedding.OperationsCalculus
import Canon.PlanarAlgebra.Shaded.PrincipalGraph

/-!
# The dictionary

In the calculus of a subfactor planar algebra the unit is nested cups, the inclusion is a cup in
the middle, the trace is the closure, the ideal of the Jones projection is the ideal of the boxes
that factor through two strings fewer, and each algebra `P (+, n)` is the algebra of boxes.
-/

noncomputable section

namespace PlanarEmbedding

open ShadedPlanar

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
variable {O : Operations P} {δ : ℝ} (h : IsSubfactor O δ) {s : Bool}

/-- Embedding a colour into the product is injective. -/
theorem towerSingle_injective {c : Colour} :
    Function.Injective (towerSingle : P c →ₗ[ℂ] Tower P c.1) :=
  fun _ _ e => Pi.single_injective (M := fun k => P (c.1, k)) c.2 e

/-- Nested minima give nested cups. -/
theorem foldl_mins {ι : Type} {X : ι → Colour} (hP : IsPlanarAlgebra O) (x : ∀ i, P (X i))
    (n : ℕ) : towerWord hP x s (mins 0 n) =
      nestWith (W := Tower P) (towerCup hP) (towerUnit O) s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show (mins 0 (n + 1) : List (Slice ι)) = mins 0 n ++ [Slice.min n] by
      simp [mins, List.range_succ], towerWord_concat, ih]
    rfl

/-- The unit is nested cups. -/
theorem towerSingle_unit (n : ℕ) :
    towerSingle (O.unit s n) = (subfactorCalculus h).idn s n := by
  rw [Operations.unit, single_act_eq_towerWord h.toIsPlanarAlgebra]
  exact foldl_mins h.toIsPlanarAlgebra _ n

/-- The inclusion is a cup in the middle. -/
theorem towerSingle_incl {n : ℕ} (x : P (s, n)) :
    towerSingle (O.incl x) =
      (subfactorCalculus h).cup n (towerSingle (c := (s, n)) x) := by
  rw [Operations.incl, single_act_eq_towerWord h.toIsPlanarAlgebra]
  show towerCup h.toIsPlanarAlgebra n
    (towerIns h.toIsPlanarAlgebra 0 (towerSingle (c := (s, n)) x) (towerUnit O s)) = _
  rw [towerIns_unit]
  rfl

/-- The product is composition. -/
theorem towerSingle_mul' {n : ℕ} (a b : P (false, n)) :
    towerSingle (O.mul a b) = (subfactorCalculus h).act n n
      (towerSingle (c := (false, n)) a) (towerSingle (c := (false, n)) b) :=
  towerSingle_mul h.toIsPlanarStarAlgebra h.loop a b

/-- The adjoint is the reflection. -/
theorem towerSingle_star {c : Colour} (a : P c) :
    towerSingle (O.star a) = (subfactorCalculus h).adj (towerSingle a) :=
  (towerAdj_single h.toIsPlanarStarAlgebra a).symm

/-- The trace is the closure. -/
theorem trace_eq {n : ℕ} (a : P (s, n)) :
    O.rightTrace a = (subfactorCalculus h).coeff
      ((subfactorCalculus h).contract 0 n (towerSingle (c := (s, n)) a)) := by
  show _ = towerCoeff h _
  rw [Operations.rightTrace, ← towerCoeff_single h,
    towerSingle_closeRight h.toIsPlanarAlgebra a]
  rfl

/-- The Jones projection is a multiple of two cups side by side. -/
theorem towerSingle_jonesProjection (m : ℕ) :
    towerSingle (O.jonesProjection m) =
      (δ : ℂ)⁻¹ • (subfactorCalculus h).doubleCup m := by
  set K := subfactorCalculus h
  rw [Operations.jonesProjection, map_smul, O.loopParameter_of_isSubfactor h]
  congr 1
  rw [single_act_eq_towerWord h.toIsPlanarAlgebra]
  simp only [Picture.capCup]
  rw [show mins 0 m ++ [Slice.min m, Slice.min (m + 2)] =
    (mins 0 m ++ [Slice.min m] ++ [Slice.min (m + 2)] : List (Slice Empty)) by simp]
  rw [towerWord_concat, towerWord_concat, foldl_mins]
  show K.cup (m + 2) (K.cup m (K.idn false m)) = K.cup m (K.cup m (K.idn false m))
  have hI := K.idn_mem (s := false) m
  have hc := K.cup_mem hI (p := m) (by omega)
  have hu : ∀ t, K.cup 0 (K.unit t) ∈ K.gr t 2 := fun t => K.cup_mem (K.unit_mem t) le_rfl
  rw [K.cup_eq_ins hc (p := m) (by omega), K.cup_eq_ins hI (p := m) (by omega),
    K.ins_comm rfl rfl (shade_add_two false m).symm (hu _) (hu _) hI le_rfl (by omega),
    ← K.cup_eq_ins hI (by omega), K.cup_eq_ins hc (p := m + 2) (by omega), shade_add_two]

/-- The ideal of the Jones projection is carried into the boxes through two strings fewer. -/
theorem map_basicIdeal (k : ℕ) :
    (O.basicIdeal k).map (towerSingle : P (false, k) →ₗ[ℂ] Tower P false) =
      (subfactorCalculus h).through k := by
  match k with
  | 0 => exact Submodule.map_bot _
  | 1 => exact Submodule.map_bot _
  | m + 2 =>
    set K := subfactorCalculus h
    have hδ : (δ : ℂ) ≠ 0 := by exact_mod_cast h.pos_delta.ne'
    have hmem : ∀ x : P (false, m + 1), towerSingle (c := (false, m + 1)) x ∈
        K.gr false (m + 1 + (m + 1)) := fun x => by
      rw [← two_mul]
      exact towerSingle_mem (c := (false, m + 1)) x
    have key : ∀ x y : P (false, m + 1),
        towerSingle (O.mul (O.mul (O.incl x) (O.jonesProjection m)) (O.incl y)) =
          (δ : ℂ)⁻¹ • K.act (m + 2) m (towerSingle (c := (false, m + 1)) x)
            (towerSingle (c := (false, m + 1)) y) := by
      intro x y
      have hx := K.cup_mem (hmem x) (p := m + 1) (by omega)
      have hy := K.cup_mem (hmem y) (p := m + 1) (by omega)
      rw [towerSingle_mul' h, towerSingle_mul' h, towerSingle_jonesProjection h,
        towerSingle_incl h x, towerSingle_incl h y, map_smul, map_smul, LinearMap.smul_apply]
      congr 1
      rw [K.act_assoc (r := m + 2) (by convert hx using 2; omega) (K.doubleCup_mem m)
        (by convert hy using 2; omega)]
      exact K.act_doubleCup (hmem x) (hmem y)
    rw [Operations.basicIdeal, Submodule.map_span, SliceCalculus.through]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨_, ⟨x, y, rfl⟩, rfl⟩
      rw [key]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨_, by convert hmem x using 2; omega, _, by convert hmem y using 2; omega, rfl⟩)
    · rintro _ ⟨f, hf, g, hg, rfl⟩
      rcases tower_cases hf with rfl | ⟨i, x, hi, rfl⟩
      · rw [map_zero, LinearMap.zero_apply]
        exact Submodule.zero_mem _
      rcases tower_cases hg with rfl | ⟨j, y, hj, rfl⟩
      · rw [map_zero]
        exact Submodule.zero_mem _
      obtain rfl : i = m + 1 := by omega
      obtain rfl : j = m + 1 := by omega
      rw [show K.act (m + 2) m (towerSingle (c := (false, m + 1)) x)
          (towerSingle (c := (false, m + 1)) y) =
          (δ : ℂ) • towerSingle (O.mul (O.mul (O.incl x) (O.jonesProjection m)) (O.incl y)) by
        rw [key, smul_smul, mul_inv_cancel₀ hδ, one_smul]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨x, y, rfl⟩, rfl⟩)

/-- Membership in the ideal, read in the calculus. -/
theorem mem_basicIdeal_iff {k : ℕ} (z : P (false, k)) :
    z ∈ O.basicIdeal k ↔
      towerSingle (c := (false, k)) z ∈ (subfactorCalculus h).through k := by
  rw [← map_basicIdeal h k]
  exact (Function.Injective.mem_set_image towerSingle_injective).symm

/-- The algebra `P (+, n)` as the algebra of boxes. -/
def boxEquiv (n : ℕ) : P (false, n) ≃ₗ[ℂ] (subfactorCalculus h).EndBox n :=
  LinearEquiv.ofBijective
    { toFun := fun a => SubfactorCalculus.EndBox.of (towerSingle (c := (false, n)) a)
        (by rw [← two_mul]; exact towerSingle_mem (c := (false, n)) a)
      map_add' := fun a b => SubfactorCalculus.EndBox.ext (by simp)
      map_smul' := fun r a => SubfactorCalculus.EndBox.ext (by simp) }
    ⟨fun a b e => towerSingle_injective (congrArg SubfactorCalculus.EndBox.val e),
      fun x => by
        rcases tower_cases (SubfactorCalculus.EndBox.val_mem x) with e | ⟨k, a, hk, e⟩
        · exact ⟨0, SubfactorCalculus.EndBox.ext (by simp [e])⟩
        · obtain rfl : k = n := by omega
          exact ⟨a, SubfactorCalculus.EndBox.ext e.symm⟩⟩

/-- The box of an element. -/
@[simp] theorem val_boxEquiv {n : ℕ} (a : P (false, n)) :
    SubfactorCalculus.EndBox.val (boxEquiv h n a) = towerSingle (c := (false, n)) a := rfl

/-- Boxes multiply as elements do. -/
theorem boxEquiv_mul {n : ℕ} (a b : P (false, n)) :
    boxEquiv h n (O.mul a b) = boxEquiv h n a * boxEquiv h n b :=
  SubfactorCalculus.EndBox.ext (towerSingle_mul' h a b)

/-- The unit goes to the unit. -/
theorem boxEquiv_unit (n : ℕ) : boxEquiv h n (O.unit false n) = 1 :=
  SubfactorCalculus.EndBox.ext (towerSingle_unit h n)

/-- Adjoints go to adjoints. -/
theorem boxEquiv_star {n : ℕ} (a : P (false, n)) :
    boxEquiv h n (O.star a) = star (boxEquiv h n a) :=
  SubfactorCalculus.EndBox.ext (towerSingle_star h (c := (false, n)) a)

/-- The trace is the closure of the box. -/
theorem trace_eq_closure {n : ℕ} (a : P (false, n)) :
    O.rightTrace a = SubfactorCalculus.EndBox.closure (subfactorCalculus h) n (boxEquiv h n a) :=
  trace_eq h a

/-- Equivalence of projections is the same in boxes. -/
theorem mvNEquiv_iff {n : ℕ} (p q : P (false, n)) :
    O.MvNEquiv p q ↔ ProjEquiv (boxEquiv h n p) (boxEquiv h n q) := by
  constructor
  · rintro ⟨u, hp, hq⟩
    exact ⟨boxEquiv h n u, by rw [← boxEquiv_star, ← boxEquiv_mul, hp],
      by rw [← boxEquiv_star, ← boxEquiv_mul, hq]⟩
  · rintro ⟨u, hp, hq⟩
    obtain ⟨u, rfl⟩ := (boxEquiv h n).surjective u
    rw [← boxEquiv_star, ← boxEquiv_mul] at hp hq
    exact ⟨u, (boxEquiv h n).injective hp, (boxEquiv h n).injective hq⟩

/-- A projection is a projection box. -/
theorem isProjection_iff {n : ℕ} (p : P (false, n)) :
    O.IsProjection p ↔ IsStarProjection (boxEquiv h n p) := by
  rw [Operations.IsProjection, isStarProjection_iff', ← boxEquiv_star, ← boxEquiv_mul,
    (boxEquiv h n).injective.eq_iff, (boxEquiv h n).injective.eq_iff, and_comm]

/-- A minimal projection of a planar algebra is a minimal projection of the algebra of boxes. -/
theorem isMinimalProjection_iff {n : ℕ} (p : P (false, n)) :
    O.IsMinimalProjection p ↔ IsMinimalProj (boxEquiv h n p) := by
  rw [(SubfactorCalculus.EndBox.isPosTrace n).isMinimalProj_iff, Operations.IsMinimalProjection,
    isProjection_iff h]
  refine and_congr Iff.rfl (and_congr (boxEquiv h n).map_ne_zero_iff.symm ⟨fun H Q hQ e => ?_,
    fun H q hq e => ?_⟩)
  · obtain ⟨q, rfl⟩ := (boxEquiv h n).surjective Q
    rw [← boxEquiv_mul, (boxEquiv h n).injective.eq_iff] at e
    exact (H q ((isProjection_iff h q).2 hQ) e).imp (fun e' => by rw [e', map_zero])
      fun e' => by rw [e']
  · refine (H _ ((isProjection_iff h q).1 hq) (by rw [← boxEquiv_mul, e])).imp (fun e' => ?_)
      fun e' => (boxEquiv h n).injective e'
    exact (boxEquiv h n).map_eq_zero_iff.1 e'

end PlanarEmbedding

end
