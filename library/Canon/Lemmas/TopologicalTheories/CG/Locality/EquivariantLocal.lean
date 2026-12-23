/-
Matrices over a group algebra which are local for an isometric action.
-/
import Canon.Lemmas.TopologicalFour.LTwoSignature.Local
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Equivariant locality

Let a finite commutative group `G` act by isometries on a space.  A matrix over `ℂ[G]` with rows
and columns at points of the space is equivariantly local when the coefficient at `g` of an entry
vanishes unless the row sits near the translate by `g` of the column.  Evaluated at a character
such a matrix is local for the distance of the orbits, and multiplying the character by one
trivial on the isotropy groups is, near each orbit, a change of trivialisation.

## Main definitions

* `FarTopology.CG.orbitPseudoMetric`: the distance of the orbits, on the space.
* `FarTopology.CG.IsEquivariantlyLocal`: equivariantly local matrices.
* `FarTopology.CG.charEval`: evaluation at a character.

## Main results

* `FarTopology.CG.exists_isometricGauge`: the change of trivialisation near an orbit.
-/

open Matrix TopologicalFour.LTwo

noncomputable section

namespace FarTopology.CG

variable {G : Type} [CommGroup G] {Y : Type*} [MetricSpace Y] [MulAction G Y] [IsIsometricSMul G Y]

/-- The distance of two orbits, as a pseudo-metric on the space. -/
@[implicit_reducible]
def orbitPseudoMetric (G : Type) [CommGroup G] [Fintype G] (Y : Type*) [MetricSpace Y]
    [MulAction G Y] [IsIsometricSMul G Y] : PseudoMetricSpace Y where
  dist x y := Finset.univ.inf' Finset.univ_nonempty fun g : G => dist x (g • y)
  dist_self x := le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 1)).trans (by simp))
    (Finset.le_inf' _ _ fun g _ => dist_nonneg)
  dist_comm x y := by
    refine le_antisymm ?_ ?_ <;>
      refine Finset.le_inf' _ _ fun g _ =>
        (Finset.inf'_le _ (Finset.mem_univ g⁻¹)).trans (le_of_eq ?_)
    all_goals rw [← dist_smul g, smul_inv_smul, dist_comm]
  dist_triangle x y z := by
    obtain ⟨g, -, hg⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun g : G => dist x (g • y)
    obtain ⟨h, -, hh⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun g : G => dist y (g • z)
    rw [hg, hh]
    refine (Finset.inf'_le _ (Finset.mem_univ (g * h))).trans ((dist_triangle _ (g • y) _).trans ?_)
    rw [mul_smul, dist_smul]

/-- The coefficient at `g` of an entry vanishes unless the row is within `r` of the translate by
`g` of the column. -/
def IsEquivariantlyLocal {I J : Type*} (p : I → Y) (q : J → Y) (r : ℝ)
    (M : Matrix I J (MonoidAlgebra ℂ G)) : Prop :=
  ∀ i j g, (M i j).coeff g ≠ 0 → dist (p i) (g • q j) ≤ r

section Closure

variable {I J K : Type*} {p : I → Y} {q : J → Y} {u : K → Y} {r s : ℝ}
  {M N : Matrix I J (MonoidAlgebra ℂ G)}

omit [IsIsometricSMul G Y] in
/-- A local matrix is local for every larger radius. -/
theorem IsEquivariantlyLocal.mono (h : IsEquivariantlyLocal p q r M) (hrs : r ≤ s) :
    IsEquivariantlyLocal p q s M := fun i j g hg => (h i j g hg).trans hrs

omit [IsIsometricSMul G Y] in
/-- The zero matrix is local. -/
theorem isEquivariantlyLocal_zero (r : ℝ) :
    IsEquivariantlyLocal p q r (0 : Matrix I J (MonoidAlgebra ℂ G)) :=
  fun _ _ _ h => (h (by simp)).elim

omit [IsIsometricSMul G Y] in
/-- Sums of local matrices are local. -/
theorem IsEquivariantlyLocal.add (hM : IsEquivariantlyLocal p q r M)
    (hN : IsEquivariantlyLocal p q r N) : IsEquivariantlyLocal p q r (M + N) := fun i j g h => by
  by_cases hg : (M i j).coeff g = 0
  · exact hN i j g fun hNg => h (by simp [hg, hNg])
  · exact hM i j g hg

omit [IsIsometricSMul G Y] in
/-- The negative of a local matrix is local. -/
theorem IsEquivariantlyLocal.neg (hM : IsEquivariantlyLocal p q r M) :
    IsEquivariantlyLocal p q r (-M) := fun i j g h => hM i j g fun h0 => h (by simp [h0])

omit [IsIsometricSMul G Y] in
/-- Differences of local matrices are local. -/
theorem IsEquivariantlyLocal.sub (hM : IsEquivariantlyLocal p q r M)
    (hN : IsEquivariantlyLocal p q r N) : IsEquivariantlyLocal p q r (M - N) :=
  sub_eq_add_neg M N ▸ hM.add hN.neg

omit [IsIsometricSMul G Y] in
/-- Rational multiples of local matrices are local. -/
theorem IsEquivariantlyLocal.smul (hM : IsEquivariantlyLocal p q r M) (c : ℚ) :
    IsEquivariantlyLocal p q r (c • M) := fun i j g h => hM i j g fun h0 => h (by simp [h0])

/-- The adjoint of a local matrix is local. -/
theorem IsEquivariantlyLocal.conjTranspose (hM : IsEquivariantlyLocal p q r M) :
    letI := groupStarRing G
    IsEquivariantlyLocal q p r Mᴴ := by
  intro j i g hg
  have hstar : ∀ (w : MonoidAlgebra ℂ G) (g : G),
      (GroupRing.adjointElement w).coeff g = starRingEnd ℂ (w.coeff g⁻¹) := by
    intro w g
    induction w using MonoidAlgebra.induction_linear with
    | zero => simp [GroupRing.adjointElement]
    | add a b ha hb =>
      rw [show GroupRing.adjointElement (a + b) =
        GroupRing.adjointElement a + GroupRing.adjointElement b from
          Finsupp.sum_add_index' (by simp) (by simp)]
      simp [ha, hb]
    | single h c =>
      classical
      rcases eq_or_ne h g⁻¹ with rfl | hne
      · simp [GroupRing.adjointElement]
      · have hne' : h⁻¹ ≠ g := fun e => hne (by rw [← e, inv_inv])
        simp [GroupRing.adjointElement, hne.symm, hne'.symm]
  change (GroupRing.adjointElement (M i j)).coeff g ≠ 0 at hg
  have h := hM i j g⁻¹ fun h0 => hg (by rw [hstar, h0, map_zero])
  rw [← dist_smul g, smul_inv_smul, dist_comm] at h
  exact h

/-- The radius of a product is at most the sum of the radii. -/
theorem IsEquivariantlyLocal.mul [Fintype J] {B : Matrix J K (MonoidAlgebra ℂ G)}
    (hM : IsEquivariantlyLocal p q r M) (hB : IsEquivariantlyLocal q u s B) :
    IsEquivariantlyLocal p u (r + s) (M * B) := by
  classical
  intro i k g hg
  rw [Matrix.mul_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hg
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.1
    (MonoidAlgebra.support_coeff_mul_subset _ _ (Finsupp.mem_support_iff.2 hj))
  refine (dist_triangle _ (a • q j) _).trans
    (add_le_add (hM i j a (Finsupp.mem_support_iff.1 ha)) ?_)
  rw [mul_smul, dist_smul]
  exact hB j k b (Finsupp.mem_support_iff.1 hb)

omit [IsIsometricSMul G Y] in
/-- The identity is local of radius zero. -/
theorem isEquivariantlyLocal_one [DecidableEq I] (p : I → Y) :
    IsEquivariantlyLocal p p 0 (1 : Matrix I I (MonoidAlgebra ℂ G)) := fun i j g hg => by
  classical
  rcases eq_or_ne i j with rfl | hij
  · rw [Matrix.one_apply_eq, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
      Finsupp.single_apply] at hg
    split at hg
    · rename_i h
      simp [← h]
    · exact (hg rfl).elim
  · rw [Matrix.one_apply_ne hij] at hg
    exact (hg (by simp)).elim

omit [IsIsometricSMul G Y] in
/-- A matrix of blocks of local matrices is local. -/
theorem isEquivariantlyLocal_fromBlocks {L : Type*} {v : L → Y}
    {A : Matrix I J (MonoidAlgebra ℂ G)} {B : Matrix I L (MonoidAlgebra ℂ G)}
    {C : Matrix K J (MonoidAlgebra ℂ G)} {D : Matrix K L (MonoidAlgebra ℂ G)}
    (hA : IsEquivariantlyLocal p q r A) (hB : IsEquivariantlyLocal p v r B)
    (hC : IsEquivariantlyLocal u q r C) (hD : IsEquivariantlyLocal u v r D) :
    IsEquivariantlyLocal (Sum.elim p u) (Sum.elim q v) r (fromBlocks A B C D) := by
  rintro (i | i) (j | j) g hg
  exacts [hA i j g hg, hB i j g hg, hC i j g hg, hD i j g hg]

/-- An equivariantly local matrix is local for the distance of the orbits. -/
theorem IsEquivariantlyLocal.isLocal [Fintype G] (hM : IsEquivariantlyLocal p q r M) :
    letI := orbitPseudoMetric G Y
    IsLocal p q r M := by
  intro i j hij
  obtain ⟨g, hg⟩ : ∃ g, (M i j).coeff g ≠ 0 := by
    by_contra h
    push Not at h
    exact hij (MonoidAlgebra.ext (Finsupp.ext h))
  exact (Finset.inf'_le _ (Finset.mem_univ g)).trans (hM i j g hg)

end Closure

/-- Evaluation at a character. -/
def charEval (ψ : G →* Circle) : MonoidAlgebra ℂ G →+* ℂ :=
  (MonoidAlgebra.lift ℂ ℂ G (Circle.coeHom.comp ψ)).toRingHom

omit [MetricSpace Y] [MulAction G Y] [IsIsometricSMul G Y] in
/-- The value at a monomial. -/
theorem charEval_single (ψ : G →* Circle) (g : G) (a : ℂ) :
    charEval ψ (MonoidAlgebra.single g a) = a * ψ g := by
  exact MonoidAlgebra.lift_single (Circle.coeHom.comp ψ) g a

/-- Evaluation at a character commutes with the involutions. -/
theorem charEval_star (ψ : G →* Circle) (w : MonoidAlgebra ℂ G) :
    letI := groupStarRing G
    charEval ψ (star w) = star (charEval ψ w) := by
  show charEval ψ (GroupRing.adjointElement w) = starRingEnd ℂ (charEval ψ w)
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp [GroupRing.adjointElement]
  | add a b ha hb =>
    rw [show GroupRing.adjointElement (a + b) =
      GroupRing.adjointElement a + GroupRing.adjointElement b from
        Finsupp.sum_add_index' (by simp) (by simp)]
    simp [ha, hb]
  | single h c =>
    simp [GroupRing.adjointElement, charEval_single, ← Circle.coe_inv_eq_conj]

/-- Evaluation at a character commutes with adjoints of matrices. -/
theorem charEval_conjTranspose (ψ : G →* Circle) {I J : Type*}
    (M : Matrix I J (MonoidAlgebra ℂ G)) :
    letI := groupStarRing G
    Mᴴ.map (charEval ψ) = (M.map (charEval ψ))ᴴ :=
  Matrix.ext fun i j => charEval_star ψ (M j i)

/-- Where the multiplier is constant on the coefficients of an entry, multiplying the character
multiplies the value. -/
theorem charEval_mul_eq {ψ η : G →* Circle} (w : MonoidAlgebra ℂ G) (a : Circle)
    (h : ∀ g, w.coeff g ≠ 0 → η g = a) :
    charEval (ψ * η) w = a * charEval ψ w := by
  classical
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single w]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single w]
  rw [map_finsuppSum, map_finsuppSum, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun g hg => ?_
  rw [charEval_single, charEval_single, MonoidHom.mul_apply, h g (Finsupp.mem_support_iff.1 hg),
    Circle.coe_mul]
  ring

/-- A character trivial on the isotropy groups is trivial on the elements which move some point
little. -/
theorem exists_trivial_radius [Finite G] [CompactSpace Y] (η : G →* Circle)
    (hη : ∀ (g : G) (x : Y), g • x = x → η g = 1) :
    ∃ σ > 0, ∀ (g : G) (x : Y), dist (g • x) x ≤ σ → η g = 1 := by
  have hone : ∀ g : G, ∀ᶠ σ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∀ x : Y, dist (g • x) x ≤ σ → η g = 1 := by
    intro g
    by_cases hg : η g = 1
    · exact Filter.Eventually.of_forall fun _ _ _ => hg
    rcases isEmpty_or_nonempty Y with hY | hY
    · exact Filter.Eventually.of_forall fun _ x => hY.elim x
    obtain ⟨x₀, -, hx₀⟩ := (isCompact_univ (X := Y)).exists_isMinOn Set.univ_nonempty
      ((((isometry_smul Y g).continuous).dist continuous_id).continuousOn (s := Set.univ))
    have hpos : 0 < dist (g • x₀) x₀ := dist_pos.2 fun h => hg (hη g x₀ h)
    filter_upwards [Ioo_mem_nhdsGT hpos] with σ hσ x hx
    exact absurd ((hx₀ (Set.mem_univ x)).trans hx) (not_le.2 hσ.2)
  obtain ⟨σ, hσ, hpos⟩ :=
    ((Filter.eventually_all.2 hone).and self_mem_nhdsWithin).exists
  exact ⟨σ, hpos, hσ⟩

/-- **The change of trivialisation near an orbit.**  If `η` is trivial on the elements moving a
point at most `σ`, then near the orbit of `b` there is `h` with `η g = h x / h y` when `x` is
close to `g • y`. -/
theorem exists_isometricGauge {η : G →* Circle} {σ ρ : ℝ}
    (hσ : ∀ (g : G) (x : Y), dist (g • x) x ≤ σ → η g = 1) (hρ : 3 * ρ ≤ σ) (b : Y) :
    ∃ h : Y → Circle, ∀ (x y : Y) (g gx : G), dist x (gx • b) ≤ ρ / 2 →
      dist x (g • y) ≤ ρ / 2 → η g = h x * (h y)⁻¹ := by
  classical
  let h : Y → Circle := fun x =>
    if hx : ∃ g : G, dist x (g • b) ≤ ρ then η hx.choose else 1
  have hval : ∀ (x : Y) (g : G), dist x (g • b) ≤ ρ → h x = η g := fun x g hg => by
    have hx : ∃ g : G, dist x (g • b) ≤ ρ := ⟨g, hg⟩
    simp only [h, dif_pos hx]
    have hc := hx.choose_spec
    have hd : dist ((g⁻¹ * hx.choose) • b) b ≤ σ := by
      rw [← dist_smul g, ← mul_smul, mul_inv_cancel_left]
      linarith [dist_triangle_left (hx.choose • b) (g • b) x, dist_nonneg (x := x) (y := g • b)]
    have := hσ _ _ hd
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact this.symm
  refine ⟨h, fun x y g gx hx hxy => ?_⟩
  have hy : dist y ((g⁻¹ * gx) • b) ≤ ρ := by
    rw [← dist_smul g, ← mul_smul, mul_inv_cancel_left]
    linarith [dist_triangle_left (g • y) (gx • b) x]
  rw [hval x gx (hx.trans (by linarith [dist_nonneg (x := x) (y := gx • b)])), hval y _ hy,
    map_mul, map_inv]
  simp [mul_comm, mul_left_comm]

end FarTopology.CG
