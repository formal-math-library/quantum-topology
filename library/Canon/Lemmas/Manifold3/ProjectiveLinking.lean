/-
The linking number of real projective three-space.
-/
import Canon.Lemmas.Manifold3.ProjectiveFundamentalCycle
import Canon.Lemmas.AlgebraicTopology.CapCycle
import Canon.Lemmas.SingularHomology.FreeCyclicCovering
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# The linking number of real projective three-space

Real projective three-space, the quotient of the unit quaternions by `±1`, has a first homology
group with two elements, and the linking number of the non-zero class with itself is `1/2`
modulo `ℤ`.  This file proves the facts on singular chains and cochains behind this value.

A singular simplex of projective space has two lifts to the sphere, opposite to each other.
The sign cochain `s` takes the value `1` on a singular `1`-simplex when the ends of a lift lie
in different halves of the sphere, and `0` otherwise.  Half of it is a rational cochain whose
coboundary is the integral cocycle `s ⌣ s`, and whose reduction modulo `ℤ` is a cocycle with
values in `ℚ/ℤ`.  The cap product of `s ⌣ s` with the fundamental cycle carried by the
cross-polytope is a `1`-cycle, on which the reduction of `s / 2` takes the value `1/2`: only one
of the eight simplices contributes.

## Main results

* `Manifold3.signCochain`, `Manifold3.signCup`, `Manifold3.halfSignCochain`,
  `Manifold3.halfSignCocycle`: the cochains, with
  `Manifold3.singularCoboundary_halfSignCochain`.
* `Manifold3.card_homology_one_projective`: the first homology group has two elements.
* `Manifold3.exists_cycles_kronecker_halfSignCocycle`: the cap product of `s ⌣ s` with the
  fundamental cycle is a cycle on whose class the class of `s / 2` modulo `ℤ` has the value
  `1/2`.
-/

open Metric Set Module CategoryTheory Simplicial Opposite AlgebraicTopology
open scoped Quaternion Manifold ContDiff Topology

noncomputable section

namespace AddCircle

/-- The class of `1/2` in `ℚ/ℤ` is not zero. -/
theorem coe_inv_two_ne_zero : ((2⁻¹ : ℚ) : AddCircle (1 : ℚ)) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).1 h
  have h2 : ((2 * n : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
    push_cast
    rw [zsmul_eq_mul, mul_one] at hn
    rw [hn]
    norm_num
  have h3 := Int.cast_injective h2
  omega

/-- An element of `ℚ/ℤ` that is not zero and whose double is zero is the class of `1/2`. -/
theorem eq_coe_inv_two_of_two_nsmul_eq_zero {q : AddCircle (1 : ℚ)} (h0 : q ≠ 0)
    (h2 : 2 • q = 0) : q = ((2⁻¹ : ℚ) : AddCircle (1 : ℚ)) := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective q
  change (r : AddCircle (1 : ℚ)) ≠ 0 at h0
  change 2 • (r : AddCircle (1 : ℚ)) = 0 at h2
  rw [← AddCircle.coe_nsmul] at h2
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).1 h2
  rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hn
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
  · exfalso
    apply h0
    refine (AddCircle.coe_eq_zero_iff (1 : ℚ)).2 ⟨k, ?_⟩
    rw [zsmul_eq_mul, mul_one]
    push_cast at hn
    linarith
  · change (r : AddCircle (1 : ℚ)) = _
    rw [← sub_eq_zero, ← AddCircle.coe_sub]
    refine (AddCircle.coe_eq_zero_iff (1 : ℚ)).2 ⟨k, ?_⟩
    rw [zsmul_eq_mul, mul_one]
    push_cast at hn
    linarith

end AddCircle

namespace Manifold3

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-! ### A half of the sphere -/

/-- A vector of Euclidean four-space is positive for the lexicographic order: its first
non-zero coordinate is positive.  Of two opposite non-zero vectors exactly one is positive. -/
def IsLexPos (u : EuclideanSpace ℝ (Fin 4)) : Prop :=
  0 < u 0 ∨ (u 0 = 0 ∧ (0 < u 1 ∨ (u 1 = 0 ∧ (0 < u 2 ∨ (u 2 = 0 ∧ 0 < u 3)))))

theorem isLexPos_neg_iff {u : EuclideanSpace ℝ (Fin 4)} (hu : u ≠ 0) :
    IsLexPos (-u) ↔ ¬IsLexPos u := by
  have h : ∀ i, (-u) i = -(u i) := fun i => rfl
  unfold IsLexPos
  rw [h 0, h 1, h 2, h 3]
  rcases lt_trichotomy (u 0) 0 with h0 | h0 | h0
  · have h0' : ¬(0 < u 0) := not_lt.2 h0.le
    simp [h0, h0', h0.ne]
  · rcases lt_trichotomy (u 1) 0 with h1 | h1 | h1
    · have h1' : ¬(0 < u 1) := not_lt.2 h1.le
      simp [h0, h1, h1', h1.ne]
    · rcases lt_trichotomy (u 2) 0 with h2 | h2 | h2
      · have h2' : ¬(0 < u 2) := not_lt.2 h2.le
        simp [h0, h1, h2, h2', h2.ne]
      · rcases lt_trichotomy (u 3) 0 with h3 | h3 | h3
        · have h3' : ¬(0 < u 3) := not_lt.2 h3.le
          simp [h0, h1, h2, h3, h3']
        · exfalso
          apply hu
          ext i
          fin_cases i <;> simpa
        · have h3' : ¬(u 3 < 0) := not_lt.2 h3.le
          simp [h0, h1, h2, h3, h3']
      · have h2' : ¬(u 2 < 0) := not_lt.2 h2.le
        simp [h0, h1, h2, h2', h2.ne']
    · have h1' : ¬(u 1 < 0) := not_lt.2 h1.le
      simp [h0, h1, h1', h1.ne']
  · have h0' : ¬(u 0 < 0) := not_lt.2 h0.le
    simp [h0, h0', h0.ne']

/-- A multiple of a standard basis vector is positive exactly when the coefficient is. -/
theorem isLexPos_smul_stdVec (c : ℝ) (k : Fin 4) : IsLexPos (c • stdVec k) ↔ 0 < c := by
  have h : ∀ i, (c • stdVec k) i = if i = k then c else 0 := by
    intro i
    simp [stdVec]
  unfold IsLexPos
  rw [h 0, h 1, h 2, h 3]
  fin_cases k <;> simp

/-! ### Lifts of singular simplices -/

/-- The projection of the sphere onto real projective three-space is a covering map. -/
theorem isCoveringMap_projectiveCover : IsCoveringMap projectiveCover :=
  (SphereQuotient.isCoveringMap_mk Quaternion.signSubgroup).comp_homeomorph
    Quaternion.unitSphereHomeomorph.symm

/-- Every singular simplex of real projective three-space lifts to the sphere. -/
theorem exists_lift_simplex {n : ℕ}
    (f : C(stdSimplex ℝ (Fin (n + 1)), SphereQuotient Quaternion.signSubgroup)) :
    ∃ g : C(stdSimplex ℝ (Fin (n + 1)), sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      projectiveCoverMap.comp g = f :=
  surjective_comp_left_of_isCoveringMap (π := projectiveCoverMap) isCoveringMap_projectiveCover
    projectiveCover_surjective n f

/-- Two lifts of a singular simplex of real projective three-space are equal or opposite. -/
theorem lift_eq_or_eq_neg {n : ℕ}
    (g g' : C(stdSimplex ℝ (Fin (n + 1)), sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (h : projectiveCoverMap.comp g = projectiveCoverMap.comp g') :
    (∀ t, g' t = g t) ∨ ∀ t, g' t = -g t := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have h0 : projectiveCover (g (stdSimplex.vertex 0)) = projectiveCover (g' (stdSimplex.vertex 0)) :=
    congrArg (fun k : C(stdSimplex ℝ (Fin (n + 1)), SphereQuotient Quaternion.signSubgroup) =>
      k (stdSimplex.vertex 0)) h
  rcases projectiveCover_eq_iff.1 h0 with h1 | h1
  · left
    have h2 : (g' : stdSimplex ℝ (Fin (n + 1)) → _) = g :=
      isCoveringMap_projectiveCover.eq_of_comp_eq g'.continuous g.continuous
        (funext fun t => (congrArg (fun k : C(stdSimplex ℝ (Fin (n + 1)),
          SphereQuotient Quaternion.signSubgroup) => k t) h).symm) (stdSimplex.vertex 0) h1
    exact fun t => congrFun h2 t
  · right
    have h2 : (g' : stdSimplex ℝ (Fin (n + 1)) → _) = fun t => -g t :=
      isCoveringMap_projectiveCover.eq_of_comp_eq g'.continuous (continuous_neg.comp g.continuous)
        (funext fun t => by
          have h3 := (congrArg (fun k : C(stdSimplex ℝ (Fin (n + 1)),
            SphereQuotient Quaternion.signSubgroup) => k t) h).symm
          simp only [Function.comp_apply]
          rw [projectiveCover_neg]
          exact h3) (stdSimplex.vertex 0) h1
    exact fun t => congrFun h2 t

/-! ### The cochains -/

/-- The vertex `j` of a singular simplex of the sphere lies in the positive half. -/
def vertexPos {n : ℕ}
    (g : C(stdSimplex ℝ (Fin (n + 1)), sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (j : Fin (n + 1)) : Prop :=
  IsLexPos (g (stdSimplex.vertex j) : EuclideanSpace ℝ (Fin 4))

open Classical in
/-- The number `1` if the two ends of a singular `1`-simplex of the sphere lie in different
halves, and `0` otherwise. -/
def edgeSign (g : C(stdSimplex ℝ (Fin 2), sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : ℤ :=
  if vertexPos g 0 ↔ vertexPos g 1 then 0 else 1

/-- The integral `1`-cochain of real projective three-space whose value on a singular
`1`-simplex is `1` if the ends of a lift to the sphere lie in different halves, and `0`
otherwise.  Its reduction modulo `2` is a cocycle that represents the generator of the first
cohomology with coefficients `ℤ/2`. -/
def signCochain : singularCochain (SphereQuotient Quaternion.signSubgroup) ℤ 1 :=
  fun σ => edgeSign (exists_lift_simplex (SingularSimplex.toMap σ)).choose

theorem vertexPos_of_forall_eq_neg {n : ℕ}
    {g g' : C(stdSimplex ℝ (Fin (n + 1)), sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : ∀ t, g' t = -g t) (j : Fin (n + 1)) : vertexPos g' j ↔ ¬vertexPos g j := by
  unfold vertexPos
  rw [h, coe_neg_sphere]
  exact isLexPos_neg_iff (ne_zero_of_mem_unit_sphere _)

/-- The value of the sign cochain, computed with any lift. -/
theorem signCochain_eq (σ : (TopCat.toSSet.obj (TopCat.of (SphereQuotient Quaternion.signSubgroup))) _⦋1⦌)
    (g : C(stdSimplex ℝ (Fin 2), sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hg : projectiveCoverMap.comp g = SingularSimplex.toMap σ) : signCochain σ = edgeSign g := by
  classical
  have hc := (exists_lift_simplex (SingularSimplex.toMap σ)).choose_spec
  set g₀ := (exists_lift_simplex (SingularSimplex.toMap σ)).choose with hg₀
  show edgeSign g₀ = edgeSign g
  rcases lift_eq_or_eq_neg g₀ g (hc.trans hg.symm) with h | h
  · have : g = g₀ := ContinuousMap.ext h
    rw [this]
  · unfold edgeSign
    simp only [vertexPos_of_forall_eq_neg h, not_iff_not]

/-- The map underlying the pull-back of a singular simplex along a morphism of the simplex
category. -/
theorem toMap_map_op {X : Type} [TopologicalSpace X] {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (s : stdSimplex ℝ (Fin (m + 1))) :
    SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of X)).map f.op σ) s =
      SingularSimplex.toMap σ (stdSimplex.map f.toOrderHom s) := by
  conv_lhs => rw [← SingularSimplex.ofMap_toMap σ]
  rfl

open Classical in
/-- The value of the sign cochain on an edge of a singular simplex, in terms of the vertices of
a lift of the simplex. -/
theorem signCochain_map {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of (SphereQuotient Quaternion.signSubgroup))) _⦋n⦌)
    (g : C(stdSimplex ℝ (Fin (n + 1)), sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hg : projectiveCoverMap.comp g = SingularSimplex.toMap σ) (f : ⦋1⦌ ⟶ ⦋n⦌) :
    signCochain ((TopCat.toSSet.obj (TopCat.of (SphereQuotient Quaternion.signSubgroup))).map
        f.op σ) =
      if vertexPos g (f.toOrderHom 0) ↔ vertexPos g (f.toOrderHom 1) then 0 else 1 := by
  have h1 : projectiveCoverMap.comp
      (g.comp ⟨stdSimplex.map f.toOrderHom, stdSimplex.continuous_map _⟩) =
      SingularSimplex.toMap ((TopCat.toSSet.obj
        (TopCat.of (SphereQuotient Quaternion.signSubgroup))).map f.op σ) := by
    refine ContinuousMap.ext fun s => ?_
    rw [toMap_map_op, ← hg]
    rfl
  rw [signCochain_eq _ _ h1]
  unfold edgeSign vertexPos
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, stdSimplex.map_vertex]

/-- The cup square of the sign cochain, an integral `2`-cochain of real projective
three-space. -/
def signCup : singularCochain (SphereQuotient Quaternion.signSubgroup) ℤ (1 + 1) :=
  cochainCup (LinearMap.mul ℤ ℤ) 1 1 signCochain signCochain

open Classical in
/-- The value of the cup square of the sign cochain on a triangle of a singular simplex, in
terms of the vertices of a lift of the simplex: it is `1` when the middle vertex lies in the
other half than both the first and the last. -/
theorem signCup_map {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of (SphereQuotient Quaternion.signSubgroup))) _⦋n⦌)
    (g : C(stdSimplex ℝ (Fin (n + 1)), sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hg : projectiveCoverMap.comp g = SingularSimplex.toMap σ) (f : ⦋1 + 1⦌ ⟶ ⦋n⦌) :
    signCup ((TopCat.toSSet.obj (TopCat.of (SphereQuotient Quaternion.signSubgroup))).map
        f.op σ) =
      (if vertexPos g (f.toOrderHom 0) ↔ vertexPos g (f.toOrderHom 1) then 0 else 1) *
        (if vertexPos g (f.toOrderHom 1) ↔ vertexPos g (f.toOrderHom 2) then 0 else 1) := by
  rw [signCup, cochainCup_apply, sset_map_map, sset_map_map, signCochain_map σ g hg,
    signCochain_map σ g hg]
  rfl

/-- Half the sign cochain, a rational `1`-cochain of real projective three-space. -/
def halfSignCochain : singularCochain (SphereQuotient Quaternion.signSubgroup) ℚ 1 :=
  fun σ => (signCochain σ : ℚ) / 2

/-- **The coboundary of half the sign cochain is the cup square of the sign cochain**: the
Bockstein of the generator of the first cohomology with coefficients `ℤ/2` is its square. -/
theorem singularCoboundary_halfSignCochain
    (ρ : (TopCat.toSSet.obj (TopCat.of (SphereQuotient Quaternion.signSubgroup))) _⦋1 + 1⦌) :
    singularCoboundary ℤ (SphereQuotient Quaternion.signSubgroup) ℚ 1 halfSignCochain ρ =
      (signCup ρ : ℚ) := by
  classical
  obtain ⟨g, hg⟩ := exists_lift_simplex (SingularSimplex.toMap ρ)
  have hδ : ∀ i : Fin 3, signCochain
      ((TopCat.toSSet.obj (TopCat.of (SphereQuotient Quaternion.signSubgroup))).δ i ρ) =
      if vertexPos g ((SimplexCategory.δ i).toOrderHom 0) ↔
        vertexPos g ((SimplexCategory.δ i).toOrderHom 1) then 0 else 1 :=
    fun i => signCochain_map ρ g hg (SimplexCategory.δ i)
  have hid : (TopCat.toSSet.obj (TopCat.of (SphereQuotient Quaternion.signSubgroup))).map
      (𝟙 ⦋1 + 1⦌).op ρ = ρ := by
    simp
  have hcup := signCup_map ρ g hg (𝟙 ⦋1 + 1⦌)
  rw [hid] at hcup
  rw [singularCoboundary_apply, Fin.sum_univ_three, hcup]
  simp only [halfSignCochain, hδ]
  have e00 : (SimplexCategory.δ (0 : Fin 3)).toOrderHom (0 : Fin 2) = 1 := rfl
  have e01 : (SimplexCategory.δ (0 : Fin 3)).toOrderHom (1 : Fin 2) = 2 := rfl
  have e10 : (SimplexCategory.δ (1 : Fin 3)).toOrderHom (0 : Fin 2) = 0 := rfl
  have e11 : (SimplexCategory.δ (1 : Fin 3)).toOrderHom (1 : Fin 2) = 2 := rfl
  have e20 : (SimplexCategory.δ (2 : Fin 3)).toOrderHom (0 : Fin 2) = 0 := rfl
  have e21 : (SimplexCategory.δ (2 : Fin 3)).toOrderHom (1 : Fin 2) = 1 := rfl
  have i0 : (𝟙 ⦋1 + 1⦌ : ⦋1 + 1⦌ ⟶ ⦋1 + 1⦌).toOrderHom (0 : Fin 3) = 0 := rfl
  have i1 : (𝟙 ⦋1 + 1⦌ : ⦋1 + 1⦌ ⟶ ⦋1 + 1⦌).toOrderHom (1 : Fin 3) = 1 := rfl
  have i2 : (𝟙 ⦋1 + 1⦌ : ⦋1 + 1⦌ ⟶ ⦋1 + 1⦌).toOrderHom (2 : Fin 3) = 2 := rfl
  rw [e00, e01, e10, e11, e20, e21, i0, i1, i2]
  by_cases h0 : vertexPos g 0 <;> by_cases h1 : vertexPos g 1 <;> by_cases h2 : vertexPos g 2 <;>
    simp [h0, h1, h2] <;> norm_num

/-- The cup square of the sign cochain is an integral cocycle. -/
theorem singularCoboundary_signCup :
    singularCoboundary ℤ (SphereQuotient Quaternion.signSubgroup) ℤ (1 + 1) signCup = 0 := by
  funext τ
  have h1 : singularCoboundary ℤ (SphereQuotient Quaternion.signSubgroup) ℚ (1 + 1)
      (singularCoboundary ℤ (SphereQuotient Quaternion.signSubgroup) ℚ 1 halfSignCochain) τ = 0 := by
    rw [singularCoboundary_singularCoboundary]
    rfl
  rw [singularCoboundary_apply] at h1 ⊢
  simp only [singularCoboundary_halfSignCochain] at h1
  have h2 : ((∑ i : Fin (1 + 1 + 2), (-1 : ℤ) ^ (i : ℕ) • signCup
      ((TopCat.toSSet.obj (TopCat.of (SphereQuotient Quaternion.signSubgroup))).δ i τ) : ℤ) : ℚ) =
      0 := by
    rw [← h1]
    simp only [zsmul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one]
  exact_mod_cast h2

/-- The reduction modulo `ℤ` of half the sign cochain: a cocycle of real projective three-space
with values in `ℚ/ℤ`. -/
def halfSignCocycle :
    singularCocyclesB ℤ (SphereQuotient Quaternion.signSubgroup) (AddCircle (1 : ℚ)) 1 :=
  ⟨fun σ => ((halfSignCochain σ : ℚ) : AddCircle (1 : ℚ)), by
    rw [mem_singularCocycles]
    funext ρ
    rw [singularCoboundary_apply]
    have h1 : ∑ i : Fin (1 + 2), (-1 : ℤ) ^ (i : ℕ) • ((halfSignCochain
        ((TopCat.toSSet.obj (TopCat.of (SphereQuotient Quaternion.signSubgroup))).δ i ρ) : ℚ) :
          AddCircle (1 : ℚ)) =
        ((singularCoboundary ℤ (SphereQuotient Quaternion.signSubgroup) ℚ 1 halfSignCochain ρ : ℚ) :
          AddCircle (1 : ℚ)) := by
      rw [singularCoboundary_apply]
      have h2 : ∀ x : ℚ, (x : AddCircle (1 : ℚ)) =
          QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ)) x := fun _ => rfl
      simp only [h2, ← map_zsmul, ← map_sum]
    rw [h1, singularCoboundary_halfSignCochain]
    exact (AddCircle.coe_eq_zero_iff (1 : ℚ)).2 ⟨signCup ρ, by simp⟩⟩

theorem halfSignCocycle_apply
    (σ : (TopCat.toSSet.obj (TopCat.of (SphereQuotient Quaternion.signSubgroup))) _⦋1⦌) :
    (halfSignCocycle : singularCochain (SphereQuotient Quaternion.signSubgroup)
      (AddCircle (1 : ℚ)) 1) σ = ((halfSignCochain σ : ℚ) : AddCircle (1 : ℚ)) :=
  rfl

/-! ### The value -/

/-- The vertex `j` of the radial projection of an affine simplex lies in the positive half
exactly when the coefficient of the vertex is positive, if the vertex is a multiple of a
standard basis vector. -/
theorem vertexPos_radialSimplex {m : ℕ} (v : Fin (m + 1) → EuclideanSpace ℝ (Fin 4))
    (h : ∀ τ, SingularSimplex.toMap (affSimplex v) τ ≠ 0) (j : Fin (m + 1)) (c : ℝ) (k : Fin 4)
    (hv : v j = c • stdVec k) :
    vertexPos (SingularSimplex.toMap (radialSimplex (affSimplex v) h)) j ↔ 0 < c := by
  classical
  have h1 : SingularSimplex.toMap (affSimplex v) (stdSimplex.vertex j) = v j := by
    rw [toMap_affSimplex]
    simp [stdSimplex.vertex_coe, Pi.single_apply, ite_smul]
  have h2 : v j ≠ 0 := h1 ▸ h (stdSimplex.vertex j)
  unfold vertexPos
  rw [toMap_radialSimplex, h1, hv, smul_smul, isLexPos_smul_stdVec]
  rw [← hv]
  exact mul_pos_iff_of_pos_left (inv_pos.2 (norm_pos_iff.2 h2))

theorem crossSign_castSucc_pos_iff (t : Fin 3 → ℤˣ) (i : Fin 3) :
    0 < crossSign t i.castSucc ↔ t i = 1 := by
  rw [crossSign_castSucc]
  rcases Int.units_eq_one_or (t i) with h | h <;> simp [h]

/-- The signs of the simplex of the cross-polytope that carries the linking number. -/
def linkSigns : Fin 3 → ℤˣ := ![-1, 1, -1]

theorem eq_linkSigns_iff (t : Fin 3 → ℤˣ) : t = linkSigns ↔ t 0 = -1 ∧ t 1 = 1 ∧ t 2 = -1 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

/-- The simplex with the signs `t` of the chain of real projective three-space. -/
def projectiveSimplex (t : Fin 3 → ℤˣ) :
    (TopCat.toSSet.obj (TopCat.of (SphereQuotient Quaternion.signSubgroup))) _⦋3⦌ :=
  singularSimplexMap 3 projectiveCoverMap (radialSimplex (affSimplex (crossVertex stdVec t))
    (toMap_affSimplex_ne_zero (linearIndependent_crossVertex linearIndependent_stdVec t)))

open Classical in
/-- The contribution of the simplex with the signs `t` to the value of half the sign cochain on
the cap product of the cup square of the sign cochain with the fundamental cycle. -/
theorem signCup_smul_halfSignCocycle_projectiveSimplex (t : Fin 3 → ℤˣ) :
    (∏ i, (t i : ℤ)) • (signCup ((TopCat.toSSet.obj
        (TopCat.of (SphereQuotient Quaternion.signSubgroup))).map
          (backFace (1 + 1) (0 + (1 + 1) + 1)).op (projectiveSimplex t)) •
      (halfSignCocycle : singularCochain (SphereQuotient Quaternion.signSubgroup)
        (AddCircle (1 : ℚ)) 1) ((TopCat.toSSet.obj
          (TopCat.of (SphereQuotient Quaternion.signSubgroup))).map
            (frontFace (0 + 1) (0 + (1 + 1) + 1)).op (projectiveSimplex t))) =
      if t = linkSigns then ((2⁻¹ : ℚ) : AddCircle (1 : ℚ)) else 0 := by
  set g := SingularSimplex.toMap (radialSimplex (affSimplex (crossVertex stdVec t))
    (toMap_affSimplex_ne_zero (linearIndependent_crossVertex linearIndependent_stdVec t))) with hg
  have hlift : projectiveCoverMap.comp g = SingularSimplex.toMap (projectiveSimplex t) := rfl
  have hv : ∀ j : Fin 4, vertexPos g j ↔ 0 < crossSign t j := fun j =>
    vertexPos_radialSimplex _ _ j (crossSign t j) j rfl
  have hv0 : vertexPos g 0 ↔ t 0 = 1 := (hv 0).trans (crossSign_castSucc_pos_iff t 0)
  have hv1 : vertexPos g 1 ↔ t 1 = 1 := (hv 1).trans (crossSign_castSucc_pos_iff t 1)
  have hv2 : vertexPos g 2 ↔ t 2 = 1 := (hv 2).trans (crossSign_castSucc_pos_iff t 2)
  have h3 : (3 : Fin 4) = Fin.last 3 := rfl
  have hv3 : vertexPos g 3 := (hv 3).2 (by rw [h3, crossSign_last]; exact one_pos)
  rw [halfSignCocycle_apply, halfSignCochain, signCup_map _ g hlift,
    signCochain_map _ g hlift]
  have b0 : (backFace (1 + 1) (0 + (1 + 1) + 1)).toOrderHom (0 : Fin 3) = (1 : Fin 4) := rfl
  have b1 : (backFace (1 + 1) (0 + (1 + 1) + 1)).toOrderHom (1 : Fin 3) = (2 : Fin 4) := rfl
  have b2 : (backFace (1 + 1) (0 + (1 + 1) + 1)).toOrderHom (2 : Fin 3) = (3 : Fin 4) := rfl
  have f0 : (frontFace (0 + 1) (0 + (1 + 1) + 1)).toOrderHom (0 : Fin 2) = (0 : Fin 4) := rfl
  have f1 : (frontFace (0 + 1) (0 + (1 + 1) + 1)).toOrderHom (1 : Fin 2) = (1 : Fin 4) := rfl
  rw [b0, b1, b2, f0, f1, Fin.prod_univ_three]
  simp only [eq_linkSigns_iff, hv0, hv1, hv2, hv3]
  rcases Int.units_eq_one_or (t 0) with h0 | h0 <;>
    rcases Int.units_eq_one_or (t 1) with h1 | h1 <;>
    rcases Int.units_eq_one_or (t 2) with h2 | h2 <;>
    simp [h0, h1, h2]

/-! ### The first homology group -/

/-- The first integral homology group of real projective three-space has two elements. -/
theorem card_homology_one_projective :
    Nat.card (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.signSubgroup))) = 2 := by
  set P : SphereQuotient Quaternion.signSubgroup := SphereQuotient.mk _ 1 with hP
  have e := Hurewicz.hurewiczAddEquiv (X := SphereQuotient Quaternion.signSubgroup)
    (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv P
  rw [← Nat.card_congr e.toEquiv]
  have hfin : Finite (FundamentalGroup (SphereQuotient Quaternion.signSubgroup) P) :=
    SphereQuotient.finite_fundamentalGroup _ P
  have hcard := SphereQuotient.card_fundamentalGroup_signSubgroup P
  have hsurj : Function.Surjective
      (Abelianization.of : FundamentalGroup (SphereQuotient Quaternion.signSubgroup) P →
        Abelianization (FundamentalGroup (SphereQuotient Quaternion.signSubgroup) P)) :=
    QuotientGroup.mk_surjective
  have hfin' : Finite (Abelianization (FundamentalGroup (SphereQuotient Quaternion.signSubgroup) P)) :=
    Finite.of_surjective _ hsurj
  have hle : Nat.card (Abelianization
      (FundamentalGroup (SphereQuotient Quaternion.signSubgroup) P)) ≤ 2 := by
    rw [← hcard]
    exact Nat.card_le_card_of_surjective _ hsurj
  have hnt : Nontrivial (Abelianization
      (FundamentalGroup (SphereQuotient Quaternion.signSubgroup) P)) :=
    not_subsingleton_iff_nontrivial.1
      (SphereQuotient.not_subsingleton_abelianization_signSubgroup P)
  have hgt : 1 < Nat.card (Abelianization
      (FundamentalGroup (SphereQuotient Quaternion.signSubgroup) P)) :=
    Finite.one_lt_card
  have h2 : Nat.card (Additive (Abelianization
      (FundamentalGroup (SphereQuotient Quaternion.signSubgroup) P))) =
      Nat.card (Abelianization (FundamentalGroup (SphereQuotient Quaternion.signSubgroup) P)) :=
    rfl
  omega

/-- The first integral homology group of real projective three-space is finite. -/
theorem finite_homology_one_projective :
    Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.signSubgroup))) :=
  Nat.finite_of_card_ne_zero (by rw [card_homology_one_projective]; norm_num)

/-- **The linking number of real projective three-space is `1/2`.**  The cap product of the cup
square of the sign cochain with the fundamental cycle carried by the cross-polytope is a
`1`-cycle `c`: every integral `1`-cochain `φ` takes on `c` the value of `φ ⌣ (s ⌣ s)` on the
fundamental cycle.  The Kronecker pairing of the class of half the sign cochain modulo `ℤ` with
the class of `c` is the class of `1/2` in `ℚ/ℤ`. -/
theorem exists_cycles_kronecker_halfSignCocycle :
    ∃ c : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of (SphereQuotient Quaternion.signSubgroup))).cycles 1,
      (∀ φ : singularCochain (SphereQuotient Quaternion.signSubgroup) ℤ 1,
        singularChainEval ℤ 1 φ
            (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
                (TopCat.of (SphereQuotient Quaternion.signSubgroup))).iCycles 1).hom c) =
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 1 (1 + 1) φ signCup)
            (projectiveChain stdVec)) ∧
      singularCohomologyB.kronecker ℤ (SphereQuotient Quaternion.signSubgroup)
          (AddCircle (1 : ℚ)) 1 (Submodule.Quotient.mk halfSignCocycle)
          (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
              (TopCat.of (SphereQuotient Quaternion.signSubgroup))).homologyπ 1).hom c) =
        ((2⁻¹ : ℚ) : AddCircle (1 : ℚ)) := by
  classical
  set μ : singularChain (SphereQuotient Quaternion.signSubgroup) (0 + (1 + 1) + 1) :=
    projectiveChain stdVec with hμ
  have hμcyc : singularChainBoundary (SphereQuotient Quaternion.signSubgroup) (0 + (1 + 1) + 1)
      μ = 0 := singularChainBoundary_projectiveChain linearIndependent_stdVec
  set c₀ : singularChain (SphereQuotient Quaternion.signSubgroup) (0 + 1) :=
    capChain (0 + 1) (1 + 1) (0 + (1 + 1) + 1) signCup μ with hc₀
  have hc₀cyc : singularChainBoundary (SphereQuotient Quaternion.signSubgroup) (0 + 1) c₀ = 0 :=
    singularChainBoundary_capChain_one (1 + 1) signCup singularCoboundary_signCup μ hμcyc
  obtain ⟨z, hz⟩ := exists_cycles_eq_of_singularChainBoundary_eq_zero (n := 0) c₀ hc₀cyc
  refine ⟨z, ?_, ?_⟩
  · intro φ
    rw [hz, singularChainEval_symm_apply, hc₀, linearCombination_capChain_eq_cochainCupAux]
    rfl
  · rw [singularCohomologyB.kronecker_mk_homologyπ, hz, singularChainEval_symm_apply, hc₀,
      linearCombination_capChain, hμ, projectiveChain_eq_sum linearIndependent_stdVec, map_sum]
    simp only [Finsupp.linearCombination_single]
    have h1 := fun t : Fin 3 → ℤˣ => signCup_smul_halfSignCocycle_projectiveSimplex t
    unfold projectiveSimplex at h1
    rw [Finset.sum_congr rfl fun t _ => h1 t, Finset.sum_ite_eq' Finset.univ linkSigns,
      if_pos (Finset.mem_univ _)]

end Manifold3
