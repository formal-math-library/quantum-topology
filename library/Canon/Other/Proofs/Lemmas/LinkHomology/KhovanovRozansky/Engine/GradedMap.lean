import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.StepMap

/-!
# Composites and multiples of graded maps of homology

Composition of graded maps is associative with the identities as units and commutes with rational
factors, so graded maps up to non-zero factors form a category.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky.GradedMap

variable {n : ℕ} {D D' D'' D''' : LinkDiagram} (φ : GradedMap n D D') (ψ : GradedMap n D' D'')

/-- Equal degrees and equal components of that degree make equal maps. -/
lemma ext_of_degree {φ φ' : GradedMap n D D'} (hd : φ.degree = φ'.degree)
    (h : ∀ i j j', j' = j + φ.degree → φ i j j' = φ' i j j') : φ = φ' := by
  refine GradedMap.ext hd (funext fun i => funext fun j => funext fun j' => ?_)
  by_cases hj : j' = j + φ.degree
  · exact h i j j' hj
  · rw [φ.component_eq_zero i j j' hj, φ'.component_eq_zero i j j' (hd ▸ hj)]

/-- A component of a composite through the middle degree, named. -/
lemma comp_component {i j k j'' : ℤ} (hk : k = j + φ.degree) :
    comp φ ψ i j j'' = ψ i k j'' ∘ₗ φ i j k := by
  subst hk
  rfl

/-- Composition is associative. -/
theorem comp_assoc (χ : GradedMap n D'' D''') : comp (comp φ ψ) χ = comp φ (comp ψ χ) := by
  refine ext_of_degree (add_assoc _ _ _) fun i j j' _ => ?_
  rw [comp_component (comp φ ψ) χ (k := j + φ.degree + ψ.degree)
      (add_assoc j φ.degree ψ.degree),
    comp_component φ ψ (k := j + φ.degree) rfl, comp_component φ (comp ψ χ) (k := j + φ.degree) rfl,
    comp_component ψ χ (k := j + φ.degree + ψ.degree) rfl, LinearMap.comp_assoc]

/-- The identity is a unit on the left. -/
theorem id_comp : comp (GradedMap.id n D) φ = φ := by
  refine ext_of_degree (zero_add φ.degree) fun i j j' _ => ?_
  rw [comp_component (GradedMap.id n D) φ (k := j) (add_zero j).symm,
    show GradedMap.id n D i j j = LinearMap.id from dif_pos rfl, LinearMap.comp_id]

/-- The identity is a unit on the right. -/
theorem comp_id : comp φ (GradedMap.id n D') = φ := by
  refine ext_of_degree (add_zero φ.degree) fun i j j' hj => ?_
  obtain rfl : j' = j + φ.degree := hj.trans (by
    show j + (φ.degree + 0) = _
    rw [add_zero])
  rw [comp_component φ (GradedMap.id n D') rfl,
    show GradedMap.id n D' i (j + φ.degree) (j + φ.degree) = LinearMap.id from dif_pos rfl,
    LinearMap.id_comp]

/-- A factor of the first map comes out of a composite. -/
theorem smul_comp (a : ℚ) : comp (a • φ) ψ = a • comp φ ψ := by
  refine ext_of_degree rfl fun i j j' _ => ?_
  exact LinearMap.comp_smul (ψ i (j + φ.degree) j') a (φ i j (j + φ.degree))

/-- A factor of the second map comes out of a composite. -/
theorem comp_smul (a : ℚ) : comp φ (a • ψ) = a • comp φ ψ := by
  refine ext_of_degree rfl fun i j j' _ => ?_
  exact LinearMap.smul_comp a (ψ i (j + φ.degree) j') (φ i j (j + φ.degree))

/-- A factor keeps the degree. -/
lemma degree_smul (a : ℚ) : (a • φ).degree = φ.degree := rfl

/-- A factor multiplies the components. -/
lemma component_smul (a : ℚ) : (a • φ).component = a • φ.component := rfl

/-- Factors multiply. -/
theorem smul_smul (a b : ℚ) : a • b • φ = (a * b) • φ :=
  GradedMap.ext (by rw [degree_smul, degree_smul, degree_smul])
    (by rw [component_smul, component_smul, component_smul, _root_.smul_smul])

/-- The factor one changes nothing. -/
theorem one_smul : (1 : ℚ) • φ = φ :=
  GradedMap.ext (degree_smul φ 1) (by rw [component_smul, _root_.one_smul])

/-- A non-zero factor cancels against its inverse. -/
theorem inv_smul_smul {a : ℚ} (ha : a ≠ 0) : a⁻¹ • a • φ = φ := by
  rw [smul_smul, inv_mul_cancel₀ ha, one_smul]

end Canon.LinkHomology.KhovanovRozansky.GradedMap

end
