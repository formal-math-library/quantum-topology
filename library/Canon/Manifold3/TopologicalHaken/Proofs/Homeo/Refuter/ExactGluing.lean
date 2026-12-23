/-
Elements that carry one marked end exactly to another by a matrix.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphCode.GluedMap
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.VertexModel

/-!
# Exact gluings

An element that carries a model of one end of an edge to the model of the other can be chosen so
that it is there the map of one matrix, without an inner automorphism.  Across such a gluing the
fibres are read in coordinates.

## Main definitions

* `LowDimensionalTopology.Refuter.IsExactGluing`.

## Main results

* `LowDimensionalTopology.Refuter.exists_isExactGluing`, `LowDimensionalTopology.Refuter.IsExactGluing.symm`.
* `LowDimensionalTopology.Refuter.IsExactGluing.fibre_det_ne`,
  `LowDimensionalTopology.Refuter.IsExactGluing.fibre_coord_ne`.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.AffineGluing LowDimensionalTopology.Splitting MulAction

noncomputable section

namespace LowDimensionalTopology.Refuter

variable {O : Type} [Group O] {X : Type} [MulAction O X] {T : SimpleGraph X}
  {χ : O →* Multiplicative (ZMod 2)} {x y : X}

/-- The element takes the vertex of the second model to the neighbour of the first end, and the
marks to one another by the matrix. -/
structure IsExactGluing (A : VertexModel T χ x) (B : VertexModel T χ y) (e e' : ℕ) (g : O)
    (C : Constants) : Prop where
  /-- The neighbour of the first end. -/
  smul_eq : g • y = A.edge e
  /-- The neighbour of the second end. -/
  inv_smul_eq : g⁻¹ • x = B.edge e'
  /-- The matrix is invertible. -/
  isUnit_det : IsUnit (const C).det
  /-- At annular ends it is diagonal. -/
  diagonal : (A.vertex.mark e).isRight → C.1.2 = 0 ∧ C.2.1 = 0
  /-- The marks are glued by it. -/
  isGluedMap : MarkedCode.IsGluedMap C (A.vertex.mark e) (B.vertex.mark e') fun a b =>
    (A.equiv a : O) * g = g * B.equiv b

variable {A : VertexModel T χ x} {B : VertexModel T χ y} {e e' : ℕ}

/-- **An exact gluing exists at the two ends of an edge.** -/
theorem exists_isExactGluing (he : e ∈ A.glued) (he' : e' ∈ B.glued) {g₀ : O}
    (h1 : g₀ • y = A.edge e) (h2 : g₀⁻¹ • x = B.edge e') :
    ∃ g C, IsExactGluing A B e e' g C := by
  let ι : listedGroup A.presentation →* O := (stabilizer O x).subtype.comp A.equiv.toMonoidHom
  let κ : listedGroup B.presentation →* O := (stabilizer O y).subtype.comp B.equiv.toMonoidHom
  have hι : Function.Injective ι := Subtype.val_injective.comp A.equiv.injective
  have hκ : Function.Injective κ := Subtype.val_injective.comp B.equiv.injective
  have hA : ∀ z, z ∈ ((A.vertex.mark e).map ι).range ↔ z • x = x ∧ z • A.edge e = A.edge e := by
    intro z
    rw [MarkedEnd.range_map]
    refine ⟨?_, fun hz => ?_⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(A.equiv a).2, (A.range_iff e he a).1 ha⟩
    · obtain ⟨a, ha⟩ := A.equiv.surjective ⟨z, hz.1⟩
      have haz : (A.equiv a : O) = z := congrArg Subtype.val ha
      exact ⟨a, (A.range_iff e he a).2 (by rw [haz]; exact hz.2), haz⟩
  have hB : ∀ z, z ∈ ((B.vertex.mark e').map κ).range ↔
      z • y = y ∧ z • B.edge e' = B.edge e' := by
    intro z
    rw [MarkedEnd.range_map]
    refine ⟨?_, fun hz => ?_⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(B.equiv a).2, (B.range_iff e' he' a).1 ha⟩
    · obtain ⟨a, ha⟩ := B.equiv.surjective ⟨z, hz.1⟩
      have haz : (B.equiv a : O) = z := congrArg Subtype.val ha
      exact ⟨a, (B.range_iff e' he' a).2 (by rw [haz]; exact hz.2), haz⟩
  obtain ⟨M, hM⟩ := MarkedEnd.exists_actsAt (ψ := (MulAut.conj g₀⁻¹).toMonoidHom)
    (m := (A.vertex.mark e).map ι) (m' := (B.vertex.mark e').map κ) (MulAut.conj g₀⁻¹).injective
    (injective_markedEnd_map hι (A.injective e (A.glued_subset e he)))
    (injective_markedEnd_map hκ (B.injective e' (B.glued_subset e' he'))) 1 fun z => by
      simp only [inv_one, one_mul, mul_one, Subgroup.mem_map, hA, hB]
      constructor
      · rintro ⟨u, ⟨hu, hu'⟩, rfl⟩
        rw [← h1] at hu'
        rw [← h2]
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, mul_smul,
          smul_inv_smul, hu, hu', inv_smul_smul, and_self]
      · rintro ⟨hz, hz'⟩
        rw [← h2] at hz'
        refine ⟨g₀ * z * g₀⁻¹, ?_, by simp [mul_assoc]⟩
        rw [← h1]
        simp only [mul_smul, inv_smul_smul, hz, hz', smul_inv_smul, and_self]
  have hconst : const ((M 0 0, M 0 1), (M 1 0, M 1 1)) = M := (Matrix.eta_fin_two M).symm
  have hconj : ∀ (u : O) (a b : listedGroup B.presentation) (f : O),
      g₀⁻¹ * u * g₀ = f * κ a * f⁻¹ → f = κ b → u * (g₀ * κ b) = g₀ * κ b * κ a := by
    rintro u a b _ hu rfl
    rw [show u = g₀ * (g₀⁻¹ * u * g₀) * g₀⁻¹ by group, hu]
    group
  suffices key : ∃ b ∈ (B.vertex.mark e').range, IsUnit M.det ∧
      ((A.vertex.mark e).isRight → M 0 1 = 0 ∧ M 1 0 = 0) ∧
      MarkedCode.IsGluedMap ((M 0 0, M 0 1), (M 1 0, M 1 1)) (A.vertex.mark e)
        (B.vertex.mark e') fun a c => (A.equiv a : O) * (g₀ * κ b) = g₀ * κ b * B.equiv c by
    obtain ⟨b, hb, hdet, hoff, hglue⟩ := key
    have hby : κ b • y = y := (B.equiv b).2
    refine ⟨g₀ * κ b, ((M 0 0, M 0 1), (M 1 0, M 1 1)), by rw [mul_smul, hby, h1], ?_,
      by rwa [hconst], hoff, hglue⟩
    rw [mul_inv_rev, mul_smul, h2, inv_smul_eq_iff]
    exact ((B.range_iff e' he' b).1 hb).symm
  revert hM
  generalize A.vertex.mark e = p, B.vertex.mark e' = q
  intro hM
  rcases p with p | p <;> rcases q with q | q <;> first | exact hM.elim | skip
  · obtain ⟨hdet, a, ha⟩ := hM
    refine ⟨q a, ⟨a, rfl⟩, hdet, fun h => Bool.noConfusion h, fun z => ?_⟩
    rw [hconst]
    refine hconj _ _ (q a) (κ (q a)) ?_ rfl
    have := ha z
    simp only [inv_one, one_mul, mul_one, MulEquiv.coe_toMonoidHom,
      MonoidHom.comp_apply, map_mul, map_inv] at this
    exact this
  · obtain ⟨⟨s, d, hsd⟩, a, ha⟩ := hM
    refine ⟨q a, ⟨a, rfl⟩, ?_, fun _ => by simp [hsd, signMatrix], fun z => ?_⟩
    · simp [hsd, signMatrix, Matrix.det_fin_two_of, s.isUnit, d.isUnit,
        -Units.isUnit_units_mul]
    rw [hconst]
    refine hconj _ _ (q a) (κ (q a)) ?_ rfl
    have := ha z
    simp only [inv_one, one_mul, mul_one, MulEquiv.coe_toMonoidHom,
      MonoidHom.comp_apply, map_mul, map_inv] at this
    exact this

variable {g : O} {C : Constants}

/-- The opposite gluing. -/
theorem IsExactGluing.symm (h : IsExactGluing A B e e' g C) :
    IsExactGluing B A e' e g⁻¹ (constantsInv C) := by
  obtain ⟨-, -, hdet, hoff⟩ := MarkedCode.const_mul_constantsInv h.isUnit_det
  refine ⟨h.inv_smul_eq, by rw [inv_inv]; exact h.smul_eq, hdet, fun hr => hoff (h.diagonal ?_),
    ?_⟩
  · rw [h.isGluedMap.isRight_eq]
    exact hr
  · have hid := (h.isGluedMap.symm h.isUnit_det h.diagonal).map (MonoidHom.id _) (MonoidHom.id _)
      (R' := fun b a => (B.equiv b : O) * g⁻¹ = g⁻¹ * A.equiv a) fun b a hab => by
        simp only [MonoidHom.id_apply]
        rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hab, mul_assoc, mul_inv_cancel, mul_one]
    have hmap : ∀ {P : Presentation} (m : MarkedEnd (listedGroup P)),
        m.map (MonoidHom.id _) = m := fun m => by rcases m with m | m <;> rfl
    rwa [hmap, hmap] at hid

/-- The fibre of the first model seen in the second. -/
theorem IsExactGluing.fibreVal_eq (h : IsExactGluing A B e e' g C) {p : ℤ × ℤ}
    (hp : coordVal (A.vertex.mark e) p = A.vertex.fibre) :
    A.fibreVal = g * B.equiv (coordVal (B.vertex.mark e') (applyConst C p)) * g⁻¹ := by
  rw [VertexModel.fibreVal, ← hp, eq_mul_inv_iff_mul_eq]
  exact PieceCode.apply_coordVal h.isGluedMap h.isUnit_det h.diagonal p

/-- **Independent fibres have coordinates of nonzero determinant.** -/
theorem IsExactGluing.fibre_det_ne (h : IsExactGluing A B e e' g C) (he' : e' ∈ B.glued)
    (hne : NoCommonPower A.fibreVal (g * B.fibreVal * g⁻¹)) (hA : A.vertex.fibre ≠ 1)
    (hB : B.vertex.fibre ≠ 1) {p p' : ℤ × ℤ} (hp : coordVal (A.vertex.mark e) p = A.vertex.fibre)
    (hp' : coordVal (B.vertex.mark e') p' = B.vertex.fibre) :
    (applyConst C p).1 * p'.2 - (applyConst C p).2 * p'.1 ≠ 0 := by
  intro hdet
  have hFA := h.fibreVal_eq hp
  have hinj : Function.Injective fun q => (B.equiv (coordVal (B.vertex.mark e') q) : O) :=
    Subtype.val_injective.comp (B.equiv.injective.comp
      (PieceCode.coordVal_injective (B.injective e' (B.glued_subset e' he'))))
  generalize applyConst C p = q at hdet hFA
  have hzero : ∀ a b : ℤ, (a * q.1, a * q.2) = (b * p'.1, b * p'.2) →
      a * q.1 = 0 ∧ a * q.2 = 0 := by
    intro a b hab
    have h1 := hne a b (by
      rw [hFA, conj_zpow, conj_zpow, VertexModel.fibreVal, ← hp', ← SubgroupClass.coe_zpow,
        ← map_zpow, ← SubgroupClass.coe_zpow, ← map_zpow, PieceCode.coordVal_zpow,
        PieceCode.coordVal_zpow, hab])
    rw [hFA, conj_zpow, conj_eq_one_iff, ← SubgroupClass.coe_zpow, ← map_zpow,
      PieceCode.coordVal_zpow] at h1
    have h2 : ((a * q.1, a * q.2) : ℤ × ℤ) = (0, 0) := hinj (h1.trans (by
      simp [coordVal_zero]))
    exact Prod.ext_iff.1 h2
  have hq : q.1 ≠ 0 ∨ q.2 ≠ 0 := by
    by_contra! hq
    refine hA (A.equiv.injective (Subtype.ext ?_))
    have hF : A.fibreVal = 1 := by
      rw [hFA, show q = (0, 0) from Prod.ext hq.1 hq.2, coordVal_zero]
      simp
    simpa [VertexModel.fibreVal] using hF
  have h1 := hzero p'.1 q.1 (Prod.ext (mul_comm _ _) (by linear_combination -hdet))
  have h2 := hzero p'.2 q.2 (Prod.ext (by linear_combination hdet) (mul_comm _ _))
  refine hB ?_
  rw [← hp', show p' = (0, 0) from Prod.ext ?_ ?_, coordVal_zero]
  · rcases hq with hq | hq
    · exact (mul_eq_zero.1 h1.1).resolve_right hq
    · exact (mul_eq_zero.1 h1.2).resolve_right hq
  · rcases hq with hq | hq
    · exact (mul_eq_zero.1 h2.1).resolve_right hq
    · exact (mul_eq_zero.1 h2.2).resolve_right hq

/-- **Beside a small vertex of Klein type both coordinates of the fibre are nonzero.** -/
theorem IsExactGluing.fibre_coord_ne (h : IsExactGluing A B e e' g C) (he' : e' ∈ B.glued)
    (hne : ∀ k : O, k • g • y = g • y → k • x ≠ x →
      NoCommonPower A.fibreVal (k * A.fibreVal * k⁻¹))
    {z : listedGroup B.presentation} (hz : z ∉ (B.vertex.mark e').range)
    (hklein : ∀ a b, z * coordVal (B.vertex.mark e') (a, b) * z⁻¹ =
      coordVal (B.vertex.mark e') (-a, b))
    (hA : A.vertex.fibre ≠ 1) {p : ℤ × ℤ} (hp : coordVal (A.vertex.mark e) p = A.vertex.fibre) :
    (applyConst C p).1 ≠ 0 ∧ (applyConst C p).2 ≠ 0 := by
  have hFA := h.fibreVal_eq hp
  generalize applyConst C p = q at hFA
  have hF : A.fibreVal ≠ 1 := fun hF =>
    hA (A.equiv.injective (Subtype.ext (by simpa [VertexModel.fibreVal] using hF)))
  have hk : (g * B.equiv z * g⁻¹) • g • y = g • y := by
    rw [mul_smul, mul_smul, inv_smul_smul, show (B.equiv z : O) • y = y from (B.equiv z).2]
  have hk' : (g * B.equiv z * g⁻¹) • x ≠ x := fun hx => hz <| by
    rw [B.range_iff e' he', ← h.inv_smul_eq]
    rw [mul_smul, mul_smul, ← eq_inv_smul_iff] at hx
    exact hx
  have hconj : g * B.equiv z * g⁻¹ * A.fibreVal * (g * B.equiv z * g⁻¹)⁻¹ =
      g * B.equiv (coordVal (B.vertex.mark e') (-q.1, q.2)) * g⁻¹ := by
    rw [← hklein q.1 q.2, hFA, map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul,
      Subgroup.coe_inv]
    group
  have hN := hne _ hk hk'
  rw [hconj] at hN
  refine ⟨fun hq => hF ?_, fun hq => hF ?_⟩
  · have := hN 1 1 (by rw [hFA, hq, neg_zero, show q = (0, q.2) from Prod.ext hq rfl])
    simpa using this
  · have := hN 1 (-1) (by
      rw [hFA, zpow_one, conj_zpow, ← SubgroupClass.coe_zpow, ← map_zpow, PieceCode.coordVal_zpow,
        show ((-1 * -q.1, -1 * q.2) : ℤ × ℤ) = q from Prod.ext (by ring) (by simp [hq])])
    simpa using this

end LowDimensionalTopology.Refuter
