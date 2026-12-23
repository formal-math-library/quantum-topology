import Canon.Other.Proofs.Lemmas.CharacterVariety.LatticeTree.Basic

/-!
# The action of `SL₂` on lattice classes

Determinants of pairs of vectors scale by `a²` under homothety by `a` and are kept by `SL₂`.
Hence there are no inversions, the stabiliser of the standard vertex consists of the integral
matrices, and a matrix fixing some vertex has integral trace.
-/

open Pointwise MatrixGroups

namespace Canon.BassSerreTree

variable {F : Type*} [Field F] {O : ValuationSubring F} [IsDiscreteValuationRing O]
  {π : O} (hπ : Irreducible π)

theorem smul_normalVertex_eq (g : SL(2, F)) {e e' : Fin 2 → F} (he : IsPrimitiveVec O e)
    (he' : IsPrimitiveVec O e') {n k : ℕ} :
    g • normalVertex hπ he n = normalVertex hπ he' k ↔
      ∃ a : Fˣ, (detLattice e (π ^ n)).map (matrixMap g) = a • detLattice e' (π ^ k) := by
  rw [normalVertex, normalVertex, smul_of, Vertex.of_eq_of]
  exact ⟨fun ⟨a, ha⟩ => ⟨a⁻¹, eq_inv_smul_iff.2 ha⟩,
    fun ⟨a, ha⟩ => ⟨a⁻¹, by
      show a⁻¹ • (detLattice e (π ^ n)).map (matrixMap g) = detLattice e' (π ^ k)
      rw [ha, inv_smul_smul]⟩⟩

omit [IsDiscreteValuationRing O] in
theorem planeDet_mem_detLattice {e x y : Fin 2 → F} (he : IsPrimitiveVec O e) {c : O}
    (hx : x ∈ detLattice e c) (hy : y ∈ detLattice e c) :
    ∃ r : O, planeDet x y = (c : F) * r := by
  obtain ⟨f, hf, hef⟩ := he.exists_partner
  obtain ⟨hxi, r, hr⟩ := hx
  obtain ⟨hyi, s, hs⟩ := hy
  refine ⟨⟨planeDet x f, hxi.planeDet_mem hf⟩ * s - r * ⟨planeDet y f, hyi.planeDet_mem hf⟩, ?_⟩
  push_cast
  calc planeDet x y
      = planeDet x f * planeDet e y - planeDet e x * planeDet y f := by
        conv_lhs => rw [eq_add_smul hef x, eq_add_smul hef y]
        simp only [planeDet] at hef
        simp only [planeDet, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination
          ((x 0 * f 1 - x 1 * f 0) * (e 0 * y 1 - e 1 * y 0) -
            (e 0 * x 1 - e 1 * x 0) * (y 0 * f 1 - y 1 * f 0)) * hef
    _ = _ := by rw [hr, hs]; ring

omit [IsDiscreteValuationRing O] in
include hπ in
theorem exists_unit_of_map_eq {g : SL(2, F)} {e e' : Fin 2 → F} (he : IsPrimitiveVec O e)
    (he' : IsPrimitiveVec O e') {n k : ℕ} {a : Fˣ}
    (h : (detLattice e (π ^ n)).map (matrixMap g) = a • detLattice e' (π ^ k)) :
    ∃ u : Oˣ, (a : F) ^ 2 * (π : F) ^ k = ((u : O) : F) * (π : F) ^ n := by
  have hπ0 : (π : F) ≠ 0 := fun h0 => hπ.ne_zero (Subtype.ext h0)
  obtain ⟨z, hz, -, hdz⟩ := exists_partner_mem he (π ^ n)
  obtain ⟨w, hw, -, hdw⟩ := exists_partner_mem he' (π ^ k)
  obtain ⟨x', hx', hgx⟩ : matrixMap g e ∈ a • detLattice e' (π ^ k) :=
    h ▸ Submodule.mem_map_of_mem (self_mem_detLattice he _)
  obtain ⟨y', hy', hgy⟩ : matrixMap g z ∈ a • detLattice e' (π ^ k) :=
    h ▸ Submodule.mem_map_of_mem hz
  obtain ⟨r, hr⟩ := planeDet_mem_detLattice he' hx' hy'
  have h1 : (π : F) ^ n = (a : F) ^ 2 * (π : F) ^ k * r := by
    have := congrArg₂ planeDet hgx hgy
    rw [matrixMap_apply, matrixMap_apply, planeDet_mulVec, hdz] at this
    push_cast at this hr
    rw [← this]
    show planeDet ((a : F) • x') ((a : F) • y') = _
    rw [planeDet_smul_smul, hr]; ring
  obtain ⟨x, hx, hxe⟩ : a • e' ∈ (detLattice e (π ^ n)).map (matrixMap g) :=
    h ▸ Submodule.smul_mem_pointwise_smul e' a _ (self_mem_detLattice he' _)
  obtain ⟨y, hy, hye⟩ : a • w ∈ (detLattice e (π ^ n)).map (matrixMap g) :=
    h ▸ Submodule.smul_mem_pointwise_smul w a _ hw
  obtain ⟨s, hs⟩ := planeDet_mem_detLattice he hx hy
  have h2 : (a : F) ^ 2 * (π : F) ^ k = (π : F) ^ n * s := by
    have := congrArg₂ planeDet hxe hye
    rw [matrixMap_apply, matrixMap_apply, planeDet_mulVec, hs, Units.smul_def, Units.smul_def,
      planeDet_smul_smul, hdw] at this
    push_cast at this
    rw [this]; ring
  have hrs : s * r = 1 := by
    apply Subtype.ext
    push_cast
    apply mul_left_cancel₀ (pow_ne_zero n hπ0)
    rw [← mul_assoc, ← h2, ← h1, mul_one]
  exact ⟨(IsUnit.of_mul_eq_one r hrs).unit, by rw [h2, mul_comm]; rfl⟩

omit [IsDiscreteValuationRing O] in
theorem mem_of_sq_eq {a : F} {r : O} (h : a ^ 2 = r) : a ∈ O := by
  rcases O.mem_or_inv_mem a with ha | ha
  · exact ha
  · by_cases h0 : a = 0
    · simp [h0]
    · have : a = (r : F) * a⁻¹ := by rw [← h]; field_simp
      rw [this]
      exact mul_mem r.2 ha

omit [IsDiscreteValuationRing O] in
theorem units_mem_and_inv_mem {a : Fˣ} {u : Oˣ} (h : (a : F) ^ 2 = ((u : O) : F)) :
    (a : F) ∈ O ∧ ((a⁻¹ : Fˣ) : F) ∈ O := by
  refine ⟨mem_of_sq_eq h, mem_of_sq_eq (r := ↑u⁻¹) ?_⟩
  rw [Units.val_inv_eq_inv_val, inv_pow, h]
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← Subring.coe_mul]
  simp

include hπ in
/-- A matrix that fixes a vertex maps one of the normal-form lattices of that class onto
itself. -/
theorem map_eq_self_of_smul_eq {g : SL(2, F)} {e : Fin 2 → F} (he : IsPrimitiveVec O e) {n : ℕ}
    (h : g • normalVertex hπ he n = normalVertex hπ he n) :
    (detLattice e (π ^ n)).map (matrixMap g) = detLattice e (π ^ n) := by
  obtain ⟨a, ha⟩ := (smul_normalVertex_eq hπ g he he).1 h
  obtain ⟨u, hu⟩ := exists_unit_of_map_eq hπ he he ha
  have hπn : (π : F) ^ n ≠ 0 := pow_ne_zero _ fun h0 => hπ.ne_zero (Subtype.ext h0)
  obtain ⟨h1, h2⟩ := units_mem_and_inv_mem (u := u) (mul_right_cancel₀ hπn hu)
  rw [ha, smul_units_eq_self h1 h2]

include hπ in
theorem trace_mem_of_fixes {g : SL(2, F)} {v : Vertex O} (h : g • v = v) :
    (g : Matrix (Fin 2) (Fin 2) F).trace ∈ O := by
  obtain ⟨n, e, he, rfl⟩ := exists_hasExponent hπ v
  have h' : g⁻¹ • normalVertex hπ he n = normalVertex hπ he n := inv_smul_eq_iff.2 h.symm
  have m1 : matrixMap (O := O) g e ∈ detLattice e (π ^ n) :=
    map_eq_self_of_smul_eq hπ he h ▸ Submodule.mem_map_of_mem (self_mem_detLattice he _)
  have m2 : matrixMap (O := O) g⁻¹ e ∈ detLattice e (π ^ n) :=
    map_eq_self_of_smul_eq hπ he h' ▸ Submodule.mem_map_of_mem (self_mem_detLattice he _)
  have hsum : (g : Matrix (Fin 2) (Fin 2) F).trace • e =
      matrixMap (O := O) g e + matrixMap (O := O) g⁻¹ e := by
    rw [matrixMap_apply, matrixMap_apply, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two]
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.trace_fin_two] <;> ring
  exact he.mem_of_smul (hsum ▸ (add_mem m1 m2 : _ ∈ detLattice e (π ^ n)).1)

include hπ in
theorem not_adj_smul (g : SL(2, F)) (v : Vertex O) : ¬ (graph O).Adj v (g • v) := by
  intro h
  obtain ⟨n, e, he, rfl⟩ := exists_hasExponent hπ v
  have hπ0 : (π : F) ≠ 0 := fun h0 => hπ.ne_zero (Subtype.ext h0)
  have key : ∀ {c : F} {t : Oˣ}, c ^ 2 * (π : F) = ((t : O) : F) → False := by
    intro c t hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp only [zero_pow two_ne_zero, zero_mul] at hc
      exact t.ne_zero (Subtype.ext hc.symm)
    rcases O.mem_or_inv_mem c with hmem | hmem
    · refine hπ.not_isUnit (isUnit_of_mul_isUnit_right (x := (⟨c, hmem⟩ : O) ^ 2) ?_)
      have : (⟨c, hmem⟩ : O) ^ 2 * π = (t : O) := Subtype.ext (by push_cast; exact hc)
      exact this ▸ t.isUnit
    · have : π = ((t : O) * ⟨c⁻¹, hmem⟩) * ⟨c⁻¹, hmem⟩ := by
        apply Subtype.ext
        push_cast
        rw [← hc]
        field_simp
      rcases hπ.isUnit_or_isUnit this with hu | hu
      · exact hπ.not_isUnit (this ▸ hu.mul (isUnit_of_mul_isUnit_right hu))
      · exact hπ.not_isUnit (this ▸ (t.isUnit.mul hu).mul hu)
  rcases adj_normalVertex hπ he h with ⟨e', he', hk⟩ | ⟨m, rfl, hk⟩
  · obtain ⟨a, ha⟩ := (smul_normalVertex_eq hπ g he he').1 hk.symm
    obtain ⟨u, hu⟩ := exists_unit_of_map_eq hπ he he' ha
    refine key (c := (a : F)) (t := u) (mul_right_cancel₀ (pow_ne_zero n hπ0) ?_)
    rw [← hu, pow_succ]; ring
  · obtain ⟨a, ha⟩ := (smul_normalVertex_eq hπ g he he).1 hk
    obtain ⟨u, hu⟩ := exists_unit_of_map_eq hπ he he ha
    refine key (c := ((a⁻¹ : Fˣ) : F)) (t := u⁻¹) (mul_right_cancel₀ (pow_ne_zero m hπ0) ?_)
    have huu : (((u⁻¹ : Oˣ) : O) : F) * ((u : O) : F) = 1 := by
      rw [← Subring.coe_mul]; simp
    rw [pow_succ (π : F) m, ← mul_assoc (((u : O) : F))] at hu
    calc ((a⁻¹ : Fˣ) : F) ^ 2 * (π : F) * (π : F) ^ m
        = ((a⁻¹ : Fˣ) : F) ^ 2 * ((π : F) * (π : F) ^ m) *
          ((((u⁻¹ : Oˣ) : O) : F) * ((u : O) : F)) := by rw [huu]; ring
      _ = ((a⁻¹ : Fˣ) : F) ^ 2 * (((u⁻¹ : Oˣ) : O) : F) *
          (((u : O) : F) * (π : F) ^ m * π) := by ring
      _ = _ := by
        rw [← hu, Units.val_inv_eq_inv_val]
        field_simp

include hπ in
theorem smul_standard_eq_iff {e : Fin 2 → F} (he : IsPrimitiveVec O e) (g : SL(2, F)) :
    g • normalVertex hπ he 0 = normalVertex hπ he 0 ↔
      ∀ i j, (g : Matrix (Fin 2) (Fin 2) F) i j ∈ O := by
  constructor
  · intro h i j
    have hj : IsIntegralVec O (Pi.single j (1 : F)) := fun k => by
      rcases eq_or_ne k j with rfl | hk <;> simp [*]
    have := (map_eq_self_of_smul_eq hπ he h ▸
      Submodule.mem_map_of_mem (f := matrixMap g) (mem_detLattice_one (π := π) he hj)).1 i
    simpa [matrixMap_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply] using this
  · intro h
    have hint : ∀ g' : SL(2, F), (∀ i j, (g' : Matrix (Fin 2) (Fin 2) F) i j ∈ O) →
        ∀ x, IsIntegralVec O x → IsIntegralVec O (matrixMap (O := O) g' x) := by
      intro g' hg' x hx i
      rw [matrixMap_apply]
      simp only [Matrix.mulVec, dotProduct]
      exact sum_mem fun j _ => mul_mem (hg' i j) (hx j)
    have hginv : ∀ i j, (g⁻¹ : SL(2, F)).1 i j ∈ O := by
      intro i j
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      fin_cases i <;> fin_cases j <;> simp [h]
    refine (smul_normalVertex_eq hπ g he he).2 ⟨1, ?_⟩
    rw [one_smul]
    refine le_antisymm ?_ fun x hx => ⟨matrixMap (O := O) g⁻¹ x, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact mem_detLattice_one he (hint g h x hx.1)
    · exact mem_detLattice_one he (hint _ hginv x hx.1)
    · rw [matrixMap_apply, matrixMap_apply, Matrix.mulVec_mulVec,
        ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
        Matrix.one_mulVec]

end Canon.BassSerreTree
