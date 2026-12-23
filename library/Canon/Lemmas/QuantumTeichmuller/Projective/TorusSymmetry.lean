/-
The operator of the symmetry of order three of the triangulated torus with one puncture.
-/
import Canon.Lemmas.FareySet.FareyTriangulation
import Canon.Lemmas.FareySet.PuncturedTorus
import Canon.Lemmas.FareySet.SymmetryLifts
import Canon.Lemmas.QuantumTeichmuller.Projective.Representation
import Canon.Lemmas.QuantumTeichmuller.SymmetryRealization

/-!
# The operator of a symmetry of the triangulated torus

The translation `z ↦ z + 1` of the upper half plane descends to the torus with one puncture and
carries its Farey triangulation to itself, moving the edge of index `i + 1` to the one of index
`i`. The operator of this mapping class needs no flip: up to a number of modulus one it is the
transport `x_{i+1} ↦ x_i` of the generators, and is no transport in the opposite direction.

## Main results

* `FareySet.Modular.exists_mappingClassIntertwiner_puncturedTorus`: the example.
-/

noncomputable section

open QuantumTeichmuller Cluster
open scoped MatrixGroups

namespace FareySet.Modular

open IdealTriangulation

/-- The matrix of `z ↦ z + 1`. -/
private def shift : SL(2, ℤ) := ModularGroup.T

set_option maxRecDepth 100000 in
/-- Conjugation by `z ↦ z + 1` and by its inverse keeps the conditions modulo `3`. -/
private theorem isQuaternion_conj : ∀ a b c d : ZMod 3, IsQuaternion a b c d →
    IsQuaternion (a + c) (b + d - a - c) c (d - c) ∧
      IsQuaternion (a - c) (b - d + a - c) c (d + c) := by
  unfold IsQuaternion
  decide

set_option maxRecDepth 100000 in
/-- Conjugation by `z ↦ z + 1` and by its inverse keeps the conditions modulo `4`. -/
private theorem isAlternating_conj : ∀ a b c d : ZMod 4, a * d - b * c = 1 →
    IsAlternating a b c d → IsAlternating (a + c) (b + d - a - c) c (d - c) ∧
      IsAlternating (a - c) (b - d + a - c) c (d + c) := by
  unfold IsAlternating
  decide

set_option maxRecDepth 100000 in
/-- The inverse translation adds one to the index of an edge. -/
private theorem index_shift : ∀ u₁ u₂ v₁ v₂ : ZMod 3,
    u₁ * v₂ - u₂ * v₁ = 1 ∨ u₁ * v₂ - u₂ * v₁ = -1 →
      index (u₁ - u₂) u₂ (v₁ - v₂) v₂ = index u₁ u₂ v₁ v₂ + 1 := by
  unfold index
  decide

/-- The entries of the translation. -/
private theorem coe_shift : (shift : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] := rfl

/-- The entries of the inverse translation. -/
private theorem coe_shift_inv :
    ((shift⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -1; 0, 1] := by
  rw [Matrix.SpecialLinearGroup.coe_inv, coe_shift, Matrix.adjugate_fin_two_of]
  norm_num

/-- The conjugates of the group of the torus by the translation lie in it. -/
private theorem conj_mem {h : SL(2, ℤ)} (hh : h ∈ torusGroup) :
    shift * h * shift⁻¹ ∈ torusGroup ∧ shift⁻¹ * h * shift ∈ torusGroup := by
  obtain ⟨h3, h4⟩ := mem_torusGroup.mp hh
  have e3 := isQuaternion_conj _ _ _ _ h3
  have e4 := isAlternating_conj _ _ _ _ (det_intCast h 4) h4
  constructor <;> rw [mem_torusGroup] <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, coe_shift, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_two] <;>
    ring_nf <;> ring_nf at e3 e4
  · exact ⟨e3.1, e4.1⟩
  · exact ⟨e3.2, e4.2⟩

/-- The translation as a symmetry of the Farey set of the torus. -/
private def shiftSymmetry : orderNormalizer torusGroup Cusp :=
  ⟨MulAction.toPerm shift, fun a b c => by
      rw [btw_iff_not_sbtw, btw_iff_not_sbtw, MulAction.toPerm_apply, MulAction.toPerm_apply,
        MulAction.toPerm_apply, sbtw_smul_iff],
    fun g => ⟨⟨shift * g * shift⁻¹, (conj_mem g.2).1⟩, fun x => by
      simp [Subgroup.smul_def, smul_smul]⟩,
    fun g => ⟨⟨shift⁻¹ * g * shift, (conj_mem g.2).2⟩, fun x => by
      simp [Subgroup.smul_def, smul_smul, ← mul_assoc]⟩⟩

/-- The translation carries the triangulation to itself with the indices moved by one. -/
private theorem puncturedTorus_eq_map :
    puncturedTorus = (puncturedTorus.map shiftSymmetry).reindex (Equiv.addRight 1) := by
  refine ext_label (funext fun s => ?_)
  change puncturedTorus.label s = (puncturedTorus.label
    (Sym2.map (fun x => shift⁻¹ • x) s)).map (Equiv.addRight (1 : Fin 3)).symm
  induction s using Sym2.ind with
  | _ x y =>
  rw [Sym2.map_mk, puncturedTorus_label, puncturedTorus_label]
  simp only [torusLabel, abs_det_vec_smul]
  split_ifs with h
  · have hk : torusIndex (act shift⁻¹ (vec x)) (act shift⁻¹ (vec y)) =
        torusIndex (vec x) (vec y) + 1 := by
      have key := index_shift _ _ _ _ (det_intCast_eq_or h 3)
      simp only [torusIndex, act, coe_shift_inv, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_mul, one_mul,
        zero_mul, zero_add, ← sub_eq_add_neg]
      push_cast
      exact key
    simp only [Option.map_some, Option.some.injEq, eq_comm (a := torusIndex (vec x) (vec y)),
      Equiv.symm_apply_eq, Equiv.coe_addRight]
    rcases vec_smul shift⁻¹ x with hx | hx <;> rcases vec_smul shift⁻¹ y with hy | hy <;>
      simp only [hx, hy, torusIndex_neg_left, torusIndex_neg_right, hk]
  · rfl

/-- Example: on the torus with one puncture the homeomorphism `φ` of the translation `z ↦ z + 1`
has at the Farey triangulation `T` an operator `u` with `u x_{i+1} = x_i u`; every operator of
`φ` is a multiple of `u` by a number of modulus one, and none satisfies `u x_i = x_{i+1} u`. -/
theorem exists_mappingClassIntertwiner_puncturedTorus
    {V : NondegenerateTriangulation torusGroup (modelProj torusGroup Cusp (Fin 3))
      (modelCusp torusGroup Cusp (Fin 3)) (Fin 3) → Type*}
    [∀ T, NormedAddCommGroup (V T)] [∀ T, InnerProductSpace ℂ (V T)] [∀ T, CompleteSpace (V T)]
    {ħ a : ℝ} (hħ : 0 < ħ) {W : ∀ T, (Fin 3 → ℝ) → V T →L[ℂ] V T}
    (hW : ∀ T : NondegenerateTriangulation torusGroup (modelProj torusGroup Cusp (Fin 3))
      (modelCusp torusGroup Cusp (Fin 3)) (Fin 3),
      T.1.IsHeisenbergRepresentation ħ (fun _ => a) (W T))
    (T : NondegenerateTriangulation torusGroup (modelProj torusGroup Cusp (Fin 3))
      (modelCusp torusGroup Cusp (Fin 3)) (Fin 3)) (hT : T.1 = puncturedTorus) :
    ∃ (φ : ModelSurface torusGroup Cusp (Fin 3) ≃ₜ ModelSurface torusGroup Cusp (Fin 3))
        (Φ : orderNormalizer torusGroup Cusp),
      IsSymmetryOver (modelProj torusGroup Cusp (Fin 3)) (modelCusp torusGroup Cusp (Fin 3)) φ Φ ∧
      (∀ c, (Φ : Equiv.Perm Cusp) c = ModularGroup.T • c) ∧
      (∃ u, IsMappingClassIntertwiner hW T φ u ∧
        (∀ (i : Fin 3) (t : ℝ) x,
          u (W T (t • Pi.single (i + 1) 1) x) = W T (t • Pi.single i 1) (u x)) ∧
        ∀ u', IsMappingClassIntertwiner hW T φ u' → ∃ z : Circle, u' = (z : ℂ) • u) ∧
      ∀ u, IsMappingClassIntertwiner hW T φ u →
        ¬ ∀ (i : Fin 3) (t : ℝ) x,
          u (W T (t • Pi.single i 1) x) = W T (t • Pi.single (i + 1) 1) (u x) := by
  have hin : ∀ (A : ModelTriangulation torusGroup Cusp (Fin 3)) i, A.IsInnerEdge i :=
    fun A i _ _ h => exists_sbtw_of_ne (A.isEdge_of_label_eq_some h).ne
  have hc : ∀ d : Cusp, ∃! j : Fin 1, d ∈ MulAction.orbit torusGroup
      ((fun _ => infty) j : Cusp) := fun d =>
    ⟨0, MulAction.mem_orbit_iff.2 (MulAction.exists_smul_eq torusGroup infty d),
      fun _ _ => Subsingleton.elim _ _⟩
  have : Nonempty Cusp := ⟨infty⟩
  have hnd : puncturedTorus.IsNondegenerate := hT ▸ T.2
  obtain ⟨θ, h1, h2, h3, h4⟩ := exists_centralCharacter hnd (hin _) hc (fun _ => a) fun _ _ => rfl
  choose W₀ hW₀ using fun A : ModelTriangulation torusGroup Cusp (Fin 3) =>
    exists_isCharacterSystem A.signedAdjacency_apply_eq_neg (θ A) hħ.ne' (N := 1) (by
      rw [finrank_formRadical hnd (hin _) hc]
      rfl)
  have hWθ := fun A : NondegenerateTriangulation torusGroup (modelProj torusGroup Cusp (Fin 3))
      (modelCusp torusGroup Cusp (Fin 3)) (Fin 3) =>
    (hW A).isCharacterSystem A.2 (h3 A.1 A.2)
  have := T.1.isFareyAction
  obtain ⟨P, -, heq, hval⟩ := exists_symmetryOperators hħ hW hWθ hW₀ h1 h2
    (fun φ _ => h4 φ fun _ => rfl) hin T
  -- the homeomorphism
  obtain ⟨φ, Ψ, hΨ, -, hcusp⟩ :=
    puncturedTorus.exists_homeomorph_of_orderNormalizer shiftSymmetry
  obtain ⟨Φ₁, hΦ₁⟩ := puncturedTorus.exists_perm_cusp hΨ
  have hsym : IsSymmetryOver (modelProj torusGroup Cusp (Fin 3))
      (modelCusp torusGroup Cusp (Fin 3)) φ
      (shiftSymmetry : Equiv.Perm Cusp) := by
    refine ⟨Ψ, hΨ, fun c => ?_⟩
    rw [hΦ₁]
    congr 1
    by_contra hne
    have := hcusp c
    rw [hΦ₁, (puncturedTorus.disjoint_cusp _ _ hne).eq_bot] at this
    exact this.ne rfl
  have hT' : T.1 = (shiftSymmetry • T.1).reindex (Equiv.addRight 1) := by
    rw [hT]
    exact puncturedTorus_eq_map
  obtain ⟨J, hJ, -⟩ := exists_transport hħ hWθ h2 (fun A => h4 shiftSymmetry (fun _ => rfl) A) hT'
  set u := (ContinuousLinearMap.id ℂ (V T)) ∘L J.toLinearIsometry.toContinuousLinearMap with hu
  have hmc : IsMappingClassIntertwiner hW T φ u :=
    ⟨T, Equiv.addRight 1, shiftSymmetry, J, _, _, hsym, hT', .refl T, hJ, rfl⟩
  have huniq : ∀ u', IsMappingClassIntertwiner hW T φ u' → ∃ z : Circle, u' = (z : ℂ) • u := by
    rintro u' ⟨T', σ, Φ, J', R, l, hΦ, hT'', hR, hJ', rfl⟩
    obtain ⟨z, hz⟩ := (hval shiftSymmetry fun _ => rfl).2 T _ J _ _ hT' (.refl T) hJ
    obtain ⟨w, hw⟩ := (hval Φ fun _ => rfl).2 T' σ J' R l hT'' hR hJ'
    have hdeck : ∀ A : ModelTriangulation torusGroup Cusp (Fin 3),
        Φ • A = shiftSymmetry • A := by
      obtain ⟨ψ, hψ, hψc⟩ := hΦ
      obtain ⟨ψ₀, hψ₀, hψ₀c⟩ := hsym
      have hq := puncturedTorus.isQuotientCoveringMap
      have := hq.toContinuousConstSMul
      obtain ⟨e₀⟩ : Nonempty (ModelCover torusGroup Cusp (Fin 3)) := PathConnectedSpace.nonempty
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1
        (hq.apply_eq_iff_mem_orbit.1 ((hψ e₀).trans (hψ₀ e₀).symm))
      have hlift : (fun e => g • ψ₀ e) = ψ :=
        hq.isCoveringMap.eq_of_comp_eq ((continuous_const_smul g).comp ψ₀.continuous)
          ψ.continuous (funext fun e => by
            simp only [Function.comp_apply, hψ, ← hψ₀]
            exact hq.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩) e₀ hg
      intro A
      have hΦg : Φ = (smulPerm g : orderNormalizer torusGroup Cusp) * shiftSymmetry :=
        Subtype.ext <| Equiv.ext fun c => by
          change (Φ : Equiv.Perm Cusp) c = g • (shiftSymmetry : Equiv.Perm Cusp) c
          by_contra hne
          have hd := puncturedTorus.disjoint_cusp _ _ hne
          rw [← hψc, ← puncturedTorus.map_smul_cusp, ← hψ₀c, Filter.map_map, ← hlift] at hd
          rw [show ((fun e => g • e) ∘ ⇑ψ₀) = fun e => g • ψ₀ e from rfl, disjoint_self] at hd
          have := puncturedTorus.cusp_neBot c
          exact Filter.map_neBot.ne hd
      rw [hΦg, mul_smul, IdealTriangulation.smulPerm_smul]
    obtain ⟨v, hv⟩ := heq Φ shiftSymmetry (fun _ => rfl) (fun _ => rfl) hdeck
    refine ⟨w⁻¹ * (v * z), ContinuousLinearMap.ext fun x => ?_⟩
    have e : (w : ℂ) • R (J' x) = ((v : ℂ) * z) • u x := by
      rw [← hw, hv, hz, smul_smul]
      rfl
    show R (J' x) = ((w⁻¹ * (v * z) : Circle) : ℂ) • u x
    rw [Circle.coe_mul, Circle.coe_mul, mul_smul, ← e, smul_smul, ← Circle.coe_mul,
      inv_mul_cancel, Circle.coe_one, one_smul]
  refine ⟨φ, shiftSymmetry, hsym, fun _ => rfl, ⟨u, hmc, hJ, huniq⟩, fun u' hu' hrev => ?_⟩
  obtain ⟨z, rfl⟩ := huniq u' hu'
  -- then the groups of two different generators would be equal
  have key : ∀ t : ℝ, W T (t • Pi.single 0 1) = W T (t • Pi.single 2 1) := fun t => by
    refine ContinuousLinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := J.surjective y
    have e := hrev 1 t x
    simp only [smul_apply, map_smul] at e
    have e' := smul_right_injective _ (Circle.coe_ne_zero z) e
    exact (hJ 0 t x).symm.trans e'
  have hweyl := (hWθ T).weyl
  have := (hWθ T).nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : V T)
  have hω : ∀ s : ℝ, Complex.exp ((-xForm ħ T.1.signedAdjacency (fun _ => 1)
      (s • Pi.single 0 1) (Pi.single 1 1) : ℝ) * Complex.I) = Complex.exp ((-xForm ħ
        T.1.signedAdjacency (fun _ => 1) (s • Pi.single 2 1) (Pi.single 1 1) : ℝ) * Complex.I) :=
    fun s => by
      have e1 := DFunLike.congr_fun (hweyl.mul_comm_smul (s • Pi.single 0 1) (Pi.single 1 1)) x
      have e2 := DFunLike.congr_fun (hweyl.mul_comm_smul (s • Pi.single 2 1) (Pi.single 1 1)) x
      rw [← key s] at e2
      have e := e1.symm.trans e2
      simp only [smul_apply, mul_apply_eq_comp] at e
      refine smul_left_injective ℂ (fun h => hx (norm_eq_zero.1 ?_)) e
      rw [← hweyl.norm_map (s • Pi.single 0 1) x, ← hweyl.norm_map (Pi.single 1 1), h, norm_zero]
  have hσ : ∀ i j, T.1.signedAdjacency i j =
      if i = j + 1 then 2 else if j = i + 1 then -2 else 0 := fun i j => by
    rw [hT, hnd.signedAdjacency_apply, adjacency_puncturedTorus]
  have e := hω (1 / (8 * ħ))
  simp [xForm_one_apply, hσ, Fin.sum_univ_three, Pi.single_apply] at e
  rw [Complex.exp_eq_exp_iff_exists_int] at e
  obtain ⟨n, hn⟩ := e
  have hn' := congrArg Complex.im hn
  simp at hn'
  field_simp at hn'
  have h2n : (2 * n : ℤ) = 1 := by
    have : ((2 * n : ℤ) : ℝ) = 1 := by
      push_cast
      linarith
    exact_mod_cast this
  omega

end FareySet.Modular

end
