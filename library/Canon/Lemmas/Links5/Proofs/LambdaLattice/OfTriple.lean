import Canon.Lemmas.Links5.Proofs.LambdaLattice.PowerModel
import Canon.Lemmas.Links5.Proofs.LambdaLattice.UnitaryAction
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The maps of a λ-lattice that is the lattice of a triple
-/

universe v u

namespace Links5

open TensorCat CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory
open Canon (tensorPow tensorPowSuccIso)
open Canon.Subfactor.StandardLambdaLattice (evalLast insertLast mulFirst)

/-- A self-adjoint endomorphism that is a projection onto a multiple `i` of an isometry is
`t⁻¹ i† i`. -/
theorem eq_inv_smul_dagger_comp {D : Type*} [Category* D] [Preadditive D] [Linear ℂ D]
    [DaggerCategory D] {Y Z : D} {i : Y ⟶ Z} {t : ℂ} (ht : t ≠ 0) (hi : i ≫ dagger i = t • 𝟙 Y)
    {p : Z ⟶ Z} (hp : dagger p = p) (h : i ≫ p = i) {f : Z ⟶ Y} (hf : f ≫ i = p) :
    p = t⁻¹ • (dagger i ≫ i) := by
  have h1 : t • dagger f = i := by
    rw [← Category.id_comp (dagger f), ← Linear.smul_comp, ← hi, Category.assoc, ← dagger_comp, hf,
      hp, h]
  rw [← hp, ← hf, dagger_comp]
  nth_rw 3 [← h1]
  rw [Linear.comp_smul, smul_smul, inv_mul_cancel₀ ht, one_smul]

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M]
  [MonoidalLeftAction C M] [DaggerCategory M] {U : Canon.UnitaryModuleStructure C M}

/-- The rebracketing of tensor powers is unitary. -/
theorem HasDaggers.dagger_tensorPowSuccIso_hom (hU : HasDaggers U) (A : C) (n : ℕ) :
    dagger (tensorPowSuccIso A n).hom = (tensorPowSuccIso A n).inv := by
  induction n with
  | zero =>
    change dagger ((λ_ A).hom ≫ (ρ_ A).inv) = (ρ_ A).hom ≫ (λ_ A).inv
    rw [dagger_comp, hU.dagger_leftUnitor_hom,
      dagger_inv_of_dagger_hom _ (hU.dagger_rightUnitor_hom A)]
  | succ n ih =>
    change dagger ((α_ A (tensorPow A n) A).hom ≫ A ◁ (tensorPowSuccIso A n).hom) =
      A ◁ (tensorPowSuccIso A n).inv ≫ (α_ A (tensorPow A n) A).inv
    rw [dagger_comp, hU.dagger_whiskerLeft, ih, hU.dagger_associator_hom]

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C] {X : M} {A : C}
  {e : ((actionRight C X).op ⋙ yoneda.obj X).RepresentableBy A}

/-- The squared norm of the insertion of the unit is the same after every tensor power. -/
theorem HasDaggers.insertLast_comp_dagger (hU : HasDaggers U) {t : ℂ}
    (ht : insertLast e 0 ≫ dagger (insertLast e 0) = t • 𝟙 (tensorPow A 0)) (n : ℕ) :
    insertLast e n ≫ dagger (insertLast e n) = t • 𝟙 (tensorPow A n) := by
  obtain ⟨i, hi⟩ : ∃ i : 𝟙_ C ⟶ A, ∀ n, insertLast e n =
    (ρ_ (tensorPow A n)).inv ≫ tensorPow A n ◁ i ≫ (tensorPowSuccIso A n).hom := ⟨_, fun _ => rfl⟩
  have h1 : ∀ n, insertLast e n ≫ dagger (insertLast e n) =
      (ρ_ (tensorPow A n)).inv ≫ tensorPow A n ◁ (i ≫ dagger i) ≫ (ρ_ (tensorPow A n)).hom := by
    intro n
    rw [hi, dagger_comp, dagger_comp, hU.dagger_whiskerLeft, hU.dagger_tensorPowSuccIso_hom,
      dagger_inv_of_dagger_hom _ (hU.dagger_rightUnitor_hom _), whiskerLeft_comp]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have h2 : i ≫ dagger i = t • 𝟙 (𝟙_ C) := by
    rw [h1 0] at ht
    change (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (i ≫ dagger i) ≫ (ρ_ (𝟙_ C)).hom = t • 𝟙 (𝟙_ C) at ht
    rwa [← unitors_equal, ← unitors_inv_equal, leftUnitor_naturality, Iso.inv_hom_id_assoc] at ht
  rw [h1, h2, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, Iso.inv_hom_id]

/-- The maps from the endomorphisms of `A^⊗n` and `A^⊗n ⊙ X` to a λ-lattice that is the lattice of
the triple in the other part of the library. -/
theorem exists_isPowerModel [ActionLinear ℂ C M] (hU : HasDaggers U) {𝔄 : Type} [Ring 𝔄]
    [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄} {hL : L.IsStandard}
    (h : (L.toOther hL).IsLatticeOfTripleVia U e) :
    ∃ (t c : ℂ) (ψ : ∀ n, End (tensorPow A n) →ₐ[ℂ] 𝔄)
      (ψ' : ∀ n, End (tensorPow A n ⊙ₗ X) →ₐ[ℂ] 𝔄), IsPowerModel L U e t c ψ ψ' := by
  obtain ⟨g, g', hstar, hstar', hact, hwhisk, h5, h6, h7, -⟩ := h
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ∀ n, End (tensorPow A n) →ₐ[ℂ] 𝔄, ∀ n f, ψ n f = ((g n).symm f : 𝔄) :=
    ⟨fun n => (L.alg 0 (2 * n)).toSubalgebra.val.comp (g n).symm.toAlgHom, fun _ _ => rfl⟩
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : ∀ n, End (tensorPow A n ⊙ₗ X) →ₐ[ℂ] 𝔄,
      ∀ n f, ψ' n f = ((g' n).symm f : 𝔄) :=
    ⟨fun n => (L.alg 0 (2 * n + 1)).toSubalgebra.val.comp (g' n).symm.toAlgHom, fun _ _ => rfl⟩
  have hg : ∀ n x, ψ n (g n x) = x := fun n x => by rw [hψ, AlgEquiv.symm_apply_apply]
  have hg' : ∀ n x, ψ' n (g' n x) = x := fun n x => by rw [hψ', AlgEquiv.symm_apply_apply]
  obtain ⟨t, ht⟩ : ∃ t : ℂ, insertLast e 0 ≫ dagger (insertLast e 0) = t • 𝟙 (tensorPow A 0) := by
    have h1 := h7 ((g 0).symm (insertLast e 0 ≫ dagger (insertLast e 0)))
    rw [AlgEquiv.apply_symm_apply] at h1
    exact ⟨_, h1⟩
  have hins := hU.insertLast_comp_dagger ht
  have hlam : ((L.modulus⁻¹ ^ 2 : ℝ) : ℂ) = ((L.modulus : ℂ) ^ 2)⁻¹ := by
    push_cast
    rw [inv_pow]
  have hev : ∀ n, (((L.modulus : ℂ) ^ 2)⁻¹ * t) • (dagger (evalLast e n) ≫ evalLast e n) =
      𝟙 (tensorPow A n ⊙ₗ X) := by
    intro n
    have h1 := (h6 n).1
    change ((L.modulus⁻¹ ^ 2 : ℝ) : ℂ) • (U.moduleDagger (evalLast e n) ≫ evalLast e n ≫
      (insertLast e n ≫ U.dagger (insertLast e n)) ⊵ₗ X) = 𝟙 (tensorPow A n ⊙ₗ X) at h1
    rwa [hU.dagger_eq, hU.moduleDagger_eq, hins, ActionLinear.smul_actionHomLeft, id_actionHomLeft,
      Linear.comp_smul, Category.comp_id, Linear.comp_smul, smul_smul, hlam] at h1
  have ht0 : t ≠ 0 := by
    rintro rfl
    have h1 := hev 0
    rw [mul_zero, zero_smul] at h1
    have h2 : ψ' 0 1 = ψ' 0 0 := congrArg (ψ' 0) h1.symm
    rw [map_one, map_zero] at h2
    exact LambdaLattice.one_ne_zero_of_lambdaLattice L h2
  have hd : (L.modulus : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 L.modulus_pos.ne')
  obtain ⟨c, hc⟩ : ∃ c : ℂ, t * c = (L.modulus : ℂ) ^ 2 :=
    ⟨t⁻¹ * (L.modulus : ℂ) ^ 2, mul_inv_cancel_left₀ ht0 _⟩
  have hc0 : c ≠ 0 := right_ne_zero_of_mul (hc ▸ hd)
  have hev' : ∀ n, dagger (evalLast e n) ≫ evalLast e n = c • 𝟙 (tensorPow A n ⊙ₗ X) := by
    intro n
    rw [← hev n, smul_smul, ← hc, mul_inv, mul_comm t⁻¹, mul_assoc, inv_mul_cancel₀ ht0, mul_one,
      mul_inv_cancel₀ hc0, one_smul]
  refine ⟨t, c, ψ, ψ', ?_⟩
  exact {
    injective := fun n => by
      intro f f' hf
      rw [hψ, hψ] at hf
      exact (g n).symm.injective (Subtype.ext hf)
    injective' := fun n => by
      intro f f' hf
      rw [hψ', hψ'] at hf
      exact (g' n).symm.injective (Subtype.ext hf)
    map_dagger := fun n f => by
      obtain ⟨x, rfl⟩ := (g n).surjective f
      rw [hg, ← hstar, hg]
      rfl
    map_dagger' := fun n f => by
      obtain ⟨x, rfl⟩ := (g' n).surjective f
      rw [hg', ← hstar', hg']
      rfl
    map_action := fun n f => by
      obtain ⟨x, rfl⟩ := (g n).surjective f
      rw [hg, ← hact, hg']
      rfl
    map_whiskerRight := fun n f => by
      obtain ⟨x, rfl⟩ := (g n).surjective f
      rw [hg, ← hwhisk, hg]
      rfl
    exists_map := fun n f => by
      obtain ⟨y, rfl⟩ := (g' n).surjective f
      refine ⟨_, ?_, (h5 n).2.1 y⟩
      rw [hg, hg']
      rfl
    mem_alg_zero := fun n x =>
      ⟨fun hx => ⟨g n ⟨x, hx⟩, hg n _⟩, fun ⟨f, hf⟩ => by rw [← hf, hψ]; exact Subtype.property _⟩
    mem_alg_zero' := fun n x =>
      ⟨fun hx => ⟨g' n ⟨x, hx⟩, hg' n _⟩,
        fun ⟨f, hf⟩ => by rw [← hf, hψ']; exact Subtype.property _⟩
    mem_alg_one := fun n f => by
      obtain ⟨x, rfl⟩ := (g (n + 1)).surjective f
      rw [hg]
      exact (h5 n).1 x
    mem_alg_add_two := fun i n x => by
      have h1 := (h6 n).2.2.2.2 i
      constructor
      · intro hx
        obtain ⟨y, hy, hxy⟩ := (h1 ⟨x, L.alg_mono _ _ _ _ (Nat.zero_le _) le_rfl hx⟩).1 hx
        refine ⟨g n y, by rw [hg]; exact hy, ?_⟩
        exact (congrArg (ψ (n + 1)) hxy.symm).trans (hg (n + 1) _)
      · rintro ⟨f, hf, rfl⟩
        obtain ⟨y, rfl⟩ := (g n).surjective f
        rw [hg] at hf
        obtain ⟨x, hx⟩ := (g (n + 1)).surjective
          (A ◁ (g n y : tensorPow A n ⟶ tensorPow A n))
        have h2 := (h1 x).2 ⟨y, hf, hx⟩
        rwa [← hg (n + 1) x, hx] at h2
    e_odd := fun n => by
      have hp := L.e_isStarProjection (2 * n + 1) (by omega)
      have hp' : L.e (2 * n + 1) ∈ L.alg 0 (2 * (n + 1)) :=
        L.alg_mono _ _ _ _ (Nat.zero_le _) le_rfl (L.e_mem (2 * n + 1) (by omega))
      obtain ⟨h1, f, hf⟩ := (h5 n).2.2.1 ⟨L.e (2 * n + 1), hp'⟩ rfl
      have h2 := hstar (n + 1) ⟨L.e (2 * n + 1), hp'⟩
      rw [hU.dagger_eq] at h2
      have h3 : star (⟨L.e (2 * n + 1), hp'⟩ : L.alg 0 (2 * (n + 1))) = ⟨L.e (2 * n + 1), hp'⟩ :=
        Subtype.ext hp.isSelfAdjoint.star_eq
      have h4 := eq_inv_smul_dagger_comp ht0 (hins n) (h2.symm.trans (congrArg (g (n + 1)) h3))
        h1 hf
      rw [hU.dagger_eq, ← map_smul]
      exact (hg (n + 1) ⟨L.e (2 * n + 1), hp'⟩).symm.trans (congrArg (ψ (n + 1)) h4)
    e_even := fun n => by
      have hp := L.e_isStarProjection (2 * n + 2) (by omega)
      have hp' : L.e (2 * n + 2) ∈ L.alg 0 (2 * (n + 1) + 1) :=
        L.alg_mono _ _ _ _ (Nat.zero_le _) le_rfl (L.e_mem (2 * n + 2) (by omega))
      obtain ⟨h1, f, hf⟩ := (h5 n).2.2.2 ⟨L.e (2 * n + 2), hp'⟩ rfl
      have h2 := hstar' (n + 1) ⟨L.e (2 * n + 2), hp'⟩
      rw [hU.moduleDagger_eq] at h2
      have h3 : star (⟨L.e (2 * n + 2), hp'⟩ : L.alg 0 (2 * (n + 1) + 1)) =
          ⟨L.e (2 * n + 2), hp'⟩ := Subtype.ext hp.isSelfAdjoint.star_eq
      have h4 := h2.symm.trans (congrArg (g' (n + 1)) h3)
      have h5 := eq_inv_smul_dagger_comp (i := dagger (evalLast e n)) hc0
        (by rw [dagger_dagger, hev']) h4 (by
          have h6 := congrArg dagger h1
          rwa [dagger_comp, h4] at h6) (f := dagger f) (by rw [← dagger_comp, hf, h4])
      rw [dagger_dagger] at h5
      rw [hU.moduleDagger_eq, ← map_smul]
      exact (hg' (n + 1) ⟨L.e (2 * n + 2), hp'⟩).symm.trans (congrArg (ψ' (n + 1)) h5)
    insertLast_comp := fun n => by rw [hU.dagger_eq, hins]
    comp_evalLast := fun n => by rw [hU.moduleDagger_eq, hev']
    mul_eq := hc }

end Links5
