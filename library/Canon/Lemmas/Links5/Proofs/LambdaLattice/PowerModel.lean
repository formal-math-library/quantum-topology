import Canon.Bridge.Proofs.Subfactor.Lattice
import Canon.Other.Proofs.Subfactor.FusionTriple
import Canon.TensorCat.ModuleCategory

/-!
# λ-lattices of tensor powers
-/

universe v u

namespace Links5

open TensorCat CategoryTheory MonoidalCategory MonoidalLeftAction
open Canon (tensorPow tensorPowSuccIso)
open Canon.Subfactor.StandardLambdaLattice (evalLast insertLast mulFirst)

/-- The insertion of the unit as last factor is natural. -/
theorem insertLast_naturality {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u}
    [Category.{v} M] [MonoidalLeftAction C M] {X : M} {A : C}
    (e : ((actionRight C X).op ⋙ yoneda.obj X).RepresentableBy A) (n : ℕ)
    (f : tensorPow A n ⟶ tensorPow A n) : insertLast e n ≫
      (tensorPowSuccIso A n).inv ≫ f ▷ A ≫ (tensorPowSuccIso A n).hom = f ≫ insertLast e n := by
  simp only [insertLast, Category.assoc, Iso.hom_inv_id_assoc]
  rw [whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]

section Lattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- Membership of an element of `A 0 j` in a lower row does not depend on the column. -/
theorem mem_alg_iff_mem_alg_succ {i j : ℕ} {x : 𝔄} (hx : x ∈ L.alg 0 j) :
    x ∈ L.alg i j ↔ x ∈ L.alg i (j + 1) := by
  refine ⟨fun h => L.alg_mono _ _ _ _ le_rfl (Nat.le_succ j) h, fun h => ?_⟩
  rcases Nat.lt_or_ge j i with hij | hij
  · rw [L.alg_eq_bot i (j + 1) hij] at h
    rwa [L.alg_eq_bot i j hij.le]
  · have h1 := L.cond_cond 0 j i (j + 1) (Nat.zero_le i) hij (Nat.le_succ j) x
    rw [L.cond_of_mem h, L.cond_of_mem hx] at h1
    rw [h1]
    exact L.cond_mem i j x

end Lattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]
  {X : M} {A : C}

/-- Maps `ψ n` and `ψ' n` from the endomorphisms of `A^⊗n` and of `A^⊗n ⊙ X` to the union of a
λ-lattice that make it the lattice of the internal endomorphism object `A` of `X`, whose unit and
evaluation have the squared norms `t` and `c`. -/
structure IsPowerModel (L : LambdaLattice 𝔄) (U : Canon.UnitaryModuleStructure C M)
    (e : ((actionRight C X).op ⋙ yoneda.obj X).RepresentableBy A) (t c : ℂ)
    (ψ : ∀ n, End (tensorPow A n) →ₐ[ℂ] 𝔄) (ψ' : ∀ n, End (tensorPow A n ⊙ₗ X) →ₐ[ℂ] 𝔄) :
    Prop where
  injective (n : ℕ) : Function.Injective (ψ n)
  injective' (n : ℕ) : Function.Injective (ψ' n)
  map_dagger (n : ℕ) (f : tensorPow A n ⟶ tensorPow A n) : ψ n (U.dagger f) = star (ψ n f)
  map_dagger' (n : ℕ) (f : tensorPow A n ⊙ₗ X ⟶ tensorPow A n ⊙ₗ X) :
    ψ' n (U.moduleDagger f) = star (ψ' n f)
  map_action (n : ℕ) (f : tensorPow A n ⟶ tensorPow A n) : ψ' n (f ⊵ₗ X) = ψ n f
  map_whiskerRight (n : ℕ) (f : tensorPow A n ⟶ tensorPow A n) :
    ψ (n + 1) ((tensorPowSuccIso A n).inv ≫ f ▷ A ≫ (tensorPowSuccIso A n).hom) = ψ n f
  exists_map (n : ℕ) (f : tensorPow A n ⊙ₗ X ⟶ tensorPow A n ⊙ₗ X) :
    ∃ g : tensorPow A (n + 1) ⟶ tensorPow A (n + 1), ψ (n + 1) g = ψ' n f ∧
      g ⊵ₗ X ≫ evalLast e n = evalLast e n ≫ f
  mem_alg_zero (n : ℕ) (x : 𝔄) : x ∈ L.alg 0 (2 * n) ↔ ∃ f, ψ n f = x
  mem_alg_zero' (n : ℕ) (x : 𝔄) : x ∈ L.alg 0 (2 * n + 1) ↔ ∃ f, ψ' n f = x
  mem_alg_one (n : ℕ) (f : tensorPow A (n + 1) ⟶ tensorPow A (n + 1)) :
    ψ (n + 1) f ∈ L.alg 1 (2 * n + 2) ↔ A ◁ f ≫ mulFirst e n = mulFirst e n ≫ f
  mem_alg_add_two (i n : ℕ) (x : 𝔄) : x ∈ L.alg (i + 2) (2 * n + 2) ↔
    ∃ f : tensorPow A n ⟶ tensorPow A n, ψ n f ∈ L.alg i (2 * n) ∧ ψ (n + 1) (A ◁ f) = x
  e_odd (n : ℕ) : L.e (2 * n + 1) = t⁻¹ •
    ψ (n + 1) (U.dagger (insertLast e n) ≫ insertLast e n)
  e_even (n : ℕ) : L.e (2 * n + 2) = c⁻¹ •
    ψ' (n + 1) (evalLast e n ≫ U.moduleDagger (evalLast e n))
  insertLast_comp (n : ℕ) : insertLast e n ≫ U.dagger (insertLast e n) = t • 𝟙 (tensorPow A n)
  comp_evalLast (n : ℕ) : U.moduleDagger (evalLast e n) ≫ evalLast e n =
    c • 𝟙 (tensorPow A n ⊙ₗ X)
  mul_eq : t * c = (L.modulus : ℂ) ^ 2

/-- An injective map of algebras onto a star-subalgebra, inverted. -/
theorem exists_algEquiv_of_mem_iff {E : Type*} [Ring E] [Algebra ℂ E] (ψ : E →ₐ[ℂ] 𝔄)
    (hψ : Function.Injective ψ) {S : StarSubalgebra ℂ 𝔄} (hS : ∀ x, x ∈ S ↔ ∃ f, ψ f = x) :
    ∃ g : S ≃ₐ[ℂ] E, ∀ x, ψ (g x) = x := by
  have hb : Function.Bijective (ψ.codRestrict S.toSubalgebra fun f => (hS _).2 ⟨f, rfl⟩) := by
    refine ⟨fun f f' h => hψ (congrArg Subtype.val h), fun x => ?_⟩
    obtain ⟨f, hf⟩ := (hS x).1 x.2
    exact ⟨f, Subtype.ext hf⟩
  exact ⟨(AlgEquiv.ofBijective _ hb).symm, fun x =>
    congrArg Subtype.val ((AlgEquiv.ofBijective _ hb).apply_symm_apply x)⟩

namespace IsPowerModel

variable {L : LambdaLattice 𝔄} {U : Canon.UnitaryModuleStructure C M}
  {e : ((actionRight C X).op ⋙ yoneda.obj X).RepresentableBy A} {t c : ℂ}
  {ψ : ∀ n, End (tensorPow A n) →ₐ[ℂ] 𝔄} {ψ' : ∀ n, End (tensorPow A n ⊙ₗ X) →ₐ[ℂ] 𝔄}
  (h : IsPowerModel L U e t c ψ ψ')

include h

theorem ne_zero : t ≠ 0 ∧ c ≠ 0 :=
  mul_ne_zero_iff.1 (h.mul_eq ▸ pow_ne_zero 2 (Complex.ofReal_ne_zero.2 L.modulus_pos.ne'))

/-- The partial trace by the evaluation is a multiple of the conditional expectation. -/
theorem comp_evalLast_eq (n : ℕ) (g : tensorPow A (n + 1) ⟶ tensorPow A (n + 1))
    (f : tensorPow A n ⊙ₗ X ⟶ tensorPow A n ⊙ₗ X)
    (hf : ψ' n f = L.cond 0 (2 * n + 1) (ψ (n + 1) g)) :
    U.moduleDagger (evalLast e n) ≫ g ⊵ₗ X ≫ evalLast e n = c • f := by
  have hd : c ≠ 0 := h.ne_zero.2
  obtain ⟨k, hk, hk'⟩ := h.exists_map n f
  have h1 := L.e_mul_mul_e 0 (2 * n + 2) (by omega) (ψ (n + 1) g)
    ((h.mem_alg_zero (n + 1) _).2 ⟨g, rfl⟩)
  have h2 := L.e_mul_comm_of_mem (k := 2 * n + 2) le_rfl (L.cond_mem 0 (2 * n + 1) (ψ (n + 1) g))
  have h3 : L.e (2 * n + 2) * ψ (n + 1) g * L.e (2 * n + 2) = L.e (2 * n + 2) * ψ (n + 1) k := by
    rw [hk, hf, h2]
    exact h1
  set P : tensorPow A (n + 1) ⊙ₗ X ⟶ tensorPow A (n + 1) ⊙ₗ X :=
    c⁻¹ • (evalLast e n ≫ U.moduleDagger (evalLast e n)) with hP
  have he : L.e (2 * n + 2) = ψ' (n + 1) P := (h.e_even n).trans (map_smul (ψ' (n + 1)) _ _).symm
  have h4 : ∀ p x y : End (tensorPow A (n + 1) ⊙ₗ X), ψ' (n + 1) p * ψ' (n + 1) x * ψ' (n + 1) p =
      ψ' (n + 1) p * ψ' (n + 1) y → p * x * p = p * y := fun p x y hxy =>
    h.injective' (n + 1) (by simpa only [map_mul] using hxy)
  have h5 : P ≫ g ⊵ₗ X ≫ P = k ⊵ₗ X ≫ P :=
    h4 P (g ⊵ₗ X) (k ⊵ₗ X) (by rwa [h.map_action, h.map_action, ← he])
  have h6 := congrArg (fun z => U.moduleDagger (evalLast e n) ≫ z ≫ evalLast e n) h5
  simp only [hP, Linear.smul_comp, Linear.comp_smul, Category.assoc, h.comp_evalLast,
    reassoc_of% (h.comp_evalLast n), reassoc_of% hk', Category.comp_id, Category.id_comp,
    smul_smul, inv_mul_cancel₀ hd, one_smul] at h6
  rwa [show c⁻¹ * c⁻¹ * c * c = 1 by field_simp, one_smul] at h6

/-- The partial trace by the unit is a multiple of the conditional expectation. -/
theorem insertLast_comp_eq (n : ℕ) (g : tensorPow A (n + 1) ⟶ tensorPow A (n + 1))
    (hg : ψ (n + 1) g ∈ L.alg 0 (2 * n + 1)) (f : tensorPow A n ⟶ tensorPow A n)
    (hf : ψ n f = L.cond 0 (2 * n) (ψ (n + 1) g)) :
    insertLast e n ≫ g ≫ U.dagger (insertLast e n) = t • f := by
  have hd : t ≠ 0 := h.ne_zero.1
  have h1 := L.e_mul_mul_e 0 (2 * n + 1) (by omega) (ψ (n + 1) g) hg
  set k := (tensorPowSuccIso A n).inv ≫ f ▷ A ≫ (tensorPowSuccIso A n).hom with hk
  have h3 : L.e (2 * n + 1) * ψ (n + 1) g * L.e (2 * n + 1) = ψ (n + 1) k * L.e (2 * n + 1) := by
    rw [hk, h.map_whiskerRight, hf]
    exact h1
  set P : tensorPow A (n + 1) ⟶ tensorPow A (n + 1) :=
    t⁻¹ • (U.dagger (insertLast e n) ≫ insertLast e n) with hP
  have he : L.e (2 * n + 1) = ψ (n + 1) P := (h.e_odd n).trans (map_smul (ψ (n + 1)) _ _).symm
  have h4 : ∀ p x y : End (tensorPow A (n + 1)), ψ (n + 1) p * ψ (n + 1) x * ψ (n + 1) p =
      ψ (n + 1) y * ψ (n + 1) p → p * x * p = y * p := fun p x y hxy =>
    h.injective (n + 1) (by simpa only [map_mul] using hxy)
  have h5 : P ≫ g ≫ P = P ≫ k := h4 P g k (by rwa [← he])
  have h6 := congrArg (fun z => insertLast e n ≫ z ≫ U.dagger (insertLast e n)) h5
  simp only [hP, Linear.smul_comp, Linear.comp_smul, Category.assoc, h.insertLast_comp,
    reassoc_of% (h.insertLast_comp n), hk, reassoc_of% (insertLast_naturality e n f),
    Category.comp_id, Category.id_comp, smul_smul, inv_mul_cancel₀ hd, one_smul] at h6
  rwa [show t⁻¹ * t⁻¹ * t * t = 1 by field_simp, one_smul] at h6

end IsPowerModel

/-- A λ-lattice with maps from the endomorphisms of `A^⊗n` and `A^⊗n ⊙ X` as above is the lattice of
the triple, in the other part of the library. -/
theorem IsPowerModel.isLatticeOfTripleVia {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] [ActionLinear ℂ C M] {L : LambdaLattice 𝔄} (hL : L.IsStandard)
    {U : Canon.UnitaryModuleStructure C M}
    {e : ((actionRight C X).op ⋙ yoneda.obj X).RepresentableBy A} {t c : ℂ}
    {ψ : ∀ n, End (tensorPow A n) →ₐ[ℂ] 𝔄} {ψ' : ∀ n, End (tensorPow A n ⊙ₗ X) →ₐ[ℂ] 𝔄}
    (h : IsPowerModel L U e t c ψ ψ') : (L.toOther hL).IsLatticeOfTripleVia U e := by
  choose g hg using fun n => exists_algEquiv_of_mem_iff (ψ n) (h.injective n) (h.mem_alg_zero n)
  choose g' hg' using fun n =>
    exists_algEquiv_of_mem_iff (ψ' n) (h.injective' n) (h.mem_alg_zero' n)
  obtain ⟨ht, hc⟩ := h.ne_zero
  refine ⟨g, g', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n x
    refine h.injective n ?_
    rw [h.map_dagger]
    exact (hg n (star x)).trans (congrArg star (hg n x)).symm
  · intro n x
    refine h.injective' n ?_
    rw [h.map_dagger']
    exact (hg' n (star x)).trans (congrArg star (hg' n x)).symm
  · intro n x
    refine h.injective' n ?_
    rw [h.map_action]
    exact (hg' n _).trans (hg n x).symm
  · intro n x
    refine h.injective (n + 1) ?_
    rw [h.map_whiskerRight]
    exact (hg (n + 1) _).trans (hg n x).symm
  · intro n
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x
      have h1 := h.mem_alg_one n (g (n + 1) x)
      rwa [hg (n + 1) x] at h1
    · intro y
      obtain ⟨f, hf, hf'⟩ := h.exists_map n (g' n y)
      have h1 : ψ (n + 1) (g (n + 1) (StarSubalgebra.inclusion
          (L.alg_mono _ _ _ _ le_rfl (Nat.le_succ (2 * n + 1))) y)) = ψ (n + 1) f :=
        (hg (n + 1) _).trans ((hg' n y).symm.trans hf.symm)
      rw [← h.injective (n + 1) h1] at hf'
      exact hf'
    · intro p hp
      have h1 : (g (n + 1) p : tensorPow A (n + 1) ⟶ tensorPow A (n + 1)) =
          t⁻¹ • (U.dagger (insertLast e n) ≫ insertLast e n) := by
        refine h.injective (n + 1) ((hg (n + 1) p).trans (hp.trans ((h.e_odd n).trans ?_)))
        exact (map_smul (ψ (n + 1)) _ _).symm
      rw [h1]
      refine ⟨?_, t⁻¹ • U.dagger (insertLast e n), Linear.smul_comp _ _ _ _ _ _⟩
      rw [Linear.comp_smul, reassoc_of% (h.insertLast_comp n), Linear.smul_comp, smul_smul,
        inv_mul_cancel₀ ht, one_smul, Category.id_comp]
    · intro p hp
      have h1 : (g' (n + 1) p : tensorPow A (n + 1) ⊙ₗ X ⟶ tensorPow A (n + 1) ⊙ₗ X) =
          c⁻¹ • (evalLast e n ≫ U.moduleDagger (evalLast e n)) := by
        refine h.injective' (n + 1) ((hg' (n + 1) p).trans (hp.trans ((h.e_even n).trans ?_)))
        exact (map_smul (ψ' (n + 1)) _ _).symm
      rw [h1]
      refine ⟨?_, c⁻¹ • U.moduleDagger (evalLast e n), Linear.comp_smul _ _ _ _ _ _⟩
      rw [Linear.smul_comp, Category.assoc, h.comp_evalLast, Linear.comp_smul, smul_smul,
        inv_mul_cancel₀ hc, one_smul, Category.comp_id]
  · intro n
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hlam : (((L.modulus⁻¹ ^ 2 : ℝ) : ℝ) : ℂ) = (t * c)⁻¹ := by
        rw [h.mul_eq]
        push_cast
        rw [inv_pow]
      change (((L.modulus⁻¹ ^ 2 : ℝ) : ℝ) : ℂ) • (U.moduleDagger (evalLast e n) ≫ evalLast e n ≫
          (insertLast e n ≫ U.dagger (insertLast e n)) ⊵ₗ X) = 𝟙 (tensorPow A n ⊙ₗ X)
      rw [h.insertLast_comp, ActionLinear.smul_actionHomLeft, id_actionHomLeft, Linear.comp_smul,
        Category.comp_id, Linear.comp_smul, h.comp_evalLast, smul_smul, smul_smul, hlam, mul_assoc,
        inv_mul_cancel₀ (mul_ne_zero ht hc), one_smul]
    · intro x y hxy
      have hy : (y : 𝔄) = L.cond 0 (2 * n + 1) x := L.eq_cond_of_isTraceExpectation hxy
      have h1 := h.comp_evalLast_eq n (g (n + 1) x) (g' n y) (by rw [hg', hg, hy])
      rw [h1, reassoc_of% (h.comp_evalLast n), Linear.smul_comp, Category.id_comp]
    · intro x y hxy
      have hy : (y : 𝔄) = L.cond 0 (2 * n) x := L.eq_cond_of_isTraceExpectation hxy
      have h1 := h.insertLast_comp_eq n (g (n + 1) (StarSubalgebra.inclusion
        (L.alg_mono _ _ _ _ le_rfl (Nat.le_succ (2 * n + 1))) x)) (by rw [hg]; exact x.2) (g n y)
        (by rw [hg, hg, hy]; rfl)
      rw [h.insertLast_comp, Linear.comp_smul, Category.comp_id]
      exact h1
    · intro i x
      exact mem_alg_iff_mem_alg_succ L x.2
    · intro i x
      refine (h.mem_alg_add_two i n x).trans ⟨?_, ?_⟩
      · rintro ⟨f, hf, hx⟩
        have hf0 : ψ n f ∈ L.alg 0 (2 * n) := (h.mem_alg_zero n _).2 ⟨f, rfl⟩
        refine ⟨⟨ψ n f, hf0⟩, hf, ?_⟩
        have h1 : g n ⟨ψ n f, hf0⟩ = f := h.injective n (hg n _)
        rw [h1]
        exact h.injective (n + 1) ((hg (n + 1) x).trans hx.symm)
      · rintro ⟨y, hy, hxy⟩
        refine ⟨g n y, by rw [hg]; exact hy, ?_⟩
        rw [← hg (n + 1) x]
        exact congrArg (ψ (n + 1)) hxy.symm
  · intro x
    have hx : (x : 𝔄) ∈ (⊥ : StarSubalgebra ℂ 𝔄) := L.alg_eq_bot 0 0 le_rfl ▸ x.2
    obtain ⟨z, hz⟩ := StarSubalgebra.mem_bot.1 hx
    have htr : L.tr x = z := by rw [← hz, L.tr_algebraMap]
    refine h.injective 0 ((hg 0 x).trans ?_)
    change (x : 𝔄) = ψ 0 (L.tr x • 1)
    rw [htr, map_smul, map_one, ← hz, Algebra.algebraMap_eq_smul_one]
  · intro n
    refine ⟨?_, ?_⟩
    · intro x y hxy
      obtain ⟨f, hf⟩ := (h.mem_alg_zero' n _).1 (L.cond_mem 0 (2 * n + 1) (x : 𝔄))
      have h1 := h.comp_evalLast_eq n (g (n + 1) x) f (by rw [hg, hf])
      rw [h1, reassoc_of% (h.comp_evalLast n), Linear.smul_comp, Category.id_comp] at hxy
      have h2 : f = g' n y := smul_right_injective _ hc hxy
      have h3 : (y : 𝔄) = L.cond 0 (2 * n + 1) x := by rw [← hg' n y, ← h2, hf]
      change L.tr x = L.tr y
      rw [h3, L.tr_cond]
    · intro x y hxy
      obtain ⟨f, hf⟩ := (h.mem_alg_zero n _).1 (L.cond_mem 0 (2 * n) (x : 𝔄))
      have h1 := h.insertLast_comp_eq n (g (n + 1) (StarSubalgebra.inclusion
        (L.alg_mono _ _ _ _ le_rfl (Nat.le_succ (2 * n + 1))) x)) (by rw [hg]; exact x.2) f
        (by rw [hg, hf]; rfl)
      rw [h.insertLast_comp, Linear.comp_smul, Category.comp_id] at hxy
      have h2 : f = g n y := smul_right_injective _ ht (h1.symm.trans hxy)
      have h3 : (y : 𝔄) = L.cond 0 (2 * n) x := by rw [← hg n y, ← h2, hf]
      change L.tr x = L.tr y
      rw [h3, L.tr_cond]

end Links5
