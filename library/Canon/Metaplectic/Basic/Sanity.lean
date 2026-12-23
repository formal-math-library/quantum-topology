import Canon.Lemmas.FusionMat.SU2Four
import Canon.Lemmas.Grothendieck.FusionRuleValues
import Canon.Lemmas.TensorCat.DoubleBraidingScalar
import Canon.Lemmas.TensorCat.HasFusionRules
import Canon.Lemmas.TensorCat.HasFusionRulesFPdim
import Canon.Lemmas.TensorCat.TwistCentralize
import Canon.Lemmas.TensorCat.VecG.Cyclic
import Canon.Lemmas.TensorCat.VecG.Pointed
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.Lemmas.TensorCat.VecG.Unitary
import Canon.Metaplectic.Basic
import Canon.Metaplectic.FusionRules.Sanity
import Canon.TensorCat.Integral

/-!
# Tests for metaplectic modular categories

* What the definition contains: the parameter is odd and greater than `1`, and the category is
  unitary modular.
* The rank of an `N`-metaplectic modular category is `(N + 7) / 2`, so the parameter `N` is
  determined by the category, and categories of rank less than `5` are not metaplectic.
* The simple objects, as the sources list them: `one` and `Z` of dimension `1`, the `Y i` of
  dimension `2`, `X 0` and `X 1` of dimension `√N` (Frobenius–Perron dimensions), with
  `Z ⊗ Z ≅ 𝟙`, `Z ⊗ Y i ≅ Y i`, and `Z` exchanging `X 0` and `X 1`.
* The Frobenius–Perron dimension of the category is `4 N`, so the category is weakly integral;
  it is integral exactly when `N` is a square, and it is not pointed.
* The objects `one`, `Z`, `Y i` are closed under tensor products and multiply as the
  irreducible characters of the dihedral group of order `2 N`.
* The braiding: `Z` centralizes `one`, `Z` and the `Y i`, its double braiding with `X 0` and
  `X 1` is `-1`, and `Z` is a boson: every twist is trivial on `Z`, and takes opposite values
  on `X 0` and `X 1`.
* The toric code, which realises the formulas for `N = 1`, is not metaplectic, and
  neither is the pointed modular category of `ℤ/25`, although it has as many simple objects as
  the parameter `43` asks for.
* An example: the modular category `SU(2)₄ = SO(3)₂`, built from the quantum `6j`-symbols on
  the matrix model, is `N`-metaplectic exactly for `N = 3`.
-/

namespace Metaplectic

universe v u

open CategoryTheory MonoidalCategory TensorCat

variable {N N' : ℕ} {hN' : Odd N} {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C]

/-- The parameter of a metaplectic modular category is greater than `1`. -/
theorem IsMetaplectic.one_lt (h : IsMetaplectic N C) : 1 < N :=
  h.1

/-- The parameter of a metaplectic modular category is odd. -/
theorem IsMetaplectic.odd (h : IsMetaplectic N C) : Odd N :=
  h.2.elim fun hN _ => hN

/-- A metaplectic modular category is a unitary modular category. -/
theorem IsMetaplectic.isUnitaryModular (h : IsMetaplectic N C) : IsUnitaryModular C :=
  h.2.elim fun _ hU => hU.1

/-- A metaplectic modular category is a unitary braided fusion category. -/
theorem IsMetaplectic.isUnitaryBraidedFusion (h : IsMetaplectic N C) :
    IsUnitaryBraidedFusion C :=
  h.isUnitaryModular.toIsUnitaryBraidedFusion

/-- The Müger centre of a metaplectic modular category is trivial. -/
theorem IsMetaplectic.hasTrivialMugerCenter (h : IsMetaplectic N C) :
    HasTrivialMugerCenter C :=
  h.isUnitaryModular.hasTrivialMugerCenter

/-- No category is `N`-metaplectic for an even `N`. -/
theorem not_isMetaplectic_of_even (hN : Even N) : ¬ IsMetaplectic N C := fun h =>
  (Nat.not_odd_iff_even.2 hN) h.odd

/-- An `N`-metaplectic modular category has `(N + 7) / 2` simple objects up to
isomorphism. -/
theorem IsMetaplectic.rank_eq (h : IsMetaplectic N C) : rank C = (N + 7) / 2 := by
  obtain ⟨hN, hodd, -, L, hL⟩ := h
  rw [← hL.card_eq_rank, Nat.card_eq_fintype_card, card_label_of_odd]

/-- The parameter of a metaplectic modular category is determined by the category. -/
theorem IsMetaplectic.eq_of_isMetaplectic (h : IsMetaplectic N C) (h' : IsMetaplectic N' C) :
    N = N' := by
  have h1 := h.rank_eq
  have h2 := h'.rank_eq
  obtain ⟨r, rfl⟩ := h.odd
  obtain ⟨r', rfl⟩ := h'.odd
  omega

/-- A category with fewer than five simple objects up to isomorphism is not metaplectic. -/
theorem not_isMetaplectic_of_rank_lt (hr : rank C < 5) : ¬ IsMetaplectic N C := fun h => by
  have h1 := h.rank_eq
  have h2 := h.one_lt
  obtain ⟨r, rfl⟩ := h.odd
  omega

/-! ### Products with the invertible object -/

section Products

omit [BraidedCategory C] [DaggerCategory C]

variable {L : Label N hN' → C}

/-- In a fusion category that realises the rules, `Z ⊗ Z ≅ 𝟙`. -/
theorem nonempty_tensor_Z_Z (hL : HasFusionRules ℂ (fusionCoeff N) L) :
    Nonempty (L Label.Z ⊗ L Label.Z ≅ 𝟙_ C) := by
  obtain ⟨e⟩ := hL.nonempty_tensor_iso Label.Z Label.Z Label.one fun l => by
    rw [fusionCoeff, fusion_Z_Z, Multiset.count_singleton]
  obtain ⟨e'⟩ := hL.unit_iso
  exact ⟨e ≪≫ e'⟩

/-- In a fusion category that realises the rules, `Z ⊗ Y i ≅ Y i`. -/
theorem nonempty_tensor_Z_Y (hL : HasFusionRules ℂ (fusionCoeff N) L) (i : ℕ)
    (hi : IsIndex N i) : Nonempty (L Label.Z ⊗ L (Label.Y i hi) ≅ L (Label.Y i hi)) :=
  hL.nonempty_tensor_iso Label.Z (Label.Y i hi) (Label.Y i hi) fun l => by
    rw [fusionCoeff, fusion_Z_Y, Multiset.count_singleton]

/-- In a fusion category that realises the rules, tensoring with `Z` exchanges `X 0` and
`X 1`. -/
theorem nonempty_tensor_Z_X (hL : HasFusionRules ℂ (fusionCoeff N) L) (a : Fin 2) :
    Nonempty (L Label.Z ⊗ L (Label.X a) ≅ L (Label.X (a + 1))) :=
  hL.nonempty_tensor_iso Label.Z (Label.X a) (Label.X (a + 1)) fun l => by
    rw [fusionCoeff, fusion_Z_X, Multiset.count_singleton]

end Products

/-! ### Dimensions -/

omit [BraidedCategory C] [DaggerCategory C] in
/-- In a fusion category that realises the fusion rules of `SO(N)₂`, `N` odd, the
Frobenius–Perron dimensions of the simple objects are the dimensions given in the sources:
`1` for `one` and `Z`, `2` for the `Y i` and `√N` for `X 0` and `X 1`. -/
theorem FPdim_eq_dim {L : Label N hN' → C}
    (hL : HasFusionRules ℂ (fusionCoeff N) L) (a : Label N hN') : FPdim (L a) = dim N a := by
  have h := eq_dim_of_pos_of_mul (fun a => FPdim (L a))
    (fun a => lt_of_lt_of_le one_pos (hL.one_le_FPdim a)) fun a b => by
      rw [hL.FPdim_mul a b, ← sum_count_nsmul]
      simp [fusionCoeff, nsmul_eq_mul]
  exact congrFun h a

/-- The simple objects of an `N`-metaplectic modular category, as the sources list them: they
are labelled by `one`, `Z`, the `Y i` and `X 0`, `X 1`, with the rules `fusionCoeff N`, in such
a way that `one` and `Z` have Frobenius–Perron dimension `1`, the `Y i` dimension `2`, `X 0`
and `X 1` dimension `√N`, and `Z ⊗ Z ≅ 𝟙`, `Z ⊗ Y i ≅ Y i`, `Z ⊗ X a ≅ X (a + 1)`. -/
theorem IsMetaplectic.exists_labelling (h : IsMetaplectic N C) :
    ∃ (hN : Odd N) (L : Label N hN → C), HasFusionRules ℂ (fusionCoeff N) L ∧
      FPdim (L Label.one) = 1 ∧ FPdim (L Label.Z) = 1 ∧
      (∀ i hi, FPdim (L (Label.Y i hi)) = 2) ∧ (∀ x, FPdim (L (Label.X x)) = Real.sqrt N) ∧
      Nonempty (L Label.Z ⊗ L Label.Z ≅ 𝟙_ C) ∧
      (∀ i hi, Nonempty (L Label.Z ⊗ L (Label.Y i hi) ≅ L (Label.Y i hi))) ∧
      ∀ x, Nonempty (L Label.Z ⊗ L (Label.X x) ≅ L (Label.X (x + 1))) := by
  obtain ⟨hN, hodd, -, L, hL⟩ := h
  exact ⟨hodd, L, hL, FPdim_eq_dim hL _, FPdim_eq_dim hL _,
    fun i hi => FPdim_eq_dim hL _, fun x => FPdim_eq_dim hL _, nonempty_tensor_Z_Z hL,
    nonempty_tensor_Z_Y hL, nonempty_tensor_Z_X hL⟩

/-- A metaplectic modular category has a simple object `Z`, not the unit, with `Z ⊗ Z ≅ 𝟙`,
and a simple object `X` of Frobenius–Perron dimension `√N` with `Z ⊗ X` simple and not
isomorphic to `X`. -/
theorem IsMetaplectic.exists_simple_tensor_self_iso_unit (h : IsMetaplectic N C) :
    ∃ W V : C, Simple W ∧ IsEmpty (W ≅ 𝟙_ C) ∧ Nonempty (W ⊗ W ≅ 𝟙_ C) ∧
      Simple V ∧ FPdim V = Real.sqrt N ∧ Simple (W ⊗ V) ∧ IsEmpty (W ⊗ V ≅ V) := by
  obtain ⟨hN, hodd, -, L, hL⟩ := h
  obtain ⟨e⟩ := hL.unit_iso
  obtain ⟨f⟩ := nonempty_tensor_Z_X hL 0
  have := hL.simple (Label.X (0 + 1))
  refine ⟨L Label.Z, L (Label.X 0), hL.simple _, ⟨fun g => ?_⟩, nonempty_tensor_Z_Z hL,
    hL.simple _, FPdim_eq_dim hL _, Simple.of_iso f, ⟨fun g => ?_⟩⟩
  · have h0 : (Label.Z : Label N hodd) = 0 := hL.eq_of_iso (g ≪≫ e.symm)
    cases h0
  · have h0 : (Label.X (0 + 1) : Label N hodd) = Label.X 0 := hL.eq_of_iso (f.symm ≪≫ g)
    cases h0

/-- The Frobenius–Perron dimension of an `N`-metaplectic modular category is `4 N`. -/
theorem IsMetaplectic.FPdimCat_eq (h : IsMetaplectic N C) : FPdimCat ℂ C = 4 * (N : ℝ) := by
  obtain ⟨hN, hodd, -, L, hL⟩ := h
  rw [hL.FPdimCat_eq, ← sum_dim_sq]
  exact Finset.sum_congr rfl fun a _ => by rw [FPdim_eq_dim hL]

/-- A metaplectic modular category is weakly integral. -/
theorem IsMetaplectic.isWeaklyIntegral (h : IsMetaplectic N C) : IsWeaklyIntegral ℂ C :=
  ⟨inferInstance, 4 * (N : ℤ), by rw [h.FPdimCat_eq]; push_cast; ring⟩

/-- An `N`-metaplectic modular category is integral exactly when `N` is a square. -/
theorem IsMetaplectic.isIntegral_iff (h : IsMetaplectic N C) : IsIntegral ℂ C ↔ IsSquare N := by
  obtain ⟨hN, hodd, -, L, hL⟩ := h
  rw [← GrothendieckRing.exists_int_eq_sqrt_natCast_iff]
  constructor
  · intro hint
    obtain ⟨n, hn⟩ := hint.2 (L (Label.X 0))
    exact ⟨n, by rw [← hn, FPdim_eq_dim hL]; rfl⟩
  · rintro ⟨m, hm⟩
    refine ⟨inferInstance,
      GrothendieckRing.exists_int_perronEigenvalue_mk_of_simple ℂ fun W hW => ?_⟩
    obtain ⟨a, ⟨e⟩⟩ := hL.exists_iso W
    have ha : FPdim W = dim N a := by
      rw [FrobeniusPerron.FPdim_eq_of_iso e, FPdim_eq_dim hL]
    change ∃ n : ℤ, FPdim W = n
    rw [ha]
    cases a with
    | one => exact ⟨1, by simp [dim]⟩
    | Z => exact ⟨1, by simp [dim]⟩
    | Y i hi => exact ⟨2, by simp [dim]⟩
    | X x => exact ⟨m, hm⟩

/-- A metaplectic modular category is not pointed: the objects `Y i` have Frobenius–Perron
dimension `2`. -/
theorem IsMetaplectic.not_isPointed (h : IsMetaplectic N C) : ¬ IsPointed C := by
  obtain ⟨hN, hodd, -, L, hL⟩ := h
  intro hp
  have h1 : IsIndex N 1 := ⟨le_rfl, by obtain ⟨r, rfl⟩ := hodd; omega⟩
  have h2 := (FrobeniusPerron.isPointed_iff_forall_simple_FPdim_eq_one ℂ).1 hp (L (Label.Y 1 h1))
    (hL.simple _)
  rw [FPdim_eq_dim hL] at h2
  norm_num [dim] at h2

/-! ### The objects `one`, `Z` and `Y i` -/

omit [BraidedCategory C] [DaggerCategory C] in
open ComplexConjugate in
/-- In a fusion category that realises the rules, as every `N`-metaplectic modular category
does, the simple objects `one`, `Z` and `Y i` are closed
under tensor products, and they multiply as the irreducible characters of the dihedral group
of order `2 N`: no `X x` occurs in the product of two of them, and the multiplicity of a third
one is the inner product of class functions `⟨χ_a χ_b, χ_c⟩`. -/
theorem fusionCoeff_obj_eq_sum_dihedralChar [NeZero N]
    {L : Label N hN' → C} (hL : HasFusionRules ℂ (fusionCoeff N) L) {a b : Label N hN'}
    (ha : ∀ x, a ≠ Label.X x) (hb : ∀ x, b ≠ Label.X x) :
    (∀ x, TensorCat.fusionCoeff ℂ (L a) (L b) (L (Label.X x)) = 0) ∧
      ∀ c : Label N hN', (∀ x, c ≠ Label.X x) →
        2 * (N : ℂ) * TensorCat.fusionCoeff ℂ (L a) (L b) (L c) =
          ∑ g, dihedralChar N a g * dihedralChar N b g * conj (dihedralChar N c g) := by
  refine ⟨fun x => ?_, fun c hc => ?_⟩
  · rw [hL.fusionCoeff_eq, fusionCoeff_X_eq_zero ha hb]
  · rw [hL.fusionCoeff_eq]
    exact two_mul_fusionCoeff_eq_sum_dihedralChar ha hb hc

/-! ### The braiding with `Z` -/

section Braiding

variable {L : Label N hN' → C}

omit [BraidedCategory C] [DaggerCategory C] in
/-- In a fusion category that realises the rules, the product of `Z` with each of the simple
objects is simple. -/
theorem simple_tensor_Z (hL : HasFusionRules ℂ (fusionCoeff N) L) (a : Label N hN') :
    Simple (L Label.Z ⊗ L a) := by
  have key : ∃ l₀ : Label N hN', ∀ l, fusionCoeff N Label.Z a l = if l = l₀ then 1 else 0 := by
    cases a with
    | one =>
      have h1 : fusion N (hN := hN') Label.Z Label.one = {Label.Z} := rfl
      exact ⟨Label.Z, fun l => by rw [fusionCoeff, h1, Multiset.count_singleton]⟩
    | Z => exact ⟨Label.one, fun l => by rw [fusionCoeff, fusion_Z_Z, Multiset.count_singleton]⟩
    | Y i hi =>
      exact ⟨Label.Y i hi, fun l => by rw [fusionCoeff, fusion_Z_Y, Multiset.count_singleton]⟩
    | X x =>
      exact ⟨Label.X (x + 1), fun l => by
        rw [fusionCoeff, fusion_Z_X, Multiset.count_singleton]⟩
  obtain ⟨l₀, h0⟩ := key
  obtain ⟨e⟩ := hL.nonempty_tensor_iso Label.Z a l₀ h0
  have := hL.simple l₀
  exact Simple.of_iso e

omit [DaggerCategory C] in
/-- The double braiding of `Z` with the simple objects of a braided fusion category with
trivial Müger centre that realises the rules, for odd `N > 1`: it is the identity on `one`,
`Z` and the `Y i`, and minus the identity on `X 0` and `X 1`.  The scalars are multiplicative
along the fusion rules, which forces them to be `1` except on the two `X`, and they are not
all `1` because `Z` is not transparent. -/
theorem doubleBraiding_Z (hN : 1 < N) (hM : HasTrivialMugerCenter C)
    (hL : HasFusionRules ℂ (fusionCoeff N) L) (a : Label N hN') :
    (β_ (L Label.Z) (L a)).hom ≫ (β_ (L a) (L Label.Z)).hom =
      (if ∃ x, a = Label.X x then (-1 : ℂ) else 1) • 𝟙 (L Label.Z ⊗ L a) := by
  obtain ⟨m, hm, h0, hmul⟩ := hL.exists_doubleBraiding_eq_smul Label.Z (simple_tensor_Z hL)
  have h1 : IsIndex N 1 := ⟨le_refl 1, by obtain ⟨r, rfl⟩ := hN'; omega⟩
  have hone : m Label.one = 1 := h0
  have hXX : m (Label.X 0) * m (Label.X 0) = 1 := by
    rw [← hmul (Label.X 0) (Label.X 0) Label.one (by rw [fusionCoeff_X_X_self]; simp), hone]
  have hY : ∀ i hi, m (Label.Y i hi) = 1 := fun i hi => by
    rw [hmul (Label.X 0) (Label.X 0) (Label.Y i hi) (by rw [fusionCoeff_X_X_self]; simp), hXX]
  have hZ : m Label.Z = 1 := by
    have h2 := hmul Label.Z (Label.Y 1 h1) (Label.Y 1 h1) (by
      rw [fusionCoeff, fusion_Z_Y, Multiset.count_singleton, if_pos rfl]
      exact one_ne_zero)
    rw [hY, mul_one] at h2
    exact h2.symm
  have hX1 : m (Label.X 1) = m (Label.X 0) := by
    have h2 := hmul Label.Z (Label.X 0) (Label.X 1) (by
      rw [fusionCoeff, fusion_Z_X, Multiset.count_singleton, if_pos (by simp)]
      exact one_ne_zero)
    rw [hZ, one_mul] at h2
    exact h2
  have hX0 : m (Label.X 0) = -1 := by
    rcases mul_self_eq_one_iff.1 hXX with h2 | h2
    · exfalso
      have hall : ∀ b, m b = 1 := fun b => by
        cases b with
        | one => exact hone
        | Z => exact hZ
        | Y i hi => exact hY i hi
        | X x =>
          have hx : x = 0 ∨ x = 1 := by omega
          rcases hx with rfl | rfl
          · exact h2
          · rw [hX1, h2]
      have hmc : mugerCenter C (L Label.Z) :=
        hL.mugerCenter_of_forall_centralize _ fun b => by
          rw [Centralize, hm b, hall b, one_smul]
      obtain ⟨e⟩ := hL.unit_iso
      have hsimp : Simple (𝟙_ C) := by
        have := hL.simple (0 : Label N hN')
        exact Simple.of_iso e.symm
      obtain ⟨f⟩ := ((hasTrivialMugerCenter_iff_forall_simple ℂ).1 hM) _ (hL.simple Label.Z) hmc
      have h3 : (Label.Z : Label N hN') = 0 := hL.eq_of_iso (f ≪≫ e.symm)
      cases h3
    · exact h2
  rw [hm a]
  cases a with
  | one => rw [hone, if_neg (by simp)]
  | Z => rw [hZ, if_neg (by simp)]
  | Y i hi => rw [hY, if_neg (by simp)]
  | X x =>
    have hx : x = 0 ∨ x = 1 := by omega
    rw [if_pos ⟨x, rfl⟩]
    rcases hx with rfl | rfl
    · rw [hX0]
    · rw [hX1, hX0]

end Braiding

/-- In an `N`-metaplectic modular category the object `Z` centralizes the simple objects
`one`, `Z` and `Y i`, and does not centralize `X 0` and `X 1`: among the simple objects, the
centralizer of `Z` consists of `one`, `Z` and the `Y i`. -/
theorem IsMetaplectic.centralize_Z_iff (h : IsMetaplectic N C) {L : Label N hN' → C}
    (hL : HasFusionRules ℂ (fusionCoeff N) L) (a : Label N hN') :
    Centralize (L Label.Z) (L a) ↔ ∀ x, a ≠ Label.X x := by
  have h1 := doubleBraiding_Z h.one_lt h.hasTrivialMugerCenter hL a
  have := simple_tensor_Z hL a
  rw [Centralize, h1]
  constructor
  · intro h2 x hx
    rw [if_pos ⟨x, hx⟩, neg_smul, one_smul] at h2
    have h3 : (2 : ℂ) • 𝟙 (L Label.Z ⊗ L a) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h2]
      exact neg_add_cancel _
    rcases smul_eq_zero.1 h3 with h4 | h4
    · exact two_ne_zero h4
    · exact id_nonzero _ h4
  · intro h2
    rw [if_neg fun ⟨x, hx⟩ => h2 x hx, one_smul]

/-- In an `N`-metaplectic modular category the double braiding of `Z` with `X 0` and with
`X 1` is minus the identity. -/
theorem IsMetaplectic.doubleBraiding_Z_X (h : IsMetaplectic N C)
    {L : Label N hN' → C} (hL : HasFusionRules ℂ (fusionCoeff N) L) (x : Fin 2) :
    (β_ (L Label.Z) (L (Label.X x))).hom ≫ (β_ (L (Label.X x)) (L Label.Z)).hom =
      -𝟙 (L Label.Z ⊗ L (Label.X x)) := by
  rw [doubleBraiding_Z h.one_lt h.hasTrivialMugerCenter hL, if_pos ⟨x, rfl⟩, neg_smul,
    one_smul]

/-- In an `N`-metaplectic modular category the object `Z` is a boson: every twist of the
category is the identity on `Z`.  Indeed `Z ⊗ Y 1 ≅ Y 1` and `Z` centralizes `Y 1`, so the
twist of `Y 1` is its product with the twist of `Z`. -/
theorem IsMetaplectic.twist_Z (h : IsMetaplectic N C) {L : Label N hN' → C}
    (hL : HasFusionRules ℂ (fusionCoeff N) L) {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) :
    θ.hom.app (L Label.Z) = 𝟙 (L Label.Z) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have := IsLocallyFinite.hasKernels ℂ C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := ℂ) X Y
  have h1 : IsIndex N 1 :=
    ⟨le_refl 1, by have := h.one_lt; obtain ⟨r, rfl⟩ := h.odd; omega⟩
  obtain ⟨φ⟩ := nonempty_tensor_Z_Y hL 1 h1
  have hc : Centralize (L Label.Z) (L (Label.Y 1 h1)) :=
    (h.centralize_Z_iff hL _).2 fun x hx => by cases hx
  have h2 := hθ.app_tensor_of_centralize hc
  have h3 := θ.hom.naturality φ.hom
  have := hL.simple Label.Z
  have := hL.simple (Label.Y 1 h1)
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s • 𝟙 (L Label.Z) = θ.hom.app (L Label.Z) :=
    endomorphism_simple_eq_smul_id ℂ _
  obtain ⟨t, ht⟩ : ∃ t : ℂ, t • 𝟙 (L (Label.Y 1 h1)) = θ.hom.app (L (Label.Y 1 h1)) :=
    endomorphism_simple_eq_smul_id ℂ _
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ht
    have h4 : IsIso (0 : L (Label.Y 1 h1) ⟶ L (Label.Y 1 h1)) := by
      rw [ht]
      infer_instance
    exact id_nonzero _
      ((IsIso.hom_inv_id (f := (0 : L (Label.Y 1 h1) ⟶ L (Label.Y 1 h1)))).symm.trans
        Limits.zero_comp)
  have hφ : φ.hom ≠ 0 := by
    intro h4
    have h5 : 𝟙 (L (Label.Y 1 h1)) = 0 := by rw [← φ.inv_hom_id, h4, Limits.comp_zero]
    exact id_nonzero _ h5
  rw [h2, ← hs, ← ht] at h3
  dsimp only [Functor.id_obj, Functor.id_map] at h3
  rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    id_whiskerRight, whiskerLeft_id, Linear.comp_smul, Linear.smul_comp, Linear.smul_comp,
    Linear.comp_smul, Category.comp_id, Category.comp_id, Linear.smul_comp, Category.id_comp,
    smul_smul] at h3
  have h6 : (t - s * t) • φ.hom = 0 := by rw [sub_smul, h3, sub_self]
  rcases smul_eq_zero.1 h6 with h7 | h7
  · have h8 : s = 1 := by
      have h9 : t * (1 - s) = 0 := by linear_combination h7
      rcases mul_eq_zero.1 h9 with h10 | h10
      · exact absurd h10 ht0
      · linear_combination -h10
    rw [← hs, h8, one_smul]
  · exact absurd h7 hφ

/-- In an `N`-metaplectic modular category the twists of `X 0` and `X 1` are distinct: under
every twist of the category they are opposite scalars.  Indeed `Z ⊗ X x ≅ X (x + 1)`, the
twist of `Z` is trivial and the double braiding of `Z` with `X x` is `-1`. -/
theorem IsMetaplectic.twist_X (h : IsMetaplectic N C) {L : Label N hN' → C}
    (hL : HasFusionRules ℂ (fusionCoeff N) L) {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (x : Fin 2)
    {t : ℂ} (ht : θ.hom.app (L (Label.X x)) = t • 𝟙 (L (Label.X x))) :
    θ.hom.app (L (Label.X (x + 1))) = (-t) • 𝟙 (L (Label.X (x + 1))) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨φ⟩ := nonempty_tensor_Z_X hL x
  have h2 := hθ (L Label.Z) (L (Label.X x))
  have h3 := θ.hom.naturality φ.hom
  dsimp only [Functor.id_obj, Functor.id_map] at h2 h3
  rw [h2, ← Category.assoc, h.doubleBraiding_Z_X hL x, h.twist_Z hL hθ, ht, tensorHom_def,
    id_whiskerRight, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Category.id_comp,
    Preadditive.neg_comp, Category.id_comp, Preadditive.neg_comp, Linear.smul_comp,
    Category.id_comp] at h3
  have h4 : θ.hom.app (L (Label.X (x + 1))) =
      φ.inv ≫ φ.hom ≫ θ.hom.app (L (Label.X (x + 1))) := by
    rw [φ.inv_hom_id_assoc]
  rw [h4, h3, Preadditive.comp_neg, Linear.comp_smul, φ.inv_hom_id, neg_smul]

/-! ### The Klein four-group -/

section KleinFour

open groupCohomology

/-- The formulas `fusionCoeff N` for `N = 1`, outside the range of the definition,
are the multiplication table of the Klein four-group, and the toric code, the vector spaces
graded by `ℤ/2 × ℤ/2` with the braiding `(-1) ^ (p₁ q₂)`, is a unitary modular category that
realises them.  It is not metaplectic: a metaplectic modular category has at least five simple
objects. -/
theorem not_isMetaplectic_toric (N : ℕ) :
    ¬ IsMetaplectic N (VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle ℂ))) := by
  refine not_isMetaplectic_of_rank_lt ?_
  rw [VecG.rank_eq, Nat.card_eq_fintype_card]
  decide

/-- No category of vector spaces graded by `ℤ/2 × ℤ/2` is metaplectic, whatever the
braiding. -/
theorem not_isMetaplectic_vecG_kleinFour (N : ℕ)
    (ζ : mulAbelianCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ) :
    ¬ IsMetaplectic N (VecG ℂ (mulAbelianCocycles₃.toCocycle ζ)) := by
  refine not_isMetaplectic_of_rank_lt ?_
  rw [VecG.rank_eq, Nat.card_eq_fintype_card]
  decide

/-- The pointed modular category of the cyclic group of order `25` with the braiding
`ζ ^ (a b)` has the `25` simple objects that a `43`-metaplectic category would have, and it is
not `43`-metaplectic: all its simple objects are invertible. -/
theorem not_isMetaplectic_cyclic25 :
    ¬ IsMetaplectic 43 (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.cyclic25Cocycle)) :=
  fun h => h.not_isPointed (VecG.isPointed ℂ _)

end KleinFour

section SU2Four

open Label

/-- The labels of `SO(3)₂` as the labels of `SU(2)₄`, twice the spins: `one` is the spin `0`,
`X 0` the spin `1/2`, `Y 1` the spin `1`, `X 1` the spin `3/2` and `Z` the spin `2`. -/
def spinLabel : Label 3 odd_three ≃ Fin 5 where
  toFun
    | .one => 0
    | .Z => 4
    | .Y _ _ => 2
    | .X a => if a = 0 then 1 else 3
  invFun := ![one, X 0, Y 1 (by decide), X 1, Z]
  left_inv := by
    intro a
    rcases a with _ | _ | ⟨i, hi⟩ | a
    · rfl
    · rfl
    · obtain rfl : i = 1 := le_antisymm hi.2 hi.1
      rfl
    · fin_cases a <;> rfl
  right_inv := by
    intro s
    fin_cases s <;> rfl

/-- The fusion rules of `SO(3)₂` are the truncated Clebsch–Gordan rules of `SU(2)₄`. -/
theorem fusionCoeff_three_eq :
    ∀ a b c : Label 3 odd_three, fusionCoeff 3 a b c =
      if FSymbol.SU2Four.fusion (spinLabel a) (spinLabel b) (spinLabel c) then 1 else 0 := by
  decide

/-- The modular category `SU(2)₄ = SO(3)₂`, built from the quantum `6j`-symbols of `SU(2)` at
level four on the matrix model with five simple objects, is a `3`-metaplectic modular
category. -/
theorem isMetaplectic_three_su2Four : IsMetaplectic 3 FSymbol.SU2Four.Model := by
  refine ⟨by norm_num, by decide, FSymbol.SU2Four.Model.isUnitaryModular,
    FSymbol.SU2Four.Model.obj ∘ spinLabel, ?_⟩
  have h := FSymbol.SU2Four.Model.hasFusionRules.relabel spinLabel rfl
  have e : fusionCoeff 3 (hN := odd_three) = fun a b c : Label 3 odd_three =>
      if FSymbol.SU2Four.fusion (spinLabel a) (spinLabel b) (spinLabel c) then 1 else 0 := by
    funext a b c
    exact fusionCoeff_three_eq a b c
  rw [e]
  exact h

/-- The category `SU(2)₄` is `N`-metaplectic for `N = 3` only. -/
theorem isMetaplectic_su2Four_iff (N : ℕ) : IsMetaplectic N FSymbol.SU2Four.Model ↔ N = 3 :=
  ⟨fun h => h.eq_of_isMetaplectic isMetaplectic_three_su2Four,
    fun h => h ▸ isMetaplectic_three_su2Four⟩

end SU2Four

end Metaplectic
