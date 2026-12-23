import Canon.BraidRep.HomRep
import Canon.Lemmas.BraidRep.Generator
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.TensorFactorScalar
import Mathlib.LinearAlgebra.Determinant

/-!
# Scalar actions of subgroups of finite index force the braiding to have finite order

Let `X` be an object of a braided fusion category such that, for every `n`, a subgroup of finite
index of the braid group `B_n` acts on `X^{⊗n}` by scalars, and such that there is a nonzero
morphism `u` from the unit object to `X ⊗ X`. Then the images of the Artin generators in the
automorphism groups of the tensor powers of `X` have finite order
(`TensorCat.isOfFinOrder_rep_σ_of_scalar`).

A power `c_{X,X} ^ m` of the braiding is a scalar `μ`, and so is the `m`-th power of every
generator on any number of strands. To see that `μ` is a root of unity, let `B_4` act on the
finite-dimensional space `H` of morphisms from the unit object to `X^{⊗4}`. The braid
`σ₁ σ₀ σ₂ σ₁` acts on `X^{⊗4}` as the braiding of `X ⊗ X` with itself, so it fixes the tensor
square of `u`; a power of it acts by a scalar, hence trivially, and its determinant on `H` is a
root of unity. The `m`-th power of this determinant is `μ ^ (4 dim H)`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat

section Powers

variable {C : Type u} [Category.{v} C]

/-- The morphism of a power of an automorphism, one factor at a time. -/
private theorem pow_succ_hom {Y : C} (g : Aut Y) (m : ℕ) :
    (g ^ (m + 1)).hom = g.hom ≫ (g ^ m).hom := by
  rw [pow_succ]
  rfl

/-- If a morphism is fixed by an automorphism, it is fixed by its powers. -/
private theorem comp_pow_hom_eq {A Y : C} {h : A ⟶ Y} {g : Aut Y} (hfix : h ≫ g.hom = h)
    (N : ℕ) : h ≫ (g ^ N).hom = h := by
  induction N with
  | zero => rw [pow_zero]; exact Category.comp_id h
  | succ N ih => rw [pow_succ_hom, reassoc_of% hfix, ih]

/-- The powers of an automorphism that is a scalar multiple of the identity. -/
private theorem hom_pow_of_hom_eq_smul {k : Type w} [Field k] [Preadditive C] [Linear k C]
    {Y : C} {g : Aut Y} {μ : k} (h : g.hom = μ • 𝟙 Y) (N : ℕ) :
    (g ^ N).hom = μ ^ N • 𝟙 Y := by
  induction N with
  | zero => rw [pow_zero, pow_zero, one_smul]; rfl
  | succ N ih =>
    rw [pow_succ_hom, h, ih, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
      pow_succ']

variable [MonoidalCategory C]

/-- The powers of an automorphism tensored on the left with an identity. -/
private theorem whiskerLeftIso_pow_hom (X : C) {Y : C} (g : Aut Y) (m : ℕ) :
    ((show Aut (X ⊗ Y) from whiskerLeftIso X g) ^ m).hom = X ◁ (g ^ m).hom := by
  induction m with
  | zero => rw [pow_zero, pow_zero]; exact (MonoidalCategory.whiskerLeft_id X Y).symm
  | succ m ih =>
    rw [pow_succ_hom, pow_succ_hom, ih, MonoidalCategory.whiskerLeft_comp]
    rfl

variable [BraidedCategory C]

/-- The braiding of `X` with itself, as an automorphism of `X ⊗ X`. -/
private def braidAut (X : C) : Aut (X ⊗ X) :=
  β_ X X

/-- The powers of the braiding of the first two factors of `X ⊗ (X ⊗ T)`. -/
private theorem braidFirst_pow_hom (X T : C) (m : ℕ) :
    ((BraidRep.braidFirst X T) ^ m).hom =
      (α_ X X T).inv ≫ (braidAut X ^ m).hom ▷ T ≫ (α_ X X T).hom := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    change 𝟙 _ = (α_ X X T).inv ≫ 𝟙 (X ⊗ X) ▷ T ≫ (α_ X X T).hom
    rw [id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  | succ m ih =>
    rw [pow_succ_hom, pow_succ_hom, ih, BraidRep.braidFirst_hom, comp_whiskerRight]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rfl

/-- If a power of the braiding of `X` with itself is a scalar, the same power of every generator
of the braid group action on the tensor powers of `X` is that scalar. -/
private theorem gen_pow_hom {k : Type w} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (X : C) {m : ℕ} {μ : k}
    (h : (braidAut X ^ m).hom = μ • 𝟙 (X ⊗ X)) :
    ∀ (n : ℕ) (i : Fin n),
      ((BraidRep.gen X n i) ^ m).hom = μ • 𝟙 (BraidRep.tensorPow X (n + 1))
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero =>
      refine (braidFirst_pow_hom X (BraidRep.tensorPow X n) m).trans ?_
      rw [h, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
        Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]
      rfl
    | succ j =>
      refine (whiskerLeftIso_pow_hom X (BraidRep.gen X n j) m).trans ?_
      rw [gen_pow_hom X h n j, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id]
      rfl

/-- If a power of the image of the generator of the braid group on two strands is a scalar, the
same power of the braiding of `X` with itself is that scalar. -/
private theorem braidAut_pow_hom {k : Type w} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (X : C) {m : ℕ} {μ : k}
    (h : ((BraidRep.gen X 1 0) ^ m).hom = μ • 𝟙 (BraidRep.tensorPow X 2)) :
    (braidAut X ^ m).hom = μ • 𝟙 (X ⊗ X) := by
  have h0 : (α_ X X (𝟙_ C)).inv ≫ (braidAut X ^ m).hom ▷ 𝟙_ C ≫ (α_ X X (𝟙_ C)).hom =
      μ • 𝟙 (X ⊗ (X ⊗ 𝟙_ C)) :=
    (braidFirst_pow_hom X (𝟙_ C) m).symm.trans h
  have h1 : (braidAut X ^ m).hom ▷ 𝟙_ C = μ • 𝟙 ((X ⊗ X) ⊗ 𝟙_ C) := by
    calc (braidAut X ^ m).hom ▷ 𝟙_ C
        = (α_ X X (𝟙_ C)).hom ≫ ((α_ X X (𝟙_ C)).inv ≫
            (braidAut X ^ m).hom ▷ 𝟙_ C ≫ (α_ X X (𝟙_ C)).hom) ≫
              (α_ X X (𝟙_ C)).inv := by simp
      _ = μ • 𝟙 ((X ⊗ X) ⊗ 𝟙_ C) := by
        rw [h0, Linear.smul_comp, Linear.comp_smul]
        simp
  calc (braidAut X ^ m).hom
      = (ρ_ (X ⊗ X)).inv ≫ (braidAut X ^ m).hom ▷ 𝟙_ C ≫ (ρ_ (X ⊗ X)).hom := by simp
    _ = μ • 𝟙 (X ⊗ X) := by
      rw [h1, Linear.smul_comp, Linear.comp_smul]
      simp

end Powers

section Determinant

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

open Braid.BraidGroup in
/-- The determinant argument. Suppose that the `m`-th powers of the generators of the braid group
on four strands act on `X^{⊗4}` by the scalar `μ`, that a subgroup of finite index acts by
scalars, and that a product of four generators fixes a nonzero morphism from the unit object to
`X^{⊗4}`. Then `μ` is a root of unity: on the morphisms from the unit object to `X^{⊗4}` the
determinant of the product is both a root of unity and, up to a power, a power of `μ`. -/
private theorem exists_pow_eq_one_of_comp_rep_eq {X : C}
    [Module.Finite k (𝟙_ C ⟶ BraidRep.tensorPow X 4)] {K : Subgroup (Braid.BraidGroup 4)}
    (hK : K.FiniteIndex)
    (hs : ∀ b ∈ K, ∃ c : k, (BraidRep.rep X 4 b).hom = c • 𝟙 (BraidRep.tensorPow X 4))
    {m : ℕ} {μ : k}
    (hgen : ∀ i : Fin 3, ((BraidRep.gen X 3 i) ^ m).hom = μ • 𝟙 (BraidRep.tensorPow X 4))
    (i₁ i₂ i₃ i₄ : Fin 3) {h₀ : 𝟙_ C ⟶ BraidRep.tensorPow X 4} (hh₀ : h₀ ≠ 0)
    (hfix : h₀ ≫ (BraidRep.rep X 4 (σ (n := 4) i₁ * σ (n := 4) i₂ * σ (n := 4) i₃ *
      σ (n := 4) i₄)).hom = h₀) :
    ∃ N, 0 < N ∧ μ ^ N = 1 := by
  have hD : 0 < Module.finrank k (𝟙_ C ⟶ BraidRep.tensorPow X 4) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨h₀, hh₀⟩
  -- the determinant of the `m`-th power of a generator
  have hdet : ∀ i : Fin 3,
      LinearMap.det (BraidRep.homRep k (𝟙_ C) X 4 (σ (n := 4) i)) ^ m =
        μ ^ Module.finrank k (𝟙_ C ⟶ BraidRep.tensorPow X 4) := by
    intro i
    have h1 : BraidRep.homRep k (𝟙_ C) X 4 (σ (n := 4) i ^ m) = μ • LinearMap.id := by
      ext f
      change f ≫ (BraidRep.rep X 4 (σ (n := 4) i ^ m)).hom = μ • f
      rw [map_pow, BraidRep.rep_σ X 3 i, hgen i, Linear.comp_smul, Category.comp_id]
    rw [← map_pow LinearMap.det, ← map_pow (BraidRep.homRep k (𝟙_ C) X 4), h1,
      LinearMap.det_smul, LinearMap.det_id, mul_one]
  have hdet₀ : LinearMap.det (BraidRep.homRep k (𝟙_ C) X 4
      (σ (n := 4) i₁ * σ (n := 4) i₂ * σ (n := 4) i₃ * σ (n := 4) i₄)) ^ m =
        μ ^ (4 * Module.finrank k (𝟙_ C ⟶ BraidRep.tensorPow X 4)) := by
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, mul_pow, mul_pow, mul_pow, hdet,
      hdet, hdet, hdet]
    ring
  -- a power of the product lies in `K`, acts by a scalar and fixes `h₀`: it acts trivially
  obtain ⟨m', hm', -, hmK⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hK.index_ne_zero
    (σ (n := 4) i₁ * σ (n := 4) i₂ * σ (n := 4) i₃ * σ (n := 4) i₄)
  obtain ⟨c, hc⟩ := hs _ hmK
  have hc1 : c = 1 := by
    have h1 := comp_pow_hom_eq hfix m'
    rw [← map_pow, hc, Linear.comp_smul, Category.comp_id] at h1
    by_contra hne
    have h2 : (c - 1) • h₀ = 0 := by rw [sub_smul, h1, one_smul, sub_self]
    rcases smul_eq_zero.mp h2 with h | h
    · exact hne (sub_eq_zero.mp h)
    · exact hh₀ h
  have hdet1 : LinearMap.det (BraidRep.homRep k (𝟙_ C) X 4
      (σ (n := 4) i₁ * σ (n := 4) i₂ * σ (n := 4) i₃ * σ (n := 4) i₄)) ^ m' = 1 := by
    have h1 : BraidRep.homRep k (𝟙_ C) X 4
        ((σ (n := 4) i₁ * σ (n := 4) i₂ * σ (n := 4) i₃ * σ (n := 4) i₄) ^ m') =
          LinearMap.id := by
      ext f
      change f ≫ (BraidRep.rep X 4 _).hom = f
      rw [hc, hc1, one_smul, Category.comp_id]
    rw [← map_pow LinearMap.det, ← map_pow (BraidRep.homRep k (𝟙_ C) X 4), h1, LinearMap.det_id]
  refine ⟨4 * Module.finrank k (𝟙_ C ⟶ BraidRep.tensorPow X 4) * m', by positivity, ?_⟩
  rw [pow_mul, ← hdet₀, ← pow_mul, mul_comm, pow_mul, hdet1, one_pow]

end Determinant

section Fixed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The braiding of `P` with itself fixes `v ⊗ v`, for a morphism `v` from the unit object to
`P`. -/
private theorem tensorHom_self_comp_braidHead {P : C} (v : 𝟙_ C ⟶ P) :
    ((λ_ (𝟙_ C)).inv ≫ (v ⊗ₘ v) ≫ P ◁ (ρ_ P).inv) ≫ (BraidRep.braidHead P P (𝟙_ C)).hom =
      (λ_ (𝟙_ C)).inv ≫ (v ⊗ₘ v) ≫ P ◁ (ρ_ P).inv := by
  have h1 : P ◁ (ρ_ P).inv ≫ (BraidRep.braidHead P P (𝟙_ C)).hom =
      (β_ P P).hom ≫ P ◁ (ρ_ P).inv := by
    rw [BraidRep.braidHead_hom]
    monoidal
  have h2 : (λ_ (𝟙_ C)).inv ≫ (β_ (𝟙_ C) (𝟙_ C)).hom = (λ_ (𝟙_ C)).inv := by
    rw [braiding_tensorUnit_left, unitors_equal]
    simp
  rw [Category.assoc, Category.assoc, h1, ← Category.assoc (v ⊗ₘ v),
    BraidedCategory.braiding_naturality, Category.assoc, reassoc_of% h2]

/-- One strand crossing two strands is the composite of two generators. -/
private theorem strandCross_two_hom (X : C) (c : ℕ) :
    (BraidRep.strandCross X c 2).hom =
      (BraidRep.gen X (c + 2) 0).hom ≫ (BraidRep.gen X (c + 2) (Fin.succ 0)).hom := by
  rw [BraidRep.strandCross_succ X c 1, BraidRep.strandCross_succ X c 0,
    BraidRep.strandCross_zero X c]
  change (BraidRep.gen X (c + 2) 0).hom ≫
    X ◁ ((BraidRep.gen X (c + 1) 0).hom ≫ X ◁ 𝟙 (BraidRep.tensorPow X (c + 1))) = _
  rw [MonoidalCategory.whiskerLeft_id]
  erw [Category.comp_id]
  rfl

open Braid.BraidGroup in
/-- Two strands crossing two strands is the action of the braid `σ₁ σ₀ σ₂ σ₁`. -/
private theorem rep_blockCross (X : C) :
    (BraidRep.rep X 4 (σ (n := 4) (1 : Fin 3) * σ (n := 4) (0 : Fin 3) * σ (n := 4) (2 : Fin 3) *
      σ (n := 4) (1 : Fin 3))).hom = (BraidRep.blockCross X 2 2 0).hom := by
  have e1 : (BraidRep.blockCross X 2 2 0).hom =
      X ◁ (BraidRep.strandCross X 0 2).hom ≫ (BraidRep.strandCross X 1 2).hom := by
    rw [BraidRep.blockCross_succ X 1 2 0, BraidRep.blockCross_succ X 0 2 0,
      BraidRep.blockCross_zero X 2 0]
    change X ◁ (X ◁ 𝟙 (BraidRep.tensorPow X 2) ≫ (BraidRep.strandCross X 0 2).hom) ≫
      (BraidRep.strandCross X 1 2).hom = _
    rw [MonoidalCategory.whiskerLeft_id]
    erw [Category.id_comp]
    rfl
  have e2 : X ◁ (BraidRep.strandCross X 0 2).hom =
      (BraidRep.gen X 3 1).hom ≫ (BraidRep.gen X 3 2).hom := by
    rw [strandCross_two_hom]
    exact MonoidalCategory.whiskerLeft_comp X _ _
  rw [e1, e2, strandCross_two_hom, map_mul, map_mul, map_mul,
    BraidRep.rep_σ X 3 1, BraidRep.rep_σ X 3 0, BraidRep.rep_σ X 3 2]
  exact (Category.assoc _ _ _).symm

/-- A morphism into `P ⊗ (P ⊗ T)` that is fixed by the braiding of the first two factors stays
fixed when this braiding is transported along isomorphisms of the last factors. -/
private theorem comp_conj_braidHead {A P T Q R : C} (e₁ : P ⊗ T ≅ Q) (e₂ : P ⊗ Q ≅ R)
    {g : A ⟶ P ⊗ (P ⊗ T)} (hg : g ≫ (BraidRep.braidHead P P T).hom = g) :
    (g ≫ P ◁ e₁.hom ≫ e₂.hom) ≫ e₂.inv ≫ P ◁ e₁.inv ≫ (BraidRep.braidHead P P T).hom ≫
      P ◁ e₁.hom ≫ e₂.hom = g ≫ P ◁ e₁.hom ≫ e₂.hom := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, reassoc_of% hg]

omit [BraidedCategory C] in
/-- The tensor square of a split monomorphism from the unit object is not zero, when the unit
object is not zero. -/
private theorem tensorHom_self_ne_zero [Preadditive C] {P : C} {v : 𝟙_ C ⟶ P} {r : P ⟶ 𝟙_ C}
    (hr : v ≫ r = 𝟙 (𝟙_ C)) (h1 : 𝟙 (𝟙_ C) ≠ 0) :
    (λ_ (𝟙_ C)).inv ≫ (v ⊗ₘ v) ≫ P ◁ (ρ_ P).inv ≠ 0 := by
  intro h0
  apply h1
  have h2 : 𝟙 (𝟙_ C ⊗ 𝟙_ C) = (v ⊗ₘ v) ≫ (r ⊗ₘ r) := by
    rw [tensorHom_comp_tensorHom, hr, id_tensorHom_id]
  have h3 : v ⊗ₘ v = 0 := zero_of_comp_mono _ (zero_of_epi_comp _ h0)
  calc 𝟙 (𝟙_ C) = (λ_ (𝟙_ C)).inv ≫ 𝟙 (𝟙_ C ⊗ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := by simp
    _ = 0 := by rw [h2, h3, zero_comp, zero_comp, comp_zero]

omit [BraidedCategory C] in
/-- A nonzero morphism stays nonzero when it is followed by isomorphisms. -/
private theorem comp_whiskerLeft_comp_ne_zero [Preadditive C] {A P T Q R : C} (e₁ : P ⊗ T ≅ Q)
    (e₂ : P ⊗ Q ≅ R) {g : A ⟶ P ⊗ (P ⊗ T)} (hg : g ≠ 0) : g ≫ P ◁ e₁.hom ≫ e₂.hom ≠ 0 :=
  fun h0 => hg (zero_of_comp_mono _ h0)

end Fixed

open Braid.BraidGroup in
/-- If for every `n` a subgroup of finite index of `B_n` acts on `X^{⊗n}` by scalars and there is
a nonzero morphism from the unit object to `X ⊗ X`, the images of the Artin generators have
finite order. -/
theorem isOfFinOrder_rep_σ_of_scalar {k : Type w} [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [IsFusion k C] (X : C)
    (hscal : ∀ n, ∃ K : Subgroup (Braid.BraidGroup n), K.FiniteIndex ∧
      ∀ b ∈ K, ∃ c : k, (BraidRep.rep X n b).hom = c • 𝟙 (BraidRep.tensorPow X n))
    (u : 𝟙_ C ⟶ X ⊗ X) (hu : u ≠ 0) (n : ℕ) (i : Fin (n - 1)) :
    IsOfFinOrder (BraidRep.rep X n (Braid.BraidGroup.σ i)) := by
  have : HasKernels C := IsLocallyFinite.hasKernels k C
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have : Module.Finite k (𝟙_ C ⟶ BraidRep.tensorPow X 4) := IsLocallyFinite.finite_hom _ _
  -- on two strands a power of the generator lies in the subgroup, so it is a scalar `μ`
  obtain ⟨K₂, hK₂, hs₂⟩ := hscal 2
  obtain ⟨m, hm, -, hmK⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hK₂.index_ne_zero
    (σ (n := 2) (0 : Fin 1))
  obtain ⟨μ, hμ⟩ := hs₂ _ hmK
  rw [map_pow, BraidRep.rep_σ X 1 0] at hμ
  -- hence the same power of every generator on any number of strands is `μ`
  have hgen := gen_pow_hom X (braidAut_pow_hom X hμ)
  -- the tensor square of `u`, a nonzero morphism to `X^{⊗4}` fixed by the braid `σ₁ σ₀ σ₂ σ₁`
  obtain ⟨v, hv⟩ : ∃ v : 𝟙_ C ⟶ BraidRep.tensorPow X 2, v ≠ 0 :=
    ⟨u ≫ X ◁ (ρ_ X).inv, fun h0 => hu (zero_of_comp_mono (X ◁ (ρ_ X).inv) h0)⟩
  obtain ⟨r, hr⟩ :=
    IsSemisimpleObject.exists_retraction (exists_bicone_simple k (BraidRep.tensorPow X 2)) hv
  have hne := comp_whiskerLeft_comp_ne_zero (BraidRep.tensorPowMul X 2 0)
    (BraidRep.tensorPowMul X 2 (0 + 2)) (tensorHom_self_ne_zero hr
      (id_ne_zero_of_bijective_algebraMap (IsFusion.unit_end (k := k) (C := C))))
  have hfix := comp_conj_braidHead (BraidRep.tensorPowMul X 2 0)
    (BraidRep.tensorPowMul X 2 (0 + 2)) (tensorHom_self_comp_braidHead v)
  -- so `μ` is a root of unity
  obtain ⟨K₄, hK₄, hs₄⟩ := hscal 4
  obtain ⟨N, hN, hμN⟩ := exists_pow_eq_one_of_comp_rep_eq hK₄ hs₄ (hgen 3) 1 0 2 1 hne (by
    rw [rep_blockCross]
    exact hfix)
  -- and the generators have finite order
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨m * N, Nat.mul_pos hm hN, ?_⟩
    rw [BraidRep.rep_σ X n i, pow_mul]
    apply Iso.ext
    rw [hom_pow_of_hom_eq_smul (hgen n i) N, hμN, one_smul]
    rfl

end TensorCat
