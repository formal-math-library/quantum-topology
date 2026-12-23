/-
The dagger of the constructed Deligne product of two unitary fusion categories.
-/
import Canon.Lemmas.CategoryTheory.MatMonoidal.Dagger
import Canon.Lemmas.TensorCat.DeligneProductBox
import Canon.Lemmas.TensorCat.CStar.Decomposition
import Canon.Lemmas.TensorCat.HomTensor
import Canon.Lemmas.TensorCat.ModularDeligneProduct
import Canon.Lemmas.TensorCat.Unitarise.CStarOfPositive
import Canon.Lemmas.TensorCat.Unitary.Positive
import Canon.Lemmas.DeligneProduct.Solvable.Fusion

/-!
# The dagger of the constructed Deligne product

For `ℂ`-linear categories `K` and `L` with daggers, the linear product
`TensorCat.LinearProduct ℂ K L` (pairs of objects, tensor products of morphism spaces) has the
dagger `(f ⊗ g)† = f† ⊗ g†`, and the constructed Deligne product
`TensorCat.DeligneProduct ℂ K L` of finite families has the conjugate transpose of matrices.

* `TensorCat.LinearProduct.daggerCategory`: the dagger of the linear product; the daggers of its
  tensor product, associator, unitors and braiding.
* `TensorCat.LinearProduct.forall_eq_zero_or_exists_pos`: positivity, for semisimple
  C*-categories `K` and `L`: a sum of `g i ≫ (g i)†` that is a multiple `c • 𝟙` of an identity has
  all `g i = 0` or `c > 0`.  The proof compresses with isometries out of pairs of simple objects
  and expands in an orthonormal basis of the morphisms out of a simple object.
* `TensorCat.DeligneProduct.isPositiveDagger`, `isUnitaryFusion`, `isUnitaryBraidedFusion`,
  `isUnitaryModular`: the Deligne product of unitary (braided, modular) fusion categories is one.
* `TensorCat.DeligneProduct.dagger_box_map`, `dagger_μ_box`, `dagger_ε_box`: the functor `box`
  commutes with daggers and its monoidal structure is unitary.

The dagger of `Mat_` is the definition `CategoryTheory.Mat_.daggerCategory`, a local instance
here and in every file that uses these results.
-/

open CategoryTheory MonoidalCategory TensorProduct

universe v u₁ u₂

namespace TensorCat

namespace LinearProduct

section Dagger

variable {K : Type u₁} [Category.{v} K] [Preadditive K] [Linear ℂ K] [DaggerCategory K]
  {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear ℂ L] [DaggerCategory L]

/-- The conjugate-linear map `f ⊗ g ↦ f† ⊗ g†` between morphism spaces of the linear product. -/
noncomputable def daggerₛₗ (p q : LinearProduct ℂ K L) : (p ⟶ q) →ₛₗ[starRingEnd ℂ] (q ⟶ p) :=
  TensorProduct.map (DaggerCategory.dagger (X := p.1) (Y := q.1))
    (DaggerCategory.dagger (X := p.2) (Y := q.2))

/-- On a pure tensor the conjugate-linear map is `(f ⊗ g) ↦ f† ⊗ g†`. -/
theorem daggerₛₗ_homMk {p q : LinearProduct ℂ K L} (f : p.1 ⟶ q.1) (g : p.2 ⟶ q.2) :
    daggerₛₗ p q (homMk f g) = homMk (DaggerCategory.dagger f) (DaggerCategory.dagger g) :=
  TensorProduct.map_tmul _ _ f g

/-- The dagger of the linear product of two `ℂ`-linear categories with daggers: the
conjugate-linear extension of `(f ⊗ g)† = f† ⊗ g†`. -/
noncomputable instance daggerCategory : DaggerCategory (LinearProduct ℂ K L) where
  dagger {p q} := daggerₛₗ p q
  dagger_comp {p q r} s t := by
    induction s using hom_induction with
    | add s s' hs hs' => simp only [Preadditive.add_comp, Preadditive.comp_add, map_add, hs, hs']
    | homMk f g =>
      induction t using hom_induction with
      | add t t' ht ht' => simp only [Preadditive.add_comp, Preadditive.comp_add, map_add, ht, ht']
      | homMk f' g' =>
        rw [homMk_comp_homMk, daggerₛₗ_homMk, daggerₛₗ_homMk, daggerₛₗ_homMk, homMk_comp_homMk,
          DaggerCategory.dagger_comp, DaggerCategory.dagger_comp]
  dagger_dagger {p q} s := by
    induction s using hom_induction with
    | add s s' hs hs' => simp only [map_add, hs, hs']
    | homMk f g =>
      rw [daggerₛₗ_homMk, daggerₛₗ_homMk, DaggerCategory.dagger_dagger,
        DaggerCategory.dagger_dagger]

/-- The dagger of a tensor is the tensor of the daggers. -/
@[simp]
theorem dagger_homMk {p q : LinearProduct ℂ K L} (f : p.1 ⟶ q.1) (g : p.2 ⟶ q.2) :
    DaggerCategory.dagger (homMk f g) =
      homMk (DaggerCategory.dagger f) (DaggerCategory.dagger g) :=
  daggerₛₗ_homMk f g

end Dagger

section Monoidal

variable {K : Type u₁} [Category.{v} K] [Preadditive K] [Linear ℂ K] [DaggerCategory K]
  [MonoidalCategory K] [MonoidalPreadditive K] [MonoidalLinear ℂ K]
  {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear ℂ L] [DaggerCategory L]
  [MonoidalCategory L] [MonoidalPreadditive L] [MonoidalLinear ℂ L]

/-- The dagger of the linear product respects the tensor product of morphisms when those of the
two factors do. -/
theorem dagger_tensorHom
    (hK : ∀ {W X Y Z : K} (f : W ⟶ X) (g : Y ⟶ Z),
      DaggerCategory.dagger (f ⊗ₘ g) = DaggerCategory.dagger f ⊗ₘ DaggerCategory.dagger g)
    (hL : ∀ {W X Y Z : L} (f : W ⟶ X) (g : Y ⟶ Z),
      DaggerCategory.dagger (f ⊗ₘ g) = DaggerCategory.dagger f ⊗ₘ DaggerCategory.dagger g)
    {p q p' q' : LinearProduct ℂ K L} (s : p ⟶ q) (t : p' ⟶ q') :
    DaggerCategory.dagger (s ⊗ₘ t) = DaggerCategory.dagger s ⊗ₘ DaggerCategory.dagger t := by
  change DaggerCategory.dagger (tensorHom s t) =
    tensorHom (DaggerCategory.dagger s) (DaggerCategory.dagger t)
  induction s using hom_induction with
  | add s s' hs hs' => simp only [tensorHom_add_left, map_add, hs, hs']
  | homMk f g =>
    induction t using hom_induction with
    | add t t' ht ht' => simp only [tensorHom_add_right, map_add, ht, ht']
    | homMk f' g' =>
      rw [tensorHom_homMk, dagger_homMk, dagger_homMk, dagger_homMk, tensorHom_homMk, hK, hL]

/-- The associator of the linear product is unitary when those of the two factors are. -/
theorem dagger_associator_hom
    (hK : ∀ X Y Z : K, DaggerCategory.dagger (α_ X Y Z).hom = (α_ X Y Z).inv)
    (hL : ∀ X Y Z : L, DaggerCategory.dagger (α_ X Y Z).hom = (α_ X Y Z).inv)
    (p q r : LinearProduct ℂ K L) :
    DaggerCategory.dagger (α_ p q r).hom = (α_ p q r).inv := by
  change DaggerCategory.dagger (homMk (p := (p ⊗ q) ⊗ r) (q := p ⊗ (q ⊗ r))
    (α_ p.1 q.1 r.1).hom (α_ p.2 q.2 r.2).hom) =
      homMk (p := p ⊗ (q ⊗ r)) (q := (p ⊗ q) ⊗ r) (α_ p.1 q.1 r.1).inv (α_ p.2 q.2 r.2).inv
  rw [dagger_homMk, hK, hL]

/-- The left unitor of the linear product is unitary when those of the two factors are. -/
theorem dagger_leftUnitor_hom (hK : ∀ X : K, DaggerCategory.dagger (λ_ X).hom = (λ_ X).inv)
    (hL : ∀ X : L, DaggerCategory.dagger (λ_ X).hom = (λ_ X).inv) (p : LinearProduct ℂ K L) :
    DaggerCategory.dagger (λ_ p).hom = (λ_ p).inv := by
  change DaggerCategory.dagger (homMk (p := 𝟙_ _ ⊗ p) (q := p) (λ_ p.1).hom (λ_ p.2).hom) =
    homMk (p := p) (q := 𝟙_ _ ⊗ p) (λ_ p.1).inv (λ_ p.2).inv
  rw [dagger_homMk, hK, hL]

/-- The right unitor of the linear product is unitary when those of the two factors are. -/
theorem dagger_rightUnitor_hom (hK : ∀ X : K, DaggerCategory.dagger (ρ_ X).hom = (ρ_ X).inv)
    (hL : ∀ X : L, DaggerCategory.dagger (ρ_ X).hom = (ρ_ X).inv) (p : LinearProduct ℂ K L) :
    DaggerCategory.dagger (ρ_ p).hom = (ρ_ p).inv := by
  change DaggerCategory.dagger (homMk (p := p ⊗ 𝟙_ _) (q := p) (ρ_ p.1).hom (ρ_ p.2).hom) =
    homMk (p := p) (q := p ⊗ 𝟙_ _) (ρ_ p.1).inv (ρ_ p.2).inv
  rw [dagger_homMk, hK, hL]

/-- The braiding of the linear product is unitary when those of the two factors are. -/
theorem dagger_braiding_hom [BraidedCategory K] [BraidedCategory L]
    (hK : ∀ X Y : K, DaggerCategory.dagger (β_ X Y).hom = (β_ X Y).inv)
    (hL : ∀ X Y : L, DaggerCategory.dagger (β_ X Y).hom = (β_ X Y).inv)
    (p q : LinearProduct ℂ K L) :
    DaggerCategory.dagger (β_ p q).hom = (β_ p q).inv := by
  change DaggerCategory.dagger (homMk (p := p ⊗ q) (q := q ⊗ p) (β_ p.1 q.1).hom
    (β_ p.2 q.2).hom) = homMk (p := q ⊗ p) (q := p ⊗ q) (β_ p.1 q.1).inv (β_ p.2 q.2).inv
  rw [dagger_homMk, hK, hL]

end Monoidal

section Positive

open scoped ComplexOrder

variable {K : Type u₁} [Category.{v} K] [Preadditive K] [Linear ℂ K] [IsLocallyFinite ℂ K]
  [DaggerCategory K] [IsCStarCat K]
  {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear ℂ L] [IsLocallyFinite ℂ L]
  [DaggerCategory L] [IsCStarCat L]

omit [IsLocallyFinite ℂ K] [DaggerCategory K] [IsCStarCat K] [IsLocallyFinite ℂ L]
  [DaggerCategory L] [IsCStarCat L] in
/-- The tensor `f ⊗ g` is additive in `f` over finite sums. -/
theorem homMk_sum_left {p q : LinearProduct ℂ K L} {ι : Type*} (s : Finset ι)
    (f : ι → (p.1 ⟶ q.1)) (g : p.2 ⟶ q.2) :
    homMk (∑ i ∈ s, f i) g = ∑ i ∈ s, homMk (f i) g :=
  TensorProduct.sum_tmul s f g

omit [IsLocallyFinite ℂ K] [DaggerCategory K] [IsCStarCat K] [IsLocallyFinite ℂ L]
  [DaggerCategory L] [IsCStarCat L] in
/-- The tensor `f ⊗ g` is additive in `g` over finite sums. -/
theorem homMk_sum_right {p q : LinearProduct ℂ K L} {ι : Type*} (s : Finset ι)
    (f : p.1 ⟶ q.1) (g : ι → (p.2 ⟶ q.2)) :
    homMk f (∑ i ∈ s, g i) = ∑ i ∈ s, homMk f (g i) :=
  TensorProduct.tmul_sum f s g

omit [IsCStarCat K] [IsLocallyFinite ℂ L] [DaggerCategory L] [IsCStarCat L] in
/-- Every morphism of the linear product out of a pair `(S, R)` with `S` simple is a sum of
tensors `v a ⊗ h a`, for a family `v` that resolves the morphisms out of `S`. -/
theorem exists_eq_sum_homMk {p q : LinearProduct ℂ K L} [Simple p.1] {n : ℕ}
    (v : Fin n → (p.1 ⟶ q.1))
    (hv : ∀ u : p.1 ⟶ q.1, ∑ a, (u ≫ DaggerCategory.dagger (v a)) ≫ v a = u) (g : p ⟶ q) :
    ∃ h : Fin n → (p.2 ⟶ q.2), g = ∑ a, homMk (v a) (h a) := by
  induction g using hom_induction with
  | add s t hs ht =>
    obtain ⟨h, rfl⟩ := hs
    obtain ⟨h', rfl⟩ := ht
    refine ⟨h + h', ?_⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => (homMk_add_right _ _ _).symm
  | homMk f y =>
    refine ⟨fun a => daggerInner f (v a) • y, ?_⟩
    have hf : f = ∑ a, daggerInner f (v a) • v a := by
      conv_lhs => rw [← hv f]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [comp_dagger_eq_daggerInner_smul, Linear.smul_comp, Category.id_comp]
    conv_lhs => rw [hf]
    rw [homMk_sum_left]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [homMk_smul_left, homMk_smul_right]

omit [IsLocallyFinite ℂ K] [DaggerCategory K] [IsCStarCat K] [IsLocallyFinite ℂ L]
  [DaggerCategory L] [IsCStarCat L] in
/-- The identity of a pair of simple objects is not zero. -/
theorem id_ne_zero_of_simple (p : LinearProduct ℂ K L) [Simple p.1] [Simple p.2] : 𝟙 p ≠ 0 :=
  fun h => ((tmul_eq_zero_iff (k := ℂ) (𝟙 p.1) (𝟙 p.2)).1 h).elim (id_nonzero p.1)
    (id_nonzero p.2)

/-- A morphism `g` of the linear product out of a pair of simple objects has `g ≫ g†` a
non-negative multiple of the identity, which vanishes only for `g = 0`. -/
theorem exists_comp_dagger_self_eq_smul {p q : LinearProduct ℂ K L} [Simple p.1] [Simple p.2]
    (g : p ⟶ q) :
    ∃ r : ℝ, 0 ≤ r ∧ g ≫ DaggerCategory.dagger g = (r : ℂ) • 𝟙 p ∧ (r = 0 → g = 0) := by
  obtain ⟨v, hv₁, hv₂, -⟩ := exists_orthonormal_hom p.1 q.1
  obtain ⟨h, rfl⟩ := exists_eq_sum_homMk v hv₂ g
  have hre : ∀ a, daggerInner (h a) (h a) = ((daggerInner (h a) (h a)).re : ℂ) := fun a => by
    obtain ⟨-, him⟩ := Complex.nonneg_iff.mp (daggerInner_self_nonneg (h a))
    exact Complex.ext rfl (by simpa using him.symm)
  have hnn : ∀ a, 0 ≤ (daggerInner (h a) (h a)).re := fun a =>
    (Complex.nonneg_iff.mp (daggerInner_self_nonneg (h a))).1
  refine ⟨∑ a, (daggerInner (h a) (h a)).re, Finset.sum_nonneg fun a _ => hnn a, ?_, ?_⟩
  · rw [map_sum, Preadditive.sum_comp, Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Preadditive.comp_sum, Finset.sum_eq_single a]
    · rw [dagger_homMk, homMk_comp_homMk, hv₁ a a, if_pos rfl,
        comp_dagger_eq_daggerInner_smul (h a) (h a), homMk_smul_right, ← hre a]
      rfl
    · intro b _ hb
      rw [dagger_homMk, homMk_comp_homMk, hv₁ a b, if_neg (Ne.symm hb), homMk_zero_left]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  · intro h0
    have hz : ∀ a, h a = 0 := fun a => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hnn a).1 h0 a (Finset.mem_univ a)
      exact (daggerInner_self_eq_zero_iff (h a)).1 (by rw [hre a, this, Complex.ofReal_zero])
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [hz a, homMk_zero_right]

end Positive

section Isometries

variable {K : Type u₁} [Category.{v} K] [Preadditive K] [Linear ℂ K] [IsLocallyFinite ℂ K]
  [IsSemisimple K] [DaggerCategory K] [IsCStarCat K]
  {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear ℂ L] [IsLocallyFinite ℂ L]
  [IsSemisimple L] [DaggerCategory L] [IsCStarCat L]

/-- Every object of the linear product is resolved by isometries out of pairs of simple
objects: a finite family of morphisms `w c : s c ⟶ p` with `w c ≫ (w c)† = 𝟙` whose
projections `(w c)† ≫ w c` add up to the identity of `p`. -/
theorem exists_isometries (p : LinearProduct ℂ K L) :
    ∃ (J : Type) (_ : Fintype J) (s : J → LinearProduct ℂ K L) (w : ∀ c, s c ⟶ p),
      (∀ c, Simple (s c).1) ∧ (∀ c, Simple (s c).2) ∧
      (∀ c, w c ≫ DaggerCategory.dagger (w c) = 𝟙 (s c)) ∧
      ∑ c, DaggerCategory.dagger (w c) ≫ w c = 𝟙 p := by
  obtain ⟨d₁⟩ := nonempty_isometricDecomposition p.1
  obtain ⟨d₂⟩ := nonempty_isometricDecomposition p.2
  let s : d₁.J × d₂.J → LinearProduct ℂ K L := fun c => ((d₁.cls c.1).out, (d₂.cls c.2).out)
  let w : ∀ c, s c ⟶ p := fun c => homMk (p := s c) (q := p) (d₁.v c.1) (d₂.v c.2)
  have hw₁ : ∀ c, w c ≫ DaggerCategory.dagger (w c) = 𝟙 (s c) := fun c => by
    change homMk (p := s c) (q := p) (d₁.v c.1) (d₂.v c.2) ≫
      DaggerCategory.dagger (homMk (p := s c) (q := p) (d₁.v c.1) (d₂.v c.2)) = 𝟙 (s c)
    rw [dagger_homMk, homMk_comp_homMk]
    exact congrArg₂ (homMk (p := s c) (q := s c)) (d₁.comp_dagger_self c.1)
      (d₂.comp_dagger_self c.2)
  have hw₂ : ∑ c, DaggerCategory.dagger (w c) ≫ w c = 𝟙 p := by
    have h1 : ∀ c : d₁.J × d₂.J, DaggerCategory.dagger (w c) ≫ w c =
        homMk (p := p) (q := p) (DaggerCategory.dagger (d₁.v c.1) ≫ d₁.v c.1)
          (DaggerCategory.dagger (d₂.v c.2) ≫ d₂.v c.2) := fun c => by
      change DaggerCategory.dagger (homMk (p := s c) (q := p) (d₁.v c.1) (d₂.v c.2)) ≫
        homMk (p := s c) (q := p) (d₁.v c.1) (d₂.v c.2) = _
      rw [dagger_homMk, homMk_comp_homMk]
    have h2 : ∀ a, ∑ b, homMk (p := p) (q := p) (DaggerCategory.dagger (d₁.v a) ≫ d₁.v a)
        (DaggerCategory.dagger (d₂.v b) ≫ d₂.v b) =
        homMk (p := p) (q := p) (DaggerCategory.dagger (d₁.v a) ≫ d₁.v a) (𝟙 p.2) := fun a => by
      rw [← homMk_sum_right, d₂.sum_dagger_comp]
    rw [Finset.sum_congr rfl fun c _ => h1 c, Fintype.sum_prod_type,
      Finset.sum_congr rfl fun a _ => h2 a, ← homMk_sum_left, d₁.sum_dagger_comp]
    rfl
  exact ⟨d₁.J × d₂.J, inferInstance, s, w, fun c => inferInstanceAs (Simple (d₁.cls c.1).out),
    fun c => inferInstanceAs (Simple (d₂.cls c.2).out), hw₁, hw₂⟩

/-- Positivity of the dagger of the linear product: if the sum of the `g i ≫ (g i)†`, for
finitely many morphisms `g i` out of `p`, is a multiple `c • 𝟙` of the identity, then either
all `g i` vanish or `c` is a positive real number. -/
theorem forall_eq_zero_or_exists_pos {p : LinearProduct ℂ K L} {ι : Type*} [Fintype ι]
    (q : ι → LinearProduct ℂ K L) (g : ∀ i, p ⟶ q i) (c : ℂ)
    (h : ∑ i, g i ≫ DaggerCategory.dagger (g i) = c • 𝟙 p) :
    (∀ i, g i = 0) ∨ ∃ r : ℝ, 0 < r ∧ c = r := by
  by_cases hall : ∀ i, g i = 0
  · exact Or.inl hall
  right
  obtain ⟨i₀, hi₀⟩ := not_forall.1 hall
  obtain ⟨J, _, s, w, hs₁, hs₂, hw₁, hw₂⟩ := exists_isometries p
  have hex : ∃ c₀, w c₀ ≫ g i₀ ≠ 0 := by
    by_contra hcon'
    have hcon : ∀ c, w c ≫ g i₀ = 0 := fun c => by_contra fun hc => hcon' ⟨c, hc⟩
    apply hi₀
    rw [← Category.id_comp (g i₀), ← hw₂, Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun c _ => by rw [Category.assoc, hcon c, Limits.comp_zero]
  obtain ⟨c₀, hc₀⟩ := hex
  have := hs₁ c₀
  have := hs₂ c₀
  choose r hr0 hr hrz using fun i => exists_comp_dagger_self_eq_smul (w c₀ ≫ g i)
  have hsum : ((∑ i, r i : ℝ) : ℂ) • 𝟙 (s c₀) = c • 𝟙 (s c₀) := by
    calc ((∑ i, r i : ℝ) : ℂ) • 𝟙 (s c₀)
        = ∑ i, (w c₀ ≫ g i) ≫ DaggerCategory.dagger (w c₀ ≫ g i) := by
          rw [Complex.ofReal_sum, Finset.sum_smul]
          exact Finset.sum_congr rfl fun i _ => (hr i).symm
      _ = w c₀ ≫ (∑ i, g i ≫ DaggerCategory.dagger (g i)) ≫ DaggerCategory.dagger (w c₀) := by
          rw [Preadditive.sum_comp, Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [DaggerCategory.dagger_comp, Category.assoc, Category.assoc]
      _ = c • 𝟙 (s c₀) := by
          rw [h, Linear.smul_comp, Linear.comp_smul, Category.id_comp, hw₁]
  have hc : c = ((∑ i, r i : ℝ) : ℂ) :=
    (smul_id_injective ℂ (id_ne_zero_of_simple (s c₀)) hsum).symm
  refine ⟨∑ i, r i, ?_, hc⟩
  have hpos : 0 < r i₀ := lt_of_le_of_ne (hr0 i₀) fun h0 => hc₀ (hrz i₀ h0.symm)
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun i _ => hr0 i) (Finset.mem_univ i₀))

end Isometries

end LinearProduct

namespace DeligneProduct

attribute [local instance] matCompletionLinear Mat_.daggerCategory

section Positive

variable {K : Type u₁} [Category.{v} K] [Preadditive K] [Linear ℂ K] [IsLocallyFinite ℂ K]
  [IsSemisimple K] [DaggerCategory K] [IsCStarCat K]
  {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear ℂ L] [IsLocallyFinite ℂ L]
  [IsSemisimple L] [DaggerCategory L] [IsCStarCat L]

/-- In the Deligne product of two semisimple C*-categories, `F† ≫ F = 0` only for `F = 0`. -/
theorem eq_zero_of_dagger_comp_self {M N : DeligneProduct ℂ K L} (F : M ⟶ N)
    (h : DaggerCategory.dagger F ≫ F = 0) : F = 0 := by
  ext i j
  have hsum : ∑ i, DaggerCategory.dagger (F i j) ≫
      DaggerCategory.dagger (DaggerCategory.dagger (F i j)) = (0 : ℂ) • 𝟙 (N.X j) := by
    rw [zero_smul]
    have hjj : (DaggerCategory.dagger F ≫ F) j j = 0 := by rw [h]; rfl
    rw [Mat_.comp_apply] at hjj
    rw [← hjj]
    exact Finset.sum_congr rfl fun i _ => by rw [DaggerCategory.dagger_dagger]; rfl
  rcases LinearProduct.forall_eq_zero_or_exists_pos (fun i => M.X i)
    (fun i => DaggerCategory.dagger (F i j)) 0 hsum with h0 | ⟨r, hr, h0⟩
  · exact (DaggerCategory.dagger_eq_zero_iff _).1 (h0 i)
  · exact absurd (Complex.ofReal_eq_zero.1 h0.symm) hr.ne'

/-- The dagger of the Deligne product of two semisimple C*-categories is positive. -/
theorem isPositiveDagger : IsPositiveDagger (DeligneProduct ℂ K L) := by
  intro M N F c hF hc
  have hex : ∃ i j, F i j ≠ 0 := by
    by_contra hcon
    apply hF
    ext i j
    by_contra hij
    exact hcon ⟨i, j, hij⟩
  obtain ⟨i, j, hij⟩ := hex
  have hsum : ∑ j, F i j ≫ DaggerCategory.dagger (F i j) = c • 𝟙 (M.X i) := by
    have hii : (F ≫ DaggerCategory.dagger F) i i = c • 𝟙 (M.X i) := by
      rw [hc]
      change c • (𝟙 M : M ⟶ M) i i = _
      rw [Mat_.id_apply_self]
    rw [Mat_.comp_apply] at hii
    exact hii
  rcases LinearProduct.forall_eq_zero_or_exists_pos (fun j => N.X j) (fun j => F i j) c hsum
    with h0 | h0
  · exact absurd (h0 j) hij
  · exact h0

end Positive

section Fusion

variable {K : Type u₁} [Category.{v} K] [Preadditive K] [Linear ℂ K] [MonoidalCategory K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K] [IsFusion ℂ K]
  {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear ℂ L] [MonoidalCategory L]
  [MonoidalPreadditive L] [MonoidalLinear ℂ L] [IsFusion ℂ L]

variable (K L) in
/-- The constructed Deligne product of two fusion categories over `ℂ` is a fusion category. -/
theorem isFusion : IsFusion ℂ (DeligneProduct ℂ K L) :=
  (isDeligneProduct_box ℂ K L).isFusion

variable [DaggerCategory K] [IsUnitaryFusion K] [DaggerCategory L] [IsUnitaryFusion L]

/-- The constructed Deligne product of two unitary fusion categories is a unitary fusion category,
for the dagger `(f ⊗ g)† = f† ⊗ g†` extended to matrices. -/
theorem isUnitaryFusion : @IsUnitaryFusion (DeligneProduct ℂ K L) _ _ _ _ (isFusion K L) _ := by
  let _ := isFusion K L
  have : FurtherNotions.IsProperMonoidalDagger (DeligneProduct ℂ K L) :=
    { eq_zero_of_dagger_comp_self := fun F h => eq_zero_of_dagger_comp_self F h
      dagger_tensorHom := fun F G => Mat_.dagger_tensorHom
        (LinearProduct.dagger_tensorHom IsUnitaryFusion.dagger_tensorHom
          IsUnitaryFusion.dagger_tensorHom) F G
      dagger_associator := Mat_.dagger_associator_hom
        (LinearProduct.dagger_associator_hom IsUnitaryFusion.dagger_associator
          IsUnitaryFusion.dagger_associator)
      dagger_leftUnitor := Mat_.dagger_leftUnitor_hom
        (LinearProduct.dagger_leftUnitor_hom IsUnitaryFusion.dagger_leftUnitor
          IsUnitaryFusion.dagger_leftUnitor)
      dagger_rightUnitor := Mat_.dagger_rightUnitor_hom
        (LinearProduct.dagger_rightUnitor_hom IsUnitaryFusion.dagger_rightUnitor
          IsUnitaryFusion.dagger_rightUnitor) }
  exact FurtherNotions.isUnitaryFusion_of_isPositiveDagger isPositiveDagger

end Fusion

section Braided

variable {K : Type u₁} [Category.{v} K] [Preadditive K] [Linear ℂ K] [MonoidalCategory K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K] [BraidedCategory K] [IsFusion ℂ K]
  {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear ℂ L] [MonoidalCategory L]
  [MonoidalPreadditive L] [MonoidalLinear ℂ L] [BraidedCategory L] [IsFusion ℂ L]

/-- The Müger centre of the constructed Deligne product of two braided fusion categories with
trivial Müger centres is trivial. -/
theorem hasTrivialMugerCenter (hK : HasTrivialMugerCenter K) (hL : HasTrivialMugerCenter L) :
    HasTrivialMugerCenter (DeligneProduct ℂ K L) := by
  have := isFusion K L
  let _ : RigidCategory (DeligneProduct ℂ K L) :=
    IsMultitensor.rigidCategory ℂ (DeligneProduct ℂ K L)
  exact hasTrivialMugerCenter_of_isDeligneProduct (isDeligneProduct_box ℂ K L)
    (isProdBraided_box ℂ K L) hK hL

variable [DaggerCategory K] [DaggerCategory L]

/-- The constructed Deligne product of two unitary braided fusion categories is a unitary braided
fusion category. -/
theorem isUnitaryBraidedFusion [IsUnitaryBraidedFusion K] [IsUnitaryBraidedFusion L] :
    @IsUnitaryBraidedFusion (DeligneProduct ℂ K L) _ _ _ _ _ (isFusion K L) _ := by
  let _ := isFusion K L
  exact
    { isUnitaryFusion with
      dagger_braiding := Mat_.dagger_braiding_hom
        (LinearProduct.dagger_braiding_hom IsUnitaryBraidedFusion.dagger_braiding
          IsUnitaryBraidedFusion.dagger_braiding) }

/-- The constructed Deligne product of two unitary modular categories is a unitary modular
category. -/
theorem isUnitaryModular [IsUnitaryModular K] [IsUnitaryModular L] :
    @IsUnitaryModular (DeligneProduct ℂ K L) _ _ _ _ _ (isFusion K L) _ := by
  let _ := isFusion K L
  exact
    { isUnitaryBraidedFusion with
      hasTrivialMugerCenter := hasTrivialMugerCenter IsUnitaryModular.hasTrivialMugerCenter
        IsUnitaryModular.hasTrivialMugerCenter }

end Braided

section Box

variable {K : Type u₁} [Category.{v} K] [Preadditive K] [Linear ℂ K] [DaggerCategory K]
  {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear ℂ L] [DaggerCategory L]

/-- The functor `box` commutes with the daggers: the dagger of the image of a pair of morphisms
is the image of the pair of their daggers. -/
theorem dagger_box_map {X X' : K} {Y Y' : L} (f : X ⟶ X') (g : Y ⟶ Y') :
    DaggerCategory.dagger ((box ℂ K L).map (Prod.mkHom f g)) =
      (box ℂ K L).map (Prod.mkHom (DaggerCategory.dagger f) (DaggerCategory.dagger g)) := by
  ext ⟨⟩ ⟨⟩
  exact LinearProduct.dagger_homMk (p := (X, Y)) (q := (X', Y')) f g

variable [MonoidalCategory K] [MonoidalPreadditive K] [MonoidalLinear ℂ K]
  [MonoidalCategory L] [MonoidalPreadditive L] [MonoidalLinear ℂ L]

/-- The tensorator of the functor `box` is unitary. -/
theorem dagger_μ_box (Z Z' : K × L) :
    DaggerCategory.dagger (Functor.LaxMonoidal.μ (box ℂ K L) Z Z') =
      Functor.OplaxMonoidal.δ (box ℂ K L) Z Z' := by
  change DaggerCategory.dagger (boxTensorIso ℂ K L Z Z').hom = (boxTensorIso ℂ K L Z Z').inv
  refine Mat_.dagger_mono (M := (box ℂ K L).obj Z ⊗ (box ℂ K L).obj Z')
    (N := (box ℂ K L).obj (Z ⊗ Z')) _ _ _ _ (fun _ => rfl) (fun _ => rfl) fun p => ?_
  rw [eqToHom_refl, Category.comp_id]
  exact DaggerCategory.dagger_id _

/-- The unit comparison of the functor `box` is unitary. -/
theorem dagger_ε_box :
    DaggerCategory.dagger (Functor.LaxMonoidal.ε (box ℂ K L)) =
      Functor.OplaxMonoidal.η (box ℂ K L) :=
  DaggerCategory.dagger_id _

end Box

end DeligneProduct

end TensorCat
