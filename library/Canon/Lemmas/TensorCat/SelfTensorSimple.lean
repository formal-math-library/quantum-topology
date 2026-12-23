/-
Objects that map non-trivially to their tensor square.
-/
import Canon.TensorCat.Graded
import Canon.Lemmas.TensorCat.GradedFamily
import Canon.Lemmas.TensorCat.RepParity
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Objects that map non-trivially to their tensor square

For a `k`-linear monoidal category `C`, `TensorCat.HasSelfTensorSimple k C` says that `C`
has an object `V` whose endomorphisms are the scalars, with no non-zero morphism to the unit
object and a non-zero morphism to `V ⊗ V`. In a fusion category these are the simple objects
`V ≠ 𝟙` that occur in `V ⊗ V`. The property is an obstruction to being built from vector
spaces by graded extensions:

* `TensorCat.HasSelfTensorSimple.of_isTensorEquivalent`: the property passes along tensor
  equivalences.
* `TensorCat.not_hasSelfTensorSimple_fgModuleCat`: the vector spaces have no such object.
* `TensorCat.Grading.component_one_of_end_scalar`: for a grading `γ` of `C` by a group, an
  object `V`, not zero, whose endomorphisms are the scalars and which has a non-zero
  morphism to `V ⊗ V`, is homogeneous of degree `1`: it is homogeneous because its identity
  is not a sum of two orthogonal non-zero idempotents, and its degree `g` satisfies
  `g = g * g`.
* `TensorCat.Grading.hasSelfTensorSimple_component_one`: if `C` has the property, so has
  the component of degree `1` of `γ`.

## The standard representation of the permutations of three letters

The permutations of three letters act on `k³` by permuting coordinates, and on the plane of
vectors whose coordinates add up to zero; this is the representation
`TensorCat.RepPermThree.std k` of Mathlib's `FDRep k (Equiv.Perm (Fin 3))`. When `2 ≠ 0` and
`3 ≠ 0` in `k`:

* its endomorphisms are the scalars (`exists_eq_smul_id`);
* it has no non-zero morphism to the trivial representation (`eq_zero_of_invariant`);
* `x ↦ ∑ i, x i • (c i ⊗ c i)`, with `c i` the vector with coordinate `2` at `i` and `-1`
  elsewhere, is a non-zero morphism to its tensor square (`squareLin`).

So the representations of the symmetric group on three letters have the property
(`hasSelfTensorSimple_rep_perm`).
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v₁ v₂ u₁ u₂

/-- A `k`-linear monoidal category has an object `V` that is not zero, all of whose
endomorphisms are scalar multiples of the identity, with no non-zero morphism to the unit
object and a non-zero morphism to `V ⊗ V`. -/
def HasSelfTensorSimple (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] : Prop :=
  ∃ V : C, 𝟙 V ≠ 0 ∧ (∀ φ : V ⟶ V, ∃ c : k, φ = c • 𝟙 V) ∧ (∀ φ : V ⟶ 𝟙_ C, φ = 0) ∧
    ∃ f : V ⟶ V ⊗ V, f ≠ 0

variable {k : Type w} [Field k]
  {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear k B] [MonoidalCategory B]

/-- The property `HasSelfTensorSimple` passes along a tensor equivalence: the image of the
object has the same endomorphisms, morphisms to the unit and morphisms to its tensor
square. -/
theorem HasSelfTensorSimple.of_isTensorEquivalent (h : HasSelfTensorSimple k A)
    (e : IsTensorEquivalent k A B) : HasSelfTensorSimple k B := by
  obtain ⟨V, h1, h2, h3, f, hf⟩ := h
  obtain ⟨F, hM, hF, hE⟩ := e
  have := hF.additive
  have := hF.linear
  have := hF.faithful
  refine ⟨F.obj V, ?_, ?_, ?_, F.map f ≫ Functor.OplaxMonoidal.δ F V V, ?_⟩
  · intro h0
    apply h1
    apply F.map_injective
    rw [F.map_id, F.map_zero]
    exact h0
  · intro φ
    obtain ⟨ψ, rfl⟩ := F.map_surjective φ
    obtain ⟨c, rfl⟩ := h2 ψ
    exact ⟨c, by rw [F.map_smul, F.map_id]⟩
  · intro φ
    obtain ⟨ψ, hψ⟩ := F.map_surjective (φ ≫ Functor.LaxMonoidal.ε F)
    rw [h3 ψ, F.map_zero] at hψ
    have h0 : φ ≫ Functor.LaxMonoidal.ε F ≫ Functor.OplaxMonoidal.η F = 0 := by
      rw [← Category.assoc, ← hψ, zero_comp]
    rwa [Functor.Monoidal.ε_η, Category.comp_id] at h0
  · intro h0
    apply hf
    apply F.map_injective
    rw [F.map_zero]
    have h4 : F.map f ≫ Functor.OplaxMonoidal.δ F V V ≫ Functor.LaxMonoidal.μ F V V = 0 := by
      rw [← Category.assoc, h0, zero_comp]
    rwa [Functor.Monoidal.δ_μ, Category.comp_id] at h4

/-- The category of finite-dimensional vector spaces has no object with the property: every
non-zero vector space has a non-zero morphism to the unit object. -/
theorem not_hasSelfTensorSimple_fgModuleCat : ¬ HasSelfTensorSimple k (FGModuleCat.{w} k) := by
  rintro ⟨V, h1, -, h3, -⟩
  have hV : ¬ IsZero V := fun h => h1 ((IsZero.iff_id_eq_zero V).1 h)
  have hunit : ¬ IsZero (𝟙_ (FGModuleCat.{w} k)) := by
    rw [fgModuleCat_isZero_iff_finrank]
    exact (Module.finrank_self k).trans_ne one_ne_zero
  obtain ⟨g, hg⟩ := RepParity.exists_hom_ne_zero_of_not_isZero hV hunit
  exact hg (h3 g)

end TensorCat

namespace TensorCat

namespace Grading

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w' w v₁ u₁

variable {k : Type w'} [Field k] {G : Type w} [Group G]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- A non-zero object whose endomorphisms are the scalars is homogeneous for every
grading. -/
theorem exists_component_of_end_scalar (γ : Grading G C) {V : C} (h1 : 𝟙 V ≠ 0)
    (h2 : ∀ φ : V ⟶ V, ∃ c : k, φ = c • 𝟙 V) : ∃ g : G, γ.component g V := by
  classical
  obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition V
  have htot : ∑ i, e.hom ≫ (b.π i ≫ b.ι i) ≫ e.inv = 𝟙 V := by
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, IsBilimit.total hb, Category.id_comp,
      e.hom_inv_id]
  have hex : ∃ i, e.hom ≫ (b.π i ≫ b.ι i) ≫ e.inv ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply h1
    rw [← htot]
    exact Finset.sum_eq_zero fun i _ => hcon i
  obtain ⟨i, hi⟩ := hex
  obtain ⟨c, hc⟩ := h2 (e.hom ≫ (b.π i ≫ b.ι i) ≫ e.inv)
  have hidem : (e.hom ≫ (b.π i ≫ b.ι i) ≫ e.inv) ≫ (e.hom ≫ (b.π i ≫ b.ι i) ≫ e.inv) =
      e.hom ≫ (b.π i ≫ b.ι i) ≫ e.inv := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, bicone_ι_π_self_assoc]
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hi (by rw [hc, zero_smul])
  have hc1 : c = 1 := by
    rw [hc, Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul] at hidem
    have h3 : (c * c - c) • 𝟙 V = 0 := by rw [sub_smul, hidem, sub_self]
    rcases smul_eq_zero.1 h3 with h4 | h4
    · have h5 : c * (c - 1) = 0 := by rw [mul_sub, mul_one]; exact h4
      rcases mul_eq_zero.1 h5 with h6 | h6
      · exact absurd h6 hc0
      · exact sub_eq_zero.1 h6
    · exact absurd h4 h1
  rw [hc1, one_smul] at hc
  have hiso : Y i ≅ V :=
    { hom := b.ι i ≫ e.inv
      inv := e.hom ≫ b.π i
      hom_inv_id := by simp
      inv_hom_id := by simpa using hc }
  exact ⟨d i, GradedFamily.of_iso γ.component γ.biproduct_mem hiso (hY i)⟩

/-- A non-zero object whose endomorphisms are the scalars and which has a non-zero morphism
to its tensor square is homogeneous of degree `1`. -/
theorem component_one_of_end_scalar (γ : Grading G C) {V : C} (h1 : 𝟙 V ≠ 0)
    (h2 : ∀ φ : V ⟶ V, ∃ c : k, φ = c • 𝟙 V) {f : V ⟶ V ⊗ V} (hf : f ≠ 0) :
    γ.component 1 V := by
  obtain ⟨g, hg⟩ := exists_component_of_end_scalar γ h1 h2
  have hgg : g = g * g := by
    by_contra hne
    exact hf (γ.eq_zero_of_ne hne hg (γ.tensor_mem hg hg) f)
  have hg1 : g = 1 := by
    have h3 : g * 1 = g * g := by rw [mul_one]; exact hgg
    exact (mul_left_cancel h3).symm
  exact hg1 ▸ hg

/-- If `C` has an object with the property `HasSelfTensorSimple`, then so has the component
of degree `1` of every grading of `C`. -/
theorem hasSelfTensorSimple_component_one (γ : Grading G C) (h : HasSelfTensorSimple k C) :
    HasSelfTensorSimple k (γ.component 1).FullSubcategory := by
  obtain ⟨V, h1, h2, h3, f, hf⟩ := h
  have hV : γ.component 1 V := component_one_of_end_scalar γ h1 h2 hf
  refine ⟨⟨V, hV⟩, ?_, ?_, ?_, ObjectProperty.homMk f, ?_⟩
  · intro h0
    apply h1
    have h4 := congrArg (fun t => (γ.component 1).ι.map t) h0
    simpa using h4
  · intro φ
    obtain ⟨c, hc⟩ := h2 φ.hom
    refine ⟨c, ?_⟩
    apply (γ.component 1).ι.map_injective
    rw [Functor.map_smul]
    exact hc
  · intro φ
    apply (γ.component 1).ι.map_injective
    rw [Functor.map_zero]
    exact h3 φ.hom
  · intro h0
    apply hf
    have h4 := congrArg (fun t => (γ.component 1).ι.map t) h0
    simpa using h4

end Grading

end TensorCat

open CategoryTheory MonoidalCategory Limits

universe u

noncomputable section

namespace TensorCat.RepPermThree

variable (k : Type u) [Field k]

/-- The vectors of `k³` whose coordinates add up to zero. -/
def sumZero : Submodule k (Fin 3 → k) :=
  LinearMap.ker (∑ i : Fin 3, (LinearMap.proj i : (Fin 3 → k) →ₗ[k] k))

variable {k}

/-- A vector lies in the plane exactly when its three coordinates add up to zero. -/
theorem mem_sumZero {x : Fin 3 → k} : x ∈ sumZero k ↔ x 0 + x 1 + x 2 = 0 := by
  simp [sumZero, Fin.sum_univ_three]

/-- The last coordinate of a vector of the plane is minus the sum of the first two. -/
theorem coe_two_eq (x : sumZero k) : (x : Fin 3 → k) 2 = -((x : Fin 3 → k) 0 + (x : Fin 3 → k) 1) := by
  have h := mem_sumZero.1 x.2
  linear_combination h

variable (k)

/-- A permutation of three letters acts on `k³` by permuting the coordinates. -/
def permLin (σ : Equiv.Perm (Fin 3)) : (Fin 3 → k) →ₗ[k] (Fin 3 → k) :=
  LinearMap.funLeft k k σ.symm

variable {k}

/-- Permuting the coordinates preserves the plane of coordinate sum zero. -/
theorem permLin_mem (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → k) (hx : x ∈ sumZero k) :
    permLin k σ x ∈ sumZero k := by
  have h1 : ∑ i : Fin 3, x (σ.symm i) = ∑ i : Fin 3, x i := Equiv.sum_comp σ.symm x
  have h2 : ∑ i : Fin 3, x i = 0 := by
    rw [Fin.sum_univ_three]
    exact mem_sumZero.1 hx
  rw [mem_sumZero]
  have h3 : permLin k σ x 0 + permLin k σ x 1 + permLin k σ x 2 = ∑ i : Fin 3, x (σ.symm i) := by
    rw [Fin.sum_univ_three]
    rfl
  rw [h3, h1, h2]

variable (k)

/-- The action of the permutations of three letters on the vectors of coordinate sum zero. -/
def stdRho : Equiv.Perm (Fin 3) →* (sumZero k →ₗ[k] sumZero k) where
  toFun σ := (permLin k σ).restrict (permLin_mem σ)
  map_one' := by
    ext x i
    rfl
  map_mul' σ τ := by
    ext x i
    rfl

variable {k}

/-- The coordinates of a permuted vector of the plane. -/
theorem stdRho_apply_coe (σ : Equiv.Perm (Fin 3)) (x : sumZero k) (i : Fin 3) :
    (stdRho k σ x : Fin 3 → k) i = (x : Fin 3 → k) (σ.symm i) := rfl

section Vectors

variable (k)

/-- The vector `(1, -1, 0)`. -/
def e₁ : sumZero k := ⟨![1, -1, 0], by rw [mem_sumZero]; simp⟩

/-- The vector `(0, 1, -1)`. -/
def e₂ : sumZero k := ⟨![0, 1, -1], by rw [mem_sumZero]; simp⟩

variable {k}

/-- The coordinates of `(1, -1, 0)`. -/
theorem e₁_coe (i : Fin 3) : (e₁ k : Fin 3 → k) i = ![1, -1, 0] i := rfl

/-- The coordinates of `(0, 1, -1)`. -/
theorem e₂_coe (i : Fin 3) : (e₂ k : Fin 3 → k) i = ![0, 1, -1] i := rfl

/-- The vector `(1, -1, 0)` is not zero. -/
theorem e₁_ne_zero : e₁ k ≠ 0 := by
  intro h
  have h1 : (e₁ k : Fin 3 → k) 0 = 0 := by rw [h]; rfl
  exact one_ne_zero (α := k) h1

/-- Every vector of coordinate sum zero is a combination of `(1, -1, 0)` and `(0, 1, -1)`. -/
theorem eq_smul_add_smul (x : sumZero k) :
    x = (x : Fin 3 → k) 0 • e₁ k + ((x : Fin 3 → k) 0 + (x : Fin 3 → k) 1) • e₂ k := by
  apply Subtype.ext
  funext i
  have h2 := coe_two_eq x
  fin_cases i
  · simp [e₁, e₂]
  · simp [e₁, e₂]
  · simp [e₁, e₂, h2]

/-- The transposition of `0` and `1` fixes `2`. -/
theorem swap01_two : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide

/-- The transposition of `1` and `2` fixes `0`. -/
theorem swap12_zero : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide

/-- The transposition of `0` and `1` changes the sign of `(1, -1, 0)`. -/
theorem stdRho_swap01_e₁ : stdRho k (Equiv.swap 0 1) (e₁ k) = -e₁ k := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [stdRho_apply_coe, e₁, swap01_two]

/-- The transposition of `1` and `2` changes the sign of `(0, 1, -1)`. -/
theorem stdRho_swap12_e₂ : stdRho k (Equiv.swap 1 2) (e₂ k) = -e₂ k := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [stdRho_apply_coe, e₂, swap12_zero]

/-- The transposition of `0` and `1` sends `(0, 1, -1)` to `(1, 0, -1)`. -/
theorem stdRho_swap01_e₂ : stdRho k (Equiv.swap 0 1) (e₂ k) = e₁ k + e₂ k := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [stdRho_apply_coe, e₁, e₂, swap01_two]

end Vectors

section Schur

/-- When `2 ≠ 0`, a linear endomorphism of the space of vectors of coordinate sum zero that
commutes with all permutations is a scalar. -/
theorem exists_eq_smul_id (h2 : (2 : k) ≠ 0) (L : sumZero k →ₗ[k] sumZero k)
    (hL : ∀ (σ : Equiv.Perm (Fin 3)) (x : sumZero k), L (stdRho k σ x) = stdRho k σ (L x)) :
    ∃ c : k, L = c • LinearMap.id := by
  -- the image of `e₁` is a multiple of `e₁`
  have h₁ : ∃ c : k, L (e₁ k) = c • e₁ k := by
    have ha := hL (Equiv.swap 0 1) (e₁ k)
    rw [stdRho_swap01_e₁, map_neg] at ha
    generalize L (e₁ k) = y at ha
    have ha0 := congrArg (fun z : sumZero k => (z : Fin 3 → k) 0) ha
    have ha2 := congrArg (fun z : sumZero k => (z : Fin 3 → k) 2) ha
    simp only [stdRho_apply_coe, Submodule.coe_neg, Pi.neg_apply, Equiv.symm_swap,
      Equiv.swap_apply_left, swap01_two] at ha0 ha2
    have ha2' : (y : Fin 3 → k) 2 = 0 := by
      have h : (2 : k) * (y : Fin 3 → k) 2 = 0 := by linear_combination -ha2
      exact (mul_eq_zero.1 h).resolve_left h2
    refine ⟨(y : Fin 3 → k) 0, Subtype.ext ?_⟩
    funext i
    fin_cases i
    · simp [e₁_coe]
    · simp [e₁_coe]; linear_combination -ha0
    · simp [e₁_coe, ha2']
  -- the image of `e₂` is a multiple of `e₂`
  have h₂ : ∃ c : k, L (e₂ k) = c • e₂ k := by
    have hb := hL (Equiv.swap 1 2) (e₂ k)
    rw [stdRho_swap12_e₂, map_neg] at hb
    generalize L (e₂ k) = y at hb
    have hb0 := congrArg (fun z : sumZero k => (z : Fin 3 → k) 0) hb
    have hb1 := congrArg (fun z : sumZero k => (z : Fin 3 → k) 1) hb
    simp only [stdRho_apply_coe, Submodule.coe_neg, Pi.neg_apply, Equiv.symm_swap,
      Equiv.swap_apply_left, swap12_zero] at hb0 hb1
    have hb0' : (y : Fin 3 → k) 0 = 0 := by
      have h : (2 : k) * (y : Fin 3 → k) 0 = 0 := by linear_combination -hb0
      exact (mul_eq_zero.1 h).resolve_left h2
    refine ⟨(y : Fin 3 → k) 1, Subtype.ext ?_⟩
    funext i
    fin_cases i
    · simp [e₂_coe, hb0']
    · simp [e₂_coe]
    · simp [e₂_coe]; linear_combination -hb1
  obtain ⟨c, hc⟩ := h₁
  obtain ⟨c', hc'⟩ := h₂
  -- the two multiples agree
  have hcc : c = c' := by
    have h := hL (Equiv.swap 0 1) (e₂ k)
    rw [stdRho_swap01_e₂, map_add, hc, hc', map_smul, stdRho_swap01_e₂] at h
    have h0 := congrArg (fun z : sumZero k => (z : Fin 3 → k) 0) h
    simpa [e₁_coe, e₂_coe] using h0
  subst hcc
  refine ⟨c, LinearMap.ext fun x => ?_⟩
  obtain ⟨s, t, rfl⟩ : ∃ s t : k, x = s • e₁ k + t • e₂ k := ⟨_, _, eq_smul_add_smul x⟩
  simp only [map_add, map_smul, hc, hc', LinearMap.smul_apply, LinearMap.id_coe, id_eq]

/-- When `2 ≠ 0`, a linear form on the space of vectors of coordinate sum zero that is
invariant under all permutations is zero. -/
theorem eq_zero_of_invariant (h2 : (2 : k) ≠ 0) (L : sumZero k →ₗ[k] k)
    (hL : ∀ (σ : Equiv.Perm (Fin 3)) (x : sumZero k), L (stdRho k σ x) = L x) : L = 0 := by
  have ha := hL (Equiv.swap 0 1) (e₁ k)
  rw [stdRho_swap01_e₁, map_neg] at ha
  have ha' : L (e₁ k) = 0 := by
    have h : (2 : k) * L (e₁ k) = 0 := by linear_combination -ha
    exact (mul_eq_zero.1 h).resolve_left h2
  have hb := hL (Equiv.swap 1 2) (e₂ k)
  rw [stdRho_swap12_e₂, map_neg] at hb
  have hb' : L (e₂ k) = 0 := by
    have h : (2 : k) * L (e₂ k) = 0 := by linear_combination -hb
    exact (mul_eq_zero.1 h).resolve_left h2
  apply LinearMap.ext
  intro x
  obtain ⟨s, t, rfl⟩ : ∃ s t : k, x = s • e₁ k + t • e₂ k := ⟨_, _, eq_smul_add_smul x⟩
  simp [ha', hb']

end Schur

section Square

open TensorProduct

variable (k)

/-- The vector with coordinate `2` at `i` and `-1` elsewhere. -/
def corner (i : Fin 3) : sumZero k :=
  ⟨fun j => if j = i then 2 else -1, by
    rw [mem_sumZero]
    fin_cases i <;> simp <;> ring⟩

variable {k}

/-- The coordinates of the vector with `2` at `i` and `-1` elsewhere. -/
theorem corner_coe (i j : Fin 3) : (corner k i : Fin 3 → k) j = if j = i then 2 else -1 := rfl

/-- A permutation `σ` sends the vector attached to `i` to the vector attached to `σ i`. -/
theorem stdRho_corner (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    stdRho k σ (corner k i) = corner k (σ i) := by
  apply Subtype.ext
  funext j
  rw [stdRho_apply_coe, corner_coe, corner_coe]
  simp only [Equiv.symm_apply_eq]

variable (k)

/-- The linear map `x ↦ ∑ i, x i • (corner i ⊗ corner i)` from the vectors of coordinate sum
zero to their tensor square. -/
def squareLin : sumZero k →ₗ[k] sumZero k ⊗[k] sumZero k :=
  ∑ i : Fin 3, ((LinearMap.proj i : (Fin 3 → k) →ₗ[k] k).comp (sumZero k).subtype).smulRight
    (corner k i ⊗ₜ[k] corner k i)

variable {k}

/-- The formula for the map to the tensor square. -/
theorem squareLin_apply (x : sumZero k) :
    squareLin k x = ∑ i : Fin 3, (x : Fin 3 → k) i • (corner k i ⊗ₜ[k] corner k i) := by
  simp [squareLin]

/-- The map to the tensor square commutes with the permutations. -/
theorem squareLin_comm (σ : Equiv.Perm (Fin 3)) (x : sumZero k) :
    squareLin k (stdRho k σ x) = TensorProduct.map (stdRho k σ) (stdRho k σ) (squareLin k x) := by
  rw [squareLin_apply, squareLin_apply, map_sum]
  simp only [map_smul, TensorProduct.map_tmul, stdRho_corner, stdRho_apply_coe]
  exact (Equiv.sum_comp σ fun j => (x : Fin 3 → k) (σ.symm j) • (corner k j ⊗ₜ[k] corner k j)).symm.trans
    (by simp)

/-- When `3 ≠ 0`, the map to the tensor square is not zero. -/
theorem squareLin_ne_zero (h3 : (3 : k) ≠ 0) : squareLin k ≠ 0 := by
  intro h
  let p : sumZero k →ₗ[k] k := (LinearMap.proj 0 : (Fin 3 → k) →ₗ[k] k).comp (sumZero k).subtype
  let Λ : sumZero k ⊗[k] sumZero k →ₗ[k] k := TensorProduct.lift ((LinearMap.mul k k).compl₁₂ p p)
  have h1 : Λ (squareLin k (e₁ k)) = 3 := by
    rw [squareLin_apply, map_sum, Fin.sum_univ_three]
    simp only [map_smul, Λ, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      p, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.proj_apply, corner_coe, e₁_coe]
    simp
    norm_num
  rw [h, LinearMap.zero_apply, map_zero] at h1
  exact h3 h1.symm

end Square

section Rep

open RepParity

variable (k)

/-- The two-dimensional representation of the permutations of three letters on the vectors
of coordinate sum zero. -/
def std : FDRep k (Equiv.Perm (Fin 3)) := FDRep.of (stdRho k)

variable {k}

/-- When `2 ≠ 0` and `3 ≠ 0` in `k`, the two-dimensional representation of the permutations of
three letters is not zero, has only the scalars as endomorphisms, has no non-zero morphism to
the trivial representation and has a non-zero morphism to its tensor square. -/
theorem hasSelfTensorSimple_rep_perm (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) :
    HasSelfTensorSimple k (FDRep k (Equiv.Perm (Fin 3))) := by
  refine ⟨std k, ?_, ?_, ?_, mkHom (V := std k) (W := std k ⊗ std k) (squareLin k) ?_, ?_⟩
  · intro h
    have h1 : lin (𝟙 (std k)) (e₁ k) = lin (0 : std k ⟶ std k) (e₁ k) := by rw [h]
    exact e₁_ne_zero h1
  · intro φ
    obtain ⟨c, hc⟩ := exists_eq_smul_id h2 (lin φ) (fun σ x => lin_comm φ σ x)
    exact ⟨c, hom_ext_lin hc⟩
  · intro φ
    apply hom_ext_lin
    rw [lin_zero]
    exact eq_zero_of_invariant h2 (lin φ) (fun σ x => (lin_comm φ σ x).trans (unit_ρ_apply σ _))
  · intro σ x
    rw [tensor_ρ_apply]
    exact squareLin_comm σ x
  · intro h
    exact squareLin_ne_zero h3 (congrArg lin h)

end Rep

end TensorCat.RepPermThree
