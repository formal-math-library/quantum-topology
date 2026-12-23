/-
The projections onto the homogeneous components of the objects of a graded monoidal category.
-/
import Canon.TensorCat.Graded
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Homogeneous components in a graded category

Let `γ : TensorCat.Grading G C`. For an object `X` and a degree `a` there is exactly one
endomorphism of `X` that fixes every morphism from a homogeneous object of degree `a` to `X`
and kills every morphism from a homogeneous object of another degree to `X`
(`TensorCat.Grading.existsUnique_proj`). This endomorphism is `γ.proj a X`, the projection
onto the part of `X` of degree `a`. For any decomposition of `X` into homogeneous objects it is
the sum of the idempotents of the summands of degree `a`
(`TensorCat.Grading.proj_eq_decompositionProj`).

The projections are natural in `X` (`proj_naturality`), orthogonal idempotents
(`proj_comp_proj`), they vanish outside the finite set `γ.degrees X` of the degrees of `X` and
add up to `𝟙 X` over it (`sum_degrees_proj`; over all of `G` when `G` is finite, `sum_proj`),
they are `𝟙` or `0` on homogeneous objects (`proj_of_mem`), and they are compatible with the
tensor product (`tensorHom_proj_comp_proj`) and the unit object (`proj_one_unit`).
-/

namespace TensorCat

namespace Grading

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

variable {G : Type w} [Group G] [DecidableEq G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C]

/-- For an isomorphism `e` from `X` to a direct sum of objects `Y i`, the `i`-th of which is
given the degree `g i`, the endomorphism of `X` that projects onto the summands of degree `a`
and kills the others. -/
def decompositionProj {X : C} {n : ℕ} (g : Fin n → G) {Y : Fin n → C} (b : Bicone Y)
    (e : X ≅ b.pt) (a : G) : X ⟶ X :=
  ∑ i with g i = a, e.hom ≫ b.π i ≫ b.ι i ≫ e.inv

omit [Group G] [DecidableEq G] [MonoidalCategory C] in
theorem sum_bicone_idem {X : C} {n : ℕ} {Y : Fin n → C} {b : Bicone Y} (hb : b.IsBilimit)
    (e : X ≅ b.pt) : ∑ i, e.hom ≫ b.π i ≫ b.ι i ≫ e.inv = 𝟙 X := by
  calc ∑ i, e.hom ≫ b.π i ≫ b.ι i ≫ e.inv = e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv := by
        simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    _ = 𝟙 X := by rw [IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id]

/-- The projections attached to decompositions into homogeneous objects commute with all
morphisms, whatever the decompositions of the source and of the target. -/
theorem decompositionProj_comp (γ : Grading G C) {X X' : C} {n n' : ℕ} {g : Fin n → G}
    {g' : Fin n' → G} {Y : Fin n → C} {Y' : Fin n' → C} {b : Bicone Y} {b' : Bicone Y'}
    (hY : ∀ i, γ.component (g i) (Y i)) (hY' : ∀ j, γ.component (g' j) (Y' j))
    (hb : b.IsBilimit) (hb' : b'.IsBilimit) (e : X ≅ b.pt) (e' : X' ≅ b'.pt) (f : X ⟶ X')
    (a : G) : decompositionProj g b e a ≫ f = f ≫ decompositionProj g' b' e' a := by
  have key : ∀ i j, g i ≠ g' j → (e.hom ≫ b.π i ≫ b.ι i ≫ e.inv) ≫ f ≫
      (e'.hom ≫ b'.π j ≫ b'.ι j ≫ e'.inv) = 0 := by
    intro i j hij
    have h0 : (b.ι i ≫ e.inv) ≫ f ≫ (e'.hom ≫ b'.π j) = 0 :=
      γ.eq_zero_of_ne hij (hY i) (hY' j) _
    calc (e.hom ≫ b.π i ≫ b.ι i ≫ e.inv) ≫ f ≫ (e'.hom ≫ b'.π j ≫ b'.ι j ≫ e'.inv)
        = (e.hom ≫ b.π i) ≫ ((b.ι i ≫ e.inv) ≫ f ≫ (e'.hom ≫ b'.π j)) ≫ (b'.ι j ≫ e'.inv) := by
          simp only [Category.assoc]
      _ = 0 := by rw [h0, zero_comp, comp_zero]
  calc decompositionProj g b e a ≫ f
      = decompositionProj g b e a ≫ f ≫ ∑ j, e'.hom ≫ b'.π j ≫ b'.ι j ≫ e'.inv := by
        rw [sum_bicone_idem hb' e', Category.comp_id]
    _ = ∑ i with g i = a, ∑ j with g' j = a, (e.hom ≫ b.π i ≫ b.ι i ≫ e.inv) ≫ f ≫
          (e'.hom ≫ b'.π j ≫ b'.ι j ≫ e'.inv) := by
        rw [decompositionProj, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Preadditive.comp_sum, Preadditive.comp_sum]
        symm
        refine Finset.sum_filter_of_ne fun j _ hne => ?_
        by_contra h
        exact hne (key i j (by rw [(Finset.mem_filter.1 hi).2]; exact Ne.symm h))
    _ = ∑ j with g' j = a, ∑ i with g i = a, (e.hom ≫ b.π i ≫ b.ι i ≫ e.inv) ≫ f ≫
          (e'.hom ≫ b'.π j ≫ b'.ι j ≫ e'.inv) := Finset.sum_comm
    _ = (∑ i, e.hom ≫ b.π i ≫ b.ι i ≫ e.inv) ≫ f ≫ decompositionProj g' b' e' a := by
        rw [decompositionProj, Preadditive.comp_sum, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Preadditive.sum_comp]
        refine Finset.sum_filter_of_ne fun i _ hne => ?_
        by_contra h
        exact hne (key i j (by rw [(Finset.mem_filter.1 hj).2]; exact h))
    _ = f ≫ decompositionProj g' b' e' a := by rw [sum_bicone_idem hb e, Category.id_comp]

/-- A morphism from a homogeneous object of degree `h` to `X` is fixed by the projection
attached to a decomposition of `X` into homogeneous objects onto the summands of degree `h`
and killed by the projections onto the summands of the other degrees. -/
theorem comp_decompositionProj_of_mem (γ : Grading G C) {Z X : C} {h : G}
    (hZ : γ.component h Z) {n : ℕ} {g : Fin n → G} {Y : Fin n → C} {b : Bicone Y}
    (hY : ∀ i, γ.component (g i) (Y i)) (hb : b.IsBilimit) (e : X ≅ b.pt) (f : Z ⟶ X) (a : G) :
    f ≫ decompositionProj g b e a = if a = h then f else 0 := by
  have key : ∀ i, g i ≠ h → f ≫ e.hom ≫ b.π i ≫ b.ι i ≫ e.inv = 0 := by
    intro i hi
    have h0 : f ≫ e.hom ≫ b.π i = 0 := γ.eq_zero_of_ne (Ne.symm hi) hZ (hY i) _
    rw [← Category.assoc, ← Category.assoc, Category.assoc f, h0, zero_comp]
  rw [decompositionProj, Preadditive.comp_sum]
  split_ifs with hah
  · subst hah
    conv_rhs => rw [← Category.comp_id f, ← sum_bicone_idem hb e, Preadditive.comp_sum]
    refine Finset.sum_filter_of_ne fun i _ hne => ?_
    by_contra hi
    exact hne (key i hi)
  · refine Finset.sum_eq_zero fun i hi => key i ?_
    rw [(Finset.mem_filter.1 hi).2]
    exact hah

/-- In a graded category an object `X` has exactly one endomorphism that fixes every morphism
from a homogeneous object of degree `a` to `X` and kills every morphism from a homogeneous
object of another degree to `X`. -/
theorem existsUnique_proj (γ : Grading G C) (a : G) (X : C) :
    ∃! p : X ⟶ X, (∀ (Z : C) (f : Z ⟶ X), γ.component a Z → f ≫ p = f) ∧
      ∀ (b : G) (Z : C) (f : Z ⟶ X), b ≠ a → γ.component b Z → f ≫ p = 0 := by
  obtain ⟨n, g, Y, c, hY, ⟨hc⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  refine ⟨decompositionProj g c e a, ⟨fun Z f hZ => ?_, fun b Z f hb hZ => ?_⟩, ?_⟩
  · rw [comp_decompositionProj_of_mem γ hZ hY hc e f a, if_pos rfl]
  · rw [comp_decompositionProj_of_mem γ hZ hY hc e f a, if_neg (Ne.symm hb)]
  · rintro p ⟨h₁, h₂⟩
    calc p = (∑ i, e.hom ≫ c.π i ≫ c.ι i ≫ e.inv) ≫ p := by
          rw [sum_bicone_idem hc e, Category.id_comp]
      _ = ∑ i, if g i = a then e.hom ≫ c.π i ≫ c.ι i ≫ e.inv else 0 := by
          rw [Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hassoc : (e.hom ≫ c.π i ≫ c.ι i ≫ e.inv) ≫ p =
              e.hom ≫ c.π i ≫ (c.ι i ≫ e.inv) ≫ p := by simp only [Category.assoc]
          rw [hassoc]
          split_ifs with hi
          · rw [h₁ (Y i) (c.ι i ≫ e.inv) (hi ▸ hY i)]
          · rw [h₂ (g i) (Y i) (c.ι i ≫ e.inv) hi (hY i), comp_zero, comp_zero]
      _ = decompositionProj g c e a := by rw [decompositionProj, Finset.sum_filter]

/-- The projection of `X` onto its part of degree `a` in a graded category: the unique
endomorphism of `X` that fixes every morphism from a homogeneous object of degree `a` to `X`
and kills every morphism from a homogeneous object of another degree to `X`
(`existsUnique_proj`). For a decomposition of `X` into homogeneous objects it is the sum of
the idempotents of the summands of degree `a` (`proj_eq_decompositionProj`). -/
noncomputable def proj (γ : Grading G C) (a : G) (X : C) : X ⟶ X :=
  Exists.choose (existsUnique_proj γ a X)

variable (γ : Grading G C)

/-- A morphism out of a homogeneous object of degree `h` is fixed by the projection onto the
part of degree `h` of its target and killed by the other projections. -/
theorem comp_proj_of_mem {Z X : C} {h : G} (hZ : γ.component h Z) (f : Z ⟶ X) (a : G) :
    f ≫ γ.proj a X = if a = h then f else 0 := by
  have hp := (Exists.choose_spec (existsUnique_proj γ a X)).1
  split_ifs with hah
  · subst hah
    exact hp.1 Z f hZ
  · exact hp.2 h Z f (Ne.symm hah) hZ

/-- The projection onto the part of degree `a` is computed by any decomposition into
homogeneous objects. -/
theorem proj_eq_decompositionProj {X : C} {n : ℕ} {g : Fin n → G} {Y : Fin n → C}
    {b : Bicone Y} (hY : ∀ i, γ.component (g i) (Y i)) (hb : b.IsBilimit) (e : X ≅ b.pt)
    (a : G) : γ.proj a X = decompositionProj g b e a :=
  (existsUnique_proj γ a X).unique (Exists.choose_spec (existsUnique_proj γ a X)).1
    ⟨fun Z f hZ => by rw [comp_decompositionProj_of_mem γ hZ hY hb e f a, if_pos rfl],
      fun c Z f hc hZ => by
        rw [comp_decompositionProj_of_mem γ hZ hY hb e f a, if_neg (Ne.symm hc)]⟩

/-- The projections onto the parts of degree `a` are natural. -/
theorem proj_naturality (a : G) {X Y : C} (f : X ⟶ Y) : γ.proj a X ≫ f = f ≫ γ.proj a Y := by
  obtain ⟨n, g, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  obtain ⟨m, g', T, b', hT, ⟨hb'⟩, ⟨e'⟩⟩ := γ.exists_decomposition Y
  rw [proj_eq_decompositionProj γ hS hb e a, proj_eq_decompositionProj γ hT hb' e' a]
  exact decompositionProj_comp γ hS hT hb hb' e e' f a

/-- On a homogeneous object of degree `h` the projection onto the part of degree `a` is the
identity when `a = h` and zero otherwise. -/
theorem proj_of_mem {X : C} {h : G} (hX : γ.component h X) (a : G) :
    γ.proj a X = if a = h then 𝟙 X else 0 := by
  rw [← comp_proj_of_mem γ hX (𝟙 X) a, Category.id_comp]

/-- The projections onto the parts of different degrees are orthogonal idempotents. -/
theorem proj_comp_proj (a b : G) (X : C) :
    γ.proj a X ≫ γ.proj b X = if a = b then γ.proj a X else 0 := by
  obtain ⟨n, g, Y, c, hY, ⟨hc⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  have key : ∀ i, g i = a → (e.hom ≫ c.π i ≫ c.ι i ≫ e.inv) ≫ γ.proj b X =
      if a = b then e.hom ≫ c.π i ≫ c.ι i ≫ e.inv else 0 := by
    intro i hi
    have h0 := comp_proj_of_mem γ (hY i) (c.ι i ≫ e.inv) b
    rw [hi] at h0
    calc (e.hom ≫ c.π i ≫ c.ι i ≫ e.inv) ≫ γ.proj b X
        = (e.hom ≫ c.π i) ≫ (c.ι i ≫ e.inv) ≫ γ.proj b X := by simp only [Category.assoc]
      _ = _ := by
        rw [h0]
        by_cases hab : a = b
        · rw [if_pos hab, if_pos hab.symm, Category.assoc]
        · rw [if_neg hab, if_neg (Ne.symm hab), comp_zero]
  conv_lhs => rw [proj_eq_decompositionProj γ hY hc e a, decompositionProj, Preadditive.sum_comp]
  rw [Finset.sum_congr rfl fun i hi => key i (Finset.mem_filter.1 hi).2]
  split_ifs with hab
  · rw [proj_eq_decompositionProj γ hY hc e a, decompositionProj]
  · exact Finset.sum_const_zero

/-- The projections onto the parts of all degrees add up to the identity. -/
theorem sum_proj [Fintype G] (X : C) : ∑ a, γ.proj a X = 𝟙 X := by
  obtain ⟨n, g, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  simp only [proj_eq_decompositionProj γ hY hb e, decompositionProj]
  rw [Finset.sum_fiberwise, sum_bicone_idem hb e]

/-- An object has non-zero parts in finitely many degrees only. -/
theorem finite_setOf_proj_ne_zero (X : C) : {a : G | γ.proj a X ≠ 0}.Finite := by
  obtain ⟨n, g, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  refine (Set.finite_range g).subset fun a ha => ?_
  by_contra hna
  refine ha ?_
  rw [proj_eq_decompositionProj γ hY hb e a, decompositionProj]
  refine Finset.sum_eq_zero fun i hi => ?_
  exact absurd ⟨i, (Finset.mem_filter.1 hi).2⟩ hna

/-- The degrees of an object of a graded category: the finite set of the degrees `a` in which
the object has a non-zero part. -/
noncomputable def degrees (X : C) : Finset G :=
  (γ.finite_setOf_proj_ne_zero X).toFinset

theorem mem_degrees {X : C} {a : G} : a ∈ γ.degrees X ↔ γ.proj a X ≠ 0 := by
  rw [degrees, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

theorem proj_eq_zero_of_notMem_degrees {X : C} {a : G} (h : a ∉ γ.degrees X) :
    γ.proj a X = 0 := by
  by_contra h0
  exact h ((mem_degrees γ).2 h0)

/-- The projections onto the parts of an object in its degrees add up to the identity. -/
theorem sum_degrees_proj (X : C) : ∑ a ∈ γ.degrees X, γ.proj a X = 𝟙 X := by
  obtain ⟨n, g, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  have hsub : γ.degrees X ⊆ Finset.univ.image g := by
    intro a ha
    by_contra hna
    refine (mem_degrees γ).1 ha ?_
    rw [proj_eq_decompositionProj γ hY hb e a, decompositionProj]
    refine Finset.sum_eq_zero fun i hi => ?_
    exact absurd (Finset.mem_image.2 ⟨i, Finset.mem_univ i, (Finset.mem_filter.1 hi).2⟩) hna
  rw [Finset.sum_subset hsub fun a _ ha => proj_eq_zero_of_notMem_degrees γ ha]
  simp only [proj_eq_decompositionProj γ hY hb e, decompositionProj]
  rw [Finset.sum_fiberwise_of_maps_to fun i _ => Finset.mem_image_of_mem g (Finset.mem_univ i),
    sum_bicone_idem hb e]

/-- The projection of the unit object onto its part of degree `1` is the identity. -/
theorem proj_one_unit : γ.proj 1 (𝟙_ C) = 𝟙 (𝟙_ C) := by
  rw [proj_of_mem γ γ.unit_mem, if_pos rfl]

/-- The tensor product of the parts of degrees `a` and `b` lies in degree `a * b`. -/
theorem tensorHom_proj_comp_proj [MonoidalPreadditive C] (a b g : G) (X Y : C) :
    (γ.proj a X ⊗ₘ γ.proj b Y) ≫ γ.proj g (X ⊗ Y) =
      if a * b = g then γ.proj a X ⊗ₘ γ.proj b Y else 0 := by
  obtain ⟨n, gX, S, c, hS, ⟨hc⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  obtain ⟨m, gY, T, d, hT, ⟨hd⟩, ⟨e'⟩⟩ := γ.exists_decomposition Y
  have key : ∀ i j, gX i = a → gY j = b →
      ((e.hom ≫ c.π i ≫ c.ι i ≫ e.inv) ⊗ₘ (e'.hom ≫ d.π j ≫ d.ι j ≫ e'.inv)) ≫
        γ.proj g (X ⊗ Y) = if a * b = g then
          (e.hom ≫ c.π i ≫ c.ι i ≫ e.inv) ⊗ₘ (e'.hom ≫ d.π j ≫ d.ι j ≫ e'.inv) else 0 := by
    intro i j hi hj
    have h0 := comp_proj_of_mem γ (γ.tensor_mem (hS i) (hT j))
      ((c.ι i ≫ e.inv) ⊗ₘ (d.ι j ≫ e'.inv)) g
    rw [hi, hj] at h0
    calc ((e.hom ≫ c.π i ≫ c.ι i ≫ e.inv) ⊗ₘ (e'.hom ≫ d.π j ≫ d.ι j ≫ e'.inv)) ≫
          γ.proj g (X ⊗ Y)
        = ((e.hom ≫ c.π i) ⊗ₘ (e'.hom ≫ d.π j)) ≫ ((c.ι i ≫ e.inv) ⊗ₘ (d.ι j ≫ e'.inv)) ≫
            γ.proj g (X ⊗ Y) := by
          rw [tensorHom_comp_tensorHom_assoc]
          simp only [Category.assoc]
      _ = _ := by
        rw [h0]
        by_cases hab : a * b = g
        · rw [if_pos hab, if_pos hab.symm, tensorHom_comp_tensorHom]
          simp only [Category.assoc]
        · rw [if_neg hab, if_neg (Ne.symm hab), comp_zero]
  have hX := proj_eq_decompositionProj γ hS hc e a
  have hY := proj_eq_decompositionProj γ hT hd e' b
  rw [hX, hY]
  simp only [decompositionProj, sum_tensor, tensor_sum, Preadditive.sum_comp]
  rw [Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi =>
    key i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2]
  split_ifs with hab
  · rfl
  · simp only [Finset.sum_const_zero]

end Grading

end TensorCat
