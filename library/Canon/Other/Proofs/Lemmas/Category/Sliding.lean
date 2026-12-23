import Canon.Other.Proofs.Lemmas.Category.Split.Semisimple
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Sliding over a weighted sum of closed strands

Let `s` be a finite orthogonal family in a linear monoidal category, with two-sided duals `D i`,
through which the products with an object `U` decompose, as happens when `s` splits the category
or a tensor subcategory containing `U`, and let the bent composition pairings of these
decompositions agree; a cyclic trace compatible with the two partial traces gives this. For a
natural endomorphism `β W` of `W ⊗ V`, the sum over `i` of the partial traces over `s i` of `β (s i
⊗ U)`, weighted by the dimensions of the `s i`, is the same sum for `U = 𝟙` with `U` put beside it.
With `β` a double braiding this is the handle slide behind the orthogonality relations of the
S-matrix.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits

namespace Canon

universe w v u

/-- Two dual pairs of finite families with proportional Gram matrices give proportional values
of a bilinear map on their canonical elements. -/
theorem smul_sum_eq_smul_sum_of_dual {k A B M α γ : Type*} [CommRing k] [AddCommGroup A]
    [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup M] [Module k M] [Fintype α]
    [Fintype γ] [DecidableEq α] [DecidableEq γ] (P : A →ₗ[k] B →ₗ[k] k) (T : A →ₗ[k] B →ₗ[k] M)
    (a : α → A) (b : α → B) (a' : γ → A) (b' : γ → B) (c c' : k)
    (hab : ∀ i j, P (a i) (b j) = if i = j then c else 0)
    (hab' : ∀ i j, P (a' i) (b' j) = if i = j then c' else 0)
    (ha : ∀ i, a' i ∈ Submodule.span k (Set.range a))
    (hb : ∀ i, b i ∈ Submodule.span k (Set.range b')) :
    c' • ∑ i, T (a i) (b i) = c • ∑ j, T (a' j) (b' j) := by
  choose y hy using fun j => Submodule.mem_span_range_iff_exists_fun k |>.mp (ha j)
  choose x hx using fun i => Submodule.mem_span_range_iff_exists_fun k |>.mp (hb i)
  have key : ∀ i j, x i j * c' = y j i * c := fun i j => by
    have h1 : P (a' j) (b i) = y j i * c := by
      simp [← hy j, map_sum, LinearMap.sum_apply, hab]
    have h2 : P (a' j) (b i) = x i j * c' := by
      simp [← hx i, map_sum, hab']
    rw [← h1, h2]
  calc c' • ∑ i, T (a i) (b i) = ∑ i, ∑ j, (x i j * c') • T (a i) (b' j) := by
        simp only [← hx, map_sum, map_smul, Finset.smul_sum, smul_smul, mul_comm c']
    _ = ∑ j, ∑ i, (y j i * c) • T (a i) (b' j) := by
        simp only [key]; exact Finset.sum_comm
    _ = c • ∑ j, T (a' j) (b' j) := by
        simp only [← hy, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
          Finset.smul_sum, smul_smul, mul_comm c]

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The left partial trace over `S` of `g : S ⊗ A ⟶ S ⊗ B`, formed with a dual `D` of `S` on
both sides. -/
def loopLeft (S D : C) [ExactPairing S D] [ExactPairing D S] {A B : C} (g : S ⊗ A ⟶ S ⊗ B) :
    A ⟶ B :=
  (λ_ A).inv ≫ η_ D S ▷ A ≫ (α_ D S A).hom ≫ D ◁ g ≫ (α_ D S B).inv ≫ ε_ S D ▷ B ≫ (λ_ B).hom

/-- The right partial trace over `D` of `g : A ⊗ D ⟶ B ⊗ D`, formed with a dual `S` of `D` on
both sides. -/
def loopRight (S D : C) [ExactPairing S D] [ExactPairing D S] {A B : C} (g : A ⊗ D ⟶ B ⊗ D) :
    A ⟶ B :=
  (ρ_ A).inv ≫ A ◁ η_ D S ≫ (α_ A D S).inv ≫ g ▷ S ≫ (α_ B D S).hom ≫ B ◁ ε_ S D ≫ (ρ_ B).hom

end

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {ι : Type w} [Fintype ι]
  {s D : ι → C}

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A finite splitting family decomposes every object, with the injections and projections dual
to one another. -/
theorem IsSplittingFamily.exists_dual_decomposition (h : IsSplittingFamily k s) (X : C) :
    ∃ (α : Type w) (_ : Fintype α) (c : α → ι) (p : ∀ a, X ⟶ s (c a)) (q : ∀ a, s (c a) ⟶ X),
      (∑ a, p a ≫ q a = 𝟙 X) ∧ (∀ a, q a ≫ p a = 𝟙 _) ∧ (∀ a b, a ≠ b → q a ≫ p b = 0) := by
  classical
  obtain ⟨π, ι', ht, hd⟩ := h.exists_total X Finset.univ fun i hi => absurd (Finset.mem_univ i) hi
  refine ⟨Σ i : (Finset.univ : Finset ι), Fin (Module.finrank k (s i ⟶ X)), inferInstance,
    fun p => p.1, π, ι', ht, fun ⟨i, b⟩ => by simpa using hd i b b, ?_⟩
  rintro ⟨i, b⟩ ⟨i', b'⟩ hne
  by_cases hi : i = i'
  · subst hi
    have hbb : b ≠ b' := fun e => hne (by rw [e])
    simpa [hbb] using hd i b b'
  · exact h.eq_zero _ _ (fun e => hi (Subtype.ext e)) _

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype ι] in
/-- A map into a member of an orthogonal family of objects with scalar endomorphisms is spanned by
the projections onto that member of a decomposition of its source. -/
theorem mem_span_projections (hzero : ∀ i j, i ≠ j → ∀ f : s i ⟶ s j, f = 0)
    (hsmul : ∀ i (f : s i ⟶ s i), ∃ c : k, f = c • 𝟙 (s i)) {X : C} {α : Type w}
    [Fintype α] {c : α → ι} {p : ∀ a, X ⟶ s (c a)} {q : ∀ a, s (c a) ⟶ X}
    (ht : ∑ a, p a ≫ q a = 𝟙 X) {j : ι} (f : X ⟶ s j) :
    f ∈ Submodule.span k
      (Set.range fun a : {a // c a = j} => p a.1 ≫ eqToHom (congrArg s a.2)) := by
  rw [← Category.id_comp f, ← ht, Preadditive.sum_comp]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [Category.assoc]
  by_cases ha : c a = j
  · subst ha
    obtain ⟨r, hr⟩ := hsmul _ (q a ≫ f)
    rw [hr, Linear.comp_smul, Category.comp_id]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, rfl⟩, by simp⟩)
  · rw [hzero _ _ ha (q a ≫ f), comp_zero]
    exact Submodule.zero_mem _

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype ι] in
/-- A map out of a member of an orthogonal family of objects with scalar endomorphisms is spanned
by the injections of that member in a decomposition of its target. -/
theorem mem_span_injections (hzero : ∀ i j, i ≠ j → ∀ f : s i ⟶ s j, f = 0)
    (hsmul : ∀ i (f : s i ⟶ s i), ∃ c : k, f = c • 𝟙 (s i)) {X : C} {α : Type w}
    [Fintype α] {c : α → ι} {p : ∀ a, X ⟶ s (c a)} {q : ∀ a, s (c a) ⟶ X}
    (ht : ∑ a, p a ≫ q a = 𝟙 X) {j : ι} (f : s j ⟶ X) :
    f ∈ Submodule.span k
      (Set.range fun a : {a // c a = j} => eqToHom (congrArg s a.2.symm) ≫ q a.1) := by
  rw [← Category.comp_id f, ← ht, Preadditive.comp_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [← Category.assoc]
  by_cases ha : c a = j
  · subst ha
    obtain ⟨r, hr⟩ := hsmul _ (f ≫ p a)
    rw [hr, Linear.smul_comp, Category.id_comp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, rfl⟩, by simp⟩)
  · rw [hzero _ _ (Ne.symm ha) (f ≫ p a), zero_comp]
    exact Submodule.zero_mem _

variable [∀ i, ExactPairing (s i) (D i)] [∀ i, ExactPairing (D i) (s i)]

/-- The slide, relative to a family: a weighted sum of closed strands absorbs a parallel strand
`U` as soon as the products of `U` with the family decompose through it and some bilinear forms on
the bent morphisms give the composition pairings, scaled by the weights. -/
theorem sum_smul_loopLeft_eq_whiskerLeft_of_pairing
    (hzero : ∀ i j, i ≠ j → ∀ f : s i ⟶ s j, f = 0)
    (hsmul : ∀ i (f : s i ⟶ s i), ∃ c : k, f = c • 𝟙 (s i))
    (hzero' : ∀ i j, i ≠ j → ∀ f : D i ⟶ D j, f = 0)
    (hsmul' : ∀ i (f : D i ⟶ D i), ∃ c : k, f = c • 𝟙 (D i))
    {V : C} (β : ∀ W : C, W ⊗ V ⟶ W ⊗ V)
    (hβ : ∀ {W W' : C} (f : W ⟶ W'), f ▷ V ≫ β W' = β W ≫ f ▷ V) (U : C)
    (hdec : ∀ i, ∃ (α : Type w) (_ : Fintype α) (c : α → ι) (p : ∀ a, s i ⊗ U ⟶ s (c a))
      (q : ∀ a, s (c a) ⟶ s i ⊗ U),
        (∑ a, p a ≫ q a = 𝟙 _) ∧ (∀ a, q a ≫ p a = 𝟙 _) ∧ (∀ a b, a ≠ b → q a ≫ p b = 0))
    (hdec' : ∀ j, ∃ (α : Type w) (_ : Fintype α) (c : α → ι) (p : ∀ a, U ⊗ D j ⟶ D (c a))
      (q : ∀ a, D (c a) ⟶ U ⊗ D j),
        (∑ a, p a ≫ q a = 𝟙 _) ∧ (∀ a, q a ≫ p a = 𝟙 _) ∧ (∀ a b, a ≠ b → q a ≫ p b = 0))
    (w : ι → k) (P : ∀ i j, (U ⟶ D i ⊗ s j) →ₗ[k] (D i ⊗ s j ⟶ U) →ₗ[k] k)
    (hP : ∀ i j (p : s i ⊗ U ⟶ s j) (q : s j ⟶ s i ⊗ U) (r : k), q ≫ p = r • 𝟙 _ →
      P i j ((λ_ U).inv ≫ η_ (D i) (s i) ▷ U ≫ (α_ _ _ _).hom ≫ D i ◁ p)
        (D i ◁ q ≫ (α_ _ _ _).inv ≫ ε_ (s i) (D i) ▷ U ≫ (λ_ U).hom) = r * w j)
    (hP' : ∀ i j (p : U ⊗ D j ⟶ D i) (q : D i ⟶ U ⊗ D j) (r : k), q ≫ p = r • 𝟙 _ →
      P i j ((ρ_ U).inv ≫ U ◁ η_ (D j) (s j) ≫ (α_ _ _ _).inv ≫ p ▷ s j)
        (q ▷ s j ≫ (α_ _ _ _).hom ≫ U ◁ ε_ (s j) (D j) ≫ (ρ_ U).hom) = r * w i) :
    (∑ i, w i • loopLeft (s i) (D i) ((α_ (s i) U V).inv ≫ β (s i ⊗ U) ≫ (α_ (s i) U V).hom)) =
      U ◁ ∑ j, w j • loopLeft (s j) (D j) (β (s j)) := by
  classical
  choose A hA cA pA qA htA hdA hzA using hdec
  choose B hB cB pB qB htB hdB hzB using hdec'
  let T : ∀ i j, (U ⟶ D i ⊗ s j) →ₗ[k] (D i ⊗ s j ⟶ U) →ₗ[k] (U ⊗ V ⟶ U ⊗ V) := fun i j =>
    LinearMap.mk₂ k (fun a b => a ▷ V ≫ (α_ _ _ _).hom ≫ D i ◁ β (s j) ≫ (α_ _ _ _).inv ≫ b ▷ V)
      (fun a a' b => by simp) (fun r a b => by simp) (fun a b b' => by simp)
      (fun r a b => by simp)
  let bendP : ∀ i j, (s i ⊗ U ⟶ s j) →ₗ[k] (U ⟶ D i ⊗ s j) := fun i j =>
    { toFun := fun p => (λ_ U).inv ≫ η_ (D i) (s i) ▷ U ≫ (α_ _ _ _).hom ≫ D i ◁ p
      map_add' := fun p p' => by simp
      map_smul' := fun r p => by simp }
  let bendI : ∀ i j, (s j ⟶ s i ⊗ U) →ₗ[k] (D i ⊗ s j ⟶ U) := fun i j =>
    { toFun := fun q => D i ◁ q ≫ (α_ _ _ _).inv ≫ ε_ (s i) (D i) ▷ U ≫ (λ_ U).hom
      map_add' := fun p p' => by simp
      map_smul' := fun r p => by simp }
  let bendP' : ∀ i j, (U ⊗ D j ⟶ D i) →ₗ[k] (U ⟶ D i ⊗ s j) := fun i j =>
    { toFun := fun p => (ρ_ U).inv ≫ U ◁ η_ (D j) (s j) ≫ (α_ _ _ _).inv ≫ p ▷ s j
      map_add' := fun p p' => by simp
      map_smul' := fun r p => by simp }
  let bendI' : ∀ i j, (D i ⟶ U ⊗ D j) →ₗ[k] (D i ⊗ s j ⟶ U) := fun i j =>
    { toFun := fun q => q ▷ s j ≫ (α_ _ _ _).hom ≫ U ◁ ε_ (s j) (D j) ≫ (ρ_ U).hom
      map_add' := fun p p' => by simp
      map_smul' := fun r p => by simp }
  let a : ∀ i j, {x // cA i x = j} → (U ⟶ D i ⊗ s j) := fun i j x =>
    bendP i j (pA i x.1 ≫ eqToHom (congrArg s x.2))
  let b : ∀ i j, {x // cA i x = j} → (D i ⊗ s j ⟶ U) := fun i j x =>
    bendI i j (eqToHom (congrArg s x.2.symm) ≫ qA i x.1)
  let a' : ∀ i j, {x // cB j x = i} → (U ⟶ D i ⊗ s j) := fun i j x =>
    bendP' i j (pB j x.1 ≫ eqToHom (congrArg D x.2))
  let b' : ∀ i j, {x // cB j x = i} → (D i ⊗ s j ⟶ U) := fun i j x =>
    bendI' i j (eqToHom (congrArg D x.2.symm) ≫ qB j x.1)
  have lhs : ∀ i, loopLeft (s i) (D i) ((α_ (s i) U V).inv ≫ β (s i ⊗ U) ≫ (α_ (s i) U V).hom) =
      ∑ j, ∑ x : {x // cA i x = j}, T i j (a i j x) (b i j x) := by
    intro i
    have hsum : β (s i ⊗ U) = ∑ x, pA i x ▷ V ≫ β _ ≫ qA i x ▷ V := by
      rw [← Category.id_comp (β _), ← id_whiskerRight, ← htA i, sum_whiskerRight,
        Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun x _ => by rw [comp_whiskerRight, Category.assoc, hβ]
    rw [hsum, ← Fintype.sum_fiberwise (cA i)]
    simp only [loopLeft, Preadditive.comp_sum, Preadditive.sum_comp, whiskerLeft_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ⟨x, hx⟩ _ => ?_
    subst hx
    simp only [a, b, T, bendP, bendI, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
      eqToHom_refl, Category.comp_id, Category.id_comp]
    monoidal
  have rhs : ∀ j, U ◁ loopLeft (s j) (D j) (β (s j)) =
      ∑ i, ∑ x : {x // cB j x = i}, T i j (a' i j x) (b' i j x) := by
    intro j
    have hsum : (U ⊗ D j) ◁ β (s j) = ∑ x, pB j x ▷ _ ≫ D (cB j x) ◁ β (s j) ≫ qB j x ▷ _ := by
      rw [← Category.id_comp ((U ⊗ D j) ◁ β (s j)), ← id_whiskerRight, ← htB j, sum_whiskerRight,
        Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun x _ => by
        rw [comp_whiskerRight, Category.assoc, whisker_exchange]
    calc
      _ = 𝟙 _ ⊗≫ U ◁ η_ (D j) (s j) ▷ V ⊗≫ (U ⊗ D j) ◁ β (s j) ⊗≫
          U ◁ ε_ (s j) (D j) ▷ V ⊗≫ 𝟙 _ := by
        rw [loopLeft]; monoidal
      _ = _ := by
        rw [hsum, ← Fintype.sum_fiberwise (cB j)]
        simp only [monoidalComp, Preadditive.comp_sum, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ⟨x, hx⟩ _ => ?_
        subst hx
        simp only [a', b', T, bendP', bendI', LinearMap.mk₂_apply, LinearMap.coe_mk,
          AddHom.coe_mk, eqToHom_refl, Category.comp_id, Category.id_comp]
        monoidal
  have main : ∀ i j, w i • ∑ x, T i j (a i j x) (b i j x) =
      w j • ∑ x, T i j (a' i j x) (b' i j x) := by
    intro i j
    refine smul_sum_eq_smul_sum_of_dual (P i j) (T i j) _ _ _ _ (w j) (w i) ?_ ?_ ?_ ?_
    · rintro ⟨x, rfl⟩ ⟨y, hy⟩
      rw [show (if (⟨x, rfl⟩ : {z // cA i z = cA i x}) = ⟨y, hy⟩ then w (cA i x) else 0) =
        (if x = y then (1 : k) else 0) * w (cA i x) by simp]
      refine hP i (cA i x) _ _ _ ?_
      by_cases hxy : x = y
      · subst hxy
        simp [hdA]
      · simp [hzA i y x (Ne.symm hxy), hxy]
    · rintro ⟨x, rfl⟩ ⟨y, hy⟩
      rw [show (if (⟨x, rfl⟩ : {z // cB j z = cB j x}) = ⟨y, hy⟩ then w (cB j x) else 0) =
        (if x = y then (1 : k) else 0) * w (cB j x) by simp]
      refine hP' (cB j x) j _ _ _ ?_
      by_cases hxy : x = y
      · subst hxy
        simp [hdB]
      · simp [hzB j y x (Ne.symm hxy), hxy]
    · intro x
      obtain ⟨p, hp⟩ := (tensorLeftHomEquiv U (D i) (s i) (s j)).surjective (a' i j x)
      rw [← hp]
      have := Submodule.mem_map_of_mem (f := bendP i j) (mem_span_projections hzero hsmul (htA i) p)
      rw [Submodule.map_span, ← Set.range_comp] at this
      exact this
    · intro x
      obtain ⟨q, hq⟩ := (tensorRightHomEquiv (D i) (s j) (D j) U).symm.surjective (b i j x)
      rw [← hq]
      have := Submodule.mem_map_of_mem (f := bendI' i j)
        (mem_span_injections hzero' hsmul' (htB j) q)
      rw [Submodule.map_span, ← Set.range_comp] at this
      exact this
  rw [whiskerLeft_sum]
  calc
    _ = ∑ i, ∑ j, w j • ∑ x, T i j (a' i j x) (b' i j x) :=
      Finset.sum_congr rfl fun i _ => by
        rw [lhs i, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => main i j
    _ = ∑ j, ∑ i, w j • ∑ x, T i j (a' i j x) (b' i j x) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun j _ => by
      rw [MonoidalLinear.whiskerLeft_smul, rhs j, Finset.smul_sum]

/-- The slide in a category split by the family, with a cyclic trace compatible with the two
partial traces. -/
theorem sum_smul_loopLeft_eq_whiskerLeft (hs : IsSplittingFamily k s)
    (hD : IsSplittingFamily k D) (d : ι → k) (τ : ∀ X : C, (X ⟶ X) →ₗ[k] k)
    (hcyc : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), τ X (f ≫ g) = τ Y (g ≫ f))
    (hs_id : ∀ i, τ (s i) (𝟙 _) = d i) (hD_id : ∀ i, τ (D i) (𝟙 _) = d i)
    (hleft : ∀ i {A : C} (g : s i ⊗ A ⟶ s i ⊗ A), τ A (loopLeft (s i) (D i) g) = τ _ g)
    (hright : ∀ i {A : C} (g : A ⊗ D i ⟶ A ⊗ D i), τ A (loopRight (s i) (D i) g) = τ _ g)
    {V : C} (β : ∀ W : C, W ⊗ V ⟶ W ⊗ V)
    (hβ : ∀ {W W' : C} (f : W ⟶ W'), f ▷ V ≫ β W' = β W ≫ f ▷ V) (U : C) :
    (∑ i, d i • loopLeft (s i) (D i) ((α_ (s i) U V).inv ≫ β (s i ⊗ U) ≫ (α_ (s i) U V).hom)) =
      U ◁ ∑ j, d j • loopLeft (s j) (D j) (β (s j)) := by
  refine sum_smul_loopLeft_eq_whiskerLeft_of_pairing hs.eq_zero hs.exists_smul hD.eq_zero
    hD.exists_smul β hβ U (fun i => hs.exists_dual_decomposition _)
    (fun j => hD.exists_dual_decomposition _) d (fun i j =>
      LinearMap.mk₂ k (fun a b => τ U (a ≫ b))
        (fun a a' b => by simp) (fun r a b => by simp) (fun a b b' => by simp)
        (fun r a b => by simp)) (fun i j p q r h => ?_) fun i j p q r h => ?_
  · rw [LinearMap.mk₂_apply, ← hs_id, ← smul_eq_mul, ← map_smul, ← h, hcyc q p, ← hleft]
    simp [loopLeft]
  · rw [LinearMap.mk₂_apply, ← hD_id, ← smul_eq_mul, ← map_smul, ← h, hcyc q p, ← hright]
    simp [loopRight]

variable [BraidedCategory C]

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype ι]
  [∀ i, ExactPairing (s i) (D i)] [∀ i, ExactPairing (D i) (s i)] in
/-- Closing the first strand of a double braiding around two strands leaves a double braiding. -/
theorem loopLeft_monodromy (S D' U V : C) [ExactPairing S D'] [ExactPairing D' S] :
    loopLeft S D' ((α_ S U V).inv ≫ ((β_ (S ⊗ U) V).hom ≫ (β_ V (S ⊗ U)).hom) ≫ (α_ S U V).hom) =
      U ◁ loopLeft S D' ((β_ S V).hom ≫ (β_ V S).hom) ≫ (β_ U V).hom ≫ (β_ V U).hom := by
  calc
    _ = 𝟙 _ ⊗≫ (η_ D' S ▷ (U ⊗ V) ≫ (D' ⊗ S) ◁ (β_ U V).hom) ⊗≫
          D' ◁ ((β_ S V).hom ≫ (β_ V S).hom) ▷ U ⊗≫
          ((D' ⊗ S) ◁ (β_ V U).hom ≫ ε_ S D' ▷ (U ⊗ V)) ⊗≫ 𝟙 _ := by
      rw [loopLeft, BraidedCategory.braiding_tensor_left_hom,
        BraidedCategory.braiding_tensor_right_hom]
      monoidal
    _ = (β_ U V).hom ≫ loopLeft S D' ((β_ S V).hom ≫ (β_ V S).hom) ▷ U ≫ (β_ V U).hom := by
      rw [← whisker_exchange, whisker_exchange (ε_ S D'), loopLeft]
      monoidal
    _ = _ := by
      rw [BraidedCategory.braiding_naturality_right_assoc]

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype ι]
  [∀ i, ExactPairing (s i) (D i)] [∀ i, ExactPairing (D i) (s i)] in
/-- Two nested closed strands may be exchanged: a strand around a pair is a strand around each. -/
theorem loopLeft_loopLeft_monodromy (S D S' D' Z : C) [ExactPairing S D] [ExactPairing D S]
    [ExactPairing S' D'] [ExactPairing D' S'] :
    loopLeft S' D' (loopLeft S D ((β_ S (S' ⊗ Z)).hom ≫ (β_ (S' ⊗ Z) S).hom)) =
      loopLeft S D (loopLeft S' D' ((β_ S' S).hom ≫ (β_ S S').hom) ▷ Z ≫
        (β_ S Z).hom ≫ (β_ Z S).hom) := by
  have e1 : η_ D S ▷ S' ⊗≫ D ◁ (β_ S S').hom =
      (λ_ S').hom ≫ (ρ_ S').inv ≫ S' ◁ η_ D S ⊗≫ (β_ S' D).hom ▷ S ⊗≫
        D ◁ ((β_ S' S).hom ≫ (β_ S S').hom) := by
    have := BraidedCategory.braiding_naturality_right S' (η_ D S)
    rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at this
    calc η_ D S ▷ S' ⊗≫ D ◁ (β_ S S').hom
        = (λ_ S').hom ≫ (ρ_ S').inv ≫
            (((ρ_ S').hom ≫ (λ_ S').inv) ≫ η_ D S ▷ S') ⊗≫ D ◁ (β_ S S').hom := by monoidal
      _ = _ := by rw [← this]; monoidal
  have e2 : D ◁ (β_ S' S).hom ⊗≫ ε_ S D ▷ S' =
      𝟙 _ ⊗≫ (β_ S' D).inv ▷ S ⊗≫ S' ◁ ε_ S D ≫ (ρ_ S').hom ≫ (λ_ S').inv := by
    have := BraidedCategory.braiding_naturality_right S' (ε_ S D)
    rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at this
    calc D ◁ (β_ S' S).hom ⊗≫ ε_ S D ▷ S'
        = 𝟙 _ ⊗≫ (β_ S' D).inv ▷ S ⊗≫ ((α_ S' D S).inv ≫ (β_ S' D).hom ▷ S ≫ (α_ D S' S).hom ≫
            D ◁ (β_ S' S).hom ≫ (α_ D S S').inv) ≫ ε_ S D ▷ S' := by
          simp [monoidalComp, ← comp_whiskerRight_assoc]
      _ = _ := by rw [← this]
  have e3 : η_ D' S' ▷ D ⊗≫ D' ◁ (β_ S' D).hom =
      (λ_ D).hom ≫ (ρ_ D).inv ≫ D ◁ η_ D' S' ⊗≫ (β_ D' D).inv ▷ S' ⊗≫ 𝟙 (D' ⊗ D ⊗ S') := by
    have := BraidedCategory.braiding_naturality_left (η_ D' S') D
    rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at this
    calc η_ D' S' ▷ D ⊗≫ D' ◁ (β_ S' D).hom
        = (η_ D' S' ▷ D ≫ (α_ D' S' D).hom ≫ D' ◁ (β_ S' D).hom ≫ (α_ D' D S').inv ≫
            (β_ D' D).hom ▷ S' ≫ (α_ D D' S').hom) ⊗≫ (β_ D' D).inv ▷ S' ⊗≫ 𝟙 _ := by
          simp [monoidalComp, ← comp_whiskerRight_assoc]
      _ = _ := by rw [this]; monoidal
  have e4 : D' ◁ (β_ S' D).inv ⊗≫ ε_ S' D' ▷ D =
      𝟙 _ ⊗≫ (β_ D' D).hom ▷ S' ⊗≫ D ◁ ε_ S' D' ≫ (ρ_ D).hom ≫ (λ_ D).inv := by
    have := BraidedCategory.braiding_naturality_left (ε_ S' D') D
    rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at this
    calc D' ◁ (β_ S' D).inv ⊗≫ ε_ S' D' ▷ D
        = D' ◁ (β_ S' D).inv ≫ (α_ D' S' D).inv ≫ (ε_ S' D' ▷ D ≫ (λ_ D).hom ≫ (ρ_ D).inv) ≫
            (ρ_ D).hom ≫ (λ_ D).inv := by monoidal
      _ = _ := by rw [this]; simp [monoidalComp]
  calc loopLeft S' D' (loopLeft S D ((β_ S (S' ⊗ Z)).hom ≫ (β_ (S' ⊗ Z) S).hom))
      = 𝟙 _ ⊗≫ η_ D' S' ▷ Z ⊗≫ D' ◁ (η_ D S ▷ S' ⊗≫ D ◁ (β_ S S').hom) ▷ Z ⊗≫
          (D' ⊗ D ⊗ S') ◁ ((β_ S Z).hom ≫ (β_ Z S).hom) ⊗≫
          D' ◁ (D ◁ (β_ S' S).hom ⊗≫ ε_ S D ▷ S') ▷ Z ⊗≫ ε_ S' D' ▷ Z ⊗≫ 𝟙 _ := by
        simp only [loopLeft, BraidedCategory.braiding_tensor_left_hom,
          BraidedCategory.braiding_tensor_right_hom]
        monoidal
    _ = 𝟙 _ ⊗≫ (η_ D' S' ▷ 𝟙_ C ≫ (D' ⊗ S') ◁ η_ D S) ▷ Z ⊗≫
          D' ◁ (β_ S' D).hom ▷ (S ⊗ Z) ⊗≫
          (D' ⊗ D) ◁ (((β_ S' S).hom ≫ (β_ S S').hom) ▷ Z ⊗≫
            S' ◁ ((β_ S Z).hom ≫ (β_ Z S).hom)) ⊗≫
          D' ◁ (β_ S' D).inv ▷ (S ⊗ Z) ⊗≫
          ((D' ⊗ S') ◁ ε_ S D ≫ ε_ S' D' ▷ 𝟙_ C) ▷ Z ⊗≫ 𝟙 _ := by
        rw [e1, e2]; monoidal
    _ = 𝟙 _ ⊗≫ η_ D S ▷ Z ⊗≫ (η_ D' S' ▷ D ⊗≫ D' ◁ (β_ S' D).hom) ▷ (S ⊗ Z) ⊗≫
          (D' ⊗ D) ◁ (((β_ S' S).hom ≫ (β_ S S').hom) ▷ Z ⊗≫
            S' ◁ ((β_ S Z).hom ≫ (β_ Z S).hom)) ⊗≫
          (D' ◁ (β_ S' D).inv ⊗≫ ε_ S' D' ▷ D) ▷ (S ⊗ Z) ⊗≫ ε_ S D ▷ Z ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, whisker_exchange (ε_ S' D')]; monoidal
    _ = 𝟙 _ ⊗≫ η_ D S ▷ Z ⊗≫ D ◁ (η_ D' S' ▷ (S ⊗ Z)) ⊗≫
          ((β_ D' D).inv ▷ (S' ⊗ S ⊗ Z) ≫
            (D' ⊗ D) ◁ ((α_ S' S Z).inv ≫ ((β_ S' S).hom ≫ (β_ S S').hom) ▷ Z ⊗≫
              S' ◁ ((β_ S Z).hom ≫ (β_ Z S).hom))) ⊗≫
          (β_ D' D).hom ▷ (S' ⊗ S ⊗ Z) ⊗≫ D ◁ (ε_ S' D' ▷ (S ⊗ Z)) ⊗≫ ε_ S D ▷ Z ⊗≫ 𝟙 _ := by
        rw [e3, e4]
        monoidal
    _ = 𝟙 _ ⊗≫ η_ D S ▷ Z ⊗≫ D ◁ (η_ D' S' ▷ (S ⊗ Z)) ⊗≫
          (D ⊗ D') ◁ ((α_ S' S Z).inv ≫ ((β_ S' S).hom ≫ (β_ S S').hom) ▷ Z ⊗≫
              S' ◁ ((β_ S Z).hom ≫ (β_ Z S).hom)) ⊗≫
          ((β_ D' D).inv ≫ (β_ D' D).hom) ▷ (S' ⊗ S ⊗ Z) ⊗≫
          D ◁ (ε_ S' D' ▷ (S ⊗ Z)) ⊗≫ ε_ S D ▷ Z ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ η_ D S ▷ Z ⊗≫ D ◁ (η_ D' S' ▷ (S ⊗ Z)) ⊗≫
          (D ⊗ D') ◁ ((β_ S' S).hom ≫ (β_ S S').hom) ▷ Z ⊗≫
          D ◁ ((D' ⊗ S') ◁ ((β_ S Z).hom ≫ (β_ Z S).hom) ≫ ε_ S' D' ▷ (S ⊗ Z)) ⊗≫
          ε_ S D ▷ Z ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; monoidal
    _ = _ := by
        rw [whisker_exchange]; simp only [loopLeft]; monoidal

/-- The weighted sum of the strands of a family, closed around `V`. -/
def loopSum (s D : ι → C) [∀ i, ExactPairing (s i) (D i)] [∀ i, ExactPairing (D i) (s i)]
    (w : ι → k) (V : C) : V ⟶ V :=
  ∑ j, w j • loopLeft (s j) (D j) ((β_ (s j) V).hom ≫ (β_ V (s j)).hom)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [∀ i, ExactPairing (s i) (D i)]
  [∀ i, ExactPairing (D i) (s i)] [Fintype ι] [Preadditive C] [Linear k C] in
/-- The double braiding is natural in its first variable. -/
theorem whiskerRight_comp_monodromy {W W' : C} (f : W ⟶ W') (V : C) :
    f ▷ V ≫ ((β_ W' V).hom ≫ (β_ V W').hom) = ((β_ W V).hom ≫ (β_ V W).hom) ≫ f ▷ V := by
  rw [BraidedCategory.braiding_naturality_left_assoc,
    BraidedCategory.braiding_naturality_right, Category.assoc]

/-- If the slide holds at `U`, the weighted closed strand around `V` absorbs the double braiding
with `U`: its image centralizes `U`. -/
theorem whiskerLeft_loopSum_comp_monodromy {V U : C} {w : ι → k}
    (h : (∑ i, w i • loopLeft (s i) (D i) ((α_ (s i) U V).inv ≫
      ((β_ (s i ⊗ U) V).hom ≫ (β_ V (s i ⊗ U)).hom) ≫ (α_ (s i) U V).hom)) =
        U ◁ loopSum s D w V) :
    U ◁ loopSum s D w V ≫ (β_ U V).hom ≫ (β_ V U).hom = U ◁ loopSum s D w V := by
  simp only [loopLeft_monodromy, ← Linear.smul_comp, ← MonoidalLinear.whiskerLeft_smul] at h
  rw [← Preadditive.sum_comp, ← whiskerLeft_sum] at h
  exact h

/-- The killing property of the weighted closed strand: if its value `c` on an object `V` with
double braidings is non-zero, then `V` is transparent. -/
theorem smul_monodromy_sub_id_eq_zero (hs : IsSplittingFamily k s) (hD : IsSplittingFamily k D)
    (d : ι → k) (τ : ∀ X : C, (X ⟶ X) →ₗ[k] k)
    (hcyc : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), τ X (f ≫ g) = τ Y (g ≫ f))
    (hs_id : ∀ i, τ (s i) (𝟙 _) = d i) (hD_id : ∀ i, τ (D i) (𝟙 _) = d i)
    (hleft : ∀ i {A : C} (g : s i ⊗ A ⟶ s i ⊗ A), τ A (loopLeft (s i) (D i) g) = τ _ g)
    (hright : ∀ i {A : C} (g : A ⊗ D i ⟶ A ⊗ D i), τ A (loopRight (s i) (D i) g) = τ _ g)
    {V : C} (c : k)
    (hc : ∑ j, d j • loopLeft (s j) (D j) ((β_ (s j) V).hom ≫ (β_ V (s j)).hom) = c • 𝟙 V)
    (U : C) : c • ((β_ U V).hom ≫ (β_ V U).hom - 𝟙 (U ⊗ V)) = 0 := by
  have h := whiskerLeft_loopSum_comp_monodromy (sum_smul_loopLeft_eq_whiskerLeft hs hD d τ hcyc
    hs_id hD_id hleft hright (fun W => (β_ W V).hom ≫ (β_ V W).hom)
    (fun f => whiskerRight_comp_monodromy f V) U)
  rw [loopSum, hc] at h
  simpa [smul_sub, sub_eq_zero] using h

end Canon
