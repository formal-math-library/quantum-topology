import Canon.Lemmas.StatementNotions.WebsterWilliamson.TrivialCircleBundle
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Powers on the cohomology of a torus

The first cohomology group of the circle is free of rank one, and the class of a product of two maps
to the circle is the sum of their classes.  So the map `z ↦ z ^ m` of a torus acts on its cohomology
of degree `j` as `m ^ j`.

## Main results

* `StatementNotions.WebsterWilliamson.exists_eq_circleSnd`: the cohomology of a product with a circle.
* `StatementNotions.WebsterWilliamson.pullClass_powMap_torus`: powers on the cohomology of a torus.
-/

universe w

open CategoryTheory Limits Pretriangulated TopCat.Sheaf TopCat.Sheaf.Microlocal

noncomputable section

namespace StatementNotions.WebsterWilliamson

attribute [local instance] sheafLinear endGRing endGAlgebra

variable {k : Type} [CommRing k] {X : TopCat.{0}}
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]

/-- The projection from the product of the circle and a space to the space. -/
abbrev circleSnd (X : TopCat.{0}) : TopCat.of (Circle × X) ⟶ X :=
  TopCat.ofHom ⟨Prod.snd, continuous_snd⟩

/-- The projection from the product of the circle and a space to the circle. -/
abbrev circleFst (X : TopCat.{0}) : TopCat.of (Circle × X) ⟶ TopCat.of Circle :=
  TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

/-- The cone of the unit for the product with a circle. -/
theorem isUnitCone_circleSnd [T2Space X] :
    IsUnitCone (circleSnd X) (constantPlus k X) ((constantPlus k X)⟦(-1 : ℤ)⟧) :=
  IsUnitCone.of_iso ((isUnitCone_circle (pointPlus k)).prod (X := X)) (Iso.refl _)
    (((inverseImagePlus k (toPoint X)).commShiftIso (-1 : ℤ)).app _)

/-- The cone of the unit for the circle. -/
theorem isUnitCone_toPoint_circle :
    IsUnitCone (toPoint (TopCat.of Circle)) (constantPlus k (TopCat.of PUnit))
      ((constantPlus k (TopCat.of PUnit))⟦(-1 : ℤ)⟧) :=
  isUnitCone_circle _

variable (k) in
/-- The unit of the cohomology ring of a space. -/
abbrev oneClass (X : TopCat.{0}) : CohomologyClass k X 0 :=
  ShiftedHom.mk₀ 0 rfl (𝟙 (constantPlus k X))

/-- The scalars as classes of degree zero. -/
theorem bijective_smul_oneClass (h : IsIso (directImageAdjunction k (toPoint X)).unit) :
    Function.Bijective fun r : k ↦ r • oneClass k X := by
  have h₀ (r : k) : DirectSum.of (CohomologyClass k X) 0 (r • oneClass k X) =
      algebraMap k (CohomologyRing k X) r := by
    refine Eq.trans ?_ (DirectSum.algebraMap_apply ..).symm
    refine congrArg (DirectSum.of (CohomologyClass k X) 0) ?_
    exact (ShiftedHom.mk₀_smul (0 : ℤ) rfl r).symm
  refine ⟨fun r r' hr ↦ (bijective_algebraMap_cohomologyRing h).1 ?_, fun b ↦ ?_⟩
  · rw [← h₀, ← h₀]
    exact congrArg _ hr
  · obtain ⟨r, hr⟩ := (bijective_algebraMap_cohomologyRing h).2 (DirectSum.of _ 0 b)
    exact ⟨r, DirectSum.of_injective _ ((h₀ r).trans hr)⟩

/-- The constant complexes of the point. -/
theorem isIso_unit_point : IsIso (directImageAdjunction k (toPoint (TopCat.of PUnit.{1}))).unit :=
  isIso_unit_toPoint

/-- Products with scalars. -/
theorem smul_oneClass_comp {n : ℤ} (r : k) (y : CohomologyClass k X n) :
    (r • oneClass k X).comp y (add_zero n) = r • y := by
  rw [oneClass, ← ShiftedHom.mk₀_smul, ShiftedHom.mk₀_comp]
  simp

/-- If the classes of degree zero are the scalars, so are the endomorphisms of the constant sheaf.
-/
theorem exists_eq_smul_id (hX : ∀ b : CohomologyClass k X 0, ∃ r : k, r • oneClass k X = b)
    (f : constantPlus k X ⟶ constantPlus k X) : ∃ r : k, f = r • 𝟙 _ := by
  obtain ⟨r, hr⟩ := hX (ShiftedHom.mk₀ 0 rfl f)
  exact ⟨r, (ShiftedHom.homEquiv (0 : ℤ) rfl).injective
    (hr.symm.trans (ShiftedHom.mk₀_smul (0 : ℤ) rfl r).symm)⟩

variable (k) in
/-- The first cohomology group of the circle is free of rank one. -/
theorem exists_circleClass : ∃ t : CohomologyClass k (TopCat.of Circle) 1,
    Function.Bijective fun r : k ↦ r • t := by
  obtain ⟨y, hy⟩ := exists_class_generator (k := k) (p := toPoint (TopCat.of Circle))
    (s := pointMap (1 : Circle)) rfl isUnitCone_toPoint_circle
  have h₁ (r : k) : (pullClass (toPoint (TopCat.of Circle)) (r • oneClass k _)).comp y
      (add_zero 1) = r • y := by
    rw [pullClass_smul, pullClass_one, smul_oneClass_comp]
  refine ⟨y, fun r r' hr ↦ sub_eq_zero.1 ?_, fun x ↦ ?_⟩
  · refine (bijective_smul_oneClass isIso_unit_point).1 ?_
    refine ((hy (add_zero 1)).2 0 ((r - r') • oneClass k _) ?_).trans (zero_smul k _).symm
    rw [pullClass_zero, h₁, sub_smul, zero_add]
    exact sub_eq_zero.2 hr
  · obtain ⟨a, b, hab⟩ := (hy (add_zero 1)).1 x
    obtain ⟨r, rfl⟩ := (bijective_smul_oneClass isIso_unit_point).2 b
    rw [cohomologyClass_eq_zero_of_ne isIso_unit_point one_ne_zero a, pullClass_zero, zero_add,
      h₁] at hab
    exact ⟨r, hab.symm⟩

/-- Classes of positive degree vanish on a constant map. -/
theorem pullClass_const {P : TopCat.{0}} {f : P ⟶ X} (x₀ : X) (hf : ∀ z, f z = x₀) {n : ℤ}
    (hn : n ≠ 0) (a : CohomologyClass k X n) : pullClass f a = 0 := by
  rw [show f = toPoint P ≫ pointMap x₀ by ext z; exact hf z, pullClass_comp,
    cohomologyClass_eq_zero_of_ne isIso_unit_point hn (pullClass _ a), pullClass_zero]

/-- Every class of the product with the circle is the sum of one from the second factor and a
multiple of the generator of the first cohomology of the circle. -/
theorem exists_eq_circleSnd [T2Space X] (x₀ : X)
    (hX : ∀ b : CohomologyClass k X 0, ∃ r : k, r • oneClass k X = b)
    {t : CohomologyClass k (TopCat.of Circle) 1} (ht : Function.Bijective fun r : k ↦ r • t)
    {m n : ℤ} (hmn : 1 + m = n) (x : CohomologyClass k (TopCat.of (Circle × X)) n) :
    ∃ (a : CohomologyClass k X n) (b : CohomologyClass k X m), x = pullClass (circleSnd X) a +
      (pullClass (circleSnd X) b).comp (pullClass (circleFst X) t) hmn := by
  let s : X ⟶ TopCat.of (Circle × X) := TopCat.ofHom ⟨fun x ↦ (1, x), by fun_prop⟩
  let i : TopCat.of Circle ⟶ TopCat.of (Circle × X) := TopCat.ofHom ⟨fun z ↦ (z, x₀), by fun_prop⟩
  obtain ⟨y, hy⟩ := exists_class_generator (k := k) (p := circleSnd X) (s := s) rfl
    isUnitCone_circleSnd
  obtain ⟨a₀, b₀, h₀⟩ := (hy (add_zero 1)).1 (pullClass (circleFst X) t)
  obtain ⟨r, rfl⟩ := hX b₀
  obtain ⟨r', hr'⟩ := ht.2 (pullClass i y)
  dsimp at hr'
  rw [pullClass_smul, pullClass_one, smul_oneClass_comp] at h₀
  have h₁ : t = (r * r') • t := by
    have h := congrArg (pullClass i) h₀
    rw [← pullClass_comp, pullClass_add, ← pullClass_comp, pullClass_smul, ← hr'] at h
    have h₂ : pullClass (i ≫ circleSnd X) a₀ = 0 := pullClass_const x₀ (fun _ ↦ rfl) one_ne_zero a₀
    rw [h₂, zero_add, smul_smul] at h
    exact (pullClass_id t).symm.trans h
  have h₂ : r' * r = 1 := by
    rw [mul_comm]
    exact ht.1 (h₁.symm.trans (one_smul k t).symm)
  obtain ⟨a, b, rfl⟩ := (hy hmn).1 x
  refine ⟨a + (-r') • b.comp a₀ hmn, r' • b, ?_⟩
  rw [h₀, pullClass_add, pullClass_smul, pullClass_mul, pullClass_smul, ShiftedHom.comp_add,
    ShiftedHom.smul_comp, ShiftedHom.smul_comp, ShiftedHom.comp_smul, smul_smul, h₂]
  module

/-- The circle is connected. -/
theorem exists_smul_oneClass_circle (b : CohomologyClass k (TopCat.of Circle) 0) :
    ∃ r : k, r • oneClass k _ = b := by
  obtain ⟨y, hy⟩ := exists_class_generator (k := k) (p := toPoint (TopCat.of Circle))
    (s := pointMap (1 : Circle)) rfl isUnitCone_toPoint_circle
  obtain ⟨a, c, rfl⟩ := (hy (show 1 + -1 = (0 : ℤ) by lia)).1 b
  obtain ⟨r, rfl⟩ := (bijective_smul_oneClass isIso_unit_point).2 a
  refine ⟨r, ?_⟩
  rw [cohomologyClass_eq_zero_of_neg (by lia) c, pullClass_zero, ShiftedHom.zero_comp, add_zero,
    pullClass_smul, pullClass_one]

/-- The product of a connected space with the circle is connected. -/
theorem exists_smul_oneClass_prod [T2Space X] (x₀ : X)
    (hX : ∀ b : CohomologyClass k X 0, ∃ r : k, r • oneClass k X = b)
    (b : CohomologyClass k (TopCat.of (Circle × X)) 0) : ∃ r : k, r • oneClass k _ = b := by
  obtain ⟨t, ht⟩ := exists_circleClass k
  obtain ⟨a, c, rfl⟩ := exists_eq_circleSnd x₀ hX ht (show 1 + -1 = (0 : ℤ) by lia) b
  obtain ⟨r, rfl⟩ := hX a
  refine ⟨r, ?_⟩
  rw [cohomologyClass_eq_zero_of_neg (by lia) c, pullClass_zero, ShiftedHom.zero_comp, add_zero,
    pullClass_smul, pullClass_one]

/-- The class of a product of maps to the circle is the sum of their classes. -/
theorem pullClass_circle_mul {t : CohomologyClass k (TopCat.of Circle) 1}
    (ht : Function.Bijective fun r : k ↦ r • t) (f g : C(X, Circle)) :
    pullClass (TopCat.ofHom (f * g)) t =
      pullClass (TopCat.ofHom f) t + pullClass (TopCat.ofHom g) t := by
  let μ : TopCat.of (Circle × Circle) ⟶ TopCat.of Circle :=
    TopCat.ofHom ⟨fun z ↦ z.1 * z.2, continuous_mul⟩
  let s : TopCat.of Circle ⟶ TopCat.of (Circle × Circle) :=
    TopCat.ofHom ⟨fun x ↦ (1, x), by fun_prop⟩
  let i : TopCat.of Circle ⟶ TopCat.of (Circle × Circle) :=
    TopCat.ofHom ⟨fun z ↦ (z, 1), by fun_prop⟩
  have hμs : s ≫ μ = 𝟙 _ := ConcreteCategory.hom_ext _ _ fun z ↦ one_mul z
  have hμi : i ≫ μ = 𝟙 _ := ConcreteCategory.hom_ext _ _ fun z ↦ mul_one z
  obtain ⟨a, b, h⟩ := exists_eq_circleSnd (X := TopCat.of Circle) (1 : Circle)
    exists_smul_oneClass_circle ht (add_zero 1) (pullClass μ t)
  obtain ⟨r, rfl⟩ := exists_smul_oneClass_circle b
  rw [pullClass_smul, pullClass_one, smul_oneClass_comp] at h
  have hs : t = a := by
    have h₁ := congrArg (pullClass s) h
    have h₂ : pullClass (s ≫ circleFst (TopCat.of Circle)) t = 0 :=
      pullClass_const (1 : Circle) (fun _ ↦ rfl) one_ne_zero t
    rw [pullClass_add, pullClass_smul, ← pullClass_comp, ← pullClass_comp, ← pullClass_comp, h₂,
      smul_zero, add_zero, hμs, pullClass_id] at h₁
    exact h₁.trans (pullClass_id a)
  have hi : t = r • t := by
    have h₁ := congrArg (pullClass i) h
    have h₂ : pullClass (i ≫ circleSnd (TopCat.of Circle)) a = 0 :=
      pullClass_const (1 : Circle) (fun _ ↦ rfl) one_ne_zero a
    rw [pullClass_add, pullClass_smul, ← pullClass_comp, ← pullClass_comp, ← pullClass_comp, h₂,
      zero_add, hμi, pullClass_id] at h₁
    exact h₁.trans (congrArg (r • ·) (pullClass_id t))
  obtain rfl : r = 1 := ht.1 (hi.symm.trans (one_smul k t).symm)
  have hd := congrArg (pullClass (TopCat.ofHom ⟨fun x ↦ (f x, g x), by fun_prop⟩)) h
  rw [← hs, one_smul, pullClass_add, ← pullClass_comp, ← pullClass_comp, ← pullClass_comp,
    add_comm] at hd
  exact hd

/-- The map `z ↦ z ^ m` of a group. -/
abbrev powMap (m : ℕ) (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] :
    TopCat.of G ⟶ TopCat.of G :=
  TopCat.ofHom ⟨fun z ↦ z ^ m, continuous_pow m⟩

/-- The map `z ↦ z ^ m` of the circle acts on its first cohomology as `m`. -/
theorem pullClass_powMap_circle {t : CohomologyClass k (TopCat.of Circle) 1}
    (ht : Function.Bijective fun r : k ↦ r • t) (m : ℕ) :
    pullClass (powMap m Circle) t = (m : k) • t := by
  induction m with
  | zero =>
    rw [pullClass_const (1 : Circle) (fun z ↦ pow_zero z) one_ne_zero t, Nat.cast_zero, zero_smul]
  | succ m ih =>
    have h : powMap (m + 1) Circle =
        TopCat.ofHom (⟨fun z ↦ z ^ m, continuous_pow m⟩ * ContinuousMap.id Circle) :=
      ConcreteCategory.hom_ext _ _ fun z ↦ pow_succ z m
    have h₁ : pullClass (TopCat.ofHom (ContinuousMap.id Circle)) t = t := pullClass_id t
    rw [h]
    refine (pullClass_circle_mul (X := TopCat.of Circle) ht _ _).trans ?_
    rw [ih, h₁, Nat.cast_succ, add_smul, one_smul]

/-- A power map acts on the cohomology of the product of the circle and a group `G` by powers of the
degree, if it does so for `G`. -/
theorem pullClass_powMap_prod {m : ℕ} {G : Type} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [T2Space G]
    (hG : ∀ b : CohomologyClass k (TopCat.of G) 0, ∃ r : k, r • oneClass k _ = b)
    (h : ∀ (j : ℕ) (x : CohomologyClass k (TopCat.of G) j),
      pullClass (powMap m G) x = (m ^ j : k) • x) (j : ℕ)
    (x : CohomologyClass k (TopCat.of (Circle × G)) j) :
    pullClass (powMap m (Circle × G)) x = (m ^ j : k) • x := by
  obtain ⟨t, ht⟩ := exists_circleClass k
  obtain ⟨l, hl, hb⟩ : ∃ l : ℤ, 1 + l = j ∧ ∀ b : CohomologyClass k (TopCat.of G) l,
      (m : k) • pullClass (powMap m G) b = (m ^ j : k) • b := by
    obtain _ | j := j
    · refine ⟨-1, by lia, fun b ↦ ?_⟩
      rw [cohomologyClass_eq_zero_of_neg (by lia) b, pullClass_zero, smul_zero, smul_zero]
    · exact ⟨j, by lia, fun b ↦ by rw [h, smul_smul, pow_succ']⟩
  obtain ⟨a, b, rfl⟩ := exists_eq_circleSnd (1 : G) hG ht hl x
  have h₁ : pullClass (powMap m (Circle × G) ≫ circleSnd (TopCat.of G)) a =
      pullClass (circleSnd (TopCat.of G) ≫ powMap m G) a := rfl
  have h₂ : pullClass (powMap m (Circle × G) ≫ circleFst (TopCat.of G)) t =
      pullClass (circleFst (TopCat.of G) ≫ powMap m Circle) t := rfl
  have h₃ : pullClass (powMap m (Circle × G) ≫ circleSnd (TopCat.of G)) b =
      pullClass (circleSnd (TopCat.of G) ≫ powMap m G) b := rfl
  have h₄ := congrArg (pullClass (circleSnd (TopCat.of G))) (hb b)
  rw [pullClass_smul, pullClass_smul] at h₄
  rw [pullClass_add, pullClass_mul, ← pullClass_comp, ← pullClass_comp, ← pullClass_comp, h₁, h₂,
    h₃, pullClass_comp, h, pullClass_comp, pullClass_comp, pullClass_powMap_circle ht,
    pullClass_smul, pullClass_smul, ShiftedHom.comp_smul, ← ShiftedHom.smul_comp, h₄,
    ShiftedHom.smul_comp, smul_add]

/-- **Powers on the cohomology of a torus.** The map `z ↦ z ^ m` acts on the cohomology of degree
`j` as `m ^ j`. -/
theorem pullClass_powMap_torus (m n j : ℕ) (x : CohomologyClass k (TopCat.of (Fin n → Circle)) j) :
    pullClass (powMap m (Fin n → Circle)) x = (m ^ j : k) • x := by
  suffices h : (∀ b : CohomologyClass k (TopCat.of (Fin n → Circle)) 0,
      ∃ r : k, r • oneClass k _ = b) ∧
      ∀ (j : ℕ) (x : CohomologyClass k (TopCat.of (Fin n → Circle)) j),
        pullClass (powMap m (Fin n → Circle)) x = (m ^ j : k) • x from h.2 j x
  clear x j
  induction n with
  | zero =>
    have h : IsIso (directImageAdjunction k (toPoint (TopCat.of (Fin 0 → Circle)))).unit :=
      isIso_unit_toPoint
    refine ⟨(bijective_smul_oneClass h).2, fun j x ↦ ?_⟩
    obtain _ | j := j
    · rw [show powMap m (Fin 0 → Circle) = 𝟙 _ from ConcreteCategory.hom_ext _ _ fun z ↦
        Subsingleton.elim _ _, pow_zero, one_smul]
      exact pullClass_id x
    · rw [cohomologyClass_eq_zero_of_ne h (by lia) x, pullClass_zero, smul_zero]
  | succ n ih =>
    let u : TopCat.of (Fin (n + 1) → Circle) ⟶ TopCat.of (Circle × (Fin n → Circle)) :=
      TopCat.ofHom ⟨fun z ↦ (z 0, fun i ↦ z i.succ), by fun_prop⟩
    let v : TopCat.of (Circle × (Fin n → Circle)) ⟶ TopCat.of (Fin (n + 1) → Circle) :=
      TopCat.ofHom ⟨fun z ↦ Fin.cons z.1 z.2, by fun_prop⟩
    have huv : u ≫ v = 𝟙 _ := ConcreteCategory.hom_ext _ _ fun z ↦ Fin.cons_self_tail z
    have hx {j : ℤ} (x : CohomologyClass k (TopCat.of (Fin (n + 1) → Circle)) j) :
        pullClass u (pullClass v x) = x := by
      rw [← pullClass_comp, huv, pullClass_id]
    refine ⟨fun b ↦ ?_, fun j x ↦ ?_⟩
    · obtain ⟨r, hr⟩ := exists_smul_oneClass_prod (X := TopCat.of (Fin n → Circle))
        (1 : Fin n → Circle) ih.1 (pullClass v b)
      refine ⟨r, ?_⟩
      rw [← hx b, ← hr, pullClass_smul, pullClass_one]
    · have h : pullClass (powMap m (Fin (n + 1) → Circle) ≫ u) (pullClass v x) =
          pullClass (u ≫ powMap m (Circle × (Fin n → Circle))) (pullClass v x) := rfl
      rw [pullClass_comp, hx, pullClass_comp, pullClass_powMap_prod ih.1 ih.2, pullClass_smul, hx]
        at h
      exact h

end StatementNotions.WebsterWilliamson
