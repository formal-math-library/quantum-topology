/-
The theory of orientations of the determinant lines of families of surfaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.DetGluing
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.DetPullback
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Isotopies

/-!
# Orientations of families of surfaces and bases of cohomology

An orientation of a family of surfaces gives a sign to every pair of bases of its cohomology groups.
These orientations are carried along isomorphisms and glued as those of the complexes of functions
on points and paths, so they satisfy the same laws.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceFamily.detOrientationTheory`

## Main statements

* `StatementNotions.OpenModuli.SurfaceFamily.isSmooth_detOrientationTheory`
-/

open AlgebraicTopology ChainFactorization Set Function DetCohomology

universe u

noncomputable section

namespace StatementNotions.OpenModuli

namespace PairOrientation

variable {S T Z : Type u} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace Z] {A : Set S}
  {B : Set T} {C : Set Z}

theorem IsProduct.neg_left {W : Set Z} {h : C ⊆ W} {o : PairOrientation W}
    {o' : PairOrientation (Subtype.val ⁻¹' C : Set W)} {o'' : PairOrientation C}
    (H : IsProduct h o o' o'') : IsProduct h (-o) o' (-o'') := by
  obtain ⟨a, b, c, d, e, x, x', y, y', z, z', h₁, h₂, h₃, h₄, h₅, hQ⟩ := H
  refine ⟨a, b, c, d, e, x, x', y, y', z, z', h₁, h₂, h₃, h₄, h₅, ?_⟩
  change -o''.1 _ _ z z' = _ * -o.1 _ _ x x' * _
  rw [hQ, mul_neg, neg_mul]

theorem IsProduct.neg_right {W : Set Z} {h : C ⊆ W} {o : PairOrientation W}
    {o' : PairOrientation (Subtype.val ⁻¹' C : Set W)} {o'' : PairOrientation C}
    (H : IsProduct h o o' o'') : IsProduct h o (-o') (-o'') := by
  obtain ⟨a, b, c, d, e, x, x', y, y', z, z', h₁, h₂, h₃, h₄, h₅, hQ⟩ := H
  refine ⟨a, b, c, d, e, x, x', y, y', z, z', h₁, h₂, h₃, h₄, h₅, ?_⟩
  change -o''.1 _ _ z z' = _ * _ * -o'.1 _ _ y y'
  rw [hQ, mul_neg]

theorem IsGlued.neg_left {f : C(S, Z)} {g : C(T, Z)} {o : PairOrientation A}
    {o' : PairOrientation B} {o'' : PairOrientation C} (H : IsGlued f g o o' o'') :
    IsGlued f g (-o) o' (-o'') := by
  obtain ⟨g', p, p', e, ⟨h, hf, rfl⟩, hp', H⟩ := H
  exact ⟨g', -p, p', e, ⟨h, hf, rfl⟩, hp', H.neg_left⟩

theorem IsGlued.neg_right {f : C(S, Z)} {g : C(T, Z)} {o : PairOrientation A}
    {o' : PairOrientation B} {o'' : PairOrientation C} (H : IsGlued f g o o' o'') :
    IsGlued f g o (-o') (-o'') := by
  obtain ⟨g', p, p', e, hp, ⟨h, hf, rfl⟩, H⟩ := H
  exact ⟨g', p, -p', e, hp, ⟨h, hf, rfl⟩, H.neg_right⟩

end PairOrientation

namespace SurfaceFamily

variable {L : Type u} {α α' α'' β β' β'' : OpenClosedBoundary L} {m n : ℕ} {X : SurfaceFamily α β n}
  {Y : SurfaceFamily α' β' n} {Z : SurfaceFamily α'' β'' n}

/-- An orientation in terms of bases is one of the complex of functions on points and paths. -/
def detEquiv (X : SurfaceFamily α β n) : X.DetOrientation ≃ X.Orientation :=
  (Equiv.ofBijective OpenModuli.Orientation.toPair ⟨OpenModuli.Orientation.toPair_injective,
    fun o => X.nonempty_res.elim fun a => OpenModuli.Orientation.exists_toPair_eq a o⟩).symm

theorem detEquiv_toPair (o : X.Orientation) : X.detEquiv o.toPair = o :=
  X.detEquiv.apply_symm_apply o

theorem toPair_detEquiv (o : X.DetOrientation) : (X.detEquiv o).toPair = o :=
  X.detEquiv.symm_apply_apply o

theorem detEquiv_neg (o : X.DetOrientation) : X.detEquiv (-o) = -X.detEquiv o := by
  rw [← detEquiv_toPair (-X.detEquiv o), OpenModuli.Orientation.toPair_neg, toPair_detEquiv]

theorem detEquiv_comap (θ : Fin (m + 1) → Fin (n + 1)) (o : X.DetOrientation) :
    (X.comap θ).detEquiv (DetOrientation.comap θ o) = comapOrientation θ (X.detEquiv o) := by
  rw [← detEquiv_toPair (comapOrientation θ (X.detEquiv o))]
  conv_lhs => rw [← toPair_detEquiv o]
  exact congrArg _ (OpenModuli.Orientation.pull_toPair _ (X.isQuis_comapMap θ) _)

theorem isCarried_iff {φ : ExtendedSimplex n → X.carrier → Y.carrier} {o : X.DetOrientation}
    {o' : Y.DetOrientation} : IsCarried φ o o' ↔ Carries φ (X.detEquiv o) (Y.detEquiv o') := by
  constructor
  · rintro ⟨f, e, h, hf, ho⟩
    have hq := isQuis_of_bijective_map hf
    refine ⟨f, h, hq, e, OpenModuli.Orientation.toPair_injective ?_⟩
    rwa [← OpenModuli.Orientation.pull_toPair hf hq, toPair_detEquiv, toPair_detEquiv]
  · rintro ⟨f, h, hq, e, ho⟩
    refine ⟨f, e, h, bijective_map_of_isQuis hq, ?_⟩
    rw [← toPair_detEquiv o', OpenModuli.Orientation.pull_toPair _ hq, ho, toPair_detEquiv]

theorem IsPieces.isGlued_iff {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier} (h : IsPieces i j) {o : X.DetOrientation}
    {o' : Y.DetOrientation} {o'' : Z.DetOrientation} :
    IsGlued i j o o' o'' ↔ Glues i j (X.detEquiv o) (Y.detEquiv o') (Z.detEquiv o'') := by
  constructor
  · rintro ⟨f, g, hf, hg, H⟩
    obtain ⟨f', g', h, hf', hg'⟩ := h
    obtain rfl : f' = f := ContinuousMap.ext fun q => (hf' q).trans (hf q).symm
    obtain rfl : g' = g := ContinuousMap.ext fun q => (hg' q).trans (hg q).symm
    refine ⟨f', g', h, hf, hg, h.isGlued_toPair_iff.1 ?_⟩
    rwa [toPair_detEquiv, toPair_detEquiv, toPair_detEquiv]
  · rintro ⟨f, g, h, hf, hg, H⟩
    refine ⟨f, g, hf, hg, ?_⟩
    rw [← toPair_detEquiv o, ← toPair_detEquiv o', ← toPair_detEquiv o'']
    exact h.isGlued_toPair_iff.2 H

theorem IsPieces.isGlued_toPair_left {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier} (h : IsPieces i j) {o : X.Orientation}
    {o' : Y.DetOrientation} {o'' : Z.DetOrientation} :
    IsGlued i j o.toPair o' o'' ↔ Glues i j o (Y.detEquiv o') (Z.detEquiv o'') := by
  rw [h.isGlued_iff, detEquiv_toPair]

theorem IsPieces.isGlued_toPair_right {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier} (h : IsPieces i j) {o : X.DetOrientation}
    {o' : Y.Orientation} {o'' : Z.DetOrientation} :
    IsGlued i j o o'.toPair o'' ↔ Glues i j (X.detEquiv o) o' (Z.detEquiv o'') := by
  rw [h.isGlued_iff, detEquiv_toPair]

theorem IsPieces.exists_isGlued {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier} (h : IsPieces i j) (o : X.DetOrientation)
    (o' : Y.DetOrientation) : ∃ o'' : Z.DetOrientation, IsGlued i j o o' o'' := by
  obtain ⟨c, hc⟩ := h.exists_glues (X.detEquiv o) (Y.detEquiv o')
  exact ⟨c.toPair, h.isGlued_iff.2 (by rwa [detEquiv_toPair])⟩

theorem IsPairIso.exists_isCarried {φ : ExtendedSimplex n → X.carrier → Y.carrier}
    (h : IsPairIso φ) (o : X.DetOrientation) : ∃ o' : Y.DetOrientation, IsCarried φ o o' := by
  obtain ⟨b, hb⟩ := h.exists_carries (X.detEquiv o)
  exact ⟨b.toPair, isCarried_iff.2 (by rwa [detEquiv_toPair])⟩

theorem isCarried_trans {φ : ExtendedSimplex n → X.carrier → Y.carrier}
    {ψ : ExtendedSimplex n → Y.carrier → Z.carrier} {o : X.DetOrientation} {o' : Y.DetOrientation}
    {o'' : Z.DetOrientation} (h : IsCarried φ o o') (h' : IsCarried ψ o' o'') :
    IsCarried (fun b => ψ b ∘ φ b) o o'' :=
  isCarried_iff.2 (carries_trans (isCarried_iff.1 h) (isCarried_iff.1 h'))

theorem IsPairIso.isCarried_symm {φ : ExtendedSimplex n → X.carrier → Y.carrier}
    {ψ : ExtendedSimplex n → Y.carrier → X.carrier} (hψ : IsPairIso ψ) (e : ∀ b x, ψ b (φ b x) = x)
    {o : X.DetOrientation} {o' : Y.DetOrientation} (h : IsCarried φ o o') : IsCarried ψ o' o :=
  isCarried_iff.2 (hψ.carries_symm e (isCarried_iff.1 h))

theorem IsPairIso.isCarried_comap {φ : ExtendedSimplex n → X.carrier → Y.carrier}
    (hφ : IsPairIso φ) (θ : Fin (m + 1) → Fin (n + 1)) {o : X.DetOrientation}
    {o' : Y.DetOrientation} (h : IsCarried φ o o') :
    IsCarried (X := X.comap θ) (Y := Y.comap θ) (fun b => φ (ExtendedSimplex.map θ b))
      (DetOrientation.comap θ o) (DetOrientation.comap θ o') :=
  isCarried_iff.2 (by
    rw [detEquiv_comap, detEquiv_comap]
    exact hφ.carries_comap θ (isCarried_iff.1 h))

/-- The orientations of families of surfaces in terms of bases of their cohomology. -/
def detOrientationTheory (L : Type u) : OrientationTheory L where
  Or X := X.DetOrientation
  degree X := X.degree
  neg a := -a
  comap θ _ a := DetOrientation.comap θ a
  Carries φ a b := IsCarried φ a b
  Glues i j a b c := IsGlued i j a b c
  one h := h.one.toPair
  neg_neg {_ _ _ X} a := X.detEquiv.injective (by
    rw [detEquiv_neg, detEquiv_neg, OpenModuli.Orientation.neg_neg])
  comap_neg _ _ _ := rfl
  exists_carries h := h.isPairIso.exists_isCarried
  carries_refl _ := isCarried_iff.2 (carries_id _)
  eq_of_carries {_ _ _ X _ _} h := X.detEquiv.injective
    ((orientationTheory L).eq_of_carries (isCarried_iff.1 h))
  carries_trans _ _ := isCarried_trans
  carries_symm _ h e := h.isPairIso.isCarried_symm e
  carries_neg h := isCarried_iff.2 (by
    rw [detEquiv_neg, detEquiv_neg]
    exact (isCarried_iff.1 h).neg)
  carries_comap θ _ _ _ _ _ h := h.isPairIso.isCarried_comap θ
  comap_id a := isCarried_iff.2 (by
    rw [detEquiv_comap]
    exact carries_comap_id _)
  comap_comp η θ _ a := isCarried_iff.2 (by
    rw [detEquiv_comap, detEquiv_comap, detEquiv_comap]
    exact carries_comap_comp η θ _)
  degree_isIso := (orientationTheory L).degree_isIso
  degree_comap := (orientationTheory L).degree_comap
  glues_neg_left := fun ⟨f, g, hf, hg, h⟩ => ⟨f, g, hf, hg, h.neg_left⟩
  glues_neg_right := fun ⟨f, g, hf, hg, h⟩ => ⟨f, g, hf, hg, h.neg_right⟩
  glues_comap θ _ _ _ _ _ _ _ _ h h' := (h.comap θ).isPieces.isGlued_iff.2 (by
    rw [detEquiv_comap, detEquiv_comap, detEquiv_comap]
    exact (orientationTheory L).glues_comap θ h (h.isPieces.isGlued_iff.1 h'))
  exists_glues h := h.isPieces.exists_isGlued
  carries_of_glues h h' hφ hψ hχ e e' g g' c c' := isCarried_iff.2 <|
    (orientationTheory L).carries_of_glues h h' hφ hψ hχ e e' (h.isPieces.isGlued_iff.1 g)
      (h'.isPieces.isGlued_iff.1 g') (isCarried_iff.1 c) (isCarried_iff.1 c')
  degree_isComposite h a b :=
    (orientationTheory L).degree_isComposite h (detEquiv _ a) (detEquiv _ b)
  assoc h₁ h₂ h₃ h₄ e e' g₁ g₂ g₃ := h₄.isPieces.isGlued_iff.2 <|
    (orientationTheory L).assoc h₁ h₂ h₃ h₄ e e' (h₁.isPieces.isGlued_iff.1 g₁)
      (h₂.isPieces.isGlued_iff.1 g₂) (h₃.isPieces.isGlued_iff.1 g₃)
  glues_comap_union θ _ _ _ _ _ _ _ _ h h' := (h.comap θ).isPieces.isGlued_iff.2 (by
    rw [detEquiv_comap, detEquiv_comap, detEquiv_comap]
    exact (orientationTheory L).glues_comap_union θ h (h.isPieces.isGlued_iff.1 h'))
  exists_glues_union h a b := h.isPieces.exists_isGlued b a
  carries_of_glues_union h h' hφ hψ hχ e e' g g' c c' := isCarried_iff.2 <|
    (orientationTheory L).carries_of_glues_union h h' hφ hψ hχ e e' (h.isPieces.isGlued_iff.1 g)
      (h'.isPieces.isGlued_iff.1 g') (isCarried_iff.1 c) (isCarried_iff.1 c')
  degree_isUnion h a b := (orientationTheory L).degree_isUnion h (detEquiv _ a) (detEquiv _ b)
  interchange h₁ h₂ h₃ h₄ h₅ h₆ e₁ e₂ e₃ e₄ g₁ g₂ g₃ g₄ g₅ := h₆.isPieces.isGlued_iff.2 (by
    rw [apply_ite (detEquiv _), detEquiv_neg]
    exact (orientationTheory L).interchange h₁ h₂ h₃ h₄ h₅ h₆ e₁ e₂ e₃ e₄
      (h₁.isPieces.isGlued_iff.1 g₁) (h₂.isPieces.isGlued_iff.1 g₂) (h₃.isPieces.isGlued_iff.1 g₃)
      (h₄.isPieces.isGlued_iff.1 g₄) (h₅.isPieces.isGlued_iff.1 g₅))
  carries_one hX hY _ h := isCarried_iff.2 (by
    rw [detEquiv_toPair, detEquiv_toPair]
    exact (orientationTheory L).carries_one hX hY h)
  comap_one θ _ _ hX := (detEquiv _).injective (by
    rw [detEquiv_comap, detEquiv_toPair, detEquiv_toPair]
    exact (orientationTheory L).comap_one θ hX)
  degree_isStrip := (orientationTheory L).degree_isStrip
  glues_one_right hS _ h _ :=
    h.isPieces.isGlued_toPair_right.2 ((orientationTheory L).glues_one_right hS h _)
  glues_one_left hS _ h _ :=
    h.isPieces.isGlued_toPair_left.2 ((orientationTheory L).glues_one_left hS h _)
  glues_one_one hS hT hZ _ _ h := h.isPieces.isGlued_iff.2 (by
    rw [detEquiv_toPair, detEquiv_toPair, detEquiv_toPair]
    exact (orientationTheory L).glues_one_one hS hT hZ h)
  glues_one_one_union hS hT hZ _ _ h := h.isPieces.isGlued_iff.2 (by
    rw [detEquiv_toPair, detEquiv_toPair, detEquiv_toPair]
    exact (orientationTheory L).glues_one_one_union hS hT hZ h)
  union_assoc h₁ h₂ hA h₃ h₄ h₅ hB h₆ e₁ e₂ e₃ g₁ g₂ g₃ g₄ g₅ :=
    h₆.isPieces.isGlued_toPair_left.2 <| (orientationTheory L).union_assoc h₁ h₂ hA h₃ h₄ h₅ hB h₆
      e₁ e₂ e₃ (h₁.isPieces.isGlued_iff.1 g₁) (h₂.isPieces.isGlued_iff.1 g₂)
      (h₃.isPieces.isGlued_toPair_right.1 g₃) (h₄.isPieces.isGlued_iff.1 g₄)
      (h₅.isPieces.isGlued_iff.1 g₅)
  union_swap h₁ hA h₂ h₃ hB h₄ e₁ e₂ g₁ g₂ g₃ := h₄.isPieces.isGlued_toPair_left.2 (by
    rw [apply_ite (detEquiv _), detEquiv_neg]
    exact (orientationTheory L).union_swap h₁ hA h₂ h₃ hB h₄ e₁ e₂ (h₁.isPieces.isGlued_iff.1 g₁)
      (h₂.isPieces.isGlued_toPair_right.1 g₂) (h₃.isPieces.isGlued_iff.1 g₃))
  union_empty hO h₁ hA h₂ hB h₃ g₁ g₂ :=
    h₃.isPieces.isGlued_toPair_left.2 <| (orientationTheory L).union_empty hO h₁ hA h₂ hB h₃
      (h₁.isPieces.isGlued_toPair_right.1 g₁) (h₂.isPieces.isGlued_toPair_right.1 g₂)

/-- Orientations are carried along smooth isomorphisms and do not change along isotopies. -/
theorem isSmooth_detOrientationTheory (L : Type u) : (detOrientationTheory L).IsSmooth where
  exists_carries h := h.isPairIso.exists_isCarried
  carries_trans _ _ := isCarried_trans
  carries_symm _ h e := h.isPairIso.isCarried_symm e
  carries_comap θ _ _ _ _ _ h := h.isPairIso.isCarried_comap θ
  carries_isotopy J _ h _ := isCarried_iff.2 (carries_isotopy J h _)
  eq_or_eq_neg a b := ((isSmooth_orientationTheory L).eq_or_eq_neg (detEquiv _ a)
    (detEquiv _ b)).imp (fun h => (detEquiv _).injective h) fun h => (detEquiv _).injective
      (h.trans (detEquiv_neg b).symm)
  neg_ne a h := (isSmooth_orientationTheory L).neg_ne (detEquiv _ a)
    ((detEquiv_neg a).symm.trans (congrArg _ h))
  nonempty X := (isSmooth_orientationTheory L).nonempty X |>.map OpenModuli.Orientation.toPair

end SurfaceFamily

end StatementNotions.OpenModuli
