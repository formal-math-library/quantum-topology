/-
The homology of a space that is glued from two parts along a wall.
-/
import Canon.Lemmas.SingularHomology.DoubleMayerVietoris
import Canon.Lemmas.TopManifold.SphereProductHomology

/-!
# Spaces with a wall

A space `Y` consists of two disjoint open parts `X` and `X'` and of a wall between them.  Let `N` be
a neighbourhood of the wall with the halves `N₁` in `X` and `N₂` in `X'`.  A class of `H₂(Y)` passes
the wall in a class of `H₁(N)`.  Suppose that `N`, `N₁` and `N₂` have no second homology and that
the first homology of `N₁` and `N₂` is mapped injectively to that of `N`.  Then the classes that
pass the wall in zero are the sums of classes of the two parts, in one way, and the wall is passed
in the classes of `N` that come from both halves and die on both sides.

## Main definitions

* `SingularHomology.IsWallGluing`: the parts and the wall.
* `SingularHomology.IsWallGluing.boundary`: the boundary of what a class has in the first part.
* `SingularHomology.IsWallGluing.wallMap`: the class in which the wall is passed.

## Main results

* `SingularHomology.IsWallGluing.injective_coprod`,
  `SingularHomology.IsWallGluing.wallMap_eq_zero_iff`,
  `SingularHomology.IsWallGluing.exists_wallMap_eq_iff`: this description.
-/

open CategoryTheory AlgebraicTopology Set Topology

noncomputable section

namespace SingularHomology

variable {X X' Y N N₁ N₂ : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
  [TopologicalSpace N] [TopologicalSpace N₁] [TopologicalSpace N₂]

/-- The space `Y` consists of the disjoint open subspaces `X` and `X'` and of a wall with the
neighbourhood `N`, whose parts in `X` and `X'` are `N₁` and `N₂`. -/
structure IsWallGluing (i : C(X, Y)) (i' : C(X', Y)) (κ : C(N, Y)) (a : C(N₁, X)) (a' : C(N₂, X'))
    (c : C(N₁, N)) (c' : C(N₂, N)) : Prop where
  left : IsOpenEmbedding i
  right : IsOpenEmbedding i'
  wall : IsOpenEmbedding κ
  collar_left : IsEmbedding c
  collar_right : IsEmbedding c'
  comm_left : ∀ x, i (a x) = κ (c x)
  comm_right : ∀ x, i' (a' x) = κ (c' x)
  ne : ∀ x x', i x ≠ i' x'
  exists_left : ∀ x y, i x = κ y → ∃ p, a p = x ∧ c p = y
  exists_right : ∀ x y, i' x = κ y → ∃ p, a' p = x ∧ c' p = y
  cover : range i ∪ (range i' ∪ range κ) = univ

namespace IsWallGluing

variable {i : C(X, Y)} {i' : C(X', Y)} {κ : C(N, Y)} {a : C(N₁, X)} {a' : C(N₂, X')}
  {c : C(N₁, N)} {c' : C(N₂, N)} (G : IsWallGluing i i' κ a a' c c')

/-- The space without the first part, with the neighbourhood of the wall. -/
abbrev upper (i' : C(X', Y)) (κ : C(N, Y)) : Set Y :=
  range i' ∪ range κ

/-- The part `N₁` of the neighbourhood of the wall in the upper part. -/
def toUpper (i' : C(X', Y)) (κ : C(N, Y)) (c : C(N₁, N)) : C(N₁, upper i' κ) :=
  ⟨fun x => ⟨κ (c x), Or.inr ⟨c x, rfl⟩⟩, by fun_prop⟩

/-- The upper part as a neighbourhood of the second part. -/
def rightUpper (i' : C(X', Y)) (κ : C(N, Y)) : C(X', upper i' κ) :=
  ⟨fun x => ⟨i' x, Or.inl ⟨x, rfl⟩⟩, by fun_prop⟩

/-- A class of the second part in the whole space. -/
theorem integralH2Map_right (i' : C(X', Y)) (κ : C(N, Y)) (x : integralH2 X') : integralH2Map i' x =
    integralH2Map (⟨Subtype.val, continuous_subtype_val⟩ : C(upper i' κ, Y))
      (integralH2Map (rightUpper i' κ) x) := by
  have h : TopCat.ofHom i' = TopCat.ofHom (rightUpper i' κ) ≫
    TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(upper i' κ, Y)) := rfl
  rw [integralH2Map, h, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]

include G

/-- The collar of the first part is embedded. -/
theorem isEmbedding_left : IsEmbedding a :=
  .of_comp a.continuous i.continuous <|
    (show i ∘ a = κ ∘ c from funext G.comm_left) ▸ G.wall.isEmbedding.comp G.collar_left

/-- The collar of the second part is embedded. -/
theorem isEmbedding_right : IsEmbedding a' :=
  .of_comp a'.continuous i'.continuous <|
    (show i' ∘ a' = κ ∘ c' from funext G.comm_right) ▸ G.wall.isEmbedding.comp G.collar_right

/-- The first part and the upper part form a cover. -/
theorem isMayerVietorisSquare : IsMayerVietorisSquare (TopCat.ofHom a)
    (TopCat.ofHom (toUpper i' κ c)) (TopCat.ofHom i)
    (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(upper i' κ, Y))) where
  w := by
    ext x
    exact G.comm_left x
  isEmbedding_fst := G.isEmbedding_left
  isEmbedding_left := G.left.isEmbedding
  isEmbedding_right := .subtypeVal
  exists_of_eq := by
    rintro x ⟨_, ⟨y, rfl⟩ | ⟨y, rfl⟩⟩ e
    · exact absurd e (G.ne x y)
    · obtain ⟨p, h1, h2⟩ := G.exists_left x y e
      exact ⟨p, h1, Subtype.ext (congrArg κ h2)⟩
  cover := by
    have h : range (⟨Subtype.val, continuous_subtype_val⟩ : C(upper i' κ, Y)) = upper i' κ :=
      Subtype.range_val
    refine Eq.trans (congrArg₂ _ G.left.isOpen_range.interior_eq ?_) G.cover
    refine (congrArg interior h).trans ?_
    exact (G.right.isOpen_range.union G.wall.isOpen_range).interior_eq

/-- The second part and the neighbourhood of the wall cover the upper part. -/
theorem isMayerVietorisSquare_upper : IsMayerVietorisSquare (TopCat.ofHom a') (TopCat.ofHom c')
    (TopCat.ofHom (rightUpper i' κ)) (TopCat.ofHom (toUpper i' κ (ContinuousMap.id N))) where
  w := TopCat.ext fun x => Subtype.ext (G.comm_right x)
  isEmbedding_fst := G.isEmbedding_right
  isEmbedding_left := .of_comp (rightUpper i' κ).continuous continuous_subtype_val
    G.right.isEmbedding
  isEmbedding_right := .of_comp (toUpper i' κ (ContinuousMap.id N)).continuous
    continuous_subtype_val G.wall.isEmbedding
  exists_of_eq x y e := G.exists_right x y (congrArg Subtype.val e)
  cover := by
    have h1 : range (rightUpper i' κ) = Subtype.val ⁻¹' range i' := by
      ext ⟨y, hy⟩
      exact exists_congr fun x => Subtype.ext_iff
    have h2 : range (toUpper i' κ (ContinuousMap.id N)) = Subtype.val ⁻¹' range κ := by
      ext ⟨y, hy⟩
      exact exists_congr fun x => Subtype.ext_iff
    refine Eq.trans (congrArg₂ (· ∪ ·) ((congrArg interior h1).trans
      (G.right.isOpen_range.preimage continuous_subtype_val).interior_eq)
      ((congrArg interior h2).trans
        (G.wall.isOpen_range.preimage continuous_subtype_val).interior_eq)) ?_
    exact eq_univ_of_forall fun y => y.2

/-- The upper part does not meet what lies off the collar in the first part. -/
theorem notMem_image {K : Set X} (hK : ∀ p, a p ∉ K) (v : upper i' κ) : v.1 ∉ i '' K := by
  rintro ⟨x, hx, e⟩
  obtain ⟨y, hy⟩ | ⟨n, hn⟩ := v.2
  · exact G.ne x y (e.trans hy.symm)
  · obtain ⟨p, rfl, -⟩ := G.exists_left x n (e.trans hn.symm)
    exact hK p hx

/-- The boundary, in the collar, of what a class has in the first part. -/
def boundary : integralH2 Y →ₗ[ℤ] integralH1 N₁ :=
  (G.isMayerVietorisSquare.δ (ModuleCat.of ℤ (ULift.{0} ℤ)) 1).hom

/-- A smaller neighbourhood of the wall gives the same boundary. -/
theorem map_boundary {N' N₁' N₂' : Type} [TopologicalSpace N'] [TopologicalSpace N₁']
    [TopologicalSpace N₂'] {κ' : C(N', Y)} {j : C(N₁', N₁)} {a₂ : C(N₂', X')} {c₁ : C(N₁', N')}
    {c₂ : C(N₂', N')} (G' : IsWallGluing i i' κ' (a.comp j) a₂ c₁ c₂) (y : integralH2 Y) :
    integralH1.map j (G'.boundary y) = G.boundary y := by
  have h : upper i' κ' ⊆ upper i' κ := by
    rintro _ (h | ⟨n, rfl⟩)
    · exact Or.inl h
    · obtain ⟨x, hx⟩ | h := G.cover.ge (mem_univ (κ' n))
      · obtain ⟨p, rfl, -⟩ := G'.exists_left x n hx
        exact Or.inr ⟨c (j p), (G.comm_left (j p)).symm.trans hx⟩
      · exact h
  have e := G'.isMayerVietorisSquare.δ_naturality (ModuleCat.of ℤ (ULift.{0} ℤ))
    G.isMayerVietorisSquare (TopCat.ofHom j) (𝟙 _)
    (TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩) (𝟙 _) rfl
    (TopCat.ext fun p => Subtype.ext ((G'.comm_left p).symm.trans (G.comm_left (j p)))) rfl rfl 1
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at e
  exact congrArg (fun φ => ModuleCat.Hom.hom φ y) e

/-- **The class in which the wall is passed.** -/
def wallMap : integralH2 Y →ₗ[ℤ] integralH1 N :=
  integralH1.map c ∘ₗ G.boundary

/-- A class in which the wall is passed dies on both sides, and every such class occurs. -/
theorem exists_wallMap_eq_iff {z : integralH1 N} :
    (∃ y, G.wallMap y = z) ↔ (∃ z₁, integralH1.map a z₁ = 0 ∧ integralH1.map c z₁ = z) ∧
      ∃ z₂, integralH1.map a' z₂ = 0 ∧ integralH1.map c' z₂ = z := by
  have key : ∀ z₁ : integralH1 N₁, (∃ y, (G.isMayerVietorisSquare.δ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 1).hom y = z₁) ↔ integralH1.map a z₁ = 0 ∧
        ∃ z₂, integralH1.map a' z₂ = 0 ∧ integralH1.map c' z₂ = integralH1.map c z₁ := fun z₁ => by
    rw [G.isMayerVietorisSquare.exists_δ_apply_eq_iff]
    refine and_congr_right' ?_
    have h := G.isMayerVietorisSquare_upper.map_eq_map_iff (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 0
      (integralH1.map c z₁)
    rw [map_zero] at h
    exact (eq_comm.trans (Eq.congr_right (integralH1.map_comp_apply
      (toUpper i' κ (ContinuousMap.id N)) c z₁))).trans h
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨h1, h2⟩ := (key _).1 ⟨y, rfl⟩
    exact ⟨⟨_, h1, rfl⟩, h2⟩
  · rintro ⟨⟨z₁, h1, rfl⟩, h2⟩
    obtain ⟨y, hy⟩ := (key z₁).2 ⟨h1, h2⟩
    exact ⟨y, congrArg (integralH1.map c) hy⟩

/-- The classes of the two parts are independent. -/
theorem injective_coprod [Subsingleton (integralH2 N₁)] [Subsingleton (integralH2 N₂)] :
    Function.Injective ((integralH2Map i).coprod (integralH2Map i')) := by
  refine (injective_iff_map_eq_zero _).2 ?_
  rintro ⟨x, x'⟩ h
  rw [LinearMap.coprod_apply, add_eq_zero_iff_eq_neg, ← map_neg, integralH2Map_right i' κ] at h
  obtain ⟨z, rfl, hz⟩ := (G.isMayerVietorisSquare.map_eq_map_iff _ 2 _ _).1 h
  rw [Subsingleton.elim (α := integralH2 N₁) z 0, map_zero] at hz ⊢
  have h2 := G.isMayerVietorisSquare_upper.map_eq_map_iff (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 (-x') 0
  rw [map_zero] at h2
  obtain ⟨z', hz', -⟩ := h2.1 hz.symm
  rw [Subsingleton.elim (α := integralH2 N₂) z' 0, map_zero, zero_eq_neg] at hz'
  exact Prod.ext rfl hz'

/-- Only sums of classes of the two parts do not pass the wall. -/
theorem wallMap_eq_zero_iff [Subsingleton (integralH2 N)]
    (hc : Function.Injective (integralH1.map c)) (hc' : Function.Injective (integralH1.map c'))
    {y : integralH2 Y} :
    G.wallMap y = 0 ↔ ∃ x x', integralH2Map i x + integralH2Map i' x' = y := by
  have hs : ∀ v : integralH2 (upper i' κ), ∃ x',
      integralH2Map (rightUpper i' κ) x' = v := fun v => by
    have h1 : (G.isMayerVietorisSquare_upper.δ (ModuleCat.of ℤ (ULift.{0} ℤ)) 1).hom v = 0 :=
      hc' ((G.isMayerVietorisSquare_upper.map_snd_δ _ 1 v).trans (map_zero _).symm)
    obtain ⟨x', n, rfl⟩ := (G.isMayerVietorisSquare_upper.δ_apply_eq_zero_iff _ 1 v).1 h1
    exact ⟨x', by rw [Subsingleton.elim (α := integralH2 N) n 0, map_zero, sub_zero]⟩
  refine (map_eq_zero_iff _ hc).trans
    ((G.isMayerVietorisSquare.δ_apply_eq_zero_iff _ 1 y).trans (exists_congr fun x => ⟨?_, ?_⟩))
  · rintro ⟨v, rfl⟩
    obtain ⟨x', rfl⟩ := hs v
    exact ⟨-x', by rw [map_neg, integralH2Map_right i' κ, sub_eq_add_neg]⟩
  · rintro ⟨x', rfl⟩
    exact ⟨-integralH2Map (rightUpper i' κ) x', by
      rw [map_neg, sub_neg_eq_add, integralH2Map_right i' κ]⟩

end IsWallGluing

end SingularHomology

end
