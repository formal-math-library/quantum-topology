/-
The Mayer–Vietoris sequence of the preimages of two open sets in an infinite cyclic covering.
-/
import Canon.Lemmas.SingularHomology.CyclicCovering
import Canon.Lemmas.SingularHomology.MayerVietorisNaturality
import Canon.Lemmas.SingularHomology.CyclicCoveringMayerVietoris.Core

/-!
# Mayer–Vietoris for preimages in an infinite cyclic covering

Let `p : E → Y` be a quotient covering map for an action of the integers on `E`, and let `U₀`,
`U₁` be open sets of `Y`.  The preimages of `U₀`, `U₁`, `U₀ ∩ U₁` and `U₀ ∪ U₁` are invariant
under the deck transformations, and their homology groups are related by a Mayer–Vietoris
sequence whose maps commute with the deck transformation.  This file proves this and draws the
consequences for vanishing and for reducedness of the deck transformation on the homology of
the preimage of `U₀ ∪ U₁`.

The sequence is obtained for any square of embeddings of topological spaces that exhibits a
space as the union of two pieces whose interiors cover it
(`SingularHomology.IsMayerVietorisSquare`); the squares of subsets treated by
`SingularHomology.mayerVietorisδ` are of this kind.  The general form avoids identifying the
preimage of an intersection or union with the intersection or union of the preimages as
subspaces of a subspace.

## Main definitions

* `SingularHomology.IsMayerVietorisSquare`: a square of embeddings `P ⟶ A`, `P ⟶ B`, `A ⟶ Y`,
  `B ⟶ Y` in which `P` is the intersection of `A` and `B` and the interiors of `A` and `B`
  cover `Y`.
* `SingularHomology.IsMayerVietorisSquare.δ`: the connecting morphism
  `H_(n+1)(Y) ⟶ H_n(P)` of such a square.
* `CyclicCovering.preimageHomologyMap`: the map induced on the homology of the preimages by an
  inclusion of sets of the base.
* `CyclicCovering.mayerVietorisBoundary`: the connecting map from the homology of the preimage
  of `U₀ ∪ U₁` to the homology of the preimage of `U₀ ∩ U₁`.

## Main results

* `SingularHomology.IsMayerVietorisSquare.exact₁`, `exact₂`, `exact₃`, `epi_desc_zero`: the
  Mayer–Vietoris sequence of a square is exact, and ends with an epimorphism in degree zero.
* `SingularHomology.IsMayerVietorisSquare.δ_naturality`: the connecting morphism is natural in
  morphisms of squares.
* `CyclicCovering.mayerVietorisBoundary_eq_zero_iff`,
  `CyclicCovering.exists_mayerVietorisBoundary_eq_iff`,
  `CyclicCovering.preimageHomologyMap_union_eq_iff`,
  `CyclicCovering.exists_preimageHomologyMap_sub_eq`: the exactness of the sequence of the
  preimages, in terms of elements.
* `CyclicCovering.preimageHomologyMap_homologyShift`,
  `CyclicCovering.mayerVietorisBoundary_homologyShift`: the maps of the sequence commute with
  the deck transformation.
* `CyclicCovering.vanishesFrom_union`, `CyclicCovering.isReducedAt_succ_union`,
  `CyclicCovering.isReducedAt_succ_union_of_subsingleton`: vanishing and reducedness for the
  union of two open sets.
* `CyclicCovering.subsingleton_preimageHomology_union_of_disjoint`,
  `CyclicCovering.isReducedAt_union_of_disjoint`: the same for disjoint unions.
* `CyclicCovering.isThin_empty`, `CyclicCovering.subsingleton_preimageHomology_univ_iff`,
  `CyclicCovering.isReducedAt_univ_iff`: the empty set and the whole base.
-/

universe w v u

open CategoryTheory Limits Simplicial Opposite AlgebraicTopology

namespace SingularHomology

section Square

variable {P A B Y : TopCat.{w}}

namespace IsMayerVietorisSquare

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
variable {a : P ⟶ A} {b : P ⟶ B} {ja : A ⟶ Y} {jb : B ⟶ Y}

/-- The connecting morphism followed by the maps to the homology of the two pieces is zero. -/
theorem δ_comp_lift (h : IsMayerVietorisSquare a b ja jb) (n : ℕ) :
    h.δ R n ≫ biprod.lift (((singularHomologyFunctor C n).obj R).map a)
      (((singularHomologyFunctor C n).obj R).map b) = 0 :=
  h.sδ_comp_lift R n

/-- **Mayer–Vietoris sequence** of a Mayer–Vietoris square, exactness at the homology of the
intersection: `H_(n+1)(Y) ⟶ H_n(P) ⟶ H_n(A) ⊞ H_n(B)`. -/
theorem exact₁ (h : IsMayerVietorisSquare a b ja jb) (n : ℕ) :
    (ShortComplex.mk _ _ (h.δ_comp_lift R n)).Exact :=
  h.sexact₁ R n

end IsMayerVietorisSquare

end Square

end SingularHomology

section ModuleCatBiprod

variable {S : Type u} [Ring S] {M N K L : ModuleCat.{v} S}

/-- The value of a morphism out of a biproduct of modules. -/
private theorem biprod_desc_hom_apply (f : M ⟶ K) (g : N ⟶ K) (m : ↑(M ⊞ N)) :
    (biprod.desc f g).hom m = f.hom ((biprod.fst : M ⊞ N ⟶ M).hom m) +
      g.hom ((biprod.snd : M ⊞ N ⟶ N).hom m) := by
  have h := congrArg (fun φ => φ.hom m) (biprod.desc_eq (f := f) (g := g))
  simpa only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply,
    LinearMap.comp_apply] using h

/-- The value of a morphism into a biproduct of modules. -/
private theorem biprod_lift_hom_apply (f : K ⟶ M) (g : K ⟶ N) (z : K) :
    (biprod.lift f g).hom z = (biprod.inl : M ⟶ M ⊞ N).hom (f.hom z) +
      (biprod.inr : N ⟶ M ⊞ N).hom (g.hom z) := by
  have h := congrArg (fun φ => φ.hom z) (biprod.lift_eq (f := f) (g := g))
  simpa only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply,
    LinearMap.comp_apply] using h

/-- The first component of an element of a biproduct of modules given by its components. -/
private theorem biprod_fst_hom_apply (a : M) (b : N) :
    (biprod.fst : M ⊞ N ⟶ M).hom ((biprod.inl : M ⟶ M ⊞ N).hom a +
      (biprod.inr : N ⟶ M ⊞ N).hom b) = a := by
  have h1 := congrArg (fun φ => φ.hom a) (biprod.inl_fst (X := M) (Y := N))
  have h2 := congrArg (fun φ => φ.hom b) (biprod.inr_fst (X := M) (Y := N))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply] at h1 h2
  rw [map_add, h1, h2, add_zero]

/-- The second component of an element of a biproduct of modules given by its components. -/
private theorem biprod_snd_hom_apply (a : M) (b : N) :
    (biprod.snd : M ⊞ N ⟶ N).hom ((biprod.inl : M ⟶ M ⊞ N).hom a +
      (biprod.inr : N ⟶ M ⊞ N).hom b) = b := by
  have h1 := congrArg (fun φ => φ.hom a) (biprod.inl_snd (X := M) (Y := N))
  have h2 := congrArg (fun φ => φ.hom b) (biprod.inr_snd (X := M) (Y := N))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply] at h1 h2
  rw [map_add, h1, h2, zero_add]

/-- Every value of the difference of two morphisms of modules, as a morphism from the
biproduct, is a difference of values. -/
private theorem exists_sub_eq_of_desc_eq {f : M ⟶ K} {g : N ⟶ K} {x : K} {m : ↑(M ⊞ N)}
    (hm : (biprod.desc f (-g)).hom m = x) : ∃ (a : M) (b : N), f.hom a - g.hom b = x := by
  refine ⟨(biprod.fst : M ⊞ N ⟶ M).hom m, (biprod.snd : M ⊞ N ⟶ N).hom m, ?_⟩
  rw [← hm, biprod_desc_hom_apply, ModuleCat.hom_neg, LinearMap.neg_apply, ← sub_eq_add_neg]

/-- Elementwise exactness of `M ⊞ N ⟶ K ⟶ L`. -/
private theorem exists_sub_eq_of_exact {f : M ⟶ K} {g : N ⟶ K} {d : K ⟶ L}
    (w : biprod.desc f (-g) ≫ d = 0) (hex : (ShortComplex.mk _ _ w).Exact) {x : K}
    (hx : d.hom x = 0) : ∃ (a : M) (b : N), f.hom a - g.hom b = x := by
  obtain ⟨m, hm⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex x hx
  exact exists_sub_eq_of_desc_eq hm

/-- The two components of a complex `M ⊞ N ⟶ K ⟶ L`. -/
private theorem comp_eq_zero_of_desc_comp {f : M ⟶ K} {g : N ⟶ K} {d : K ⟶ L}
    (w : biprod.desc f (-g) ≫ d = 0) : f ≫ d = 0 ∧ g ≫ d = 0 := by
  have h1 := congrArg (fun φ => biprod.inl ≫ φ) w
  have h2 := congrArg (fun φ => biprod.inr ≫ φ) w
  simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, comp_zero, Preadditive.neg_comp,
    neg_eq_zero] at h1 h2
  exact ⟨h1, h2⟩

/-- The two components of a complex `L ⟶ K ⟶ M ⊞ N`. -/
private theorem comp_eq_zero_of_comp_lift {d : L ⟶ K} {f : K ⟶ M} {g : K ⟶ N}
    (w : d ≫ biprod.lift f g = 0) : d ≫ f = 0 ∧ d ≫ g = 0 := by
  have h1 := congrArg (fun φ => φ ≫ biprod.fst) w
  have h2 := congrArg (fun φ => φ ≫ biprod.snd) w
  simp only [Category.assoc, biprod.lift_fst, biprod.lift_snd, zero_comp] at h1 h2
  exact ⟨h1, h2⟩

/-- Elementwise exactness of `L ⟶ K ⟶ M ⊞ N`. -/
private theorem exists_eq_of_exact_lift {d : L ⟶ K} {f : K ⟶ M} {g : K ⟶ N}
    (w : d ≫ biprod.lift f g = 0) (hex : (ShortComplex.mk _ _ w).Exact) {z : K}
    (hf : f.hom z = 0) (hg : g.hom z = 0) : ∃ x, d.hom x = z := by
  refine (ShortComplex.moduleCat_exact_iff _).1 hex z ?_
  change (biprod.lift f g).hom z = 0
  rw [biprod_lift_hom_apply, hf, hg, map_zero, map_zero, add_zero]

/-- Elementwise exactness of `L ⟶ M ⊞ N ⟶ K`. -/
private theorem exists_eq_and_eq_of_exact {i₀ : L ⟶ M} {i₁ : L ⟶ N} {f : M ⟶ K} {g : N ⟶ K}
    (w : biprod.lift i₀ i₁ ≫ biprod.desc f (-g) = 0) (hex : (ShortComplex.mk _ _ w).Exact)
    {a : M} {b : N} (hab : f.hom a = g.hom b) : ∃ z, i₀.hom z = a ∧ i₁.hom z = b := by
  obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex
    ((biprod.inl : M ⟶ M ⊞ N).hom a + (biprod.inr : N ⟶ M ⊞ N).hom b) (by
      change (biprod.desc f (-g)).hom _ = 0
      rw [biprod_desc_hom_apply, biprod_fst_hom_apply, biprod_snd_hom_apply, ModuleCat.hom_neg,
        LinearMap.neg_apply, ← sub_eq_add_neg]
      exact sub_eq_zero.2 hab)
  replace hz : (biprod.lift i₀ i₁).hom z = _ := hz
  rw [biprod_lift_hom_apply] at hz
  refine ⟨z, ?_, ?_⟩
  · have h3 := congrArg (biprod.fst : M ⊞ N ⟶ M).hom hz
    rwa [biprod_fst_hom_apply, biprod_fst_hom_apply] at h3
  · have h3 := congrArg (biprod.snd : M ⊞ N ⟶ N).hom hz
    rwa [biprod_snd_hom_apply, biprod_snd_hom_apply] at h3

end ModuleCatBiprod

namespace CyclicCovering

open SingularHomology

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] [AddAction ℤ E] {p : E → Y}

/-- The map induced on the homology of the preimages by an inclusion of sets of the base. -/
noncomputable def preimageHomologyMap (p : E → Y) {U V : Set Y} (h : U ⊆ V) (k : ℕ) :
    preimageHomology p U k →+ preimageHomology p V k :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
    (subspaceInclusion (Set.preimage_mono h))).hom.toAddMonoidHom

/-- The maps induced by inclusions of sets of the base commute with the deck transformation. -/
theorem preimageHomologyMap_homologyShift (hp : IsAddQuotientCoveringMap p ℤ) {U V : Set Y}
    (h : U ⊆ V) (k : ℕ) (x : preimageHomology p U k) :
    preimageHomologyMap p h k (homologyShift hp U k x) =
      homologyShift hp V k (preimageHomologyMap p h k x) := by
  have e : TopCat.ofHom (preimageShift hp U) ≫ subspaceInclusion (Set.preimage_mono h) =
      subspaceInclusion (Set.preimage_mono h) ≫ TopCat.ofHom (preimageShift hp V) := rfl
  have h1 := congrArg (fun f => (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
    (ModuleCat.of ℤ ℤ)).map f).hom x) e
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  exact h1

omit [AddAction ℤ E] in
/-- The preimages of two open sets of the base, of their intersection and of their union form
a Mayer–Vietoris square. -/
theorem isMayerVietorisSquare_preimage (hp : Continuous p) {U₀ U₁ : Set Y} (h₀ : IsOpen U₀)
    (h₁ : IsOpen U₁) :
    IsMayerVietorisSquare
      (subspaceInclusion (Set.preimage_mono (f := p) (Set.inter_subset_left : U₀ ∩ U₁ ⊆ U₀)))
      (subspaceInclusion (Set.preimage_mono (f := p) (Set.inter_subset_right : U₀ ∩ U₁ ⊆ U₁)))
      (subspaceInclusion (Set.preimage_mono (f := p) (Set.subset_union_left : U₀ ⊆ U₀ ∪ U₁)))
      (subspaceInclusion (Set.preimage_mono (f := p) (Set.subset_union_right : U₁ ⊆ U₀ ∪ U₁)))
    where
  w := rfl
  isEmbedding_fst := Topology.IsEmbedding.inclusion (Set.preimage_mono Set.inter_subset_left)
  isEmbedding_left := Topology.IsEmbedding.inclusion (Set.preimage_mono Set.subset_union_left)
  isEmbedding_right :=
    Topology.IsEmbedding.inclusion (Set.preimage_mono Set.subset_union_right)
  exists_of_eq := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    obtain rfl : x = y := congrArg Subtype.val hxy
    exact ⟨⟨x, hx, hy⟩, rfl, rfl⟩
  cover := by
    have o₀ : IsOpen (Set.range (Set.inclusion
        (Set.preimage_mono (f := p) (Set.subset_union_left : U₀ ⊆ U₀ ∪ U₁)))) := by
      rw [Set.range_inclusion]
      exact (h₀.preimage hp).preimage continuous_subtype_val
    have o₁ : IsOpen (Set.range (Set.inclusion
        (Set.preimage_mono (f := p) (Set.subset_union_right : U₁ ⊆ U₀ ∪ U₁)))) := by
      rw [Set.range_inclusion]
      exact (h₁.preimage hp).preimage continuous_subtype_val
    change interior (Set.range (Set.inclusion
        (Set.preimage_mono (f := p) (Set.subset_union_left : U₀ ⊆ U₀ ∪ U₁)))) ∪
      interior (Set.range (Set.inclusion
        (Set.preimage_mono (f := p) (Set.subset_union_right : U₁ ⊆ U₀ ∪ U₁)))) = Set.univ
    rw [o₀.interior_eq, o₁.interior_eq, Set.range_inclusion, Set.range_inclusion]
    ext ⟨y, hy⟩
    exact ⟨fun _ => trivial, fun _ => hy⟩

/-- The connecting map of the Mayer–Vietoris sequence of the preimages of two open sets of the
base: from the homology of the preimage of the union in degree `k + 1` to the homology of the
preimage of the intersection in degree `k`. -/
noncomputable def mayerVietorisBoundary (hp : Continuous p) {U₀ U₁ : Set Y} (h₀ : IsOpen U₀)
    (h₁ : IsOpen U₁) (k : ℕ) :
    preimageHomology p (U₀ ∪ U₁) (k + 1) →+ preimageHomology p (U₀ ∩ U₁) k :=
  ((isMayerVietorisSquare_preimage hp h₀ h₁).δ (ModuleCat.of ℤ ℤ) k).hom.toAddMonoidHom

section Sequence

variable (hp : Continuous p) {U₀ U₁ : Set Y} (h₀ : IsOpen U₀) (h₁ : IsOpen U₁)

omit [AddAction ℤ E] in
/-- **Mayer–Vietoris for preimages, exactness at the union.** A class of the preimage of
`U₀ ∪ U₁` has zero boundary exactly when it is a difference of classes of the preimages of
`U₀` and `U₁`. -/
theorem mayerVietorisBoundary_eq_zero_iff (k : ℕ) (x : preimageHomology p (U₀ ∪ U₁) (k + 1)) :
    mayerVietorisBoundary hp h₀ h₁ k x = 0 ↔
      ∃ (a : preimageHomology p U₀ (k + 1)) (b : preimageHomology p U₁ (k + 1)),
        preimageHomologyMap p (Set.subset_union_left : U₀ ⊆ U₀ ∪ U₁) (k + 1) a -
          preimageHomologyMap p (Set.subset_union_right : U₁ ⊆ U₀ ∪ U₁) (k + 1) b = x := by
  have sq := isMayerVietorisSquare_preimage hp h₀ h₁
  constructor
  · intro hx
    exact exists_sub_eq_of_exact _ (sq.exact₃ (ModuleCat.of ℤ ℤ) k) hx
  · rintro ⟨a, b, rfl⟩
    obtain ⟨hl, hr⟩ := comp_eq_zero_of_desc_comp (sq.desc_comp_δ (ModuleCat.of ℤ ℤ) k)
    have hl' := congrArg (fun φ => φ.hom a) hl
    have hr' := congrArg (fun φ => φ.hom b) hr
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at hl' hr'
    rw [map_sub]
    exact sub_eq_zero.2 (hl'.trans hr'.symm)

omit [AddAction ℤ E] in
/-- **Mayer–Vietoris for preimages, exactness at the intersection.** A class of the preimage
of `U₀ ∩ U₁` is a boundary exactly when it dies in the preimages of `U₀` and of `U₁`. -/
theorem exists_mayerVietorisBoundary_eq_iff (k : ℕ) (z : preimageHomology p (U₀ ∩ U₁) k) :
    (∃ x, mayerVietorisBoundary hp h₀ h₁ k x = z) ↔
      preimageHomologyMap p (Set.inter_subset_left : U₀ ∩ U₁ ⊆ U₀) k z = 0 ∧
        preimageHomologyMap p (Set.inter_subset_right : U₀ ∩ U₁ ⊆ U₁) k z = 0 := by
  have sq := isMayerVietorisSquare_preimage hp h₀ h₁
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨hl, hr⟩ := comp_eq_zero_of_comp_lift (sq.δ_comp_lift (ModuleCat.of ℤ ℤ) k)
    have hl' := congrArg (fun φ => φ.hom x) hl
    have hr' := congrArg (fun φ => φ.hom x) hr
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at hl' hr'
    exact ⟨hl', hr'⟩
  · rintro ⟨hl, hr⟩
    exact exists_eq_of_exact_lift _ (sq.exact₁ (ModuleCat.of ℤ ℤ) k) hl hr

omit [AddAction ℤ E] in
include hp h₀ h₁ in
/-- **Mayer–Vietoris for preimages, exactness at the two pieces.** Classes of the preimages of
`U₀` and `U₁` have the same image in the preimage of `U₀ ∪ U₁` exactly when they come from
one class of the preimage of `U₀ ∩ U₁`. -/
theorem preimageHomologyMap_union_eq_iff (k : ℕ) (a : preimageHomology p U₀ k)
    (b : preimageHomology p U₁ k) :
    preimageHomologyMap p (Set.subset_union_left : U₀ ⊆ U₀ ∪ U₁) k a =
        preimageHomologyMap p (Set.subset_union_right : U₁ ⊆ U₀ ∪ U₁) k b ↔
      ∃ z, preimageHomologyMap p (Set.inter_subset_left : U₀ ∩ U₁ ⊆ U₀) k z = a ∧
        preimageHomologyMap p (Set.inter_subset_right : U₀ ∩ U₁ ⊆ U₁) k z = b := by
  have sq := isMayerVietorisSquare_preimage hp h₀ h₁
  constructor
  · intro hab
    exact exists_eq_and_eq_of_exact _ (sq.exact₂ (ModuleCat.of ℤ ℤ) k) hab
  · rintro ⟨z, rfl, rfl⟩
    have h3 := congrArg (fun f => (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).map f).hom z) sq.w
    simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h3
    exact h3

omit [AddAction ℤ E] in
include hp h₀ h₁ in
/-- **Mayer–Vietoris for preimages, the end of the sequence.** In degree zero every class of
the preimage of `U₀ ∪ U₁` is a difference of classes of the preimages of `U₀` and `U₁`. -/
theorem exists_preimageHomologyMap_sub_eq (x : preimageHomology p (U₀ ∪ U₁) 0) :
    ∃ (a : preimageHomology p U₀ 0) (b : preimageHomology p U₁ 0),
      preimageHomologyMap p (Set.subset_union_left : U₀ ⊆ U₀ ∪ U₁) 0 a -
        preimageHomologyMap p (Set.subset_union_right : U₁ ⊆ U₀ ∪ U₁) 0 b = x := by
  have sq := isMayerVietorisSquare_preimage hp h₀ h₁
  obtain ⟨m, hm⟩ := (ModuleCat.epi_iff_surjective _).1 (sq.epi_desc_zero (ModuleCat.of ℤ ℤ)) x
  exact exists_sub_eq_of_desc_eq hm

end Sequence

/-- The connecting map of the Mayer–Vietoris sequence of the preimages of two open sets
commutes with the deck transformation. -/
theorem mayerVietorisBoundary_homologyShift (hp : IsAddQuotientCoveringMap p ℤ) {U₀ U₁ : Set Y}
    (h₀ : IsOpen U₀) (h₁ : IsOpen U₁) (k : ℕ) (x : preimageHomology p (U₀ ∪ U₁) (k + 1)) :
    mayerVietorisBoundary hp.continuous h₀ h₁ k (homologyShift hp (U₀ ∪ U₁) (k + 1) x) =
      homologyShift hp (U₀ ∩ U₁) k (mayerVietorisBoundary hp.continuous h₀ h₁ k x) := by
  have sq := isMayerVietorisSquare_preimage hp.continuous h₀ h₁
  have h3 := sq.δ_naturality (ModuleCat.of ℤ ℤ) sq (TopCat.ofHom (preimageShift hp (U₀ ∩ U₁)))
    (TopCat.ofHom (preimageShift hp U₀)) (TopCat.ofHom (preimageShift hp U₁))
    (TopCat.ofHom (preimageShift hp (U₀ ∪ U₁))) rfl rfl rfl rfl k
  have h4 := congrArg (fun φ => φ.hom x) h3
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h4
  exact h4.symm

/-- The singular homology of an empty space is trivial. -/
theorem subsingleton_singularHomology_of_isEmpty (X : Type) [TopologicalSpace X] [IsEmpty X]
    (k : ℕ) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X)) := by
  cases k with
  | zero =>
    exact (singularHomologyZeroLinearEquivOfTotallyDisconnected (ModuleCat.of ℤ ℤ)
      X).toEquiv.subsingleton
  | succ k =>
    exact subsingleton_singularHomology_of_totallyDisconnectedSpace (ModuleCat.of ℤ ℤ)
      (Nat.succ_ne_zero k) X

omit [TopologicalSpace Y] [AddAction ℤ E] in
/-- The preimage of the intersection of two disjoint sets of the base has no homology. -/
theorem subsingleton_preimageHomology_of_disjoint {U₀ U₁ : Set Y} (hd : Disjoint U₀ U₁)
    (k : ℕ) : Subsingleton (preimageHomology p (U₀ ∩ U₁) k) := by
  have : IsEmpty ↥(p ⁻¹' (U₀ ∩ U₁)) := by
    rw [Set.disjoint_iff_inter_eq_empty.1 hd, Set.preimage_empty]
    infer_instance
  exact subsingleton_singularHomology_of_isEmpty _ k

/-- The homology of a space as a retract: if two continuous maps are inverse to each other
and commute with given self-maps of the two spaces, the self-maps induce reduced maps on
homology at the same time, and the homology groups are trivial at the same time. -/
private theorem isReduced_iff_of_inverse {X X' : TopCat.{0}} (ι : X ⟶ X') (κ : X' ⟶ X)
    (h1 : ι ≫ κ = 𝟙 X) (h2 : κ ≫ ι = 𝟙 X') (t : X ⟶ X) (t' : X' ⟶ X')
    (ht : t ≫ ι = ι ≫ t') (k : ℕ) :
    (Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj X) ↔
      Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
        X')) ∧
    (((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
        t).hom.toAddMonoidHom).IsReduced ↔
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
        t').hom.toAddMonoidHom).IsReduced) := by
  have ht' : t' ≫ κ = κ ≫ t := by
    calc t' ≫ κ = (κ ≫ ι) ≫ t' ≫ κ := by rw [h2, Category.id_comp]
      _ = κ ≫ (ι ≫ t') ≫ κ := by simp only [Category.assoc]
      _ = κ ≫ t := by rw [← ht, Category.assoc, h1, Category.comp_id]
  have e1 : ∀ x, (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
      κ).hom ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
        ι).hom x) = x := fun x => by
    have h : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map ι ≫
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map κ = 𝟙 _ := by
      rw [← Functor.map_comp, h1, CategoryTheory.Functor.map_id]
    have h' := congrArg (fun f => f.hom x) h
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] using h'
  have e2 : ∀ x, (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
      ι).hom ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
        κ).hom x) = x := fun x => by
    have h : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map κ ≫
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map ι = 𝟙 _ := by
      rw [← Functor.map_comp, h2, CategoryTheory.Functor.map_id]
    have h' := congrArg (fun f => f.hom x) h
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] using h'
  have c1 : ∀ x, (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
      ι).hom ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
        t).hom x) = (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
      t').hom ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
        ι).hom x) := fun x => by
    have h := congrArg (fun f => (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).map f).hom x) ht
    simpa only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] using h
  have c2 : ∀ x, (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
      κ).hom ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
        t').hom x) = (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
      t).hom ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
        κ).hom x) := fun x => by
    have h := congrArg (fun f => (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).map f).hom x) ht'
    simpa only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] using h
  have i1 : Function.Injective ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).map ι).hom.toAddMonoidHom) := Function.LeftInverse.injective e1
  have i2 : Function.Injective ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).map κ).hom.toAddMonoidHom) := Function.LeftInverse.injective e2
  exact ⟨⟨fun _ => i2.subsingleton, fun _ => i1.subsingleton⟩,
    ⟨fun h => h.of_injective _ i2 c2, fun h => h.of_injective _ i1 c1⟩⟩

variable (hp : IsAddQuotientCoveringMap p ℤ)

include hp

/-- **Mayer–Vietoris for preimages, vanishing.** If the homology of the preimages of two open
sets of the base vanishes from the degree `m + 1` on, and that of the preimage of their
intersection from the degree `m` on, then the homology of the preimage of their union vanishes
from the degree `m + 1` on. -/
theorem vanishesFrom_union {U₀ U₁ : Set Y} (h₀ : IsOpen U₀) (h₁ : IsOpen U₁) (m : ℕ)
    (hU₀ : VanishesFrom p U₀ (m + 1)) (hU₁ : VanishesFrom p U₁ (m + 1))
    (hU : VanishesFrom p (U₀ ∩ U₁) m) : VanishesFrom p (U₀ ∪ U₁) (m + 1) := by
  intro k hk
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have s₀ := hU₀ (k + 1) hk
  have s₁ := hU₁ (k + 1) hk
  have s := hU k (Nat.le_of_succ_le_succ hk)
  have key : ∀ x : preimageHomology p (U₀ ∪ U₁) (k + 1), x = 0 := fun x => by
    obtain ⟨a, b, rfl⟩ := (mayerVietorisBoundary_eq_zero_iff hp.continuous h₀ h₁ k x).1
      (Subsingleton.elim _ _)
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0, map_zero, map_zero, sub_zero]
  exact ⟨fun x y => (key x).trans (key y).symm⟩

/-- **Mayer–Vietoris for preimages, reducedness through the boundary.** If the preimages of
two open sets of the base have no homology in degree `k + 1` and the deck transformation is
reduced on the homology of the preimage of their intersection in degree `k`, then it is reduced
on the homology of the preimage of their union in degree `k + 1`. -/
theorem isReducedAt_succ_union {U₀ U₁ : Set Y} (h₀ : IsOpen U₀) (h₁ : IsOpen U₁) (k : ℕ)
    (hU₀ : Subsingleton (preimageHomology p U₀ (k + 1)))
    (hU₁ : Subsingleton (preimageHomology p U₁ (k + 1)))
    (hU : IsReducedAt hp (U₀ ∩ U₁) k) : IsReducedAt hp (U₀ ∪ U₁) (k + 1) := by
  refine AddMonoidHom.IsReduced.of_injective hU (mayerVietorisBoundary hp.continuous h₀ h₁ k) ?_
    (mayerVietorisBoundary_homologyShift hp h₀ h₁ k)
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, b, rfl⟩ := (mayerVietorisBoundary_eq_zero_iff hp.continuous h₀ h₁ k x).1 hx
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0, map_zero, map_zero, sub_zero]

/-- Reducedness on the union from reducedness on the two pieces: if the preimage of the
intersection has no homology in degree `k`, the deck transformation is reduced on the homology
of the preimages of `U₀` and `U₁` in degree `k`, and the classes of the preimage of the union
that are not differences of classes of the two pieces are detected by an equivariant map to a
group with a reduced endomorphism, then the deck transformation is reduced on the homology of
the preimage of the union in degree `k`. -/
private theorem isReducedAt_union_of_exact {U₀ U₁ : Set Y} (h₀ : IsOpen U₀) (h₁ : IsOpen U₁)
    (k : ℕ) (hU : Subsingleton (preimageHomology p (U₀ ∩ U₁) k))
    (hU₀ : IsReducedAt hp U₀ k) (hU₁ : IsReducedAt hp U₁ k)
    {Q : Type} [AddCommGroup Q] {T : Q →+ Q} (hT : T.IsReduced)
    (g : preimageHomology p (U₀ ∪ U₁) k →+ Q)
    (hg : ∀ x, g x = 0 → ∃ (a : preimageHomology p U₀ k) (b : preimageHomology p U₁ k),
      preimageHomologyMap p (Set.subset_union_left : U₀ ⊆ U₀ ∪ U₁) k a -
        preimageHomologyMap p (Set.subset_union_right : U₁ ⊆ U₀ ∪ U₁) k b = x)
    (hgT : ∀ x, g (homologyShift hp (U₀ ∪ U₁) k x) = T (g x)) :
    IsReducedAt hp (U₀ ∪ U₁) k := by
  refine AddMonoidHom.IsReduced.of_exact (AddMonoidHom.IsReduced.prodMap hU₀ hU₁) hT
    ((preimageHomologyMap p (Set.subset_union_left : U₀ ⊆ U₀ ∪ U₁) k).comp
        (AddMonoidHom.fst _ _) -
      (preimageHomologyMap p (Set.subset_union_right : U₁ ⊆ U₀ ∪ U₁) k).comp
        (AddMonoidHom.snd _ _)) g ?_ ?_ ?_ hgT
  · rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    obtain ⟨z, rfl, rfl⟩ := (preimageHomologyMap_union_eq_iff hp.continuous h₀ h₁ k a b).1
      (sub_eq_zero.1 hab)
    rw [Subsingleton.elim z 0, map_zero, map_zero]
    rfl
  · intro x hx
    obtain ⟨a, b, hab⟩ := hg x hx
    exact ⟨(a, b), hab⟩
  · rintro ⟨a, b⟩
    change preimageHomologyMap p (Set.subset_union_left : U₀ ⊆ U₀ ∪ U₁) k
        (homologyShift hp U₀ k a) -
      preimageHomologyMap p (Set.subset_union_right : U₁ ⊆ U₀ ∪ U₁) k
        (homologyShift hp U₁ k b) =
      homologyShift hp (U₀ ∪ U₁) k
        (preimageHomologyMap p (Set.subset_union_left : U₀ ⊆ U₀ ∪ U₁) k a -
          preimageHomologyMap p (Set.subset_union_right : U₁ ⊆ U₀ ∪ U₁) k b)
    rw [map_sub, preimageHomologyMap_homologyShift, preimageHomologyMap_homologyShift]

/-- **Mayer–Vietoris for preimages, reducedness of an extension.** If the preimage of the
intersection of two open sets of the base has no homology in degree `k + 1`, and the deck
transformation is reduced on the homology of the preimages of the two sets in degree `k + 1`
and of their intersection in degree `k`, then it is reduced on the homology of the preimage of
their union in degree `k + 1`. -/
theorem isReducedAt_succ_union_of_subsingleton {U₀ U₁ : Set Y} (h₀ : IsOpen U₀)
    (h₁ : IsOpen U₁) (k : ℕ) (hU : Subsingleton (preimageHomology p (U₀ ∩ U₁) (k + 1)))
    (hU₀ : IsReducedAt hp U₀ (k + 1)) (hU₁ : IsReducedAt hp U₁ (k + 1))
    (hU' : IsReducedAt hp (U₀ ∩ U₁) k) : IsReducedAt hp (U₀ ∪ U₁) (k + 1) :=
  isReducedAt_union_of_exact hp h₀ h₁ (k + 1) hU hU₀ hU₁ hU'
    (mayerVietorisBoundary hp.continuous h₀ h₁ k)
    (fun x hx => (mayerVietorisBoundary_eq_zero_iff hp.continuous h₀ h₁ k x).1 hx)
    (mayerVietorisBoundary_homologyShift hp h₀ h₁ k)

/-- For disjoint open sets of the base, every class of the preimage of the union is a
difference of classes of the preimages of the two sets. -/
private theorem exists_preimageHomologyMap_sub_eq_of_disjoint {U₀ U₁ : Set Y} (h₀ : IsOpen U₀)
    (h₁ : IsOpen U₁) (hd : Disjoint U₀ U₁) (k : ℕ) (x : preimageHomology p (U₀ ∪ U₁) k) :
    ∃ (a : preimageHomology p U₀ k) (b : preimageHomology p U₁ k),
      preimageHomologyMap p (Set.subset_union_left : U₀ ⊆ U₀ ∪ U₁) k a -
        preimageHomologyMap p (Set.subset_union_right : U₁ ⊆ U₀ ∪ U₁) k b = x := by
  cases k with
  | zero => exact exists_preimageHomologyMap_sub_eq hp.continuous h₀ h₁ x
  | succ k =>
    have := subsingleton_preimageHomology_of_disjoint (p := p) hd k
    exact (mayerVietorisBoundary_eq_zero_iff hp.continuous h₀ h₁ k x).1 (Subsingleton.elim _ _)

/-- **Disjoint unions, vanishing.** If the preimages of two disjoint open sets of the base
have no homology in degree `k`, neither has the preimage of their union. -/
theorem subsingleton_preimageHomology_union_of_disjoint {U₀ U₁ : Set Y} (h₀ : IsOpen U₀)
    (h₁ : IsOpen U₁) (hd : Disjoint U₀ U₁) (k : ℕ)
    (hU₀ : Subsingleton (preimageHomology p U₀ k))
    (hU₁ : Subsingleton (preimageHomology p U₁ k)) :
    Subsingleton (preimageHomology p (U₀ ∪ U₁) k) := by
  have key : ∀ x : preimageHomology p (U₀ ∪ U₁) k, x = 0 := fun x => by
    obtain ⟨a, b, rfl⟩ := exists_preimageHomologyMap_sub_eq_of_disjoint hp h₀ h₁ hd k x
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0, map_zero, map_zero, sub_zero]
  exact ⟨fun x y => (key x).trans (key y).symm⟩

/-- **Disjoint unions, reducedness.** If the deck transformation is reduced on the homology of
the preimages of two disjoint open sets of the base in degree `k`, it is reduced on the
homology of the preimage of their union in degree `k`. -/
theorem isReducedAt_union_of_disjoint {U₀ U₁ : Set Y} (h₀ : IsOpen U₀) (h₁ : IsOpen U₁)
    (hd : Disjoint U₀ U₁) (k : ℕ) (hU₀ : IsReducedAt hp U₀ k) (hU₁ : IsReducedAt hp U₁ k) :
    IsReducedAt hp (U₀ ∪ U₁) k := by
  have hU := subsingleton_preimageHomology_of_disjoint (p := p) hd k
  exact isReducedAt_union_of_exact hp h₀ h₁ k hU hU₀ hU₁
    (AddMonoidHom.isReduced_of_subsingleton (homologyShift hp (U₀ ∩ U₁) k)) 0
    (fun x _ => exists_preimageHomologyMap_sub_eq_of_disjoint hp h₀ h₁ hd k x)
    (fun x => (map_zero _).symm)

/-- The empty set is thin. -/
theorem isThin_empty : IsThin hp (∅ : Set Y) := by
  have h : ∀ k, Subsingleton (preimageHomology p (∅ : Set Y) k) := fun k => by
    have : IsEmpty ↥(p ⁻¹' (∅ : Set Y)) := by
      rw [Set.preimage_empty]
      infer_instance
    exact subsingleton_singularHomology_of_isEmpty _ k
  have h0 := h 0
  exact ⟨fun k _ => h k, AddMonoidHom.isReduced_of_subsingleton _⟩

/-- The homology of the preimage of the whole base is the homology of the covering space. -/
theorem subsingleton_preimageHomology_univ_iff (k : ℕ) :
    Subsingleton (preimageHomology p (Set.univ : Set Y) k) ↔
      Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)) :=
  (isReduced_iff_of_inverse (subspaceι (p ⁻¹' (Set.univ : Set Y)))
    (TopCat.ofHom ⟨fun y => ⟨y, Set.mem_univ _⟩, continuous_id.subtype_mk _⟩) rfl rfl
    (TopCat.ofHom (preimageShift hp Set.univ))
    (TopCat.ofHom ⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩) rfl k).1

/-- Reducedness of the homology of the preimage of the whole base is reducedness of the map
induced by the deck transformation on the homology of the covering space. -/
theorem isReducedAt_univ_iff (k : ℕ) :
    IsReducedAt hp (Set.univ : Set Y) k ↔
      ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom
          ⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩)).hom.toAddMonoidHom).IsReduced :=
  (isReduced_iff_of_inverse (subspaceι (p ⁻¹' (Set.univ : Set Y)))
    (TopCat.ofHom ⟨fun y => ⟨y, Set.mem_univ _⟩, continuous_id.subtype_mk _⟩) rfl rfl
    (TopCat.ofHom (preimageShift hp Set.univ))
    (TopCat.ofHom ⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩) rfl k).2

end CyclicCovering
