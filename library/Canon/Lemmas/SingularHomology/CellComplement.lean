import Canon.Lemmas.SingularHomology.ChainModule
import Canon.Lemmas.SingularHomology.MayerVietoris
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Canon.Lemmas.SingularHomology.CellComplement.Basic

/-!
# Complements of embedded cells and spheres

Let `S` be a Hausdorff space in which the complement of every point is acyclic, such as a sphere.
This file proves that the complement of every embedded cube in `S` is acyclic, and computes the
singular homology of the complement of every embedded sphere in terms of the homology of `S`.
No tameness is assumed: cubes and spheres are images of arbitrary injective continuous maps.

The file has three parts.

* Tools for the singular homology of open subsets of a fixed space: the Mayer-Vietoris sequence
  of two open subsets (`SingularHomology.unionMayerVietorisδ`) and compact supports
  (`SingularHomology.exists_map_subspaceInclusion_eq_zero`).
* Complements of embedded cells: `SingularHomology.IsAcyclic`,
  `SingularHomology.isAcyclic_compl_range_cube`, `SingularHomology.isAcyclic_compl_range_arc`.
* Complements of embedded spheres: `SingularHomology.IsSphereLike`,
  `SingularHomology.IsSphereLike.isReducedHomology`,
  `SingularHomology.isSphereLike_range_circle`, `SingularHomology.isSphereLike_range_sphere`.
-/

section

/-!
## Singular homology of open subsets of a space

Two tools for computing the singular homology of subsets of a fixed space `S`.

### The Mayer-Vietoris sequence of two open subsets

For open subsets `A`, `B` of `S` the Mayer-Vietoris sequence of the cover of `A ∪ B` by `A` and
`B`, with all terms written as homology of subspaces of `S`:

* `SingularHomology.unionMayerVietorisδ`: the connecting morphism
  `H_(n+1)(A ∪ B) ⟶ H_n(A ∩ B)`;
* `SingularHomology.unionMayerVietoris_exact₁`, `SingularHomology.unionMayerVietoris_exact₃`:
  exactness at `H_n(A ∩ B)` and at `H_(n+1)(A ∪ B)`;
* `SingularHomology.mono_unionMayerVietorisδ`, `SingularHomology.epi_unionMayerVietorisδ`,
  `SingularHomology.mono_lift_map_subspaceInclusion`: the usual consequences when some of the
  terms vanish;
* `SingularHomology.unionMayerVietoris_exact_singularHomology₀ε`: for path-connected `A` and `B`
  the sequence `H_1(A ∪ B) ⟶ H_0(A ∩ B) ⟶ R` ending with the augmentation is exact.

### Compact supports

Singular chains with coefficients in a module are finitely supported functions on simplices
(`SingularHomology.chainLinearEquivFinsupp`), and a singular simplex has compact image.  Hence a
homology class of a subset `W` which dies in the union of a directed family of open sets already
dies in one member of the family (`SingularHomology.exists_map_subspaceInclusion_eq_zero`).
-/

universe w v u t

open CategoryTheory Limits AlgebraicTopology Simplicial Opposite

namespace SingularHomology

section Ambient

variable {S : Type w} [TopologicalSpace S]

/-- Inclusions of subspaces compose. -/
theorem subspaceInclusion_comp {U V W : Set S} (h₁ : U ⊆ V) (h₂ : V ⊆ W) :
    subspaceInclusion h₁ ≫ subspaceInclusion h₂ = subspaceInclusion (h₁.trans h₂) :=
  rfl

end Ambient

section Union

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
variable {S : Type w} [TopologicalSpace S] (A B : Set S)

/-- The first of two sets, seen inside their union, is the first set. -/
def unionLeftIso : TopCat.of ↥(Subtype.val ⁻¹' A : Set ↥(A ∪ B)) ≅ TopCat.of ↥A :=
  TopCat.isoOfHomeo (subspaceHomeomorph _ Set.subset_union_left fun _ => Iff.rfl)

/-- The second of two sets, seen inside their union, is the second set. -/
def unionRightIso : TopCat.of ↥(Subtype.val ⁻¹' B : Set ↥(A ∪ B)) ≅ TopCat.of ↥B :=
  TopCat.isoOfHomeo (subspaceHomeomorph _ Set.subset_union_right fun _ => Iff.rfl)

/-- The connecting morphism of the Mayer-Vietoris sequence of two open subsets `A`, `B` of a
space: from the homology of `A ∪ B` in degree `n + 1` to the homology of `A ∩ B` in degree
`n`. -/
noncomputable def unionMayerVietorisδ (hA : IsOpen A) (hB : IsOpen B) (n : ℕ) :
    ((singularHomologyFunctor C (n + 1)).obj R).obj (TopCat.of ↥(A ∪ B)) ⟶
      ((singularHomologyFunctor C n).obj R).obj (TopCat.of ↥(A ∩ B)) :=
  mayerVietorisδ R (Subtype.val ⁻¹' A : Set ↥(A ∪ B)) (Subtype.val ⁻¹' B)
      (interior_preimage_union_eq_univ A B hA hB) n ≫
    ((singularHomologyFunctor C n).obj R).map (unionInterIso A B).hom

/-- The connecting morphism followed by the maps induced by the inclusions of `A ∩ B` into `A`
and `B` is zero. -/
theorem unionMayerVietorisδ_comp_lift (hA : IsOpen A) (hB : IsOpen B) (n : ℕ) :
    unionMayerVietorisδ R A B hA hB n ≫ biprod.lift
        (((singularHomologyFunctor C n).obj R).map
          (subspaceInclusion (Set.inter_subset_left : A ∩ B ⊆ A)))
        (((singularHomologyFunctor C n).obj R).map
          (subspaceInclusion (Set.inter_subset_right : A ∩ B ⊆ B))) = 0 := by
  have h := mayerVietorisδ_comp_lift R (Subtype.val ⁻¹' A : Set ↥(A ∪ B)) (Subtype.val ⁻¹' B)
    (interior_preimage_union_eq_univ A B hA hB) n
  have h₁ := congrArg (fun φ => φ ≫ biprod.fst) h
  have h₂ := congrArg (fun φ => φ ≫ biprod.snd) h
  simp only [Category.assoc, biprod.lift_fst, biprod.lift_snd, zero_comp] at h₁ h₂
  rw [unionMayerVietorisδ, Category.assoc]
  ext
  · rw [Category.assoc, Category.assoc, biprod.lift_fst, zero_comp, ← Functor.map_comp]
    have e : (unionInterIso A B).hom ≫ subspaceInclusion (Set.inter_subset_left : A ∩ B ⊆ A)
        = subspaceInclusion Set.inter_subset_left ≫ (unionLeftIso A B).hom := rfl
    rw [e, Functor.map_comp, reassoc_of% h₁, zero_comp]
  · rw [Category.assoc, Category.assoc, biprod.lift_snd, zero_comp, ← Functor.map_comp]
    have e : (unionInterIso A B).hom ≫ subspaceInclusion (Set.inter_subset_right : A ∩ B ⊆ B)
        = subspaceInclusion Set.inter_subset_right ≫ (unionRightIso A B).hom := rfl
    rw [e, Functor.map_comp, reassoc_of% h₂, zero_comp]

/-- The difference of the maps induced by the inclusions of `A` and `B` into `A ∪ B`, followed
by the connecting morphism, is zero. -/
theorem desc_comp_unionMayerVietorisδ (hA : IsOpen A) (hB : IsOpen B) (n : ℕ) :
    biprod.desc
        (((singularHomologyFunctor C (n + 1)).obj R).map
          (subspaceInclusion (Set.subset_union_left : A ⊆ A ∪ B)))
        (-((singularHomologyFunctor C (n + 1)).obj R).map
          (subspaceInclusion (Set.subset_union_right : B ⊆ A ∪ B)))
      ≫ unionMayerVietorisδ R A B hA hB n = 0 := by
  have h := desc_subspaceι_comp_mayerVietorisδ R (Subtype.val ⁻¹' A : Set ↥(A ∪ B))
    (Subtype.val ⁻¹' B) (interior_preimage_union_eq_univ A B hA hB) n
  have h₁ := congrArg (fun φ => biprod.inl ≫ φ) h
  have h₂ := congrArg (fun φ => biprod.inr ≫ φ) h
  simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, comp_zero, Preadditive.neg_comp,
    neg_eq_zero] at h₁ h₂
  have eA : subspaceInclusion (Set.subset_union_left : A ⊆ A ∪ B)
      = (unionLeftIso A B).inv ≫ subspaceι (Subtype.val ⁻¹' A : Set ↥(A ∪ B)) := rfl
  have eB : subspaceInclusion (Set.subset_union_right : B ⊆ A ∪ B)
      = (unionRightIso A B).inv ≫ subspaceι (Subtype.val ⁻¹' B : Set ↥(A ∪ B)) := rfl
  rw [unionMayerVietorisδ]
  ext
  · rw [biprod.inl_desc_assoc, comp_zero, eA, Functor.map_comp, Category.assoc,
      reassoc_of% h₁, zero_comp, comp_zero]
  · rw [biprod.inr_desc_assoc, comp_zero, eB, Functor.map_comp, Preadditive.neg_comp,
      Category.assoc, reassoc_of% h₂, zero_comp, comp_zero, neg_zero]

/-- **Mayer-Vietoris sequence of two open subsets**, exactness at the homology of the
intersection: `H_(n+1)(A ∪ B) ⟶ H_n(A ∩ B) ⟶ H_n(A) ⊞ H_n(B)` is exact. -/
theorem unionMayerVietoris_exact₁ (hA : IsOpen A) (hB : IsOpen B) (n : ℕ) :
    (ShortComplex.mk _ _ (unionMayerVietorisδ_comp_lift R A B hA hB n)).Exact := by
  refine ShortComplex.exact_of_iso ?_ (mayerVietoris_exact₁ R (Subtype.val ⁻¹' A : Set ↥(A ∪ B))
    (Subtype.val ⁻¹' B) (interior_preimage_union_eq_univ A B hA hB) n)
  refine ShortComplex.isoMk (Iso.refl _)
    (((singularHomologyFunctor C n).obj R).mapIso (unionInterIso A B))
    (biprod.mapIso (((singularHomologyFunctor C n).obj R).mapIso (unionLeftIso A B))
      (((singularHomologyFunctor C n).obj R).mapIso (unionRightIso A B))) ?_ ?_
  · exact (Category.id_comp _).trans rfl
  · show ((singularHomologyFunctor C n).obj R).map (unionInterIso A B).hom ≫ biprod.lift _ _
      = biprod.lift _ _ ≫ biprod.map (((singularHomologyFunctor C n).obj R).map
          (unionLeftIso A B).hom) (((singularHomologyFunctor C n).obj R).map
          (unionRightIso A B).hom)
    ext
    · rw [Category.assoc, Category.assoc, biprod.lift_fst, biprod.map_fst, biprod.lift_fst_assoc,
        ← Functor.map_comp, ← Functor.map_comp]
      rfl
    · rw [Category.assoc, Category.assoc, biprod.lift_snd, biprod.map_snd, biprod.lift_snd_assoc,
        ← Functor.map_comp, ← Functor.map_comp]
      rfl

/-- **Mayer-Vietoris sequence of two open subsets**, exactness at the homology of the union:
`H_(n+1)(A) ⊞ H_(n+1)(B) ⟶ H_(n+1)(A ∪ B) ⟶ H_n(A ∩ B)` is exact. -/
theorem unionMayerVietoris_exact₃ (hA : IsOpen A) (hB : IsOpen B) (n : ℕ) :
    (ShortComplex.mk _ _ (desc_comp_unionMayerVietorisδ R A B hA hB n)).Exact := by
  refine ShortComplex.exact_of_iso ?_ (mayerVietoris_exact₃ R (Subtype.val ⁻¹' A : Set ↥(A ∪ B))
    (Subtype.val ⁻¹' B) (interior_preimage_union_eq_univ A B hA hB) n)
  refine ShortComplex.isoMk
    (biprod.mapIso (((singularHomologyFunctor C (n + 1)).obj R).mapIso (unionLeftIso A B))
      (((singularHomologyFunctor C (n + 1)).obj R).mapIso (unionRightIso A B)))
    (Iso.refl _) (((singularHomologyFunctor C n).obj R).mapIso (unionInterIso A B)) ?_ ?_
  · show biprod.map (((singularHomologyFunctor C (n + 1)).obj R).map (unionLeftIso A B).hom)
        (((singularHomologyFunctor C (n + 1)).obj R).map (unionRightIso A B).hom)
          ≫ biprod.desc _ _ = biprod.desc _ _ ≫ 𝟙 _
    rw [Category.comp_id]
    ext
    · rw [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc, ← Functor.map_comp]
      rfl
    · rw [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc, Preadditive.comp_neg,
        ← Functor.map_comp]
      rfl
  · exact (Category.id_comp _).trans rfl

/-- The connecting morphism `H_(n+1)(A ∪ B) ⟶ H_n(A ∩ B)` is a monomorphism when `A` and `B`
have no homology in degree `n + 1`. -/
theorem mono_unionMayerVietorisδ (hA : IsOpen A) (hB : IsOpen B) (n : ℕ)
    (hA' : IsZero (((singularHomologyFunctor C (n + 1)).obj R).obj (TopCat.of ↥A)))
    (hB' : IsZero (((singularHomologyFunctor C (n + 1)).obj R).obj (TopCat.of ↥B))) :
    Mono (unionMayerVietorisδ R A B hA hB n) :=
  (unionMayerVietoris_exact₃ R A B hA hB n).mono_g
    (((biprod_isZero_iff _ _).2 ⟨hA', hB'⟩).eq_of_src _ _)

/-- The connecting morphism `H_(n+1)(A ∪ B) ⟶ H_n(A ∩ B)` is an epimorphism when `A` and `B`
have no homology in degree `n`. -/
theorem epi_unionMayerVietorisδ (hA : IsOpen A) (hB : IsOpen B) (n : ℕ)
    (hA' : IsZero (((singularHomologyFunctor C n).obj R).obj (TopCat.of ↥A)))
    (hB' : IsZero (((singularHomologyFunctor C n).obj R).obj (TopCat.of ↥B))) :
    Epi (unionMayerVietorisδ R A B hA hB n) :=
  (unionMayerVietoris_exact₁ R A B hA hB n).epi_f
    (((biprod_isZero_iff _ _).2 ⟨hA', hB'⟩).eq_of_tgt _ _)

/-- If `A ∪ B` has no homology in degree `n + 1`, a class of `A ∩ B` in degree `n` is determined
by its images in `A` and in `B`. -/
theorem mono_lift_map_subspaceInclusion (hA : IsOpen A) (hB : IsOpen B) (n : ℕ)
    (h : IsZero (((singularHomologyFunctor C (n + 1)).obj R).obj (TopCat.of ↥(A ∪ B)))) :
    Mono (biprod.lift
      (((singularHomologyFunctor C n).obj R).map
        (subspaceInclusion (Set.inter_subset_left : A ∩ B ⊆ A)))
      (((singularHomologyFunctor C n).obj R).map
        (subspaceInclusion (Set.inter_subset_right : A ∩ B ⊆ B)))) :=
  (unionMayerVietoris_exact₁ R A B hA hB n).mono_g (h.eq_of_src _ _)

/-- The connecting morphism `H_1(A ∪ B) ⟶ H_0(A ∩ B)` followed by the augmentation of `A ∩ B`
is zero. -/
theorem unionMayerVietorisδ_comp_singularHomology₀ε (hA : IsOpen A) (hB : IsOpen B) :
    unionMayerVietorisδ R A B hA hB 0 ≫ (TopCat.of ↥(A ∩ B)).singularHomology₀ε R = 0 := by
  have h := congrArg (fun φ => φ ≫ biprod.fst) (unionMayerVietorisδ_comp_lift R A B hA hB 0)
  simp only [Category.assoc, biprod.lift_fst, zero_comp] at h
  rw [← singularHomologyFunctor_map_singularHomology₀ε
    (subspaceInclusion (Set.inter_subset_left : A ∩ B ⊆ A)) R, reassoc_of% h, zero_comp]

/-- For path-connected open sets `A` and `B`, the sequence `H_1(A ∪ B) ⟶ H_0(A ∩ B) ⟶ R` formed
by the connecting morphism and the augmentation is exact. -/
theorem unionMayerVietoris_exact_singularHomology₀ε (hA : IsOpen A) (hB : IsOpen B)
    [PathConnectedSpace A] [PathConnectedSpace B] :
    (ShortComplex.mk _ _ (unionMayerVietorisδ_comp_singularHomology₀ε R A B hA hB)).Exact := by
  have hm : Mono (biprod.lift (inv ((TopCat.of A).singularHomology₀ε R))
      (inv ((TopCat.of B).singularHomology₀ε R))) :=
    mono_of_mono_fac (biprod.lift_fst _ _)
  have hl : biprod.lift
        (((singularHomologyFunctor C 0).obj R).map
          (subspaceInclusion (Set.inter_subset_left : A ∩ B ⊆ A)))
        (((singularHomologyFunctor C 0).obj R).map
          (subspaceInclusion (Set.inter_subset_right : A ∩ B ⊆ B)))
      = (TopCat.of ↥(A ∩ B)).singularHomology₀ε R
        ≫ biprod.lift (inv ((TopCat.of A).singularHomology₀ε R))
          (inv ((TopCat.of B).singularHomology₀ε R)) := by
    ext
    · rw [biprod.lift_fst, Category.assoc, biprod.lift_fst, IsIso.eq_comp_inv]
      exact singularHomologyFunctor_map_singularHomology₀ε _ R
    · rw [biprod.lift_snd, Category.assoc, biprod.lift_snd, IsIso.eq_comp_inv]
      exact singularHomologyFunctor_map_singularHomology₀ε _ R
  let φ : ShortComplex.mk _ _ (unionMayerVietorisδ_comp_singularHomology₀ε R A B hA hB)
      ⟶ ShortComplex.mk _ _ (unionMayerVietorisδ_comp_lift R A B hA hB 0) :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := biprod.lift (inv ((TopCat.of A).singularHomology₀ε R))
        (inv ((TopCat.of B).singularHomology₀ε R))
      comm₁₂ := (Category.id_comp _).trans (Category.comp_id _).symm
      comm₂₃ := (Category.id_comp _).trans hl }
  have h1 : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
  have h2 : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have h3 : Mono φ.τ₃ := hm
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2
    (unionMayerVietoris_exact₁ R A B hA hB 0)

end Union


section Chains

variable {R : Type v} [Ring R] (M : ModuleCat.{max w t} R)

/-- The chains of a simplicial set with coefficients in a module `M` are the finitely supported
`M`-valued functions on its simplices. -/
noncomputable def chainLinearEquivFinsupp (X : SSet.{w}) (n : ℕ) :
    ((X.chainComplex M).X n) ≃ₗ[R] (X _⦋n⦌ →₀ M) :=
  sigmaConstLinearEquivFinsupp (X _⦋n⦌) M

/-- The summand of a simplex corresponds to the functions supported at that simplex. -/
theorem chainLinearEquivFinsupp_ι (X : SSet.{w}) (n : ℕ) (x : X _⦋n⦌) (m : M) :
    chainLinearEquivFinsupp M X n ((SSet.ιChainComplex (R := M) X x).hom m) = Finsupp.single x m :=
  sigmaConstLinearEquivFinsupp_ι (X _⦋n⦌) M x m

/-- In terms of finitely supported functions, the chain map induced by a map of simplicial sets
is the push-forward along the map on simplices. -/
theorem chainLinearEquivFinsupp_map {X Y : SSet.{w}} (f : X ⟶ Y) (n : ℕ)
    (c : (X.chainComplex M).X n) :
    chainLinearEquivFinsupp M Y n (((SSet.chainComplexMap f M).f n).hom c)
      = Finsupp.mapDomain (f.app (op ⦋n⦌)) (chainLinearEquivFinsupp M X n c) := by
  suffices h : ((chainLinearEquivFinsupp M Y n).toLinearMap ∘ₗ ((SSet.chainComplexMap f M).f n).hom)
        ∘ₗ (chainLinearEquivFinsupp M X n).symm.toLinearMap
      = Finsupp.lmapDomain M R (f.app (op ⦋n⦌)) by
    have := LinearMap.congr_fun h (chainLinearEquivFinsupp M X n c)
    simpa using this
  refine Finsupp.lhom_ext' fun x => LinearMap.ext fun m => ?_
  have hx : (chainLinearEquivFinsupp M X n).symm (Finsupp.single x m)
      = (SSet.ιChainComplex (R := M) X x).hom m := by
    rw [LinearEquiv.symm_apply_eq, chainLinearEquivFinsupp_ι]
  have hf : ((SSet.chainComplexMap f M).f n).hom ((SSet.ιChainComplex (R := M) X x).hom m)
      = (SSet.ιChainComplex (R := M) Y (f.app _ x)).hom m := by
    rw [← SSet.ι_chainComplexMap_f _ _ f M x]
    rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lsingle_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [hx, hf, chainLinearEquivFinsupp_ι]

/-- A map of simplicial sets which is injective on `n`-simplices induces an injective map on
`n`-chains with coefficients in a module. -/
theorem chainComplexMap_f_injective {X Y : SSet.{w}} (f : X ⟶ Y) (n : ℕ)
    (hf : Function.Injective (f.app (op ⦋n⦌))) :
    Function.Injective ((SSet.chainComplexMap f M).f n).hom := by
  intro c c' h
  apply (chainLinearEquivFinsupp M X n).injective
  apply Finsupp.mapDomain_injective hf
  rw [← chainLinearEquivFinsupp_map, ← chainLinearEquivFinsupp_map, h]

/-- A chain with coefficients in a module all of whose simplices lie in the image of a map of
simplicial sets is the image of a chain. -/
theorem exists_chainComplexMap_f_eq {X Y : SSet.{w}} (f : X ⟶ Y) (n : ℕ)
    (b : (Y.chainComplex M).X n)
    (hb : ∀ y ∈ (chainLinearEquivFinsupp M Y n b).support, y ∈ Set.range (f.app (op ⦋n⦌))) :
    ∃ b' : (X.chainComplex M).X n, ((SSet.chainComplexMap f M).f n).hom b' = b := by
  suffices h : chainLinearEquivFinsupp M Y n b
      ∈ LinearMap.range (Finsupp.lmapDomain M R (f.app (op ⦋n⦌))) by
    obtain ⟨c, hc⟩ := h
    refine ⟨(chainLinearEquivFinsupp M X n).symm c, ?_⟩
    apply (chainLinearEquivFinsupp M Y n).injective
    rw [chainLinearEquivFinsupp_map, LinearEquiv.apply_symm_apply]
    exact hc
  rw [← Finsupp.sum_single (chainLinearEquivFinsupp M Y n b)]
  refine Submodule.sum_mem _ fun y hy => ?_
  obtain ⟨x, rfl⟩ := hb y hy
  exact ⟨Finsupp.single x _, Finsupp.mapDomain_single⟩

/-- **Compact supports, for simplicial sets.**  Let `g : W ⟶ T` be a map of simplicial sets which
factors through each member of a family `U m`, by maps `k m : U m ⟶ T` that are injective on
`i`-simplices and such that every finite set of `(i + 1)`-simplices of `T` lies in the image of a
single `k m`.  Then a homology class of `W` in degree `i`, with coefficients in a module, which
dies in `T` already dies in some `U m`. -/
theorem exists_homologyMap_eq_zero_of_exhaustion {W T : SSet.{w}} (g : W ⟶ T) {ι : Type*}
    (U : ι → SSet.{w}) (j : ∀ m, W ⟶ U m) (k : ∀ m, U m ⟶ T) (hjk : ∀ m, j m ≫ k m = g) (i : ℕ)
    (hinj : ∀ m, Function.Injective ((k m).app (op ⦋i⦌)))
    (hex : ∀ F : Finset (T _⦋i + 1⦌), ∃ m, ∀ σ ∈ F, σ ∈ Set.range ((k m).app (op ⦋i + 1⦌)))
    (α : (W.homology M i : ModuleCat.{max w t} R)) (hα : (SSet.homologyMap g M i).hom α = 0) :
    ∃ m, (SSet.homologyMap (j m) M i).hom α = 0 := by
  obtain ⟨z, rfl⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat
    (W.chainComplex M : ChainComplex (ModuleCat.{max w t} R) ℕ) i α
  have hz : ((T.chainComplex M).homologyπ i).hom
      ((HomologicalComplex.cyclesMap (SSet.chainComplexMap g M) i).hom z) = 0 := by
    rw [← hα]
    exact congrArg (fun φ => φ.hom z)
      (HomologicalComplex.homologyπ_naturality (SSet.chainComplexMap g M) i).symm
  obtain ⟨b, hb⟩ := HomologicalComplex.exists_toCycles_eq_of_homologyπ_eq_zero
    (T.chainComplex M : ChainComplex (ModuleCat.{max w t} R) ℕ) (i + 1) i (by simp) _ hz
  obtain ⟨m, hm⟩ := hex (chainLinearEquivFinsupp M T (i + 1) b).support
  obtain ⟨b', rfl⟩ := exists_chainComplexMap_f_eq M (k m) (i + 1) b hm
  refine ⟨m, ?_⟩
  have hcyc : (HomologicalComplex.cyclesMap (SSet.chainComplexMap (j m) M) i).hom z
      = (((U m).chainComplex M).toCycles (i + 1) i).hom b' := by
    apply (ModuleCat.mono_iff_injective (((U m).chainComplex M).iCycles i)).1 inferInstance
    apply chainComplexMap_f_injective M (k m) i (hinj m)
    have h1 : ((SSet.chainComplexMap (k m) M).f i).hom ((((U m).chainComplex M).iCycles i).hom
          ((HomologicalComplex.cyclesMap (SSet.chainComplexMap (j m) M) i).hom z))
        = ((T.chainComplex M).iCycles i).hom
          ((HomologicalComplex.cyclesMap (SSet.chainComplexMap g M) i).hom z) := by
      have e := congrArg (fun φ => φ.hom z)
        (show HomologicalComplex.cyclesMap (SSet.chainComplexMap (j m) M) i
            ≫ ((U m).chainComplex M).iCycles i ≫ (SSet.chainComplexMap (k m) M).f i
          = HomologicalComplex.cyclesMap (SSet.chainComplexMap g M) i
            ≫ (T.chainComplex M).iCycles i by
          rw [HomologicalComplex.cyclesMap_i_assoc, HomologicalComplex.cyclesMap_i,
            ← HomologicalComplex.comp_f, ← Functor.map_comp, hjk])
      exact e
    have h2 : ((SSet.chainComplexMap (k m) M).f i).hom ((((U m).chainComplex M).iCycles i).hom
          ((((U m).chainComplex M).toCycles (i + 1) i).hom b'))
        = ((T.chainComplex M).iCycles i).hom (((T.chainComplex M).toCycles (i + 1) i).hom
          (((SSet.chainComplexMap (k m) M).f (i + 1)).hom b')) := by
      have e := congrArg (fun φ => φ.hom b')
        (show ((U m).chainComplex M).toCycles (i + 1) i ≫ ((U m).chainComplex M).iCycles i
            ≫ (SSet.chainComplexMap (k m) M).f i
          = (SSet.chainComplexMap (k m) M).f (i + 1) ≫ (T.chainComplex M).toCycles (i + 1) i
            ≫ (T.chainComplex M).iCycles i by
          rw [HomologicalComplex.toCycles_i_assoc, HomologicalComplex.toCycles_i,
            HomologicalComplex.Hom.comm])
      exact e
    rw [h1, h2, hb]
  have hnat := congrArg (fun φ => φ.hom z)
    (HomologicalComplex.homologyπ_naturality (SSet.chainComplexMap (j m) M) i)
  have hzero := congrArg (fun φ => φ.hom b')
    (((U m).chainComplex M).toCycles_comp_homologyπ (i + 1) i)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat hzero
  rw [SSet.homologyMap, hnat, hcyc]
  exact hzero

end Chains

section CompactSupport

variable {R : Type v} [Ring R] (M : ModuleCat.{max w t} R)
variable {S : Type w} [TopologicalSpace S]

/-- A singular simplex of a subspace whose image lies in a smaller subspace comes from a singular
simplex of the smaller subspace. -/
theorem exists_toSSet_map_subspaceInclusion_app_eq {U V : Set S} (h : U ⊆ V)
    (n : SimplexCategoryᵒᵖ) (σ : (TopCat.toSSet.obj (TopCat.of V)).obj n)
    (hσ : ∀ z, (TopCat.toSSetObjEquiv (TopCat.of V) n σ z : S) ∈ U) :
    ∃ τ : (TopCat.toSSet.obj (TopCat.of U)).obj n,
      (TopCat.toSSet.map (subspaceInclusion h)).app n τ = σ := by
  refine ⟨(TopCat.toSSetObjEquiv (TopCat.of U) n).symm
    ⟨fun z => ⟨(TopCat.toSSetObjEquiv (TopCat.of V) n σ z : S), hσ z⟩,
      (continuous_subtype_val.comp
        (TopCat.toSSetObjEquiv (TopCat.of V) n σ).continuous).subtype_mk _⟩, ?_⟩
  apply (TopCat.toSSetObjEquiv (TopCat.of V) n).injective
  rw [toSSetObjEquiv_map_app, Equiv.apply_symm_apply]
  rfl

/-- **Compact supports.**  Let `U` be a directed family of open subsets of a space, and let `W` be
a subset of one of them.  A singular homology class of `W`, with coefficients in a module, which
dies in the union of the family already dies in a member of the family that contains `W`. -/
theorem exists_map_subspaceInclusion_eq_zero {ι : Type*} (U : ι → Set S)
    (hdir : Directed (· ⊆ ·) U) (hU : ∀ m, IsOpen (U m)) {W : Set S} {m₀ : ι} (hW : W ⊆ U m₀)
    (i : ℕ)
    (α : ((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).obj (TopCat.of W))
    (hα : (((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map
      (subspaceInclusion (hW.trans (Set.subset_iUnion U m₀)))).hom α = 0) :
    ∃ (m : ι) (h : W ⊆ U m),
      (((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map
        (subspaceInclusion h)).hom α = 0 := by
  obtain ⟨⟨m, hm⟩, h⟩ := exists_homologyMap_eq_zero_of_exhaustion M
    (TopCat.toSSet.map (subspaceInclusion (hW.trans (Set.subset_iUnion U m₀))))
    (fun m : {m : ι // W ⊆ U m} => TopCat.toSSet.obj (TopCat.of (U m.1)))
    (fun m => TopCat.toSSet.map (subspaceInclusion m.2))
    (fun m => TopCat.toSSet.map (subspaceInclusion (Set.subset_iUnion U m.1)))
    (fun m => by rw [← Functor.map_comp]; rfl) i
    (fun m => injective_toSSet_map_app _
      (Set.inclusion_injective (Set.subset_iUnion U m.1)) _)
    (fun F => by
      classical
      have hK : IsCompact (⋃ σ ∈ F, Set.range fun z =>
          (TopCat.toSSetObjEquiv (TopCat.of (⋃ m, U m)) (op ⦋i + 1⦌) σ z : S)) :=
        F.finite_toSet.isCompact_biUnion fun σ _ => isCompact_range
          (continuous_subtype_val.comp (TopCat.toSSetObjEquiv _ _ σ).continuous)
      have hsub : (⋃ σ ∈ F, Set.range fun z =>
          (TopCat.toSSetObjEquiv (TopCat.of (⋃ m, U m)) (op ⦋i + 1⦌) σ z : S)) ⊆ ⋃ m, U m := by
        intro x hx
        simp only [Set.mem_iUnion, Set.mem_range] at hx
        obtain ⟨σ, -, z, rfl⟩ := hx
        exact (TopCat.toSSetObjEquiv (TopCat.of (⋃ m, U m)) (op ⦋i + 1⦌) σ z).2
      have : Nonempty ι := ⟨m₀⟩
      obtain ⟨m₁, hm₁⟩ := hK.elim_directed_cover U hU hsub hdir
      obtain ⟨m, hm₁m, hm₀m⟩ := hdir m₁ m₀
      refine ⟨⟨m, hW.trans hm₀m⟩, fun σ hσ => ?_⟩
      exact exists_toSSet_map_subspaceInclusion_app_eq (Set.subset_iUnion U m) _ σ fun z =>
        hm₁m (hm₁ (Set.mem_biUnion hσ ⟨z, rfl⟩)))
    α hα
  exact ⟨m, hm, h⟩

end CompactSupport

end SingularHomology


end

section

/-!
## Complements of embedded cells

Let `S` be a Hausdorff space in which the complement of every point is acyclic, such as a sphere.
This part proves that the complement of every embedded cube, in particular of every embedded arc,
is again acyclic.  No tameness is assumed: the cubes are images of arbitrary injective continuous
maps.

* `AlgebraicTopology.pathConnectedSpace_of_mono_singularHomology₀ε`: a non-empty space whose
  augmentation `H_0(X) ⟶ R` is a monomorphism, for a non-zero coefficient object `R`, is
  path-connected.
* `SingularHomology.IsAcyclic`: a subspace is acyclic for a coefficient object when it is
  path-connected and has no homology in positive degrees.
* `SingularHomology.eq_zero_of_forall_map_subspaceInclusion_slabCompl_eq_zero`: the key lemma.
  For an injective continuous map `h` from `Q × [0, 1]`, with `Q` compact, a homology class of the
  complement of the image which dies in the complement of every slice `h(Q × {p})` is zero,
  provided these complements have no homology one degree higher.
* `SingularHomology.isAcyclic_slabCompl_univ`: if the complements of all slices are acyclic, so is
  the complement of the image.
* `SingularHomology.isAcyclic_compl_range_cube`, `SingularHomology.isAcyclic_compl_range_arc`:
  complements of embedded cubes and arcs are acyclic.

The key lemma is proved as usual.  By compact supports the class dies in the complement of the
part of the image over a neighbourhood of each parameter; the interval is cut into finitely many
pieces on which this holds, and the pieces are put together one at a time with the Mayer-Vietoris
sequence of the two open sets which are the complements of the parts of the image over `[0, c]`
and over `[c, d]`: their intersection is the complement of the part over `[0, d]` and their union
the complement of the slice at `c`.
-/

universe w v u t

open CategoryTheory Limits AlgebraicTopology Set
open scoped unitInterval Topology

namespace SingularHomology

section Slab

variable {S : Type w} {Q : Type*}

/-- The complement of the part of the image of a map `h` on `Q × [0, 1]` which lies over a set `J`
of parameters. -/
def slabCompl (h : Q × I → S) (J : Set I) : Set S :=
  (h '' (Prod.snd ⁻¹' J))ᶜ

/-- Over all parameters, the slab complement is the complement of the image. -/
theorem slabCompl_univ (h : Q × I → S) : slabCompl h univ = (range h)ᶜ := by
  rw [slabCompl, preimage_univ, image_univ]

/-- The slab complement shrinks when the set of parameters grows. -/
theorem slabCompl_anti (h : Q × I → S) {J J' : Set I} (hJ : J ⊆ J') :
    slabCompl h J' ⊆ slabCompl h J :=
  compl_subset_compl.2 (image_mono (preimage_mono hJ))

/-- The slab complement over a union of sets of parameters. -/
theorem slabCompl_union (h : Q × I → S) (J J' : Set I) :
    slabCompl h (J ∪ J') = slabCompl h J ∩ slabCompl h J' := by
  rw [slabCompl, preimage_union, image_union, compl_union]
  rfl

/-- The slab complement of an injective map over an intersection of sets of parameters. -/
theorem slabCompl_inter {h : Q × I → S} (hh : Function.Injective h) (J J' : Set I) :
    slabCompl h (J ∩ J') = slabCompl h J ∪ slabCompl h J' := by
  rw [slabCompl, preimage_inter, image_inter hh, compl_inter]
  rfl

/-- For a continuous map from a compact space to a Hausdorff space, the slab complement over a
closed set of parameters is open. -/
theorem isOpen_slabCompl [TopologicalSpace S] [TopologicalSpace Q] [CompactSpace Q] [T2Space S]
    {h : Q × I → S} (hc : Continuous h) {J : Set I} (hJ : IsClosed J) :
    IsOpen (slabCompl h J) :=
  ((hJ.preimage continuous_snd).isCompact.image hc).isClosed.isOpen_compl

/-- For an injective map, the slab complement over a point is the union of the slab complements
over the closed balls around that point. -/
theorem slabCompl_singleton_subset_iUnion {h : Q × I → S} (hh : Function.Injective h) (p : I) :
    slabCompl h {p} ⊆ ⋃ m : ℕ, slabCompl h (Metric.closedBall p (1 / ((m : ℝ) + 1))) := by
  intro x hx
  by_cases hxr : x ∈ range h
  · obtain ⟨⟨q, s⟩, rfl⟩ := hxr
    have hsp : s ≠ p := fun hsp => hx ⟨(q, s), hsp, rfl⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (dist_pos.2 hsp)
    refine mem_iUnion.2 ⟨m, ?_⟩
    rintro ⟨⟨q', s'⟩, hs', he⟩
    obtain ⟨-, rfl⟩ := Prod.mk.inj (hh he)
    exact absurd (Metric.mem_closedBall.1 hs') (not_le.2 hm)
  · exact mem_iUnion.2 ⟨0, fun ⟨y, _, hy⟩ => hxr ⟨y, hy⟩⟩

/-- Let `h` be an injective continuous map from `Q × [0, 1]`, with `Q` compact, to a Hausdorff
space.  If the complement of the slice of the image at an interior parameter is connected, then
`h` is not surjective. -/
theorem nonempty_slabCompl_univ [TopologicalSpace S] [TopologicalSpace Q] [CompactSpace Q]
    [T2Space S] (h : C(Q × I, S)) (hh : Function.Injective h) {p : I} (hp0 : p ≠ 0)
    (hp1 : p ≠ 1) (hc : _root_.IsPreconnected (slabCompl h {p}))
    (hne : (slabCompl h {p}).Nonempty) : (slabCompl h univ).Nonempty := by
  by_contra hempty
  rw [not_nonempty_iff_eq_empty, slabCompl_univ, compl_empty_iff, range_eq_univ] at hempty
  let e : Q × I ≃ₜ S :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h ⟨hh, hempty⟩) h.continuous
  obtain ⟨x, hx⟩ := hne
  have hmem : ∀ s : I, s ≠ p → h ((e.symm x).1, s) ∈ slabCompl h {p} := by
    rintro s hs ⟨⟨q', s'⟩, hs', he⟩
    obtain ⟨-, rfl⟩ := Prod.mk.inj (hh he)
    exact hs hs'
  have himg : _root_.IsPreconnected ((fun y => (e.symm y).2) '' slabCompl h {p}) :=
    hc.image _ (continuous_snd.comp e.symm.continuous).continuousOn
  have h0 : (0 : I) ∈ (fun y => (e.symm y).2) '' slabCompl h {p} :=
    ⟨h ((e.symm x).1, 0), hmem 0 (Ne.symm hp0),
      congrArg Prod.snd (e.symm_apply_apply ((e.symm x).1, 0))⟩
  have h1 : (1 : I) ∈ (fun y => (e.symm y).2) '' slabCompl h {p} :=
    ⟨h ((e.symm x).1, 1), hmem 1 (Ne.symm hp1),
      congrArg Prod.snd (e.symm_apply_apply ((e.symm x).1, 1))⟩
  obtain ⟨y, hy, hyp⟩ := himg.Icc_subset h0 h1 ⟨unitInterval.nonneg', unitInterval.le_one'⟩
  exact hy ⟨e.symm y, hyp, e.apply_symm_apply y⟩

end Slab

section Acyclic

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  [CategoryWithHomology C] (R : C) {S : Type w} [TopologicalSpace S]

/-- A contractible subspace is acyclic. -/
theorem isAcyclic_of_contractibleSpace (A : Set S) [ContractibleSpace ↥A] : IsAcyclic R A :=
  ⟨isPathConnected_iff_pathConnectedSpace.2 inferInstance,
    fun _ hi => isZero_singularHomologyFunctor_of_contractibleSpace R hi ↥A⟩

end Acyclic

section Module

variable {R : Type v} [Ring R] (M : ModuleCat.{max w t} R)
variable {S : Type w} [TopologicalSpace S]

/-- A class which dies in a subspace dies in every larger subspace. -/
theorem map_subspaceInclusion_eq_zero_of_subset {W A B : Set S} (hWA : W ⊆ A) (hAB : A ⊆ B)
    (i : ℕ) (α : ((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).obj (TopCat.of ↥W))
    (h : (((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map
      (subspaceInclusion hWA)).hom α = 0) :
    (((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map
      (subspaceInclusion (hWA.trans hAB))).hom α = 0 := by
  have e : ((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map
        (subspaceInclusion (hWA.trans hAB))
      = ((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map (subspaceInclusion hWA)
        ≫ ((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map
          (subspaceInclusion hAB) := by
    rw [← Functor.map_comp]
    rfl
  rw [e, ModuleCat.hom_comp, LinearMap.comp_apply, h, map_zero]

/-- If the union of two open sets `A`, `B` has no homology in degree `n + 1`, a class of `A ∩ B`
in degree `n` which dies both in `A` and in `B` is zero. -/
theorem eq_zero_of_map_subspaceInclusion_eq_zero {A B : Set S} (hA : IsOpen A) (hB : IsOpen B)
    (n : ℕ)
    (h : IsZero (((singularHomologyFunctor (ModuleCat.{max w t} R) (n + 1)).obj M).obj
      (TopCat.of ↥(A ∪ B))))
    (β : ((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).obj (TopCat.of ↥(A ∩ B)))
    (h₁ : (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).map
      (subspaceInclusion (inter_subset_left : A ∩ B ⊆ A))).hom β = 0)
    (h₂ : (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).map
      (subspaceInclusion (inter_subset_right : A ∩ B ⊆ B))).hom β = 0) : β = 0 := by
  have hm := mono_lift_map_subspaceInclusion M A B hA hB n h
  apply (ModuleCat.mono_iff_injective _).1 hm
  rw [map_zero]
  have ht := congrArg (fun φ => φ.hom ((biprod.lift
      (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).map
        (subspaceInclusion (inter_subset_left : A ∩ B ⊆ A)))
      (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).map
        (subspaceInclusion (inter_subset_right : A ∩ B ⊆ B)))).hom β))
    (biprod.total (X := ((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).obj
        (TopCat.of ↥A))
      (Y := ((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).obj (TopCat.of ↥B)))
  have e₁ := congrArg (fun φ => φ.hom β) (biprod.lift_fst
    (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).map
      (subspaceInclusion (inter_subset_left : A ∩ B ⊆ A)))
    (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).map
      (subspaceInclusion (inter_subset_right : A ∩ B ⊆ B))))
  have e₂ := congrArg (fun φ => φ.hom β) (biprod.lift_snd
    (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).map
      (subspaceInclusion (inter_subset_left : A ∩ B ⊆ A)))
    (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).map
      (subspaceInclusion (inter_subset_right : A ∩ B ⊆ B))))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_add, LinearMap.add_apply,
    ModuleCat.hom_id, LinearMap.id_apply] at ht e₁ e₂
  rw [← ht, e₁, e₂, h₁, h₂, map_zero, map_zero, add_zero]

variable {Q : Type*} [TopologicalSpace Q] [CompactSpace Q] [T2Space S]

/-- Let `h` be an injective continuous map from `Q × [0, 1]`, with `Q` compact, to a Hausdorff
space.  A homology class of a subset of the complement of the image of `h` which dies in the
complement of the slice of the image at a parameter `p` already dies in the complement of the part
of the image over a closed neighbourhood of `p`. -/
theorem exists_mem_nhds_map_subspaceInclusion_eq_zero (h : C(Q × I, S))
    (hh : Function.Injective h) (i : ℕ) {W : Set S} (hW : W ⊆ slabCompl h univ)
    (α : ((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).obj (TopCat.of ↥W)) (p : I)
    (hα : (((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map
      (subspaceInclusion (hW.trans (slabCompl_anti h (subset_univ {p}))))).hom α = 0) :
    ∃ J : Set I, IsClosed J ∧ J ∈ 𝓝 p ∧
      (((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map
        (subspaceInclusion (hW.trans (slabCompl_anti h (subset_univ J))))).hom α = 0 := by
  have hmono : Monotone fun m : ℕ => slabCompl h (Metric.closedBall p (1 / ((m : ℝ) + 1))) := by
    intro m m' hmm'
    apply slabCompl_anti
    apply Metric.closedBall_subset_closedBall
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.succ_le_succ hmm'
  obtain ⟨m, hWm, hm⟩ := exists_map_subspaceInclusion_eq_zero M
    (fun m : ℕ => slabCompl h (Metric.closedBall p (1 / ((m : ℝ) + 1)))) hmono.directed_le
    (fun m => isOpen_slabCompl h.continuous Metric.isClosed_closedBall) (m₀ := 0)
    (hW.trans (slabCompl_anti h (subset_univ _))) i α
    (map_subspaceInclusion_eq_zero_of_subset M
      (hW.trans (slabCompl_anti h (subset_univ {p})))
      (slabCompl_singleton_subset_iUnion hh p) i α hα)
  exact ⟨_, Metric.isClosed_closedBall, Metric.closedBall_mem_nhds p (by positivity), hm⟩

/-- **The key lemma on slabs.**  Let `h` be an injective continuous map from `Q × [0, 1]`, with
`Q` compact, to a Hausdorff space, and suppose that the complement of every slice `h(Q × {p})` has
no homology in degree `i + 1`.  Then a homology class in degree `i` of the complement of the image
of `h` which dies in the complement of every slice is zero. -/
theorem eq_zero_of_forall_map_subspaceInclusion_slabCompl_eq_zero (h : C(Q × I, S))
    (hh : Function.Injective h) (i : ℕ)
    (hzero : ∀ p : I, IsZero (((singularHomologyFunctor (ModuleCat.{max w t} R) (i + 1)).obj M).obj
      (TopCat.of ↥(slabCompl h {p}))))
    (α : ((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).obj
      (TopCat.of ↥(slabCompl h univ)))
    (hα : ∀ p : I, (((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map
      (subspaceInclusion (slabCompl_anti h (subset_univ {p})))).hom α = 0) : α = 0 := by
  choose J hJc hJn hJα using fun p =>
    exists_mem_nhds_map_subspaceInclusion_eq_zero M h hh i subset_rfl α p (hα p)
  obtain ⟨t, ht0, htm, ⟨N, hN⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun p => interior (J p)) (fun p => isOpen_interior)
    (fun p _ => mem_iUnion.2 ⟨p, mem_interior_iff_mem_nhds.2 (hJn p)⟩)
  have key : ∀ n, (((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map
      (subspaceInclusion (slabCompl_anti h (subset_univ (Icc 0 (t n)))))).hom α = 0 := by
    intro n
    induction n with
    | zero =>
      have hsub : slabCompl h {(0 : I)} ⊆ slabCompl h (Icc 0 (t 0)) := by
        apply slabCompl_anti
        rw [ht0, Icc_self]
      exact map_subspaceInclusion_eq_zero_of_subset M _ hsub i α (hα 0)
    | succ n ih =>
      obtain ⟨p, hp⟩ := ht n
      have hB : (((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map
          (subspaceInclusion (slabCompl_anti h (subset_univ (Icc (t n) (t (n + 1))))))).hom α
            = 0 :=
        map_subspaceInclusion_eq_zero_of_subset M _
          (slabCompl_anti h (hp.trans interior_subset)) i α (hJα p)
      have hinter : slabCompl h (Icc 0 (t n)) ∩ slabCompl h (Icc (t n) (t (n + 1)))
          = slabCompl h (Icc 0 (t (n + 1))) := by
        rw [← slabCompl_union, Icc_union_Icc_eq_Icc unitInterval.nonneg' (htm n.le_succ)]
      have hunion : slabCompl h (Icc 0 (t n)) ∪ slabCompl h (Icc (t n) (t (n + 1)))
          = slabCompl h {t n} := by
        rw [← slabCompl_inter hh, Icc_inter_Icc_eq_singleton unitInterval.nonneg' (htm n.le_succ)]
      have hz : IsZero (((singularHomologyFunctor (ModuleCat.{max w t} R) (i + 1)).obj M).obj
          (TopCat.of ↥(slabCompl h (Icc 0 (t n)) ∪ slabCompl h (Icc (t n) (t (n + 1)))))) := by
        rw [hunion]
        exact hzero (t n)
      have hWsub : slabCompl h univ
          ⊆ slabCompl h (Icc 0 (t n)) ∩ slabCompl h (Icc (t n) (t (n + 1))) :=
        subset_inter (slabCompl_anti h (subset_univ _)) (slabCompl_anti h (subset_univ _))
      have hβ := eq_zero_of_map_subspaceInclusion_eq_zero M
        (isOpen_slabCompl h.continuous isClosed_Icc) (isOpen_slabCompl h.continuous isClosed_Icc)
        i hz ((((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map
          (subspaceInclusion hWsub)).hom α) ?_ ?_
      · exact map_subspaceInclusion_eq_zero_of_subset M hWsub hinter.subset i α hβ
      · rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp]
        exact ih
      · rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp]
        exact hB
  have h1 := key N
  rw [hN N le_rfl] at h1
  have h2 := map_subspaceInclusion_eq_zero_of_subset M _
    (slabCompl_anti h (fun x _ => ⟨x.2.1, x.2.2⟩ : (univ : Set I) ⊆ Icc 0 1)) i α h1
  have e : subspaceInclusion (subset_rfl : slabCompl h univ ⊆ slabCompl h univ) = 𝟙 _ := rfl
  rw [e, CategoryTheory.Functor.map_id] at h2
  exact h2

/-- **Complements of products with an interval.**  Let `h` be an injective continuous map from
`Q × [0, 1]`, with `Q` compact, to a Hausdorff space.  If the complement of every slice
`h(Q × {p})` is acyclic, for coefficients in a non-zero module, then so is the complement of the
image of `h`. -/
theorem isAcyclic_slabCompl_univ [Nontrivial M] (h : C(Q × I, S)) (hh : Function.Injective h)
    (hp : ∀ p : I, IsAcyclic M (slabCompl h {p})) : IsAcyclic M (slabCompl h univ) := by
  have hhalf : (⟨1 / 2, by norm_num, by norm_num⟩ : I) ≠ 0 ∧
      (⟨1 / 2, by norm_num, by norm_num⟩ : I) ≠ 1 := by
    constructor <;> intro hc <;> have := congrArg Subtype.val hc <;> norm_num at this
  have hne : (slabCompl h univ).Nonempty :=
    nonempty_slabCompl_univ h hh hhalf.1 hhalf.2 (hp _).1.isConnected.isPreconnected
      (hp _).1.nonempty
  have hzero : ∀ i : ℕ, i ≠ 0 →
      IsZero (((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).obj
        (TopCat.of ↥(slabCompl h univ))) := by
    intro i hi
    rw [ModuleCat.isZero_iff_subsingleton]
    have key : ∀ α : ((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).obj
        (TopCat.of ↥(slabCompl h univ)), α = 0 := fun α =>
      eq_zero_of_forall_map_subspaceInclusion_slabCompl_eq_zero M h hh i
        (fun p => (hp p).2 (i + 1) (Nat.succ_ne_zero i)) α
        (fun p => (ModuleCat.isZero_iff_subsingleton.1 ((hp p).2 i hi)).elim _ _)
    exact ⟨fun a b => (key a).trans (key b).symm⟩
  refine ⟨?_, hzero⟩
  have : Nonempty ↥(slabCompl h univ) := hne.to_subtype
  have hmono : Mono ((TopCat.of ↥(slabCompl h univ)).singularHomology₀ε M) := by
    rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
    intro α hα
    refine eq_zero_of_forall_map_subspaceInclusion_slabCompl_eq_zero M h hh 0
      (fun p => (hp p).2 1 one_ne_zero) α fun p => ?_
    have := (hp p).pathConnectedSpace
    have hinj : Function.Injective ((TopCat.of ↥(slabCompl h {p})).singularHomology₀ε M).hom :=
      (ModuleCat.mono_iff_injective _).1 inferInstance
    apply hinj
    rw [map_zero, ← hα]
    exact congrArg (fun φ => φ.hom α) (singularHomologyFunctor_map_singularHomology₀ε
      (subspaceInclusion (slabCompl_anti h (subset_univ {p}))) M)
  have hM : ¬ IsZero M := by
    rw [ModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial]
    infer_instance
  exact isPathConnected_iff_pathConnectedSpace.2
    (pathConnectedSpace_of_mono_singularHomology₀ε (TopCat.of ↥(slabCompl h univ)) hM)

/-- **Complements of embedded cubes.**  In a Hausdorff space in which the complement of every
point is acyclic, for coefficients in a non-zero module, the complement of the image of an
injective continuous map from a cube `[0, 1]^k` is acyclic. -/
theorem isAcyclic_compl_range_cube [Nontrivial M] (hpt : ∀ x : S, IsAcyclic M ({x}ᶜ : Set S)) :
    ∀ (k : ℕ) (h : C(Fin k → I, S)), Function.Injective h → IsAcyclic M (range h)ᶜ
  | 0, h, _ => by
    have hr : range h = {h default} := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        rw [Subsingleton.elim y default]
        rfl
      · rintro rfl
        exact ⟨_, rfl⟩
    rw [hr]
    exact hpt _
  | k + 1, h, hh => by
    let e : (Fin k → I) × I ≃ₜ (Fin (k + 1) → I) :=
      ((Homeomorph.refl _).prodCongr (Homeomorph.funUnique (Fin 1) I).symm).trans
        (Fin.appendHomeomorph k 1)
    let h' : C((Fin k → I) × I, S) := h.comp ⟨e, e.continuous⟩
    have hh' : Function.Injective h' := hh.comp e.injective
    have hr : range h' = range h := by
      change range (h ∘ e) = range h
      rw [range_comp, e.surjective.range_eq, image_univ]
    have hslab : ∀ p : I, IsAcyclic M (slabCompl h' {p}) := by
      intro p
      let g : C(Fin k → I, S) := h'.comp ⟨fun y => (y, p), by fun_prop⟩
      have hg : Function.Injective g := hh'.comp fun y y' hy => (Prod.mk.inj hy).1
      have hs : slabCompl h' {p} = (range g)ᶜ := by
        rw [slabCompl]
        congr 1
        ext x
        constructor
        · rintro ⟨⟨y, s⟩, hs, rfl⟩
          exact ⟨y, by rw [show s = p from hs]; rfl⟩
        · rintro ⟨y, rfl⟩
          exact ⟨(y, p), rfl, rfl⟩
      rw [hs]
      exact isAcyclic_compl_range_cube hpt k g hg
    have := isAcyclic_slabCompl_univ M h' hh' hslab
    rwa [slabCompl_univ, hr] at this

/-- In a Hausdorff space in which the complement of every point is acyclic, for coefficients in a
non-zero module, the complement of the image of an injective continuous map from a space
homeomorphic to a cube is acyclic. -/
theorem isAcyclic_compl_range_of_homeomorph_cube [Nontrivial M]
    (hpt : ∀ x : S, IsAcyclic M ({x}ᶜ : Set S)) {D : Type*} [TopologicalSpace D] {k : ℕ}
    (e : D ≃ₜ (Fin k → I)) (h : C(D, S)) (hh : Function.Injective h) :
    IsAcyclic M (range h)ᶜ := by
  have hr : range (h.comp ⟨e.symm, e.symm.continuous⟩) = range h := by
    change range (h ∘ e.symm) = range h
    rw [range_comp, e.symm.surjective.range_eq, image_univ]
  rw [← hr]
  exact isAcyclic_compl_range_cube M hpt k _ (hh.comp e.symm.injective)

/-- **Complements of arcs.**  In a Hausdorff space in which the complement of every point is
acyclic, for coefficients in a non-zero module, the complement of the image of an injective path
is acyclic. -/
theorem isAcyclic_compl_range_arc [Nontrivial M] (hpt : ∀ x : S, IsAcyclic M ({x}ᶜ : Set S))
    (γ : C(I, S)) (hγ : Function.Injective γ) : IsAcyclic M (range γ)ᶜ :=
  isAcyclic_compl_range_of_homeomorph_cube M hpt (Homeomorph.funUnique (Fin 1) I).symm γ hγ

end Module

end SingularHomology


end

section

/-!
## Complements of embedded spheres

Let `S` be a Hausdorff space in which the complement of every point is acyclic, such as a sphere.
This part computes the homology of the complement of an embedded sphere in `S`, in terms of the
homology of `S`.  No tameness is assumed.

### Gluing

* `SingularHomology.IsReducedHomology R X i G`: the object `G` is the reduced homology of the
  subspace `X` in degree `i`: the homology itself for `i > 0`, a kernel of the augmentation for
  `i = 0`.
* `SingularHomology.IsReducedHomology.inter_of_union`: for acyclic open sets `A`, `B` the
  reduced homology of `A ∩ B` in degree `i` is that of `A ∪ B` in degree `i + 1`.
* `SingularHomology.IsReducedHomology.nonempty_iso_biprod`: the zeroth homology of a non-empty
  subspace is the sum of its reduced homology and the coefficient object.
* `SingularHomology.IsSphereLike R k K`: the set `K` is obtained from the empty set by `k`
  suspensions, a suspension of `K` being a union of two closed sets with acyclic complements
  which meet in `K`.
* `SingularHomology.IsSphereLike.isReducedHomology`: then the reduced homology of the complement
  of `K` in degree `i` is the reduced homology of the whole space in degree `i + k`; see also
  `SingularHomology.IsSphereLike.nonempty_iso`,
  `SingularHomology.IsSphereLike.mono_singularHomology₀ε`,
  `SingularHomology.IsSphereLike.nonempty_compl` and
  `SingularHomology.IsSphereLike.isPathConnected_compl`.

### Embedded circles and spheres

* `SingularHomology.isSphereLike_range_circle`: an embedded circle is obtained from the empty set
  by two suspensions (two arcs meeting in two points).
* `Metric.hemisphereMap`, `Metric.equatorMap`: the unit sphere of a real inner product space is
  the union of two closed hemispheres, each the injective image of the closed unit ball of a
  hyperplane, which meet in the unit sphere of the hyperplane.
* `Metric.nonempty_homeomorph_closedBall_cube`: the closed unit ball of a real normed space of
  dimension `m` is homeomorphic to the cube `[0, 1]^m`.
* `SingularHomology.isSphereLike_range_sphere`: the image of an injective continuous map from the
  unit sphere of a real inner product space of dimension `m` is obtained from the empty set by
  `m` suspensions.
-/

universe w v u t

open CategoryTheory Limits AlgebraicTopology Set Metric Module
open scoped unitInterval Topology InnerProductSpace

namespace SingularHomology

section Gluing

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
variable {S : Type w} [TopologicalSpace S]

/-- The object `G` is *the reduced homology* of the subspace `X` in degree `i`, with coefficients
in `R`: in positive degrees `G` is isomorphic to the homology of `X`, and in degree zero `G` is a
kernel of the augmentation `H_0(X) ⟶ R`. -/
def IsReducedHomology (X : Set S) : ℕ → C → Prop
  | 0, G => ∃ (f : G ⟶ ((singularHomologyFunctor C 0).obj R).obj (TopCat.of ↥X))
      (w : f ≫ (TopCat.of ↥X).singularHomology₀ε R = 0), Nonempty (IsLimit (KernelFork.ofι f w))
  | i + 1, G => Nonempty (G ≅ ((singularHomologyFunctor C (i + 1)).obj R).obj (TopCat.of ↥X))

/-- In positive degrees the homology of the whole space is its reduced homology. -/
theorem isReducedHomology_univ_succ (i : ℕ) :
    IsReducedHomology R (univ : Set S) (i + 1)
      (((singularHomologyFunctor C (i + 1)).obj R).obj (TopCat.of S)) :=
  ⟨(singularHomologyIsoOfHomeomorph R (i + 1) (Homeomorph.Set.univ S)).symm⟩

variable {R} in
/-- If the reduced homology in degree zero vanishes, the augmentation is a monomorphism. -/
theorem IsReducedHomology.mono_singularHomology₀ε {X : Set S} {G : C}
    (h : IsReducedHomology R X 0 G) (hG : IsZero G) :
    Mono ((TopCat.of ↥X).singularHomology₀ε R) := by
  obtain ⟨f, w, ⟨hf⟩⟩ := h
  exact Preadditive.mono_of_cancel_zero _ fun g hg => by
    obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' hf g hg
    rw [← hl, hG.eq_of_tgt l 0, zero_comp]

/-- **Gluing.**  For two acyclic open sets `A` and `B`, the reduced homology of `A ∩ B` in degree
`i` is the reduced homology of `A ∪ B` in degree `i + 1`. -/
theorem IsReducedHomology.inter_of_union {A B : Set S} (hA : IsOpen A) (hB : IsOpen B)
    (hA' : IsAcyclic R A) (hB' : IsAcyclic R B) {i : ℕ} {G : C}
    (h : IsReducedHomology R (A ∪ B) (i + 1) G) : IsReducedHomology R (A ∩ B) i G := by
  obtain ⟨e⟩ := h
  have hm := mono_unionMayerVietorisδ R A B hA hB i (hA'.2 _ (Nat.succ_ne_zero i))
    (hB'.2 _ (Nat.succ_ne_zero i))
  cases i with
  | zero =>
    have := hA'.pathConnectedSpace
    have := hB'.pathConnectedSpace
    have hK := (unionMayerVietoris_exact_singularHomology₀ε R A B hA hB).fIsKernel
    refine ⟨e.hom ≫ unionMayerVietorisδ R A B hA hB 0, ?_, ⟨?_⟩⟩
    · rw [Category.assoc, unionMayerVietorisδ_comp_singularHomology₀ε, comp_zero]
    · exact IsLimit.ofIsoLimit hK (Fork.ext e.symm (by simp))
  | succ j =>
    have he := epi_unionMayerVietorisδ R A B hA hB (j + 1) (hA'.2 _ (Nat.succ_ne_zero j))
      (hB'.2 _ (Nat.succ_ne_zero j))
    have := isIso_of_mono_of_epi (unionMayerVietorisδ R A B hA hB (j + 1))
    exact ⟨e ≪≫ asIso (unionMayerVietorisδ R A B hA hB (j + 1))⟩

variable {R} in
/-- The zeroth homology of a non-empty subspace is the sum of its reduced homology in degree zero
and the coefficient object. -/
theorem IsReducedHomology.nonempty_iso_biprod {X : Set S} {G : C}
    (h : IsReducedHomology R X 0 G) (hX : X.Nonempty) :
    Nonempty (((singularHomologyFunctor C 0).obj R).obj (TopCat.of ↥X) ≅ G ⊞ R) := by
  obtain ⟨f, w, ⟨hf⟩⟩ := h
  have : Nonempty ↥X := hX.to_subtype
  obtain ⟨s, hs⟩ := exists_section_singularHomology₀ε R ↥X
  exact ⟨(ShortComplex.Splitting.ofExactOfSection (ShortComplex.mk f _ w)
    (ShortComplex.exact_of_f_is_kernel _ hf) s hs (mono_of_isLimit_fork hf)).isoBinaryBiproduct⟩

/-- The subsets of a space obtained from the empty set by `k` *suspensions*: a suspension of `K`
is a union of two closed sets with acyclic complements which meet in `K`.  An embedded sphere of
dimension `k - 1` is of this kind, its two closed hemispheres meeting in the equator. -/
inductive IsSphereLike : ℕ → Set S → Prop
  | empty : IsSphereLike 0 ∅
  | union {k : ℕ} {K₁ K₂ : Set S} (h₁ : IsClosed K₁) (h₂ : IsClosed K₂)
      (a₁ : IsAcyclic R K₁ᶜ) (a₂ : IsAcyclic R K₂ᶜ) (h : IsSphereLike k (K₁ ∩ K₂)) :
      IsSphereLike (k + 1) (K₁ ∪ K₂)

variable {R} in
/-- **Complements of embedded spheres.**  The reduced homology in degree `i` of the complement of
a set obtained from the empty set by `k` suspensions is the reduced homology of the whole space
in degree `i + k`. -/
theorem IsSphereLike.isReducedHomology {k : ℕ} {K : Set S} (h : IsSphereLike R k K) :
    ∀ (i : ℕ) (G : C), IsReducedHomology R (univ : Set S) (i + k) G →
      IsReducedHomology R Kᶜ i G := by
  induction h with
  | empty =>
    intro i G hG
    rw [compl_empty]
    exact hG
  | union h₁ h₂ a₁ a₂ _ ih =>
    intro i G hG
    rw [compl_union]
    apply IsReducedHomology.inter_of_union R h₁.isOpen_compl h₂.isOpen_compl a₁ a₂
    rw [← compl_inter]
    apply ih
    rwa [Nat.add_right_comm]

variable {R} in
/-- In positive degrees, the homology in degree `i` of the complement of a set obtained from the
empty set by `k` suspensions is the homology of the whole space in degree `i + k`. -/
theorem IsSphereLike.nonempty_iso {k : ℕ} {K : Set S} (h : IsSphereLike R k K) {i : ℕ}
    (hi : i ≠ 0) :
    Nonempty (((singularHomologyFunctor C i).obj R).obj (TopCat.of ↥Kᶜ) ≅
      ((singularHomologyFunctor C (i + k)).obj R).obj (TopCat.of S)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  have hG := isReducedHomology_univ_succ (S := S) R (j + k)
  rw [← Nat.add_right_comm] at hG
  obtain ⟨e⟩ := h.isReducedHomology (j + 1) _ hG
  exact ⟨e.symm⟩

variable {R} in
/-- If the whole space has no homology in degree `k + 1`, the augmentation of the complement of a
set obtained from the empty set by `k + 1` suspensions is a monomorphism. -/
theorem IsSphereLike.mono_singularHomology₀ε {k : ℕ} {K : Set S}
    (h : IsSphereLike R (k + 1) K)
    (hk : IsZero (((singularHomologyFunctor C (k + 1)).obj R).obj (TopCat.of S))) :
    Mono ((TopCat.of ↥Kᶜ).singularHomology₀ε R) := by
  have hG : IsReducedHomology R (univ : Set S) (0 + (k + 1))
      (((singularHomologyFunctor C (k + 1)).obj R).obj (TopCat.of S)) := by
    rw [Nat.zero_add]
    exact isReducedHomology_univ_succ R k
  exact (h.isReducedHomology 0 _ hG).mono_singularHomology₀ε hk

variable {R} in
/-- If the coefficient object is not zero and the whole space has no homology in degree `k + 1`,
a set obtained from the empty set by `k + 2` suspensions is not the whole space. -/
theorem IsSphereLike.nonempty_compl {k : ℕ} {K : Set S} (h : IsSphereLike R (k + 2) K)
    (hR : ¬ IsZero R)
    (hk : IsZero (((singularHomologyFunctor C (k + 1)).obj R).obj (TopCat.of S))) :
    Kᶜ.Nonempty := by
  cases h with
  | @union _ K₁ K₂ h₁ h₂ a₁ a₂ h' =>
    have := h'.mono_singularHomology₀ε hk
    have : Nonempty ↥(K₁ ∩ K₂)ᶜ :=
      (a₁.1.nonempty.mono (compl_subset_compl.2 inter_subset_left)).to_subtype
    have hc : _root_.IsPreconnected (K₁ ∩ K₂)ᶜ :=
      (isPathConnected_iff_pathConnectedSpace.2 (pathConnectedSpace_of_mono_singularHomology₀ε
        (TopCat.of ↥(K₁ ∩ K₂)ᶜ) hR)).isConnected.isPreconnected
    obtain ⟨x₁, hx₁⟩ := a₁.1.nonempty
    obtain ⟨x₂, hx₂⟩ := a₂.1.nonempty
    obtain ⟨x, -, hx⟩ := hc K₁ᶜ K₂ᶜ h₁.isOpen_compl h₂.isOpen_compl (compl_inter K₁ K₂).subset
      ⟨x₁, fun h => hx₁ h.1, hx₁⟩ ⟨x₂, fun h => hx₂ h.2, hx₂⟩
    exact ⟨x, by rwa [compl_union]⟩

variable {R} in
/-- If the coefficient object is not zero and the whole space has no homology in degrees `k + 1`
and `k + 2`, the complement of a set obtained from the empty set by `k + 2` suspensions is
path-connected. -/
theorem IsSphereLike.isPathConnected_compl {k : ℕ} {K : Set S} (h : IsSphereLike R (k + 2) K)
    (hR : ¬ IsZero R)
    (hk : IsZero (((singularHomologyFunctor C (k + 1)).obj R).obj (TopCat.of S)))
    (hk' : IsZero (((singularHomologyFunctor C (k + 2)).obj R).obj (TopCat.of S))) :
    IsPathConnected Kᶜ := by
  have := h.mono_singularHomology₀ε hk'
  have : Nonempty ↥Kᶜ := (h.nonempty_compl hR hk).to_subtype
  exact isPathConnected_iff_pathConnectedSpace.2
    (pathConnectedSpace_of_mono_singularHomology₀ε (TopCat.of ↥Kᶜ) hR)

end Gluing

section Circle

variable {R : Type v} [Ring R] (M : ModuleCat.{max w t} R) [Nontrivial M]
variable {S : Type w} [TopologicalSpace S] [T2Space S]

/-- **Embedded circles.**  In a Hausdorff space in which the complement of every point is acyclic,
for coefficients in a non-zero module, the image of an injective continuous map from the circle is
obtained from the empty set by two suspensions: it is the union of two arcs which meet in two
points. -/
theorem isSphereLike_range_circle (hpt : ∀ x : S, IsAcyclic M ({x}ᶜ : Set S)) (γ : C(Circle, S))
    (hγ : Function.Injective γ) : IsSphereLike M 2 (range γ) := by
  have hne : (1 : Circle) ≠ -1 := by
    intro h
    have := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at this
  let γ₁ : C(I, S) := γ.comp ⟨Circle.path 1 (-1), (Circle.path 1 (-1)).continuous⟩
  let γ₂ : C(I, S) := γ.comp ⟨Circle.path (-1) 1, (Circle.path (-1) 1).continuous⟩
  have hγ₁ : Function.Injective γ₁ := hγ.comp (Circle.path_injective_of_ne hne)
  have hγ₂ : Function.Injective γ₂ := hγ.comp (Circle.path_injective_of_ne hne.symm)
  have hr₁ : range γ₁ = γ '' range (Circle.path 1 (-1)) := range_comp γ (Circle.path 1 (-1))
  have hr₂ : range γ₂ = γ '' range (Circle.path (-1) 1) := range_comp γ (Circle.path (-1) 1)
  have hunion : range γ = range γ₁ ∪ range γ₂ := by
    rw [hr₁, hr₂, ← image_union, Circle.range_path_union_range_path hne, image_univ]
  have hinter : range γ₁ ∩ range γ₂ = {γ 1} ∪ {γ (-1)} := by
    rw [hr₁, hr₂, ← image_inter hγ, Circle.range_path_inter_range_path hne, image_pair]
    rfl
  have hdisj : ({γ 1} ∩ {γ (-1)} : Set S) = ∅ := by
    rw [singleton_inter_eq_empty, mem_singleton_iff]
    exact fun h => hne (hγ h)
  rw [hunion]
  refine .union (isCompact_range γ₁.continuous).isClosed (isCompact_range γ₂.continuous).isClosed
    (isAcyclic_compl_range_arc M hpt γ₁ hγ₁) (isAcyclic_compl_range_arc M hpt γ₂ hγ₂) ?_
  rw [hinter]
  refine .union isClosed_singleton isClosed_singleton (hpt _) (hpt _) ?_
  rw [hdisj]
  exact .empty

end Circle

end SingularHomology


/-- The cube `[0, 1]^m`, as a subset of `ℝ^m`, is the product of `m` unit intervals. -/
def unitInterval.iccPiHomeomorph (m : ℕ) : ↥(Icc (0 : Fin m → ℝ) 1) ≃ₜ (Fin m → I) where
  toFun f i := ⟨f.1 i, f.2.1 i, f.2.2 i⟩
  invFun g := ⟨fun i => (g i).1, fun i => (g i).2.1, fun i => (g i).2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    continuous_pi fun i => ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)).subtype_mk _

/-- The closed unit ball of a real normed space of finite dimension `m` is homeomorphic to the
cube `[0, 1]^m`. -/
theorem Metric.nonempty_homeomorph_closedBall_cube (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {m : ℕ} (hm : finrank ℝ F = m) :
    Nonempty (↥(closedBall (0 : F) 1) ≃ₜ (Fin m → I)) := by
  have L : F ≃L[ℝ] (Fin m → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [hm])
  have hsc : Convex ℝ (L '' closedBall (0 : F) 1) :=
    (convex_closedBall (0 : F) 1).is_linear_image L.isLinear
  have hscomp : IsCompact (L '' closedBall (0 : F) 1) :=
    (isCompact_closedBall (0 : F) 1).image L.continuous
  have hsne : (interior (L '' closedBall (0 : F) 1)).Nonempty :=
    ⟨L 0, interior_maximal (image_mono ball_subset_closedBall)
      (L.toHomeomorph.isOpenMap _ isOpen_ball) ⟨0, mem_ball_self one_pos, rfl⟩⟩
  have htne : (interior (Icc (0 : Fin m → ℝ) 1)).Nonempty := by
    refine ⟨fun _ => 1 / 2, ?_⟩
    rw [← pi_univ_Icc, interior_pi_set finite_univ]
    intro i _
    change (1 / 2 : ℝ) ∈ interior (Icc (0 : ℝ) 1)
    rw [interior_Icc]
    constructor <;> norm_num
  obtain ⟨g, -, hg, -⟩ := exists_homeomorph_image_eq hsc hsne
    (NormedSpace.isVonNBounded_of_isBounded _ hscomp.isBounded) (convex_Icc (0 : Fin m → ℝ) 1) htne
    (NormedSpace.isVonNBounded_of_isBounded _ (isBounded_Icc 0 1))
  rw [hscomp.isClosed.closure_eq, isClosed_Icc.closure_eq, ← image_comp] at hg
  exact ⟨((L.toHomeomorph.trans g).image (closedBall (0 : F) 1)).trans
    ((Homeomorph.setCongr hg).trans (unitInterval.iccPiHomeomorph m))⟩

namespace Metric


section Hemisphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pythagoras for a vector orthogonal to a unit vector `v` and a multiple of `v`. -/
theorem norm_add_smul_sq_of_mem_orthogonal {v : E} (hv : ‖v‖ = 1) {y : E}
    (hy : y ∈ (ℝ ∙ v)ᗮ) (c : ℝ) : ‖y + c • v‖ ^ 2 = ‖y‖ ^ 2 + c ^ 2 := by
  have h0 : ⟪y, v⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.1 hy
  rw [norm_add_sq_real, inner_smul_right, h0, norm_smul, hv, Real.norm_eq_abs, mul_one, sq_abs]
  ring

/-- The hemisphere map: a point `y` of the closed unit ball of the hyperplane orthogonal to a
unit vector `v` goes to the point `y + s √(1 - ‖y‖²) v` of the unit sphere, where `s` is a sign.
For `s = 1` the image is the closed hemisphere around `v`, for `s = -1` the opposite one. -/
noncomputable def hemisphereMap {v : E} (hv : ‖v‖ = 1) {s : ℝ} (hs : s ^ 2 = 1) :
    C(↥(closedBall (0 : ↥(ℝ ∙ v)ᗮ) 1), sphere (0 : E) 1) where
  toFun y := ⟨(y.1 : E) + (s * √(1 - ‖y.1‖ ^ 2)) • v, by
    have hy : ‖y.1‖ ≤ 1 := mem_closedBall_zero_iff.1 y.2
    have h1 : 0 ≤ 1 - ‖y.1‖ ^ 2 := sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) hy)
    have h2 := norm_add_smul_sq_of_mem_orthogonal hv y.1.2 (s * √(1 - ‖y.1‖ ^ 2))
    rw [mul_pow, hs, one_mul, Real.sq_sqrt h1, Submodule.coe_norm, add_sub_cancel] at h2
    rw [mem_sphere_zero_iff_norm]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

/-- The height of a point of a hemisphere over the equatorial hyperplane. -/
theorem inner_hemisphereMap {v : E} (hv : ‖v‖ = 1) {s : ℝ} (hs : s ^ 2 = 1)
    (y : ↥(closedBall (0 : ↥(ℝ ∙ v)ᗮ) 1)) :
    ⟪v, (hemisphereMap hv hs y : E)⟫_ℝ = s * √(1 - ‖y.1‖ ^ 2) := by
  have h0 : ⟪v, (y.1 : E)⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.1.2
  change ⟪v, (y.1 : E) + (s * √(1 - ‖y.1‖ ^ 2)) • v⟫_ℝ = _
  rw [inner_add_right, h0, inner_smul_right, real_inner_self_eq_norm_sq, hv]
  ring

/-- The hemisphere maps are injective. -/
theorem hemisphereMap_injective {v : E} (hv : ‖v‖ = 1) {s : ℝ} (hs : s ^ 2 = 1) :
    Function.Injective (hemisphereMap hv hs) := by
  intro y y' h
  have h1 := inner_hemisphereMap hv hs y
  rw [h, inner_hemisphereMap hv hs y'] at h1
  have h2 : (y.1 : E) + (s * √(1 - ‖y.1‖ ^ 2)) • v
      = (y'.1 : E) + (s * √(1 - ‖y'.1‖ ^ 2)) • v := congrArg Subtype.val h
  rw [← h1] at h2
  exact Subtype.ext (Subtype.ext (add_right_cancel h2))

/-- The inclusion of the unit sphere of the hyperplane orthogonal to a vector `v` into the unit
sphere of the whole space: the equator. -/
def equatorMap (v : E) : C(sphere (0 : ↥(ℝ ∙ v)ᗮ) 1, sphere (0 : E) 1) where
  toFun y := ⟨(y.1 : E), by
    rw [mem_sphere_zero_iff_norm, ← Submodule.coe_norm]
    exact mem_sphere_zero_iff_norm.1 y.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

/-- The equator map is injective. -/
theorem equatorMap_injective (v : E) : Function.Injective (equatorMap v) := by
  intro y y' h
  have h' : (equatorMap v y : E) = (equatorMap v y' : E) := congrArg Subtype.val h
  exact Subtype.ext (Subtype.ext h')

/-- The two closed hemispheres cover the sphere. -/
theorem range_hemisphereMap_union {v : E} (hv : ‖v‖ = 1) :
    range (hemisphereMap hv (one_pow 2)) ∪ range (hemisphereMap hv (s := -1) (by norm_num))
      = univ := by
  refine eq_univ_of_forall fun x => ?_
  have hx : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  have hmem : (x : E) - ⟪v, (x : E)⟫_ℝ • v ∈ (ℝ ∙ v)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hv]
    ring
  have hpyth := norm_add_smul_sq_of_mem_orthogonal hv hmem ⟪v, (x : E)⟫_ℝ
  rw [sub_add_cancel, hx, one_pow] at hpyth
  have hle : ‖(⟨(x : E) - ⟪v, (x : E)⟫_ℝ • v, hmem⟩ : ↥(ℝ ∙ v)ᗮ)‖ ≤ 1 := by
    rw [Submodule.coe_norm]
    refine (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    nlinarith [sq_nonneg ⟪v, (x : E)⟫_ℝ]
  have hsqrt : √(1 - ‖(x : E) - ⟪v, (x : E)⟫_ℝ • v‖ ^ 2) = |⟪v, (x : E)⟫_ℝ| := by
    rw [← Real.sqrt_sq_eq_abs]
    congr 1
    linarith
  rcases le_total 0 ⟪v, (x : E)⟫_ℝ with h | h
  · refine Or.inl ⟨⟨⟨_, hmem⟩, mem_closedBall_zero_iff.2 hle⟩, Subtype.ext ?_⟩
    change (x : E) - ⟪v, (x : E)⟫_ℝ • v
      + (1 * √(1 - ‖(⟨(x : E) - ⟪v, (x : E)⟫_ℝ • v, hmem⟩ : ↥(ℝ ∙ v)ᗮ)‖ ^ 2)) • v = x
    rw [Submodule.coe_norm, hsqrt, abs_of_nonneg h, one_mul, sub_add_cancel]
  · refine Or.inr ⟨⟨⟨_, hmem⟩, mem_closedBall_zero_iff.2 hle⟩, Subtype.ext ?_⟩
    change (x : E) - ⟪v, (x : E)⟫_ℝ • v
      + (-1 * √(1 - ‖(⟨(x : E) - ⟪v, (x : E)⟫_ℝ • v, hmem⟩ : ↥(ℝ ∙ v)ᗮ)‖ ^ 2)) • v = x
    rw [Submodule.coe_norm, hsqrt, abs_of_nonpos h, neg_one_mul, neg_neg, sub_add_cancel]

/-- The two closed hemispheres meet in the equator. -/
theorem range_hemisphereMap_inter {v : E} (hv : ‖v‖ = 1) :
    range (hemisphereMap hv (one_pow 2)) ∩ range (hemisphereMap hv (s := -1) (by norm_num))
      = range (equatorMap v) := by
  ext x
  constructor
  · rintro ⟨⟨y, rfl⟩, ⟨y', hy'⟩⟩
    have h1 := inner_hemisphereMap hv (s := -1) (by norm_num) y'
    rw [hy', inner_hemisphereMap hv (one_pow 2) y] at h1
    have h2 : √(1 - ‖y.1‖ ^ 2) = 0 := by
      have := Real.sqrt_nonneg (1 - ‖y.1‖ ^ 2)
      have := Real.sqrt_nonneg (1 - ‖y'.1‖ ^ 2)
      linarith
    have h3 : (hemisphereMap hv (one_pow 2) y : E) = (y.1 : E) := by
      change (y.1 : E) + (1 * √(1 - ‖y.1‖ ^ 2)) • v = _
      rw [h2, mul_zero, zero_smul, add_zero]
    have h4 : ‖y.1‖ = 1 := by
      rw [Submodule.coe_norm, ← h3]
      exact mem_sphere_zero_iff_norm.1 (hemisphereMap hv (one_pow 2) y).2
    exact ⟨⟨y.1, mem_sphere_zero_iff_norm.2 h4⟩, Subtype.ext h3.symm⟩
  · rintro ⟨y, rfl⟩
    have hy : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
    have key : ∀ {s : ℝ} (hs : s ^ 2 = 1),
        hemisphereMap hv hs ⟨y.1, mem_closedBall_zero_iff.2 hy.le⟩ = equatorMap v y := by
      intro s hs
      refine Subtype.ext ?_
      change (y.1 : E) + (s * √(1 - ‖y.1‖ ^ 2)) • v = (y.1 : E)
      rw [hy, one_pow, sub_self, Real.sqrt_zero, mul_zero, zero_smul, add_zero]
    exact ⟨⟨_, key _⟩, ⟨_, key _⟩⟩

end Hemisphere

end Metric

namespace SingularHomology

section EmbeddedSphere

variable {R : Type v} [Ring R] (M : ModuleCat.{max w t} R) [Nontrivial M]
variable {S : Type w} [TopologicalSpace S] [T2Space S]

/-- **Embedded spheres.**  In a Hausdorff space in which the complement of every point is acyclic,
for coefficients in a non-zero module, the image of an injective continuous map from the unit
sphere of a real inner product space of dimension `m` is obtained from the empty set by `m`
suspensions: it is the union of the images of two closed hemispheres, which are cells, and these
meet in the image of the equator. -/
theorem isSphereLike_range_sphere (hpt : ∀ x : S, IsAcyclic M ({x}ᶜ : Set S)) (m : ℕ) :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      finrank ℝ E = m → ∀ γ : C(sphere (0 : E) 1, S), Function.Injective γ →
        IsSphereLike M m (range γ) := by
  induction m with
  | zero =>
    intro E _ _ _ hE γ _
    have : Subsingleton E := finrank_zero_iff.1 hE
    have : IsEmpty (sphere (0 : E) 1) :=
      ⟨fun x => by
        have h := mem_sphere_zero_iff_norm.1 x.2
        rw [Subsingleton.elim (x : E) 0, norm_zero] at h
        exact zero_ne_one h⟩
    rw [range_eq_empty]
    exact .empty
  | succ m ih =>
    intro E _ _ _ hE γ hγ
    have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) ((Nat.succ_pos _).trans_eq hE.symm)
    obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
    have hv0 : v ≠ 0 := fun h => by simp [h] at hv
    have : Fact (finrank ℝ E = m + 1) := ⟨hE⟩
    have hF : finrank ℝ ↥(ℝ ∙ v)ᗮ = m := Submodule.finrank_orthogonal_span_singleton hv0
    obtain ⟨e⟩ := nonempty_homeomorph_closedBall_cube ↥(ℝ ∙ v)ᗮ hF
    have : CompactSpace ↥(closedBall (0 : ↥(ℝ ∙ v)ᗮ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    have hr₁ : range (γ.comp (hemisphereMap hv (one_pow 2)))
        = γ '' range (hemisphereMap hv (one_pow 2)) := range_comp γ _
    have hr₂ : range (γ.comp (hemisphereMap hv (s := -1) (by norm_num)))
        = γ '' range (hemisphereMap hv (s := -1) (by norm_num)) := range_comp γ _
    have hunion : range γ = range (γ.comp (hemisphereMap hv (one_pow 2)))
        ∪ range (γ.comp (hemisphereMap hv (s := -1) (by norm_num))) := by
      rw [hr₁, hr₂, ← image_union, range_hemisphereMap_union hv, image_univ]
    have hinter : range (γ.comp (hemisphereMap hv (one_pow 2)))
        ∩ range (γ.comp (hemisphereMap hv (s := -1) (by norm_num)))
          = range (γ.comp (equatorMap v)) := by
      rw [hr₁, hr₂, ← image_inter hγ, range_hemisphereMap_inter hv]
      exact (range_comp γ _).symm
    rw [hunion]
    refine .union (isCompact_range (ContinuousMap.continuous _)).isClosed
      (isCompact_range (ContinuousMap.continuous _)).isClosed
      (isAcyclic_compl_range_of_homeomorph_cube M hpt e _
        (hγ.comp (hemisphereMap_injective hv _)))
      (isAcyclic_compl_range_of_homeomorph_cube M hpt e _
        (hγ.comp (hemisphereMap_injective hv _))) ?_
    rw [hinter]
    exact ih hF _ (hγ.comp (equatorMap_injective v))

end EmbeddedSphere

end SingularHomology


end
