/-
Families of locally presentable linear categories over the zero ring are symmetric monoidal.
-/
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.FactorizationHomology.ZeroAlgebra
import Canon.Lemmas.InfinityCat.VertexExtension
import Canon.Lemmas.PrOperad.Cells
import Canon.Lemmas.PrOperad.ZeroRingFill

/-!
# The symmetric monoidal ∞-category over the zero ring

Over the zero ring the fibres of `PrTensor.PrOp k` over pointed finite sets are contractible.

* `PrTensor.PrOp.extendsFromVertices_fibre`: maps into a fibre extend from the vertices;
* `PrTensor.PrOp.isSymmetricMonoidal_proj_zeroRing`: `PrOp k` is symmetric monoidal.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat SSet MonoidalCategory CartesianMonoidalCategory
open FactorizationHomology.Bridge

noncomputable section

namespace PrTensor.PrOp

variable {k : Type w} [CommRing k] [Subsingleton k]

/-- A monomorphism is injective in each degree. -/
theorem injective_app {K L : SSet.{w + 2}} (i : K ⟶ L) [Mono i] (d : SimplexCategoryᵒᵖ) :
    Function.Injective (i.app d) :=
  (CategoryTheory.mono_iff_injective _).1 inferInstance

/-- Maps into a fibre extend from the vertices. -/
theorem extendsFromVertices_fibre (n : ℕ) :
    ExtendsFromVertices ((fibre (proj.{w} k) (NFin.pt n) : SSet.{w + 2})) := by
  intro K L i _ hi σ
  obtain ⟨F, hF, hτ⟩ := exists_lift i hi (injective_app i _)
    (σ ≫ (fibre (proj.{w} k) (NFin.pt n)).ι) (SSet.const (NFin.pt n))
    (by rw [Category.assoc, fibre_ι_comp, comp_const, comp_const])
  refine ⟨Subcomplex.lift F (range_le_fibre _ _ _ hτ), ?_⟩
  rw [← cancel_mono (fibre (proj.{w} k) (NFin.pt n)).ι, Category.assoc, Subcomplex.lift_ι, hF]

omit [Subsingleton k] in
/-- The families of zero categories lie over the pointed finite sets. -/
theorem zeroFam_mem_fibre (n : ℕ) :
    (zeroNerve k).app _ (NFin.pt n) ∈ (fibre (proj.{w} k) (NFin.pt n)).obj (op ⦋0⦌) :=
  (vertex_mem_fibre_iff _ _ _).2 (proj_app_ofNerve_app _)

/-- The start of the map of the standard edge that classifies an edge. -/
theorem edgeOfSimplex_src {S : SSet.{w + 2}} (e : S _⦋1⦌) :
    (SSet.yonedaEquiv.symm e).app _ (SSet.stdSimplex.obj₀Equiv.symm 0) = S.δ 1 e :=
  congrArg (fun g => S.map g e) (congrArg Quiver.Hom.op
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => by fin_cases l; rfl))))

/-- The end of the map of the standard edge that classifies an edge. -/
theorem edgeOfSimplex_tgt {S : SSet.{w + 2}} (e : S _⦋1⦌) :
    (SSet.yonedaEquiv.symm e).app _ (SSet.stdSimplex.obj₀Equiv.symm 1) = S.δ 0 e :=
  congrArg (fun g => S.map g e) (congrArg Quiver.Hom.op
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => by fin_cases l; rfl))))

/-- Over the zero ring `PrOp k` is a symmetric monoidal ∞-category. -/
theorem isSymmetricMonoidal_proj_zeroRing : IsSymmetricMonoidal (proj.{w} k) where
  isCoCartesianFibration := by
    refine ⟨innerFibration_proj, fun x f hf => ?_⟩
    let G : ComposableArrows FinPtd.{w + 2} 1 := f
    have h₀ : FinPtd.of.{w + 2} (family x).1 = G.obj 0 :=
      (congrArg (fun H : ComposableArrows FinPtd.{w + 2} 0 => H.obj 0)
        (hf.trans (proj_app_vertex x))).symm
    let α : FinPtd.of.{w + 2} (family x).1 ⟶ G.obj 1 := eqToHom h₀ ≫ G.map' 0 1
    obtain ⟨g, hg⟩ := Fam.exists_hom (family x) (zeroFam k (G.obj 1).card) α
    refine ⟨edge g, (δ_one_edge g).trans (vertex_family x), (proj_app_edge g).trans ?_,
      isCoCartesianEdge_proj _⟩
    refine ComposableArrows.ext₁ h₀ rfl ?_
    change (Fam.Hom.index g : FinPtd.of.{w + 2} (family x).1 ⟶ G.obj 1) = eqToHom h₀ ≫ G.map' 0 1 ≫ 𝟙 (G.obj 1)
    exact hg.trans (congrArg (eqToHom h₀ ≫ ·) (Category.comp_id (G.map' 0 1)).symm)
  segal n := by
    let z₁ : (fibre (proj.{w} k) (NFin.pt 1) : SSet.{w + 2}) _⦋0⦌ := ⟨_, zeroFam_mem_fibre 1⟩
    refine ⟨fun _ => SSet.const z₁, fun i => ?_, (extendsFromVertices_fibre n).isEquivalence
      (ExtendsFromVertices.pi _ fun _ => extendsFromVertices_fibre 1)
      ⟨_, zeroFam_mem_fibre n⟩ _⟩
    let X : SSet.{w + 2} := fibre (proj.{w} k) (NFin.pt n)
    have := ExtendsFromVertices.mono_ends X
    have hσ := ExtendsFromVertices.pair_comp_eq (proj k) (fibre (proj.{w} k) (NFin.pt n)).ι
      (SSet.const z₁.1) (SSet.yonedaEquiv.symm (NFin.rho.{w + 2} n i).edge)
      ((fibre_ι_comp (proj k) (NFin.pt n)).trans (congrArg SSet.const ?_))
      ((const_comp (g := proj k) z₁.1).trans (congrArg SSet.const ?_))
    rotate_left
    · exact ((edgeOfSimplex_src _).trans (NFin.rho.{w + 2} n i).src_eq).symm
    · exact (show (proj k).app _ z₁.1 = NFin.pt 1 from proj_app_ofNerve_app _).trans
        ((NFin.rho.{w + 2} n i).tgt_eq.symm.trans (edgeOfSimplex_tgt _).symm)
    obtain ⟨h, hh, hp⟩ := exists_lift (ExtendsFromVertices.ends X)
      (ExtendsFromVertices.bijective_ends X) (injective_app _ _)
      (ExtendsFromVertices.pair (fibre (proj.{w} k) (NFin.pt n)).ι (SSet.const z₁.1))
      (snd X Δ[1] ≫ SSet.yonedaEquiv.symm (NFin.rho.{w + 2} n i).edge) hσ
    refine ⟨h, ⟨hp, fun _ => isCoCartesianEdge_proj _⟩, ?_, ?_⟩
    · rw [ExtendsFromVertices.ι₀_eq, Category.assoc, hh]
      rfl
    · rw [ExtendsFromVertices.ι₁_eq, Category.assoc, hh, const_comp]
      rfl

end PrTensor.PrOp

end
