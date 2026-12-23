import Canon.Bridge.Proofs.DerivedGeometry.ReducedPoints.SliceClasses
import Canon.Bridge.Proofs.DerivedGeometry.ReducedPoints.ThickeningCones
import Canon.Bridge.Proofs.InfinityCat.LeftBaseChange.SliceBaseChange
import Canon.InfinityCat.Collage.Proofs.SliceLift
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.InfinityCat.KanExtensions.NerveCofinal

/-!
# The indices of the slices of the resolutions are cofinal

Let `S` be a dg algebra and `A` the reduced quotient of `π₀ S`. For a reduced algebra of finite
type `R` over `A`, the base change of the slice of the resolutions over `S` to the algebras with a
map from `R` to their reductions is the cone space of the points of `S` with the given reduction,
so it is weakly contractible. Hence the map of the slice to the reduced algebras of finite type
over `A` is cofinal.

## Main results

* `ReducedPoints.isCofinal_sliceToIndex`
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory SSet
open DerivedGeometry InfinityCat SatakeTheory.RankOne.InfinityCat CommDGAlgCat CoherentNerve.Collage

noncomputable section

namespace SatakeTheory.RankOne.SSet

/-- The source of a monomorphism is weakly contractible when its image is. -/
theorem isContractible_range_of_mono {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f]
    (h : IsContractible X) : IsContractible (Subcomplex.range f : SSet.{u}) := by
  have : IsIso (Subcomplex.toRange f) := isIso_of_mono_of_epi _
  have h₁ : HigherCat.IsWeakEquivalence (inv (Subcomplex.toRange f)) :=
    HigherCat.isWeakEquivalence_of_homotopyInverse _ (Subcomplex.toRange f)
      (congrArg _ (IsIso.inv_hom_id _)) (congrArg _ (IsIso.hom_inv_id _))
  refine (Ulift.isWeakEquivalence_iff_higherCat _).2 ?_
  rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _)
    (inv (Subcomplex.toRange f) ≫ stdSimplex.isTerminalObj₀.from _)]
  exact h₁.comp ((Ulift.isWeakEquivalence_iff_higherCat _).1 h)

end SatakeTheory.RankOne.SSet

namespace SatakeTheory.RankOne.ReducedPoints

open _root_.ReducedPoints

variable {k : Type u} [CommRing k] [Algebra ℚ k]

instance faithful_toAlgebras (A : CommAlgCat.{u} k) : (toAlgebras A).Faithful where
  map_injective {_ _} _ _ h := ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (congrArg (fun q => q.hom) h))

omit [Algebra ℚ k] in
/-- A map of algebras over `A` that is an identity of algebras has equal ends. -/
theorem eq_of_toAlgebras_map_eq_eqToHom {A : CommAlgCat.{u} k} {a b : AlgebrasOver A} (f : a ⟶ b)
    (h : (toAlgebras A).obj a = (toAlgebras A).obj b)
    (hf : (toAlgebras A).map f = eqToHom h) : a = b := by
  have key : ∀ {p q : Over A} (g : p ⟶ q) (e : p.left = q.left), g.left = eqToHom e → p = q := by
    rintro ⟨l, ⟨⟨⟩⟩, p⟩ ⟨l', ⟨⟨⟩⟩, q⟩ g (rfl : l = l') hg
    have hw := Over.w g
    rw [hg] at hw
    obtain rfl : q = p := (Category.id_comp q).symm.trans hw
    rfl
  refine ObjectProperty.FullSubcategory.ext (key f.hom (congrArg (fun c => c.obj) h) ?_)
  refine (congrArg (fun q => q.hom) hf).trans ?_
  exact eqToHom_map (ObjectProperty.ι _) h

variable (Z : (semifreeAlgebras k).Obj) (R : Index (sliceTarget (algebraVertexOf Z)))

/-- The map of `H₀` of `Z` on the point to the reduced quotient. -/
abbrev sliceClass : ((tensorForms Z.1).obj (op ⦋0⦌)).zeroHomology →ₐ[k]
    sliceTarget (algebraVertexOf Z) :=
  classTarget Z (targetHom Z)

/-- The algebras of finite type under `R`. -/
abbrev underAlgebras : UnderIndex R ⥤ RanContractible.Algebras k :=
  StructuredArrow.proj R (toIndex _) ⋙ toAlgebras _

/-- The points with given reduction, as maps from the resolutions. -/
def pointInclusion (a : UnderIndex R) :
    (underPointSpace (sliceClass Z) R).obj (op a) ⟶
      sHom ((underAlgebras Z R ⋙ RanContractible.resolution k).obj a) Z :=
  (pointComponents (sliceClass Z) _ (pointClass (AlgHom.id k _) ((underIndexForget R).obj a))).ι

theorem pointInclusion_naturality {a b : UnderIndex R} (f : a ⟶ b) (d : SimplexCategoryᵒᵖ)
    (m : ((underPointSpace (sliceClass Z) R).obj (op b)).obj d) :
    (pointInclusion Z R a).app d (((underPointSpace (sliceClass Z) R).map f.op).app d m) =
      (sHomComp _ _ _).app d (CoherentNerve.constSimplex
        ((underAlgebras Z R ⋙ RanContractible.resolution k).map f) d,
        (pointInclusion Z R b).app d m) :=
  rfl

theorem mono_pointInclusion (a : UnderIndex R) : Mono (pointInclusion Z R a) :=
  inferInstanceAs (Mono (pointComponents _ _ _).ι)

theorem mem_range_pointInclusion (a : UnderIndex R) {d : SimplexCategoryᵒᵖ}
    (p : (sHom ((underAlgebras Z R ⋙ RanContractible.resolution k).obj a) Z).obj d) :
    p ∈ Set.range ((pointInclusion Z R a).app d) ↔
      ∀ θ : d ⟶ op ⦋0⦌, (sliceClass Z).comp ((toZeroHomology _).comp
        (zeroCyclesMap (mapsUnderFormsEquiv _ Z.1 d p ≫ (tensorForms Z.1).map θ))) =
          pointClass (AlgHom.id k _) ((underIndexForget R).obj a) :=
  ⟨by rintro ⟨m, rfl⟩; exact m.2, fun h => ⟨⟨p, h⟩, rfl⟩⟩

/-- Whether a map is a point with given reduction is decided at its vertices. -/
theorem mem_range_pointInclusion_of_vertices (a : UnderIndex R) (d : SimplexCategoryᵒᵖ)
    (p : (sHom ((underAlgebras Z R ⋙ RanContractible.resolution k).obj a) Z).obj d)
    (h : ∀ i : Fin (d.unop.len + 1), (sHom _ Z).map
      (SimplexCategory.const ⦋0⦌ d.unop i).op p ∈ Set.range ((pointInclusion Z R a).app _)) :
    p ∈ Set.range ((pointInclusion Z R a).app d) := by
  refine (mem_range_pointInclusion Z R a p).2 fun θ => ?_
  have e : θ = (SimplexCategory.const ⦋0⦌ d.unop (θ.unop.toOrderHom 0)).op :=
    Quiver.Hom.unop_inj (SimplexCategory.eq_const_of_zero θ.unop)
  have h' := (mem_range_pointInclusion Z R a _).1 (h (θ.unop.toOrderHom 0)) (𝟙 _)
  rw [← e] at h'
  refine Eq.trans ?_ h'
  exact congrArg (fun g => (sliceClass Z).comp ((toZeroHomology _).comp (zeroCyclesMap g)))
    ((congrArg (_ ≫ ·) ((tensorForms Z.1).map_id _)).trans
      ((Category.comp_id _).trans (mapsUnderFormsEquiv_map θ p))).symm

/-- The vertices of the cone space are those of the slice at which the lift is the projection. -/
theorem coneVertices_pointInclusion :
    coneVertices (underAlgebras Z R ⋙ RanContractible.resolution k) Z (pointInclusion Z R) =
      SSet.sliceVertices.{u, u + 1} (algebraVertexOf Z) (RanContractible.resolutionPoints k)
        (toAlgebras _) (StructuredArrow.proj R (toIndex _)) (sliceToOver (algebraVertexOf Z)) := by
  refine Set.ext fun p => ?_
  obtain ⟨e, φ, rfl⟩ := exists_sliceVertex
    (underAlgebras Z R ⋙ RanContractible.resolution k) Z p
  let l : (resolutionSlice (algebraVertexOf Z)) _⦋0⦌ :=
    (SSet.toFatSlice.{u, u + 1} (algebraVertexOf Z) (RanContractible.resolutionPoints k)
      (toAlgebras _) (StructuredArrow.proj R (toIndex _))).app _
      (sliceVertex (underAlgebras Z R ⋙ RanContractible.resolution k) Z e φ)
  have hl : slicePoint (algebraVertexOf Z) l =
      ((RanContractible.resolutionPiZeroIso k).inv.app ((underAlgebras Z R).obj e) ≫
        (RanContractible.semifreePiZero k).map φ ≫ targetHom Z :) :=
    slicePoint_of_edge l φ (by
      let r : (overVertex (algebraVertexOf Z)) _⦋0⦌ :=
        (sliceVertex (underAlgebras Z R ⋙ RanContractible.resolution k) Z e φ).1.2
      refine Eq.trans ?_ (slimCocone_app_vertex (algebraVertexOf Z) r)
      have hr : (((altSliceOver (SSet.yonedaEquiv.symm (algebraVertexOf Z))).σ 0
            ((altSliceOver.ofSlim (algebraVertexOf Z)).app (op ⦋0⦌) r),
          SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) :
          (altSliceOver (SSet.yonedaEquiv.symm (algebraVertexOf Z)) ⊗ Δ[1]) _⦋1⦌) =
          (altSliceOver.ofSlim (algebraVertexOf Z) ▷ Δ[1]).app (op ⦋1⦌)
            (((overVertex (algebraVertexOf Z)).σ 0 r,
              SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) :
              (overVertex (algebraVertexOf Z) ⊗ Δ[1]) _⦋1⦌) :=
        Prod.ext (σ_naturality_apply (altSliceOver.ofSlim (algebraVertexOf Z)) (n := 0) 0 r).symm
          rfl
      exact congrArg ((altSliceOver.cocone (algebraVertexOf Z)).app _) hr)
  refine (mem_coneVertices_iff _ _ _ e φ).trans ?_
  refine (mem_range_pointInclusion Z R e _).trans ?_
  refine Iff.trans ?_ (Iff.of_eq (congrArg (fun z => z = nerveEquiv.symm e.right)
    (sliceToOver_app_zero (algebraVertexOf Z) l))).symm
  refine Iff.trans ?_ nerveEquiv.symm.injective.eq_iff.symm
  constructor
  · intro h
    have h₁ : slicePoint (algebraVertexOf Z) l = e.right.obj.hom :=
      hl.trans ((slicePoint_eq_iff (targetHom Z) φ e.right.obj.hom).2 (by
        have h₀ := h (𝟙 _)
        rw [CategoryTheory.Functor.map_id, Category.comp_id] at h₀
        exact h₀))
    exact ObjectProperty.FullSubcategory.ext (congrArg Over.mk h₁)
  · intro h θ
    obtain rfl : θ = 𝟙 _ := Quiver.Hom.unop_inj (SimplexCategory.hom_zero_zero _)
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    have h₁ : slicePoint (algebraVertexOf Z) l = e.right.obj.hom :=
      eq_of_heq (congr_arg_heq (fun B : AlgebrasOver _ => B.obj.hom) h)
    exact (slicePoint_eq_iff (targetHom Z) φ e.right.obj.hom).1 (hl.symm.trans h₁)

variable [IsNoetherianRing k]

/-- **The base change of the slice to the algebras under an index is weakly contractible.** -/
theorem isContractible_baseChange_sliceToOver :
    IsContractible (baseChange.complex (nerveMap (StructuredArrow.proj R (toIndex _)))
      (sliceToOver (algebraVertexOf Z)) : SSet.{u + 1}) := by
  have := quasicategory_dgAlgebra k
  refine SSet.isContractible_baseChange_of_isContractible_sliceVertices.{u, u + 1}
    (algebraVertexOf Z) (RanContractible.resolutionPoints k)
    (StructuredArrow.proj R (toIndex _)) (sliceToOver (algebraVertexOf Z))
    (sliceToOver_comp_toAlgebras _) eq_of_toAlgebras_map_eq_eqToHom ?_
  rw [← coneVertices_pointInclusion]
  have hm := mono_pointInclusion Z R
  have := mono_coneToBaseChange (underAlgebras Z R ⋙ RanContractible.resolution k) Z
    (pointInclusion Z R) (pointInclusion_naturality Z R) hm
  have h := SSet.isContractible_range_of_mono
    (coneToBaseChange (underAlgebras Z R ⋙ RanContractible.resolution k) Z
      (pointInclusion Z R) (pointInclusion_naturality Z R))
    (isContractible_coneSpace_pointSpace (sliceClass Z)
      (isNilpotent_of_classTarget_eq_zero Z _ (isNilpotent_of_targetHom_eq_zero Z))
      (surjective_classTarget Z _ (surjective_targetHom Z)) R)
  rw [range_coneToBaseChange _ _ _ (pointInclusion_naturality Z R) hm
    (mem_range_pointInclusion_of_vertices Z R)] at h
  exact h

omit Z R in
/-- **The indices of a slice of the resolutions are cofinal.** -/
theorem isCofinal_sliceToIndex (S : (DGAlgebra k) _⦋0⦌) :
    InfinityCat.IsCofinal (sliceToIndex S) := by
  obtain ⟨Z, rfl⟩ : ∃ Z, S = algebraVertexOf Z := ⟨_, CoherentNerve.eq_ofNerve_zero S⟩
  refine (Export.isCofinal_iff_o _).2 ?_
  exact KanExtensions.isCofinal_comp_nerveMap_of_isContractible_structuredArrow.{u, u + 1}
    (classIndexIso _) (sliceToOver (algebraVertexOf Z))
    (fun R => isContractible_baseChange_sliceToOver Z R)

end SatakeTheory.RankOne.ReducedPoints

end
