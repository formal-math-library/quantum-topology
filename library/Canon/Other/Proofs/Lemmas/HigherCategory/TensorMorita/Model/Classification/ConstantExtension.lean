import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.InjectivelyFibrantLines
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.PrismSimplex
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.ConstantVertices

/-!
# Maps into vertices from diagrams constant along the simplices

A natural family of maps from Kan complexes, constant along the simplices, into an injectively
fibrant diagram of simplicial spaces extends along the constant maps to the powers by the
simplices, so gives a natural map into the vertices. This is a weak equivalence at the indices at
which the family is one.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

universe u

namespace Canon

/-- The constant maps are natural in the shape. -/
theorem constantFamilyMaps_pre {A B : SSet.{u}} (g : A ⟶ B) (K : SSet.{u}) :
    constantFamilyMaps B K ≫ (MonoidalClosed.pre g).app K = constantFamilyMaps A K := by
  rw [curry_pre_app, CartesianMonoidalCategory.whiskerRight_snd]

/-- The constant maps are natural in the target. -/
theorem constantFamilyMaps_map {K K' : SSet.{u}} (φ : K ⟶ K') (A : SSet.{u}) :
    constantFamilyMaps A K ≫ (ihom A).map φ = φ ≫ constantFamilyMaps A K' := by
  rw [← curry_natural_right, ← curry_natural_left, CartesianMonoidalCategory.whiskerLeft_snd]

/-- Maps out of a point are the values. -/
instance isIso_constantFamilyMaps_point (K : SSet.{u}) :
    IsIso (constantFamilyMaps (Δ[0] : SSet.{u}) K) := by
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  refine ⟨evalVertex pt K, ?_, uncurry_injective ?_⟩
  · exact constantFamilyMaps_evalVertex pt K
  · rw [uncurry_natural_left, uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd,
      uncurry_id_eq_ev, evalVertex, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
      Category.comp_id, SSet.comp_const]
    rw [show lift (SSet.const (X := (Δ[0] : SSet.{u}) ⊗ (ihom (Δ[0] : SSet.{u})).obj K) pt)
        (snd _ _) = 𝟙 _ from CartesianMonoidalCategory.hom_ext _ _
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)]
    exact Category.id_comp _

/-- In a Kan complex the constant maps out of a simplex are a weak equivalence. -/
theorem isWeakEquivalence_constantFamilyMaps {K : SSet.{u}} (hK : SSet.KanComplex K) (m : ℕ) :
    IsWeakEquivalence (constantFamilyMaps (Δ[m] : SSet.{u}) K) := by
  let x₀ : (Δ[0] : SSet.{u}) ⟶ Δ[m] :=
    SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin (m + 1)))
  have : IsSplitMono x₀ := IsSplitMono.mk' ⟨SSet.stdSimplex.isTerminalObj₀.from _,
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hx : IsWeakEquivalence x₀ := by
    refine (IsWeakEquivalence.comp_iff_left (isWeakEquivalence_from_stdSimplex m)).1 ?_
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (x₀ ≫ _) (𝟙 _)]
    exact IsWeakEquivalence.id _
  refine (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_rlp
    (rlp_monomorphisms_pre_app_of_isWeakEquivalence x₀ hx hK))).1 ?_
  rw [constantFamilyMaps_pre]
  exact .of_isIso _

namespace SimplicialSpace

/-- The powers by the simplices, functorially. -/
noncomputable def simplexPowersFunctor : SSet.{u} ⥤ SimplicialSpace.{u} where
  obj K := simplexPowers K
  map φ :=
    { app := fun p ↦ (ihom (SSet.stdSimplex.obj p.unop)).map φ
      naturality := fun _ _ g ↦ ((MonoidalClosed.pre (SSet.stdSimplex.map
          g.unop)).naturality φ).symm }
  map_id K := NatTrans.ext (funext fun _ ↦ (ihom _).map_id K)
  map_comp φ ψ := NatTrans.ext (funext fun _ ↦ (ihom _).map_comp φ ψ)

end SimplicialSpace

namespace SimplicialSpace

variable {J : Type} [SmallCategory J] {X : J ⥤ SSet.{u}} {M : J ⥤ SimplicialSpace.{u}}

/-- The vertices of simplicial spaces, functorially. -/
abbrev verticesFunctor : SimplicialSpace.{u} ⥤ SSet.{u} :=
  (Functor.whiskeringRight SimplexCategoryᵒᵖ SSet.{u} (Type u)).obj
    ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌))

/-- A natural map out of the powers by the simplices read on vertices. -/
noncomputable def vertexValues (h : X ⋙ simplexPowersFunctor ⟶ M) : X ⟶ M ⋙ verticesFunctor where
  app k := constantVertexMap (h.app k)
  naturality k k' g := by
    refine SSet.hom_ext fun p ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
    let u := (SSet.yonedaEquiv (X := X.obj k) (n := p.unop)).symm σ
    change ((h.app k').app p).app (op ⦋0⦌) (ihomVertex
        ((SSet.yonedaEquiv (n := p.unop)).symm ((X.map g).app p σ))) =
      ((M.map g).app p).app (op ⦋0⦌) (((h.app k).app p).app (op ⦋0⦌) (ihomVertex u))
    have e : ihomVertex ((SSet.yonedaEquiv (n := p.unop)).symm ((X.map g).app p σ)) =
        ((ihom (SSet.stdSimplex.obj p.unop)).map (X.map g)).app _ (ihomVertex u) := by
      rw [ihomVertex, ihomVertex, ← SSet.yonedaEquiv_comp, ← curry_natural_right, Category.assoc,
        SSet.yonedaEquiv_symm_comp]
    rw [e]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (h.naturality g) p)
      (op ⦋0⦌)) (ihomVertex u)

/-- The values at vertices are those on the constant powers. -/
theorem vertexValues_app_zero (h : X ⋙ simplexPowersFunctor ⟶ M) (k : J) (x : (X.obj k) _⦋0⦌) :
    ((vertexValues h).app k).app (op ⦋0⦌) x =
      (constantFamilyMaps (Δ[0] : SSet.{u}) _ ≫ (h.app k).app (op ⦋0⦌)).app (op ⦋0⦌) x := by
  refine congrArg (((h.app k).app (op ⦋0⦌)).app (op ⦋0⦌)) ?_
  change ihomVertex (SSet.yonedaEquiv.symm x) = (constantFamilyMaps (Δ[0] : SSet.{u}) _).app _ x
  rw [ihomVertex, SSet.stdSimplex.isTerminalObj₀.hom_ext (fst _ (Δ[0] : SSet.{u})) (snd _ _),
    ← CartesianMonoidalCategory.whiskerLeft_snd, curry_natural_left, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply]

/-- Values at vertices are natural in both diagrams. -/
theorem vertexValues_naturality {X' : J ⥤ SSet.{u}} {M' : J ⥤ SimplicialSpace.{u}}
    {h : X ⋙ simplexPowersFunctor ⟶ M} {h' : X' ⋙ simplexPowersFunctor ⟶ M'} {F : X ⟶ X'}
    {G : M ⟶ M'} (e : h ≫ G = Functor.whiskerRight F simplexPowersFunctor ≫ h') :
    vertexValues h ≫ Functor.whiskerRight G verticesFunctor = F ≫ vertexValues h' := by
  refine NatTrans.ext (funext fun k ↦ SSet.hom_ext fun p ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_)
  change ((G.app k).app p).app (op ⦋0⦌) (((h.app k).app p).app (op ⦋0⦌)
      (ihomVertex (SSet.yonedaEquiv.symm σ))) =
    ((h'.app k).app p).app (op ⦋0⦌)
      (ihomVertex ((SSet.yonedaEquiv (n := p.unop)).symm ((F.app k).app p σ)))
  rw [← SSet.yonedaEquiv_symm_comp σ (F.app k), ihomVertex, ihomVertex, ← Category.assoc,
    curry_natural_right, SSet.yonedaEquiv_comp]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app (NatTrans.congr_app e k) p) (op ⦋0⦌))
    (ihomVertex (SSet.yonedaEquiv.symm σ))

/-- A diagram, constant along the simplices, carried to its powers by the simplices. -/
private noncomputable def constantPowers (X : J ⥤ SSet.{u}) :
    CategoryTheory.Prod.snd SimplexCategoryᵒᵖ J ⋙ X ⟶
      Functor.uncurry.obj (X ⋙ simplexPowersFunctor).flip where
  app q := constantFamilyMaps (SSet.stdSimplex.obj q.1.unop) _
  naturality q r f := by
    change X.map f.2 ≫ constantFamilyMaps _ _ = constantFamilyMaps _ _ ≫
      (MonoidalClosed.pre (SSet.stdSimplex.map f.1.unop)).app _ ≫ (ihom _).map (X.map f.2)
    rw [← Category.assoc (constantFamilyMaps _ _), constantFamilyMaps_pre, constantFamilyMaps_map]

private theorem exists_extension (hX : ∀ k, SSet.KanComplex (X.obj k))
    (hM : IsInjectivelyFibrant (Functor.uncurry.obj M.flip))
    (δ : CategoryTheory.Prod.snd SimplexCategoryᵒᵖ J ⋙ X ⟶ Functor.uncurry.obj M.flip) :
    ∃ h : Functor.uncurry.obj (X ⋙ simplexPowersFunctor).flip ⟶ Functor.uncurry.obj M.flip,
      constantPowers X ≫ h = δ := by
  have hm : Mono (constantPowers X) := by
    have : ∀ q, Mono ((constantPowers X).app q) := fun q ↦ by
      let pt : (SSet.stdSimplex.{u}.obj q.1.unop) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
      have : IsSplitMono ((constantPowers X).app q) :=
        IsSplitMono.mk' ⟨evalVertex pt _, constantFamilyMaps_evalVertex pt _⟩
      infer_instance
    exact NatTrans.mono_of_mono_app _
  exact hM _ hm (fun q ↦ isWeakEquivalence_constantFamilyMaps (hX q.2) q.1.unop.len) _

/-- A diagram of Kan complexes mapping, constantly along the simplices, into an injectively fibrant
diagram of simplicial spaces maps naturally into their vertices, by weak equivalences where it
does. -/
theorem exists_map_vertices (hX : ∀ k, SSet.KanComplex (X.obj k))
    (hM : IsInjectivelyFibrant (Functor.uncurry.obj M.flip))
    (δ : CategoryTheory.Prod.snd SimplexCategoryᵒᵖ J ⋙ X ⟶ Functor.uncurry.obj M.flip) :
    ∃ ζ : X ⟶ M ⋙ verticesFunctor,
      (∀ (k : J) (x : (X.obj k) _⦋0⦌),
        (ζ.app k).app (op ⦋0⦌) x = (δ.app (op ⦋0⦌, k)).app (op ⦋0⦌) x) ∧
      ∀ k, (∀ p, IsWeakEquivalence (δ.app (p, k))) → IsWeakEquivalence (ζ.app k) := by
  obtain ⟨h, hh⟩ := exists_extension hX hM δ
  let line : ∀ k, simplexPowers (X.obj k) ⟶ M.obj k := fun k ↦
    { app := fun p ↦ h.app (p, k)
      naturality := fun p p' g ↦ by
        have := h.naturality (X := (p, k)) (Y := (p', k)) (Prod.mkHom g (𝟙 k))
        have e : (Functor.uncurry.obj M.flip).map
            (X := (p, k)) (Y := (p', k)) (Prod.mkHom g (𝟙 k)) = (M.obj k).map g := by
          simp
        have e' : (Functor.uncurry.obj (X ⋙ simplexPowersFunctor).flip).map
            (X := (p, k)) (Y := (p', k)) (Prod.mkHom g (𝟙 k)) =
              (simplexPowers (X.obj k)).map g := by
          simp; rfl
        rw [e, e'] at this
        exact this }
  let h' : X ⋙ simplexPowersFunctor ⟶ M :=
    { app := line
      naturality := fun k k' g ↦ NatTrans.ext (funext fun p ↦ by
        have := h.naturality (X := (p, k)) (Y := (p, k')) (Prod.mkHom (𝟙 p) g)
        simp only [Functor.uncurry_obj_map, Functor.flip_obj_map,
          CategoryTheory.Functor.map_id, Category.id_comp, NatTrans.id_app] at this
        exact this) }
  refine ⟨vertexValues h', fun k x ↦ ?_, fun k hk ↦ ?_⟩
  · refine (vertexValues_app_zero h' k x).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hh (op ⦋0⦌, k))
      (op ⦋0⦌)) x
  · have := hX k
    have hk' : (M.obj k).IsDiscretelyFibrant := fun _ _ c hc ↦
      haveI := hc
      haveI := mono_discreteSpaceMap c
      mapSpace.fibration_precomp _ (hM.flip_obj k)
    refine isWeakEquivalence_constantVertexMap _ hk' fun p ↦ ?_
    refine (IsWeakEquivalence.comp_iff_right
      (isWeakEquivalence_constantFamilyMaps (hX k) p.unop.len)).1 ?_
    change IsWeakEquivalence ((constantPowers X).app (p, k) ≫ h.app (p, k))
    rw [← NatTrans.comp_app, hh]
    exact hk p

end SimplicialSpace

end Canon
