import Canon.Other.Proofs.HigherCategory.Bordism.OrdinaryFieldTheory
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomotopyCategoryProduct

/-!
# Sums of images of pairs

In `h₁` of a symmetric monoidal Segal space the comparison of a pair at `⟨2⟩` with its fold
commutes with morphisms between lifts of pairs, in particular with the images of edges at `⟨2⟩`
and with paths of objects there.

## Main results

* `Canon.GammaSpace.imageSumIso_naturality`.
* `Canon.GammaSpace.imageSumIso_imageEdge`, `Canon.GammaSpace.imageSumIso_edge`.
* `Canon.GammaSpace.μ_map_imageSumIso`: functoriality in the target.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace Canon

-- tensor products are those of the monoidal category, rather than of its bare operations
attribute [local instance high] MonoidalCategory.toMonoidalCategoryStruct

/-- A commuting square of tensor products stays commutative when its corners are renamed along
equalities. -/
theorem tensorHom_eqToHom_naturality {C : Type*} [Category C] [MonoidalCategory C]
    {x x' y y' z z' X X' Y Y' Z Z' : C} (hx : x = X) (hy : y = Y) (hz : z = Z) (hx' : x' = X')
    (hy' : y' = Y') (hz' : z' = Z') (u : X ⟶ X') (w : Y ⟶ Y') (t : Z ⟶ Z') (S : X ⊗ Y ≅ Z)
    (S' : X' ⊗ Y' ≅ Z') (h : (u ⊗ₘ w) ≫ S'.hom = S.hom ≫ t) :
    ((eqToHom hx ≫ u ≫ eqToHom hx'.symm) ⊗ₘ (eqToHom hy ≫ w ≫ eqToHom hy'.symm)) ≫
        (MonoidalCategory.tensorIso (eqToIso hx') (eqToIso hy') ≪≫ S' ≪≫ eqToIso hz'.symm).hom =
      (MonoidalCategory.tensorIso (eqToIso hx) (eqToIso hy) ≪≫ S ≪≫ eqToIso hz.symm).hom ≫
        eqToHom hz ≫ t ≫ eqToHom hz'.symm := by
  subst hx hy hz hx' hy' hz'
  simpa using h

namespace SimplicialSpace.HomotopyCategory

variable {X Y Z : SimplicialSpace} {hX : X.IsSegalSpace} {hY : Y.IsSegalSpace}
  {hZ : Z.IsSegalSpace}

/-- A map sends the class of the image of an edge to that of its image under the composite. -/
theorem map_imageEdge_eq (F : X ⟶ Y) (G : Y ⟶ Z) (σ : (X _⦋1⦌) _⦋0⦌) :
    (map (hX := hY) (hY := hZ) G).map (imageEdge hY F σ) = imageEdge hZ (F ≫ G) σ := by
  refine congrArg SSet.π₀.mk (VertexFibreSimplex.ext rfl (funext fun i ↦ ?_))
  refine (Category.assoc _ _ _).trans (congrArg (CartesianMonoidalCategory.fst _ _ ≫ ·) ?_)
  rw [SSet.const_comp]
  fin_cases i <;> rfl

/-- The classes of images of edges with the same image agree, their ends being identified. -/
theorem imageEdge_congr {W : SimplicialSpace} (F : X ⟶ Y) (F' : W ⟶ Y) (σ : (X _⦋1⦌) _⦋0⦌)
    (σ' : (W _⦋1⦌) _⦋0⦌) (h : (F.app (op ⦋1⦌)).app _ σ = (F'.app (op ⦋1⦌)).app _ σ')
    (h₀ : (⟨(F.app (op ⦋0⦌)).app _ ((X.vertexMap ⦋1⦌ 0).app _ σ)⟩ : HomotopyCategory Y hY) =
      ⟨(F'.app (op ⦋0⦌)).app _ ((W.vertexMap ⦋1⦌ 0).app _ σ')⟩)
    (h₁ : (⟨(F.app (op ⦋0⦌)).app _ ((X.vertexMap ⦋1⦌ 1).app _ σ)⟩ : HomotopyCategory Y hY) =
      ⟨(F'.app (op ⦋0⦌)).app _ ((W.vertexMap ⦋1⦌ 1).app _ σ')⟩) :
    imageEdge hY F σ = eqToHom h₀ ≫ imageEdge hY F' σ' ≫ eqToHom h₁.symm := by
  have key : ∀ (s s' : (Y _⦋1⦌) _⦋0⦌) (_ : s = s') (x y x' y' : HomotopyCategory Y hY)
      (hx : x = x') (hy : y = y') (k : ∀ i, ![x.pt, y.pt] i =
        (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app _ s)
      (k' : ∀ i, ![x'.pt, y'.pt] i = (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app _ s'),
      (show x ⟶ y from SSet.π₀.mk (vertexFibre.ofSimplex s k)) =
        eqToHom hx ≫ (show x' ⟶ y' from SSet.π₀.mk (vertexFibre.ofSimplex s' k')) ≫
          eqToHom hy.symm := by
    intro s s' e x y x' y' hx hy k k'
    subst e hx hy
    simp
  exact key _ _ h _ _ _ _ h₀ h₁ _ _

/-- The isomorphism of a path of objects maps to that of the image path. -/
theorem map_isoOfEdge_hom (G : Y ⟶ Z) {x y : (Y _⦋0⦌) _⦋0⦌} (e : SSet.Edge y x) :
    (map (hX := hY) (hY := hZ) G).map (isoOfEdge e).hom =
      (isoOfEdge (e.map (G.app (op ⦋0⦌)))).hom := by
  refine congrArg SSet.π₀.mk (VertexFibreSimplex.ext ?_ (funext fun i ↦ ?_))
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (G.naturality (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) _) x
  · refine (Category.assoc _ _ _).trans (congrArg (CartesianMonoidalCategory.snd _ _ ≫ ·) ?_)
    refine (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm ?_)
    fin_cases i
    · exact congrArg SSet.Edge.edge (SSet.Edge.map_id x (G.app (op ⦋0⦌)))
    · rfl

/-- Paths with the same edge give the same isomorphism, their ends being identified. -/
theorem isoOfEdge_congr {x y x' y' : (Y _⦋0⦌) _⦋0⦌} (e : SSet.Edge y x) (e' : SSet.Edge y' x')
    (h : e.edge = e'.edge) (hx : (⟨x⟩ : HomotopyCategory Y hY) = ⟨x'⟩)
    (hy : (⟨y⟩ : HomotopyCategory Y hY) = ⟨y'⟩) :
    (isoOfEdge e).hom = eqToHom hx ≫ (isoOfEdge e').hom ≫ eqToHom hy.symm := by
  obtain rfl : x = x' := congrArg HomotopyCategory.pt hx
  obtain rfl : y = y' := congrArg HomotopyCategory.pt hy
  obtain rfl : e = e' := SSet.Edge.ext h
  simp

end SimplicialSpace.HomotopyCategory

namespace GammaSpace

open SimplicialSpace.HomotopyCategory (imageEdge)

variable {A B : GammaSpace.{0} 1} {hB : B.IsSymmetricMonoidalNFoldSegalSpace} (f : A ⟶ B)
  {v v' : ((A.segalSpaces.obj (SegalGamma.mk 2)) _⦋0⦌) _⦋0⦌}

/-- The image in `h₁` of a part of a point at `⟨2⟩`. -/
abbrev imagePart (a : SegalGamma.mk 2 ⟶ SegalGamma.mk 1)
    (v : ((A.segalSpaces.obj (SegalGamma.mk 2)) _⦋0⦌) _⦋0⦌) : B.HomotopyCategory hB :=
  ⟨(((segalSpacesMap f).app (SegalGamma.mk 1)).app (op ⦋0⦌)).app (op ⦋0⦌)
    (((A.segalSpaces.map a).app (op ⦋0⦌)).app (op ⦋0⦌) v)⟩

/-- The image of a point at `⟨2⟩`, as an object of `h₁` of that level. -/
abbrev imageLevel (v : ((A.segalSpaces.obj (SegalGamma.mk 2)) _⦋0⦌) _⦋0⦌) :
    (B.homotopyGammaCategory hB).Level 2 :=
  ⟨(((segalSpacesMap f).app (SegalGamma.mk 2)).app (op ⦋0⦌)).app (op ⦋0⦌) v⟩

theorem imagePart_eq (a : SegalGamma.mk 2 ⟶ SegalGamma.mk 1)
    (v : ((A.segalSpaces.obj (SegalGamma.mk 2)) _⦋0⦌) _⦋0⦌) :
    imagePart (hB := hB) f a v = ((B.homotopyGammaCategory hB).pr a).obj (imageLevel f v) :=
  congrArg SimplicialSpace.HomotopyCategory.mk (ConcreteCategory.congr_hom (NatTrans.congr_app
    (NatTrans.congr_app ((segalSpacesMap f).naturality a) (op ⦋0⦌)) (op ⦋0⦌)) v)

/-- The image of a part of a morphism between pairs. -/
noncomputable abbrev imagePartHom (g : imageLevel (hB := hB) f v ⟶ imageLevel f v')
    (a : SegalGamma.mk 2 ⟶ SegalGamma.mk 1) :
    imagePart (hB := hB) f a v ⟶ imagePart f a v' :=
  eqToHom (imagePart_eq f a v) ≫ ((B.homotopyGammaCategory hB).pr a).map g ≫
    eqToHom (imagePart_eq f a v').symm

/-- The comparison of a pair with its fold commutes with morphisms of pairs. -/
theorem imageSumIso_naturality (g : imageLevel (hB := hB) f v ⟶ imageLevel f v') :
    (imagePartHom f g (SegalGamma.proj 2 0) ⊗ₘ imagePartHom f g (SegalGamma.proj 2 1)) ≫
        (imageSumIso f v').hom =
      (imageSumIso f v).hom ≫ imagePartHom f g (SegalGamma.sumMap 2) := by
  have h := GammaCategory.sumIso_naturality (P := B.homotopyGammaCategory hB)
    SegalGamma.isSum_two g
  change (((B.homotopyGammaCategory hB).pr (SegalGamma.proj 2 0)).map g ⊗ₘ
      ((B.homotopyGammaCategory hB).pr (SegalGamma.proj 2 1)).map g) ≫ _ = _ at h
  exact tensorHom_eqToHom_naturality (imagePart_eq f _ v) (imagePart_eq f _ v) (imagePart_eq f _ v)
    (imagePart_eq f _ v') (imagePart_eq f _ v') (imagePart_eq f _ v') _ _ _ _ _ h

/-- A map of targets carries the comparison of a pair with its fold to that of the composite. -/
theorem μ_map_imageSumIso {C : GammaSpace.{0} 1} {hC : C.IsSymmetricMonoidalNFoldSegalSpace}
    (g : B ⟶ C) (v : ((A.segalSpaces.obj (SegalGamma.mk 2)) _⦋0⦌) _⦋0⦌) :
    Functor.LaxMonoidal.μ (homotopyMap (hA := hB) (hB := hC) g) _ _ ≫
        (homotopyMap (hA := hB) (hB := hC) g).map (imageSumIso f v).hom =
      (imageSumIso (hB := hC) (f ≫ g) v).hom := by
  let τ := homotopyGammaMap (hA := hB) (hB := hC) g
  let Φ := homotopyMap (hA := hB) (hB := hC) g
  let W : (B.homotopyGammaCategory hB).Level 2 := imageLevel f v
  let W' : (C.homotopyGammaCategory hC).Level 2 := imageLevel (f ≫ g) v
  have h := GammaCategory.mapTensorIso_eq τ SegalGamma.isSum_two W
  have key : ∀ {x y z : B.HomotopyCategory hB} {x' y' z' : C.HomotopyCategory hC}
      (hx : x = ((B.homotopyGammaCategory hB).pr (SegalGamma.proj 2 0)).obj W)
      (hy : y = ((B.homotopyGammaCategory hB).pr (SegalGamma.proj 2 1)).obj W)
      (hz : z = ((B.homotopyGammaCategory hB).pr (SegalGamma.sumMap 2)).obj W)
      (ex : x' = Φ.obj x) (ey : y' = Φ.obj y) (ez : z' = Φ.obj z)
      (hx' : x' = ((C.homotopyGammaCategory hC).pr (SegalGamma.proj 2 0)).obj W')
      (hy' : y' = ((C.homotopyGammaCategory hC).pr (SegalGamma.proj 2 1)).obj W')
      (hz' : z' = ((C.homotopyGammaCategory hC).pr (SegalGamma.sumMap 2)).obj W'),
      (eqToHom ex ⊗ₘ eqToHom ey) ≫ Functor.LaxMonoidal.μ Φ x y ≫
          Φ.map (MonoidalCategory.tensorIso (eqToIso hx) (eqToIso hy) ≪≫
            GammaCategory.sumIso SegalGamma.isSum_two W ≪≫ eqToIso hz.symm).hom ≫
          eqToHom ez.symm =
        (MonoidalCategory.tensorIso (eqToIso hx') (eqToIso hy') ≪≫
          GammaCategory.sumIso SegalGamma.isSum_two W' ≪≫ eqToIso hz'.symm).hom := by
    rintro x y z x' y' z' rfl rfl rfl rfl rfl rfl hx' hy' hz'
    simp only [eqToHom_refl, eqToIso_refl, Iso.trans_hom, MonoidalCategory.tensorIso_hom,
      Iso.refl_hom, MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id,
      eqToIso.hom]
    exact h.trans rfl
  have k := key (imagePart_eq f _ v) (imagePart_eq f _ v) (imagePart_eq f _ v) rfl rfl rfl
    (imagePart_eq (f ≫ g) _ v) (imagePart_eq (f ≫ g) _ v) (imagePart_eq (f ≫ g) _ v)
  simp only [eqToHom_refl, MonoidalCategory.id_tensorHom_id, Category.id_comp,
    Category.comp_id] at k
  exact k

theorem imagePart_vertexMap (a : SegalGamma.mk 2 ⟶ SegalGamma.mk 1)
    (σ : ((A.segalSpaces.obj (SegalGamma.mk 2)) _⦋1⦌) _⦋0⦌) (i : Fin 2) :
    imagePart (hB := hB) f a (((A.segalSpaces.obj (SegalGamma.mk 2)).vertexMap ⦋1⦌ i).app _ σ) =
      ⟨(((segalSpacesMap f).app (SegalGamma.mk 1)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (((A.segalSpaces.obj (SegalGamma.mk 1)).vertexMap ⦋1⦌ i).app _
          (((A.segalSpaces.map a).app (op ⦋1⦌)).app _ σ))⟩ :=
  congrArg (fun p ↦ (SimplicialSpace.HomotopyCategory.mk
    ((((segalSpacesMap f).app (SegalGamma.mk 1)).app (op ⦋0⦌)).app (op ⦋0⦌) p) :
      B.HomotopyCategory hB)) (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((A.segalSpaces.map a).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) _) σ)

/-- The part of the image of an edge at `⟨2⟩` is the image of its part. -/
theorem imagePartHom_imageEdge (a : SegalGamma.mk 2 ⟶ SegalGamma.mk 1)
    (σ : ((A.segalSpaces.obj (SegalGamma.mk 2)) _⦋1⦌) _⦋0⦌) :
    imagePartHom (hB := hB) f (imageEdge (hB.isSegalSpace_segalSpaces (SegalGamma.mk 2))
        ((segalSpacesMap f).app (SegalGamma.mk 2)) σ) a =
      eqToHom (imagePart_vertexMap f a σ 0) ≫
        imageEdge (hB.isSegalSpace_segalSpaces (SegalGamma.mk 1))
          ((segalSpacesMap f).app (SegalGamma.mk 1))
          (((A.segalSpaces.map a).app (op ⦋1⦌)).app _ σ) ≫
        eqToHom (imagePart_vertexMap f a σ 1).symm := by
  have h₁ := SimplicialSpace.HomotopyCategory.map_imageEdge_eq
    (hY := hB.isSegalSpace_segalSpaces (SegalGamma.mk 2))
    (hZ := hB.isSegalSpace_segalSpaces (SegalGamma.mk 1))
    ((segalSpacesMap f).app (SegalGamma.mk 2)) (B.segalSpaces.map a) σ
  have h₂ := SimplicialSpace.HomotopyCategory.imageEdge_congr
    (hY := hB.isSegalSpace_segalSpaces (SegalGamma.mk 1))
    ((segalSpacesMap f).app (SegalGamma.mk 2) ≫ B.segalSpaces.map a)
    ((segalSpacesMap f).app (SegalGamma.mk 1)) σ
    (((A.segalSpaces.map a).app (op ⦋1⦌)).app _ σ)
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (NatTrans.congr_app ((segalSpacesMap f).naturality a) (op ⦋1⦌)) (op ⦋0⦌)) σ).symm
    ((imagePart_eq f a _).symm.trans (imagePart_vertexMap (hB := hB) f a σ 0))
    ((imagePart_eq f a _).symm.trans (imagePart_vertexMap (hB := hB) f a σ 1))
  change _ ≫ (SimplicialSpace.HomotopyCategory.map (B.segalSpaces.map a)).map _ ≫ _ = _
  rw [h₁, h₂]
  have key : ∀ {C : Type} [Category.{0} C] {x₁ x₂ x₃ y₁ y₂ y₃ : C} (p : x₁ = x₂) (q : x₂ = x₃)
      (u : x₃ ⟶ y₁) (r : y₁ = y₂) (s : y₂ = y₃),
      eqToHom p ≫ (eqToHom q ≫ u ≫ eqToHom r) ≫ eqToHom s =
        eqToHom (p.trans q) ≫ u ≫ eqToHom (r.trans s) := by
    intros; subst_vars; simp
  exact key _ _ _ _ _

/-- The comparison of a pair with its fold commutes with the images of edges at `⟨2⟩`. -/
theorem imageSumIso_imageEdge (σ : ((A.segalSpaces.obj (SegalGamma.mk 2)) _⦋1⦌) _⦋0⦌) :
    let E := fun a : SegalGamma.mk 2 ⟶ SegalGamma.mk 1 ↦
      eqToHom (imagePart_vertexMap (hB := hB) f a σ 0) ≫
        imageEdge (hB.isSegalSpace_segalSpaces (SegalGamma.mk 1))
          ((segalSpacesMap f).app (SegalGamma.mk 1))
          (((A.segalSpaces.map a).app (op ⦋1⦌)).app _ σ) ≫
        eqToHom (imagePart_vertexMap (hB := hB) f a σ 1).symm
    (E (SegalGamma.proj 2 0) ⊗ₘ E (SegalGamma.proj 2 1)) ≫
        (imageSumIso f (((A.segalSpaces.obj (SegalGamma.mk 2)).vertexMap ⦋1⦌ 1).app _ σ)).hom =
      (imageSumIso f (((A.segalSpaces.obj (SegalGamma.mk 2)).vertexMap ⦋1⦌ 0).app _ σ)).hom ≫
        E (SegalGamma.sumMap 2) := by
  intro E
  have h := imageSumIso_naturality (hB := hB) f
    (imageEdge (hB.isSegalSpace_segalSpaces (SegalGamma.mk 2))
      ((segalSpacesMap f).app (SegalGamma.mk 2)) σ)
  simpa only [imagePartHom_imageEdge] using h

/-- The morphism of a part given by a path of pairs. -/
noncomputable abbrev imagePartPath (e : SSet.Edge v' v)
    (a : SegalGamma.mk 2 ⟶ SegalGamma.mk 1) : imagePart (hB := hB) f a v ⟶ imagePart f a v' :=
  (SimplicialSpace.HomotopyCategory.isoOfEdge
    ((e.map ((A.segalSpaces.map a).app (op ⦋0⦌))).map
      (((segalSpacesMap f).app (SegalGamma.mk 1)).app (op ⦋0⦌)))).hom

/-- The comparison of a pair with its fold commutes with paths of pairs. -/
theorem imageSumIso_edge (e : SSet.Edge v' v) :
    let E := imagePartPath (hB := hB) f e
    (E (SegalGamma.proj 2 0) ⊗ₘ E (SegalGamma.proj 2 1)) ≫ (imageSumIso f v').hom =
      (imageSumIso f v).hom ≫ E (SegalGamma.sumMap 2) := by
  intro E
  let g : imageLevel (hB := hB) f v ⟶ imageLevel f v' :=
    (SimplicialSpace.HomotopyCategory.isoOfEdge
      (e.map (((segalSpacesMap f).app (SegalGamma.mk 2)).app (op ⦋0⦌)))).hom
  have hg : ∀ a, imagePartHom f g a = E a := fun a ↦ by
    have h₁ := SimplicialSpace.HomotopyCategory.map_isoOfEdge_hom
      (hY := hB.isSegalSpace_segalSpaces (SegalGamma.mk 2))
      (hZ := hB.isSegalSpace_segalSpaces (SegalGamma.mk 1)) (B.segalSpaces.map a)
      (e.map (((segalSpacesMap f).app (SegalGamma.mk 2)).app (op ⦋0⦌)))
    change _ ≫ (SimplicialSpace.HomotopyCategory.map (B.segalSpaces.map a)).map g ≫ _ = _
    rw [show g = (SimplicialSpace.HomotopyCategory.isoOfEdge _).hom from rfl, h₁]
    refine (SimplicialSpace.HomotopyCategory.isoOfEdge_congr _ _ ?_
      (imagePart_eq f a v) (imagePart_eq f a v')).symm
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (NatTrans.congr_app ((segalSpacesMap f).naturality a) (op ⦋0⦌)) _) e.edge
  have h := imageSumIso_naturality f g
  simpa only [hg] using h

end GammaSpace

end Canon
