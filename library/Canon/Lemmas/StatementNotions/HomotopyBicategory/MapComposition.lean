/-
Homotopy 2-categories of composites of maps of Segal spaces.
-/
import Canon.CategoryTheory.Bicategory.Transformation
import Canon.StatementNotions.HomotopyBicategoryMap

/-!
# The homotopy 2-category is a functor

The pseudofunctor of homotopy 2-categories of a composite of maps of n-fold Segal spaces is the
composite of their pseudofunctors, and that of an identity is the identity.

## Main results

* `StatementNotions.DiagramMap.compIso_comp`: the comparison of composites at a composite.
* `StatementNotions.homotopyBicategoryMap_comp`, `homotopyBicategoryMap_id`.
-/

universe v u w v' u' w' v'' u'' w''

open CategoryTheory CategoryTheory.Prod Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace

namespace StatementNotions

open CobordismLurie CobordismLurie.LabelledSimplex CobordismLurie.IsSegalDiagram

/-- Isomorphisms that agree up to equalities of their ends are equal. -/
theorem iso_heq_of_hom {C : Type u} [Category.{v} C] {A A' B B' : C} {e : A ≅ B} {e' : A' ≅ B'}
    (hA : A = A') (hB : B = B') (h : e.hom ≫ eqToHom hB = eqToHom hA ≫ e'.hom) : e ≍ e' := by
  subst hA hB
  exact heq_of_eq (Iso.ext (by simpa using h))

namespace DiagramMap

variable {O : Type w} {O' : Type w'} {O'' : Type w''} {P : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{v, u}}
  {Q : (LabelledSimplex O')ᵒᵖ ⥤ Cat.{v', u'}} {R : (LabelledSimplex O'')ᵒᵖ ⥤ Cat.{v'', u''}}
  {r : O → O'} {r' : O' → O''} {θ : DiagramMap P Q r} {θ' : DiagramMap Q R r'}
  {Θ : DiagramMap P R fun a => r' (r a)}

/-- The comparison of composites at a composite of two maps of diagrams. -/
theorem compIso_comp (H : ∀ {N : ℕ} {x : Fin (N + 1) → O} {y : Fin (N + 1) → O'}
      {z : Fin (N + 1) → O''} (h : ∀ i, r (x i) = y i) (h' : ∀ i, r' (y i) = z i)
      (h'' : ∀ i, r' (r (x i)) = z i), Θ.app h'' = θ.app h ⋙ θ'.app h')
    (hP : IsSegalDiagram P) (hQ : IsSegalDiagram Q) (hR : IsSegalDiagram R) {a b c : O}
    (x : level P (pair a b)) (y : level P (pair b c)) :
    let κ := fun p q : O => eqToIso (H (image_pair r p q) (image_pair r' (r p) (r q))
      (image_pair (fun a => r' (r a)) p q))
    (hR.compFunctor _ _ _).map ((κ a b).hom.app x ×ₘ (κ b c).hom.app y) ≫
        (θ'.compIso hQ hR ((θ.edge a b).obj x) ((θ.edge b c).obj y)).hom ≫
          (θ'.edge _ _).map (θ.compIso hP hQ x y).hom =
      (Θ.compIso hP hR x y).hom ≫ (κ a c).hom.app _ := by
  intro κ
  obtain ⟨W, jx, jy, -⟩ := θ.exists_compIso_fold hP hQ x y
  let K := eqToIso (H (image_triple r a b c) (image_triple r' (r a) (r b) (r c))
    (image_triple (fun a => r' (r a)) a b c))
  have key : ∀ {p q : O} (e : pair p q ⟶ triple a b c) (e' : pair (r p) (r q) ⟶ triple _ _ _)
      (e'' : pair (r' (r p)) (r' (r q)) ⟶ triple _ _ _) (h : e.1 = e'.1) (h' : e'.1 = e''.1)
      (h'' : e.1 = e''.1) {V : level P (pair p q)} (f : V ⟶ (pr P e).obj W),
      (κ p q).hom.app V ≫
          (θ'.edge _ _).map ((θ.edge _ _).map f ≫
            (θ.edgeIso (image_triple r a b c) e e' h W).hom) ≫
            (θ'.edgeIso (image_triple r' _ _ _) e' e'' h' _).hom =
        ((Θ.edge _ _).map f ≫
          (Θ.edgeIso (image_triple (fun a => r' (r a)) a b c) e e'' h'' W).hom) ≫
          (pr R e'').map (K.hom.app W) := by
    intro p q e e' e'' h h' h'' V f
    have n := (κ p q).hom.naturality f
    dsimp only [Functor.comp_map] at n
    rw [Functor.map_comp_assoc, ← reassoc_of% n]
    simp [κ, K, edgeIso, commIso, eqToHom_app, eqToHom_map]
  let s := selfTriangle a b c
  let s' := selfTriangle (r a) (r b) (r c)
  let s'' := selfTriangle (r' (r a)) (r' (r b)) (r' (r c))
  have hf : IsIso (hP.fold s jx.hom jy.hom) := inferInstance
  rw [← cancel_mono ((θ'.edge _ _).map ((θ.edge a c).map (hP.fold s jx.hom jy.hom) ≫
    (θ.edgeIso (image_triple r a b c) _ (edge₀₂ _ _ _) rfl W).hom) ≫
      (θ'.edgeIso (image_triple r' _ _ _) _ (edge₀₂ _ _ _) rfl _).hom)]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, θ.compIso_fold (image_triple r a b c) hP hQ s s' rfl rfl rfl,
    θ'.compIso_fold (image_triple r' _ _ _) hQ hR s' s'' rfl rfl rfl, hR.map_comp_fold]
  refine (congrArg₂ (hR.fold s'') (key _ _ _ rfl rfl rfl jx.hom)
    (key _ _ _ rfl rfl rfl jy.hom)).trans ((hR.fold_comp_map _ _ _ _).symm.trans ?_)
  rw [← Θ.compIso_fold (image_triple (fun a => r' (r a)) a b c) hP hR s s'' rfl rfl rfl
    jx.hom jy.hom, Category.assoc]
  exact congrArg (_ ≫ ·) (key _ _ _ rfl rfl rfl (hP.fold s jx.hom jy.hom)).symm

/-- The comparison of composites at a composite of two maps of diagrams, as an inverse. -/
theorem compIso_symm_heq (H : ∀ {N : ℕ} {x : Fin (N + 1) → O} {y : Fin (N + 1) → O'}
      {z : Fin (N + 1) → O''} (h : ∀ i, r (x i) = y i) (h' : ∀ i, r' (y i) = z i)
      (h'' : ∀ i, r' (r (x i)) = z i), Θ.app h'' = θ.app h ⋙ θ'.app h')
    (hP : IsSegalDiagram P) (hQ : IsSegalDiagram Q) (hR : IsSegalDiagram R) {a b c : O}
    (x : level P (pair a b)) (y : level P (pair b c)) :
    (Θ.compIso hP hR x y).symm ≍ (θ'.edge _ _).mapIso (θ.compIso hP hQ x y).symm ≪≫
      (θ'.compIso hQ hR ((θ.edge a b).obj x) ((θ.edge b c).obj y)).symm := by
  have hκ := fun p q : O => H (image_pair r p q) (image_pair r' (r p) (r q))
      (image_pair (fun a => r' (r a)) p q)
  have h := compIso_comp H hP hQ hR x y
  have e : ∀ {X X' : level R (pair (r' (r a)) (r' (r b)))} {Y Y' : level R (pair _ (r' (r c)))}
      (h₁ : X = X') (h₂ : Y = Y'), (hR.compFunctor _ _ _).map (eqToHom h₁ ×ₘ eqToHom h₂) =
        eqToHom (congrArg₂ (fun p q => (hR.compFunctor _ _ _).obj (p, q)) h₁ h₂) := by
    intro X X' Y Y' h₁ h₂
    subst h₁ h₂
    exact (hR.compFunctor _ _ _).map_id _
  simp only [eqToIso.hom, eqToHom_app, e] at h
  refine iso_heq_of_hom (Functor.congr_obj (hκ a c) _) (congrArg₂ (fun p q =>
    (hR.compFunctor _ _ _).obj (p, q)) (Functor.congr_obj (hκ a b) x)
    (Functor.congr_obj (hκ b c) y)) ?_
  rw [← cancel_epi (Θ.compIso hP hR x y).hom]
  simp only [Iso.symm_hom, Iso.hom_inv_id_assoc, Iso.trans_hom, Functor.mapIso_hom]
  rw [← reassoc_of% h]
  simp

end DiagramMap

open Bicategory

/-- Pseudofunctors with the same objects, functors on hom categories and comparisons are equal. -/
theorem pseudofunctor_ext_mapFunctor {B : Type u} [Bicategory.{w, v} B] {C : Type u'}
    [Bicategory.{w', v'} C] {F G : B ⥤ᵖ C} (h : F.obj = G.obj)
    (hm : ∀ a b, F.mapFunctor a b ≍ G.mapFunctor a b) (hi : ∀ a, F.mapId a ≍ G.mapId a)
    (hc : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), F.mapComp f g ≍ G.mapComp f g) : F = G := by
  obtain ⟨⟨⟨⟨o, m⟩, m₂⟩, i₁, i₂⟩, mi, mc, l₁, l₂, l₃, l₄, l₅⟩ := F
  obtain ⟨⟨⟨⟨o', m'⟩, m₂'⟩, i₁', i₂'⟩, mi', mc', l₁', l₂', l₃', l₄', l₅'⟩ := G
  obtain rfl : o = o' := h
  obtain rfl : @m = @m' := by
    funext a b f
    exact congrArg (fun K : (a ⟶ b) ⥤ (o a ⟶ o b) => K.obj f) (eq_of_heq (hm a b))
  obtain rfl : @m₂ = @m₂' := by
    funext a b f g η
    exact eq_of_heq (Functor.hcongr_hom (eq_of_heq (hm a b)) η)
  obtain rfl : mi = mi' := funext fun a => eq_of_heq (hi a)
  obtain rfl : @mc = @mc' := by
    funext a b c f g
    exact eq_of_heq (hc f g)
  rfl

variable {n : ℕ} {X Y Z : NUpleSimplicialSpace.{u} (n + 2)} {hX : IsNFoldSegal X}
  {hY : IsNFoldSegal Y} {hZ : IsNFoldSegal Z} (φ : X ⟶ Y) (ψ : Y ⟶ Z)

/-- The map of diagrams of a composite is the composite. -/
theorem simplexDiagramMap_comp {N : ℕ} {x : Fin (N + 1) → X.Obj} {y : Fin (N + 1) → Y.Obj}
    {z : Fin (N + 1) → Z.Obj} (h : ∀ i, objMap φ (x i) = y i) (h' : ∀ i, objMap ψ (y i) = z i)
    (h'' : ∀ i, objMap (φ ≫ ψ) (x i) = z i) :
    (simplexDiagramMap (φ ≫ ψ) hX hZ).app h'' =
      (simplexDiagramMap φ hX hY).app h ⋙ (simplexDiagramMap ψ hY hZ).app h' :=
  (congrArg (fun q => FirstHoCat.map q) (simplexSpaceMap_comp φ ψ h h' h'')).trans
    (FirstHoCat.map_comp _ _)

/-- Identities go to identities. -/
theorem exists_mapId_homotopyBicategoryMap (a : HomotopyBicategory X hX) :
    ∃ h, (homotopyBicategoryMap (hY := hY) φ).mapId a = eqToIso h :=
  ⟨_, rfl⟩

/-- A composite of pseudofunctors that preserve identities preserves them. -/
theorem exists_mapId_comp {B : Type u} [Bicategory.{w, v} B] {C : Type u'} [Bicategory.{w', v'} C]
    {D : Type u''} [Bicategory.{w'', v''} D] {F : B ⥤ᵖ C} {G : C ⥤ᵖ D} {a : B}
    (h : ∃ h, F.mapId a = eqToIso h) (h' : ∃ h, G.mapId (F.obj a) = eqToIso h) :
    ∃ h, (F.comp G).mapId a = eqToIso h := by
  obtain ⟨e, h⟩ := h
  obtain ⟨e', h'⟩ := h'
  refine ⟨(congrArg G.map e).trans e', Iso.ext ?_⟩
  have k : ((F.comp G).mapId a).hom = G.map₂ (F.mapId a).hom ≫ (G.mapId (F.obj a)).hom := rfl
  rw [k, h, h']
  exact (congrArg (· ≫ _) (eqToHom_map (G.mapFunctor _ _) e)).trans (eqToHom_trans _ e')

/-- Identifications of equal objects are equal. -/
theorem eqToIso_heq {C : Type u} [Category.{v} C] {A A' B B' : C} (hA : A = A') (hB : B = B')
    (h : A = B) (h' : A' = B') : eqToIso h ≍ eqToIso h' := by
  subst hA hB
  rfl

/-- The pseudofunctor of a composite is the composite. -/
theorem homotopyBicategoryMap_comp :
    homotopyBicategoryMap (hX := hX) (hY := hZ) (φ ≫ ψ) =
      (homotopyBicategoryMap (hY := hY) φ).comp (homotopyBicategoryMap ψ) := by
  have hm : ∀ a b : HomotopyBicategory X hX,
      (homotopyBicategoryMap (hY := hZ) (φ ≫ ψ)).mapFunctor a b =
        (homotopyBicategoryMap (hY := hY) φ).mapFunctor a b ⋙
          (homotopyBicategoryMap (hY := hZ) ψ).mapFunctor _ _ := fun a b =>
    simplexDiagramMap_comp φ ψ (DiagramMap.image_pair _ _ _) (DiagramMap.image_pair _ _ _) _
  refine pseudofunctor_ext_mapFunctor rfl (fun a b => heq_of_eq (hm a b)) (fun a => ?_)
    fun {a b c} f g => ?_
  · obtain ⟨h, e⟩ := exists_mapId_homotopyBicategoryMap (hY := hZ) (φ ≫ ψ) a
    obtain ⟨h', e'⟩ := exists_mapId_comp (exists_mapId_homotopyBicategoryMap (hY := hY) φ a)
      (exists_mapId_homotopyBicategoryMap (hY := hZ) ψ _)
    rw [e, e']
    exact eqToIso_heq (Functor.congr_obj (hm a a) (𝟙 a)) rfl _ _
  · exact DiagramMap.compIso_symm_heq (simplexDiagramMap_comp φ ψ)
      (isSegalDiagram_simplexDiagram hX) (isSegalDiagram_simplexDiagram hY)
      (isSegalDiagram_simplexDiagram hZ) f g

/-- An idempotent pseudofunctor that is the identity on objects and hom categories is the
identity. -/
theorem pseudofunctor_eq_id {B : Type u} [Bicategory.{w, v} B] {F : B ⥤ᵖ B} (h : F.obj = id)
    (hm : ∀ a b, F.mapFunctor a b ≍ 𝟭 (a ⟶ b)) (hF : F.comp F = F) : F = Pseudofunctor.id B := by
  obtain ⟨⟨⟨⟨o, m⟩, m₂⟩, i₁, i₂⟩, mi, mc, l₁, l₂, l₃, l₄, l₅⟩ := F
  obtain rfl : o = id := h
  obtain rfl : @m = fun _ _ f => f := by
    funext a b f
    exact congrArg (fun K : (a ⟶ b) ⥤ (a ⟶ b) => K.obj f) (eq_of_heq (hm a b))
  obtain rfl : @m₂ = fun _ _ _ _ η => η := by
    funext a b f g η
    exact eq_of_heq (Functor.hcongr_hom (eq_of_heq (hm a b)) η)
  obtain rfl : mi = fun _ => Iso.refl _ := by
    funext a
    have k := congr_arg_heq (fun G : B ⥤ᵖ B => G.mapId a) hF
    have k : mi a ≪≫ mi a = mi a := eq_of_heq k
    exact Iso.ext ((cancel_epi (mi a).hom).1 ((congrArg Iso.hom k).trans (Category.comp_id _).symm))
  obtain rfl : @mc = fun _ _ _ _ _ => Iso.refl _ := by
    funext a b c f g
    have k := congr_arg_heq (fun G : B ⥤ᵖ B => G.mapComp f g) hF
    have k : mc f g ≪≫ mc f g = mc f g := eq_of_heq k
    exact Iso.ext ((cancel_epi (mc f g).hom).1
      ((congrArg Iso.hom k).trans (Category.comp_id _).symm))
  rfl

/-- The pseudofunctor of an identity is the identity. -/
theorem homotopyBicategoryMap_id :
    homotopyBicategoryMap (hX := hX) (hY := hX) (𝟙 X) = Pseudofunctor.id _ := by
  refine pseudofunctor_eq_id rfl (fun a b => heq_of_eq ?_) ?_
  · exact (congrArg (fun q => FirstHoCat.map q) (simplexSpaceMap_id ![a.obj, b.obj])).trans
      FirstHoCat.map_id
  · exact (homotopyBicategoryMap_comp (𝟙 X) (𝟙 X)).symm.trans
      (congrArg _ (Category.comp_id (𝟙 X)))

end StatementNotions
