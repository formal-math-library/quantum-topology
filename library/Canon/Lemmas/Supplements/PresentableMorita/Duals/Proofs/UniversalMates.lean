import Canon.Lemmas.CategoryTheory.Bicategory.UniversalMate
import Canon.Lemmas.InfinityCat.FreeLinear.TrivialFibrationEquivalence
import Canon.Lemmas.Supplements.PresentableMorita.Duals.FamilyPowers
import Canon.Lemmas.Supplements.PresentableMorita.Duals.GivenFaces
import Canon.Lemmas.Supplements.PresentableMorita.Duals.TrianglesAfter

/-!
# Universal arrows and mates

Let `f` be a left adjoint in the homotopy bicategory of a simplicial infinity-category with the
Segal condition.  A morphism from an arrow to a composite of `f` is universal if its mate is
invertible.

## Main results

* `Supplements.isUniversalArrow_of_isIso_mate`
-/

universe v u w

open CategoryTheory CategoryTheory.Prod MonoidalCategory CartesianMonoidalCategory Limits Simplicial
open Opposite CobordismLurie LabelledSimplex StatementNotions InfinityCat

noncomputable section

namespace CobordismLurie.IsSegalDiagram

variable {O : Type w} {P : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{v, u}} (hP : IsSegalDiagram P) {a b c : O}

/-- Let triangles over a fixed first side be given by their last side.  If composition with a
morphism into a composite is bijective, so is composition with it followed by the long side. -/
theorem bijective_comp_fold {E : Type*} [Category E] (I : E ⥤ level P (triple a b c)) {T T' : E}
    {p : level P (pair a b)} {q : level P (pair b c)} {z : level P (pair a c)}
    (ν : p ⟶ (pr P (edge₀₁ a b c)).obj (I.obj T)) (ν' : p ⟶ (pr P (edge₀₁ a b c)).obj (I.obj T'))
    [IsIso ν'] (μ : q ⟶ (pr P (edge₁₂ a b c)).obj (I.obj T)) [IsIso μ]
    (hν : ∀ α : T ⟶ T', ν ≫ (pr P (edge₀₁ a b c)).map (I.map α) = ν')
    (h : Function.Bijective fun α : T ⟶ T' => (pr P (edge₁₂ a b c)).map (I.map α))
    (k : z ⟶ (hP.compFunctor a b c).obj (p, q))
    (hk : ∀ q', Function.Bijective fun β : q ⟶ q' => k ≫ (hP.compFunctor a b c).map (𝟙 p ×ₘ β)) :
    Function.Bijective fun α : T ⟶ T' => k ≫
      hP.fold (DiagramMap.selfTriangle a b c) ν μ ≫ (pr P (edge₀₂ a b c)).map (I.map α) := by
  let F := hP.fold (DiagramMap.selfTriangle a b c) ν' (𝟙 ((pr P (edge₁₂ a b c)).obj (I.obj T')))
  have e (α : T ⟶ T') : k ≫ hP.fold (DiagramMap.selfTriangle a b c) ν μ ≫
      (pr P (edge₀₂ a b c)).map (I.map α) =
        (k ≫ (hP.compFunctor a b c).map (𝟙 p ×ₘ (μ ≫ (pr P (edge₁₂ a b c)).map
        (I.map α)))) ≫ F := by
    rw [hP.fold_comp_map, hν, Category.assoc, hP.map_comp_fold, Category.id_comp, Category.comp_id]
  simp only [e]
  have h₁ : Function.Bijective fun γ : z ⟶ _ => γ ≫ F :=
    ⟨fun _ _ h => (cancel_mono F).1 h, fun γ => ⟨γ ≫ inv F, by simp⟩⟩
  have h₂ : Function.Bijective fun γ : (pr P (edge₁₂ a b c)).obj (I.obj T) ⟶
      (pr P (edge₁₂ a b c)).obj (I.obj T') => μ ≫ γ :=
    ⟨fun _ _ h => (cancel_epi μ).1 h, fun γ => ⟨inv μ ≫ γ, by simp⟩⟩
  exact h₁.comp ((hk _).comp (h₂.comp h))

end CobordismLurie.IsSegalDiagram

namespace Supplements

open FamilyBicat

/-- Composition with the images of morphisms under equal functors. -/
theorem bijective_comp_of_eq {C D : Type*} [Category* C] [Category* D] {H G : C ⥤ D} (h : H = G)
    {s t : C} {x y z : D} {u : x ⟶ y} {f : y ⟶ H.obj s} {m : x ⟶ z} {e : z ⟶ G.obj s}
    (hu : u ≫ f ≫ eqToHom (Functor.congr_obj h s) = m ≫ e)
    (hb : Function.Bijective fun α : s ⟶ t => u ≫ f ≫ H.map α) :
    Function.Bijective fun α : s ⟶ t => m ≫ e ≫ G.map α := by
  subst h
  rw [eqToHom_refl, Category.comp_id] at hu
  have k (α : s ⟶ t) : m ≫ e ≫ H.map α = u ≫ f ≫ H.map α := by
    rw [← Category.assoc, ← hu, Category.assoc]
  simpa only [k] using hb

/-- An image of a morphism, with comparisons that cancel. -/
theorem map_comp_inv_comp {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {W X Y : C}
    {Z V V' : D} (c : W ⟶ Y) (s : X ≅ Y) (κ : Z ≅ F.obj X) (h : F.obj Y = V) (h' : V = V') :
    (F.map (c ≫ s.inv) ≫ κ.inv) ≫ (κ.hom ≫ F.map s.hom ≫ eqToHom h) ≫ eqToHom h' =
      F.map c ≫ eqToHom (h.trans h') := by
  subst h h'
  simp [← Functor.map_comp]

/-- Families over `K` lift against monomorphisms if the maps do. -/
theorem rlp_ihom_map (K : SSet.{u}) {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp ((ihom K).map p) := fun A B i hi => by
  have : Mono i := hi
  have := hp (K ◁ i) ⟨fun a b hab => CartesianMonoidalCategory.hom_ext _ _
    (by simpa using congrArg (· ≫ fst _ _) hab) ((cancel_mono i).1 (by
      simpa using congrArg (· ≫ snd _ _) hab))⟩
  exact ((ihom.adjunction K).hasLiftingProperty_iff i p).1 this

/-- A constant map of families. -/
theorem ihom_map_const (K X : SSet.{u}) {Y : SSet.{u}} (y : Y _⦋0⦌) :
    (ihom K).map (SSet.const y : X ⟶ Y) = SSet.const ((constantMap K Y).app _ y) := by
  refine MonoidalClosed.uncurry_injective (Eq.trans (b := SSet.const y) ?_ ?_)
  · rw [← Category.id_comp ((ihom K).map _), MonoidalClosed.uncurry_natural_right, SSet.comp_const]
  · rw [← SSet.const_comp, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      whiskerLeft_snd, SSet.comp_const]

/-- The values of a constant map. -/
theorem const_app_eq {X Y : SSet.{u}} (y : Y _⦋0⦌) {n : ℕ} (x : X _⦋n⦌) (g : ⦋n⦌ ⟶ ⦋0⦌) :
    (SSet.const y : X ⟶ Y).app _ x = Y.map g.op y :=
  congrArg (fun g => Y.map (Quiver.Hom.op g) y) (Subsingleton.elim (α := ⦋n⦌ ⟶ ⦋0⦌) _ g)

/-- The value of a constant map at a vertex. -/
theorem hoObj_const_app {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    SSet.hoObj y = SSet.hoObj ((SSet.const y : X ⟶ Y).app _ x) :=
  congrArg SSet.hoObj ((const_app_eq y x (𝟙 _)).trans
    (ConcreteCategory.congr_hom (Y.map_id _) y)).symm

/-- A constant map identifies all morphisms. -/
theorem exists_hoFunctor_map_const_eq {X Y : SSet.{u}} [SSet.Quasicategory X] (y : Y _⦋0⦌)
    {s t : X _⦋0⦌}
    (α : SSet.hoObj s ⟶ SSet.hoObj t) :
    ∃ h, (SSet.hoFunctor.map (SSet.const y : X ⟶ Y)).toFunctor.map α = eqToHom h := by
  obtain ⟨v, rfl⟩ := TwoCells.exists_homMk_eq α
  have k₀ (x : X _⦋0⦌) := hoObj_const_app (Y := Y) y x
  refine ⟨(k₀ s).symm.trans (k₀ t), ?_⟩
  refine (homMk_eq_eqToHom_comp_eqToHom (v.map (SSet.const y)) (SSet.Edge.id y) (k₀ s).symm (k₀ t)
    (const_app_eq y v.edge (SimplexCategory.σ 0))).trans ?_
  exact (congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _)
    (SSet.Truncated.HomotopyCategory.homMk_id (V := (SSet.truncation 2).obj Y) y)).trans
      ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _))

variable {Φ : SimplicialObject SSet.{u}} {f : Φ _⦋1⦌ _⦋0⦌} {c : Φ _⦋0⦌ _⦋0⦌}

variable (f c) in
/-- The triangles after `f`, as triangles with given vertices. -/
def afterTriangles : (trianglesAfter Φ f c : SSet.{u}) ⟶
    triangles ((Φ.δ 1).app _ f) ((Φ.δ 0).app _ f) c :=
  SSet.Subcomplex.lift (trianglesAfter Φ f c).ι (range_le_triangles
    (e₁ := SSet.const (selfArrow f)) (e₂ := lastEdge f c)
    (congrArg (· ≫ fst _ _) (fibre_ι_comp (lift (Φ.δ 2) (vertexOf Φ 2 2)) (f, c))) rfl)

/-- The first sides of the triangles after `f`. -/
theorem afterTriangles_firstSide :
    afterTriangles f c ≫ firstSide _ _ _ = SSet.const (selfArrow f) :=
  (cancel_mono (arrowsBetween Φ _ _).ι).1 ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) firstSide_ι).trans
      (congrArg (· ≫ fst _ _) (fibre_ι_comp (lift (Φ.δ 2) (vertexOf Φ 2 2)) (f, c)))))

/-- The last sides of the triangles after `f`. -/
theorem afterTriangles_secondSide : afterTriangles f c ≫ secondSide _ _ _ = lastEdge f c :=
  (cancel_mono (arrowsBetween Φ _ _).ι).1 ((Category.assoc _ _ _).trans
    (congrArg (afterTriangles f c ≫ ·) secondSide_ι))

/-- The long sides of the triangles after `f`. -/
theorem afterTriangles_longSide : afterTriangles f c ≫ longSide _ _ _ = composeAfter Φ f c :=
  (cancel_mono (arrowsBetween Φ _ _).ι).1 ((Category.assoc _ _ _).trans
    (congrArg (afterTriangles f c ≫ ·) longSide_ι))

variable (f c) in
/-- Families over `K` of triangles after `f`, as families of triangles with given vertices. -/
def powerAfter (K : SSet.{u}) :
    SSet.hoFunctor.obj ((ihom K).obj (trianglesAfter Φ f c : SSet.{u})) ⥤
      level (powerDiagram Φ K) (triple ((Φ.δ 1).app _ f) ((Φ.δ 0).app _ f) c) :=
  (SSet.hoFunctor.map ((ihom K).map (afterTriangles f c))).toFunctor

/-- The first sides of families of triangles after `f`. -/
theorem powerAfter_first (K : SSet.{u}) : powerAfter f c K ⋙ pr _ (edge₀₁ _ _ _) =
    (SSet.hoFunctor.map (SSet.const ((constantMap K (arrowsBetween Φ _ _ : SSet.{u})).app _
      (selfArrow f)) : (ihom K).obj (trianglesAfter Φ f c : SSet.{u}) ⟶ _)).toFunctor := by
  refine Eq.trans ?_ (congrArg (fun g => (SSet.hoFunctor.map g).toFunctor)
    ((congrArg (ihom K).map afterTriangles_firstSide).trans (ihom_map_const K _ _)))
  exact congrArg Cat.Hom.toFunctor (((SSet.hoFunctor.map_comp _ _).symm.trans
    (congrArg SSet.hoFunctor.map ((ihom K).map_comp _ _).symm)))

/-- The last sides of families of triangles after `f`. -/
theorem powerAfter_second (K : SSet.{u}) : powerAfter f c K ⋙ pr _ (edge₁₂ _ _ _) =
    (SSet.hoFunctor.map ((ihom K).map (lastEdge f c))).toFunctor := by
  refine Eq.trans ?_ (congrArg (fun g => (SSet.hoFunctor.map g).toFunctor)
    (congrArg (ihom K).map afterTriangles_secondSide))
  exact congrArg Cat.Hom.toFunctor (((SSet.hoFunctor.map_comp _ _).symm.trans
    (congrArg SSet.hoFunctor.map ((ihom K).map_comp _ _).symm)))

/-- The long sides of families of triangles after `f`. -/
theorem powerAfter_long (K : SSet.{u}) : powerAfter f c K ⋙ pr _ (edge₀₂ _ _ _) =
    (SSet.hoFunctor.map ((ihom K).map (composeAfter Φ f c))).toFunctor := by
  refine Eq.trans ?_ (congrArg (fun g => (SSet.hoFunctor.map g).toFunctor)
    (congrArg (ihom K).map afterTriangles_longSide))
  exact congrArg Cat.Hom.toFunctor (((SSet.hoFunctor.map_comp _ _).symm.trans
    (congrArg SSet.hoFunctor.map ((ihom K).map_comp _ _).symm)))

/-- A constant family of triangles after `f`. -/
abbrev constantAfter (K : SSet.{u}) (t : (trianglesAfter Φ f c : SSet.{u}) _⦋0⦌) :
    SSet.hoFunctor.obj ((ihom K).obj (trianglesAfter Φ f c : SSet.{u})) :=
  SSet.hoObj ((constantMap K _).app _ t)

variable (hΦ : IsSegalFamily Φ)

/-- Folding in a constant family of triangles after `f`. -/
theorem fold_constantAfter (K : SSet.{u}) (t : (trianglesAfter Φ f c : SSet.{u}) _⦋0⦌)
    (h₁ : @Eq (level (powerDiagram Φ K) (pair ((Φ.δ 1).app _ f) ((Φ.δ 0).app _ f)))
      ((constants hΦ K).map (arrow hΦ (selfArrow f)))
      ((pr _ (edge₀₁ _ _ _)).obj ((powerAfter f c K).obj (constantAfter K t))))
    (h₂ : @Eq (level (powerDiagram Φ K) (pair ((Φ.δ 0).app _ f) c))
      ((constants hΦ K).map (arrow hΦ ((lastEdge f c).app _ t)))
      ((pr _ (edge₁₂ _ _ _)).obj ((powerAfter f c K).obj (constantAfter K t)))) :
    ∃ h₃, (hΦ.isSegalDiagram_power K).fold
      (DiagramMap.selfTriangle ((Φ.δ 1).app _ f) ((Φ.δ 0).app _ f) c) (eqToHom h₁)
      (eqToHom h₂) = ((constants hΦ K).mapComp (arrow hΦ (selfArrow f))
        (arrow hΦ ((lastEdge f c).app _ t))).inv ≫
          (constants hΦ K).map₂ (sideIso hΦ (hasSides_trianglesAfter t)).hom ≫ eqToHom h₃ := by
  let a := (Φ.δ 1).app _ f
  let b := (Φ.δ 0).app _ f
  let φ := arrow hΦ (selfArrow f)
  let l := arrow hΦ ((lastEdge f c).app _ t)
  let θ := constantDiagramMap (Φ := Φ) K
  let ω : (triangles a b c) _⦋0⦌ := (afterTriangles f c).app _ t
  have hs := hasSides_trianglesAfter t
  have hp : φ = (pr (familyDiagram Φ) (edge₀₁ a b c)).obj (simplexObj (s := triple a b c) ω) :=
    congrArg (arrow hΦ) (firstSide_ofSides hs).symm
  have hq : l = (pr (familyDiagram Φ) (edge₁₂ a b c)).obj (simplexObj (s := triple a b c) ω) :=
    congrArg (arrow hΦ) (secondSide_ofSides hs).symm
  have hr : arrow hΦ ((composeAfter Φ f c).app _ t) =
      (pr (familyDiagram Φ) (edge₀₂ a b c)).obj (simplexObj (s := triple a b c) ω) :=
    congrArg (arrow hΦ) (longSide_ofSides hs).symm
  have fold := fold_eqToHom (hΦ := hΦ) (DiagramMap.selfTriangle a b c) ω
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Φ.map_id _) _) t.1) hs hp hq hr
  have C := θ.compIso_fold (DiagramMap.image_triple id a b c) hΦ.isSegalDiagram
    (hΦ.isSegalDiagram_power K) (DiagramMap.selfTriangle a b c) (DiagramMap.selfTriangle a b c)
    rfl rfl rfl (eqToHom hp) (eqToHom hq)
  have hκ : (θ.app (DiagramMap.image_triple id a b c)).obj (simplexObj (s := triple a b c) ω) =
      (powerAfter f c K).obj (constantAfter K t) := mk_constantMap_app (afterTriangles f c) K t
  rw [fold] at C
  have C' := (congrArg (· ≫ (pr _ (edge₀₂ a b c)).map (eqToHom hκ)) C).trans
    ((hΦ.isSegalDiagram_power K).fold_comp_map _ _ _ _)
  simp only [DiagramMap.edgeIso, DiagramMap.commIso, Iso.app_hom, eqToIso.hom, eqToHom_app,
    eqToHom_map, eqToHom_trans, Functor.map_comp, Category.assoc] at C'
  exact ⟨_, C'.symm⟩

include hΦ in
/-- Families of triangles after `f` with a given end are given by their last sides. -/
theorem bijective_powerAfter_second (K : SSet.{u})
    (s t : SSet.hoFunctor.obj ((ihom K).obj (trianglesAfter Φ f c : SSet.{u}))) :
    Function.Bijective fun α : s ⟶ t =>
      (pr _ (edge₁₂ _ _ _)).map ((powerAfter f c K).map α) := by
  have h := HigherFusion.Pants.isEquivalence_hoFunctor_map
    (rlp_ihom_map K (hΦ.rlp_lastEdge f c))
  change Function.Bijective fun α : s ⟶ t => (powerAfter f c K ⋙ pr _ (edge₁₂ _ _ _)).map α
  rw [powerAfter_second]
  exact ⟨fun _ _ k => h.faithful.map_injective k, fun β => h.full.map_surjective β⟩

/-- The constant family of arrows `f`, as a first side. -/
theorem constants_selfArrow (K : SSet.{u}) (t : (trianglesAfter Φ f c : SSet.{u}) _⦋0⦌) :
    @Eq (level (powerDiagram Φ K) (pair ((Φ.δ 1).app _ f) ((Φ.δ 0).app _ f)))
      ((constants hΦ K).map (arrow hΦ (selfArrow f)))
      ((pr _ (edge₀₁ _ _ _)).obj ((powerAfter f c K).obj (constantAfter K t))) :=
  (hoObj_const_app (X := (ihom K).obj (trianglesAfter Φ f c : SSet.{u}))
    ((constantMap K (arrowsBetween Φ _ _ : SSet.{u})).app _ (selfArrow f))
    ((constantMap K _).app _ t)).trans
      (Functor.congr_obj (powerAfter_first K) (constantAfter K t)).symm

/-- The constant family of last edges, as a last side. -/
theorem constants_lastEdge (K : SSet.{u}) (t : (trianglesAfter Φ f c : SSet.{u}) _⦋0⦌) :
    @Eq (level (powerDiagram Φ K) (pair ((Φ.δ 0).app _ f) c))
      ((constants hΦ K).map (arrow hΦ ((lastEdge f c).app _ t)))
      ((pr _ (edge₁₂ _ _ _)).obj ((powerAfter f c K).obj (constantAfter K t))) :=
  (mk_constantMap_app (lastEdge f c) K t).trans
    (Functor.congr_obj (powerAfter_second K) (constantAfter K t)).symm

/-- Morphisms of families of triangles after `f` fix the first side. -/
theorem map_powerAfter_first (K : SSet.{u}) {t t' : (trianglesAfter Φ f c : SSet.{u}) _⦋0⦌}
    (α : constantAfter K t ⟶ constantAfter K t') :
    eqToHom (constants_selfArrow hΦ K t) ≫ (pr _ (edge₀₁ _ _ _)).map ((powerAfter f c K).map α) =
      eqToHom (constants_selfArrow hΦ K t') := by
  have := hΦ.quasicategory_arrowsBetween
  have : SSet.Quasicategory (trianglesAfter Φ f c : SSet.{u}) :=
    quasicategory_of_rlp (hΦ.rlp_lastEdge f c)
  obtain ⟨h, hα⟩ : ∃ h, (powerAfter f c K ⋙ pr _ (edge₀₁ _ _ _)).map α = eqToHom h := by
    rw [powerAfter_first]
    exact exists_hoFunctor_map_const_eq _ α
  exact (congrArg (eqToHom (constants_selfArrow hΦ K t) ≫ ·) hα).trans (eqToHom_trans _ _)

open Bicategory in
/-- Families of morphisms out of a 2-morphism with an invertible mate. -/
theorem bijective_fold_constantAfter
    {g : (show FamilyBicat hΦ from (Φ.δ 0).app _ f) ⟶ (show FamilyBicat hΦ from (Φ.δ 1).app _ f)}
    (adj : arrow hΦ (selfArrow f) ⊣ g)
    {x : (show FamilyBicat hΦ from (Φ.δ 1).app _ f) ⟶ (show FamilyBicat hΦ from c)}
    {t t' : (trianglesAfter Φ f c : SSet.{u}) _⦋0⦌}
    (E : x ⟶ arrow hΦ (selfArrow f) ≫ arrow hΦ ((lastEdge f c).app _ t))
    (h : IsIso (adj.homEquiv₁ E)) (K : SSet.{u}) :
    Function.Bijective fun α : constantAfter K t ⟶ constantAfter K t' =>
      ((constants hΦ K).map₂ E ≫ ((constants hΦ K).mapComp _ _).hom) ≫
        (hΦ.isSegalDiagram_power K).fold
          (DiagramMap.selfTriangle ((Φ.δ 1).app _ f) ((Φ.δ 0).app _ f) c)
          (eqToHom (constants_selfArrow hΦ K t)) (eqToHom (constants_lastEdge hΦ K t)) ≫
            (pr _ (edge₀₂ _ _ _)).map ((powerAfter f c K).map α) := by
  let p : level (powerDiagram Φ K) (pair ((Φ.δ 1).app _ f) ((Φ.δ 0).app _ f)) :=
    (constants hΦ K).map (arrow hΦ (selfArrow f))
  let q : level (powerDiagram Φ K) (pair ((Φ.δ 0).app _ f) c) :=
    (constants hΦ K).map (arrow hΦ ((lastEdge f c).app _ t))
  have h₁ (t) : p = (pr _ (edge₀₁ _ _ _)).obj ((powerAfter f c K).obj (constantAfter K t)) :=
    constants_selfArrow hΦ K t
  have h₂ : q = (pr _ (edge₁₂ _ _ _)).obj ((powerAfter f c K).obj (constantAfter K t)) :=
    constants_lastEdge hΦ K t
  exact (hΦ.isSegalDiagram_power K).bijective_comp_fold (powerAfter f c K) (eqToHom (h₁ t))
    (eqToHom (h₁ t')) (eqToHom h₂) (map_powerAfter_first hΦ K)
    (bijective_powerAfter_second hΦ K _ _) _ (fun q' => by
      have h := (constants hΦ K).bijective_comp_whiskerLeft adj E q'
      simp only [← Category.assoc] at h
      exact h)

/-- The class of a constant family of morphisms into a composite. -/
theorem constants_cell_comp_fold (K : SSet.{u})
    {x : (arrowsBetween Φ ((Φ.δ 1).app _ f) c : SSet.{u}) _⦋0⦌}
    {t : (trianglesAfter Φ f c : SSet.{u}) _⦋0⦌} (e : SSet.Edge x ((composeAfter Φ f c).app _ t)) :
    ((constants hΦ K).map₂ (cell hΦ e ≫ (sideIso hΦ (hasSides_trianglesAfter t)).inv) ≫
      ((constants hΦ K).mapComp _ _).hom) ≫
        (hΦ.isSegalDiagram_power K).fold
          (DiagramMap.selfTriangle ((Φ.δ 1).app _ f) ((Φ.δ 0).app _ f) c)
          (eqToHom (constants_selfArrow hΦ K t)) (eqToHom (constants_lastEdge hΦ K t)) ≫
            eqToHom (Functor.congr_obj (powerAfter_long (f := f) (c := c) K) (constantAfter K t)) =
      SSet.Truncated.HomotopyCategory.homMk (e.map (constantMap K _)).toTruncated ≫
        eqToHom (mk_constantMap_app (composeAfter Φ f c) K t) := by
  obtain ⟨h₃, C⟩ := fold_constantAfter hΦ K t (constants_selfArrow hΦ K t)
    (constants_lastEdge hΦ K t)
  refine Eq.trans (congrArg (fun r => ((constants hΦ K).map₂ (cell hΦ e ≫
    (sideIso hΦ (hasSides_trianglesAfter t)).inv) ≫ ((constants hΦ K).mapComp _ _).hom) ≫ r ≫
      eqToHom (Functor.congr_obj (powerAfter_long (f := f) (c := c) K) (constantAfter K t))) C) ?_
  exact map_comp_inv_comp ((constantDiagramMap (Φ := Φ) K).edge _ _) (cell hΦ e)
    (sideIso hΦ (hasSides_trianglesAfter t)) ((constants hΦ K).mapComp _ _).symm _ _

open Bicategory in
/-- **Universal arrows and mates**: a morphism from an arrow to a composite of the left adjoint `f`
is universal if its mate is invertible. -/
theorem isUniversalArrow_of_isIso_mate
    {g : (show FamilyBicat hΦ from (Φ.δ 0).app _ f) ⟶ (show FamilyBicat hΦ from (Φ.δ 1).app _ f)}
    (adj : arrow hΦ (selfArrow f) ⊣ g)
    {x : (arrowsBetween Φ ((Φ.δ 1).app _ f) c : SSet.{u}) _⦋0⦌}
    {t : (trianglesAfter Φ f c : SSet.{u}) _⦋0⦌} {e : SSet.Edge x ((composeAfter Φ f c).app _ t)}
    (h : IsIso (adj.homEquiv₁ (cell hΦ e ≫ (sideIso hΦ (hasSides_trianglesAfter t)).inv))) :
    IsUniversalArrow (composeAfter Φ f c) e := by
  have := hΦ.quasicategory_arrowsBetween
  have : SSet.Quasicategory (trianglesAfter Φ f c : SSet.{u}) :=
    quasicategory_of_rlp (hΦ.rlp_lastEdge f c)
  refine isUniversalArrow_of_bijective_families fun K t' => ?_
  have h₁ := constants_cell_comp_fold hΦ K e
  have h₂ := bijective_fold_constantAfter (t' := t') hΦ adj _ h K
  exact bijective_comp_of_eq (powerAfter_long (f := f) (c := c) K) h₁ h₂

end Supplements

end
