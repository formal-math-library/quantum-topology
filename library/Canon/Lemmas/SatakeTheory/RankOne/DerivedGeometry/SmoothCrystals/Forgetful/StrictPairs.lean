import Canon.Lemmas.InfinityCat.MappingSimplexPairs
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Forgetful.StrictPoints
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.QCohComparison.ClassicalFamily

/-!
# Chains of tuples of D-modules with points of their last schemes

A chain of tuples of complexes of D-modules with a chain of affine points of its last scheme gives
a chain of strict points, by composing with the maps of schemes; forgetting the action gives the
chain of tuples of quasi-coherent sheaves with points.

## Main definitions and results

* `DerivedGeometry.dPointPairs P`, with `forget`: the pairs;
* `DerivedGeometry.dPointPairs.toDTuplePoint`, with `toDTuplePoint_forget`: the map.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat SSet

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k] (P : ObjectProperty (Over (Spec (CommRingCat.of k))))

/-- Diagrams in a comma category over a restricted functor are determined by their left parts
and their images. -/
theorem comma_preLeft_functor_ext {A A' B T : Type*} [Category A] [Category A'] [Category B]
    [Category T] {Φ : A' ⥤ A} {L : A ⥤ T} {R : B ⥤ T} {J : Type*} [Category J]
    {F G : J ⥤ Comma (Φ ⋙ L) R} (h₁ : F ⋙ Comma.fst _ _ = G ⋙ Comma.fst _ _)
    (h₂ : F ⋙ Comma.preLeft Φ L R = G ⋙ Comma.preLeft Φ L R) : F = G := by
  have hobj : ∀ j, F.obj j = G.obj j := fun j => by
    have e₁ := Functor.congr_obj h₁ j
    have e₂ := Functor.congr_obj h₂ j
    revert e₁ e₂
    simp only [Functor.comp_obj]
    generalize F.obj j = z
    generalize G.obj j = w
    intro e₁ e₂
    obtain ⟨l, r, a⟩ := z
    obtain ⟨l', r', a'⟩ := w
    obtain rfl : l = l' := e₁
    obtain ⟨-, rfl, e⟩ := Comma.mk.inj e₂
    exact congrArg (fun a => (⟨l, r, a⟩ : Comma (Φ ⋙ L) R)) (eq_of_heq e)
  refine CategoryTheory.Functor.ext hobj fun i j g => CommaMorphism.ext ?_ ?_
  · change (Comma.fst _ _).map (F.map g) = (Comma.fst _ _).map (eqToHom _ ≫ G.map g ≫ eqToHom _)
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact Functor.congr_hom h₁ g
  · change (Comma.snd _ _).map (F.map g) = (Comma.snd _ _).map (eqToHom _ ≫ G.map g ≫ eqToHom _)
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact Functor.congr_hom (congrArg (· ⋙ Comma.snd _ _) h₂) g

/-- A diagram in a comma category over a restricted functor, from its two parts. -/
def commaPreLeftLift {A A' B T : Type*} [Category A] [Category A'] [Category B] [Category T]
    {Φ : A' ⥤ A} {L : A ⥤ T} {R : B ⥤ T} {J : Type*} [Category J] (σ : J ⥤ A') (τ : J ⥤ B)
    (η : (σ ⋙ Φ) ⋙ L ⟶ τ ⋙ R) : J ⥤ Comma (Φ ⋙ L) R where
  obj i := { left := σ.obj i, right := τ.obj i, hom := η.app i }
  map g := { left := σ.map g, right := τ.map g, w := η.naturality g }
  map_id i := CommaMorphism.ext (σ.map_id i) (τ.map_id i)
  map_comp g h := CommaMorphism.ext (σ.map_comp g h) (τ.map_comp g h)

/-- The lift has the given left parts. -/
theorem commaPreLeftLift_fst {A A' B T : Type*} [Category A] [Category A'] [Category B]
    [Category T] {Φ : A' ⥤ A} {L : A ⥤ T} {R : B ⥤ T} {J : Type*} [Category J] (σ : J ⥤ A')
    (τ : J ⥤ B) (η : (σ ⋙ Φ) ⋙ L ⟶ τ ⋙ R) :
    commaPreLeftLift σ τ η ⋙ Comma.fst _ _ = σ :=
  rfl

/-- The image of the lift is the diagram with the images of the left parts. -/
theorem commaPreLeftLift_preLeft {A A' B T : Type*} [Category A] [Category A'] [Category B]
    [Category T] {Φ : A' ⥤ A} {L : A ⥤ T} {R : B ⥤ T} {J : Type*} [Category J] (σ : J ⥤ A')
    (τ : J ⥤ B) (η : (σ ⋙ Φ) ⋙ L ⟶ τ ⋙ R) (G : J ⥤ Comma L R)
    (hG : G = { obj := fun i => { left := (σ ⋙ Φ).obj i, right := τ.obj i, hom := η.app i }
                map := fun g =>
                  { left := (σ ⋙ Φ).map g, right := τ.map g, w := η.naturality g }
                map_id := fun i => CommaMorphism.ext ((σ ⋙ Φ).map_id i) (τ.map_id i)
                map_comp := fun g h =>
                  CommaMorphism.ext ((σ ⋙ Φ).map_comp g h) (τ.map_comp g h) }) :
    commaPreLeftLift σ τ η ⋙ Comma.preLeft Φ L R = G :=
  hG.symm

/-- A composite takes a simplex to the value at its image. -/
theorem comp_app_of_eq {K K' K'' : SSet.{u + 1}} {f : K ⟶ K'} {g : K' ⟶ K''}
    {d : SimplexCategoryᵒᵖ} (x : K.obj d) : (f ≫ g).app d x = g.app d (f.app d x) :=
  NatTrans.comp_app_apply f g d x

section

variable {A A' B T : Type (u + 1)} [Category.{u} A] [Category.{u} A'] [Category.{u} B]
  [Category.{u} T] {Φ : A' ⥤ A} {L : A ⥤ T} {R : B ⥤ T} {K : SSet.{u + 1}} (a : K ⟶ nerve A')
  (b : K ⟶ nerve (Comma L R))
  (c : ∀ d, K.obj d → ComposableArrows (Comma (Φ ⋙ L) R) d.unop.len)
  (h₁ : ∀ d x, c d x ⋙ Comma.fst _ _ = a.app d x)
  (h₂ : ∀ d x, c d x ⋙ Comma.preLeft Φ L R = b.app d x)

/-- Chains with given left parts and images make a map of simplicial sets. -/
def nervePreLeftLift : K ⟶ nerve (Comma (Φ ⋙ L) R) where
  app d := ↾c d
  naturality {d d'} θ := by
    ext x
    refine comma_preLeft_functor_ext ?_ ?_
    · exact (h₁ _ _).trans ((NatTrans.naturality_apply a θ x).trans
        (congrArg ((SimplexCategory.toCat.map θ.unop).toFunctor ⋙ ·) (h₁ _ _).symm))
    · exact (h₂ _ _).trans ((NatTrans.naturality_apply b θ x).trans
        (congrArg ((SimplexCategory.toCat.map θ.unop).toFunctor ⋙ ·) (h₂ _ _).symm))

/-- The map has the given images. -/
theorem nervePreLeftLift_map :
    nervePreLeftLift a b c h₁ h₂ ≫ nerveMap (Comma.preLeft Φ L R) = b := by
  ext d x
  exact h₂ d x

end

section

variable {K K' M B : SSet.{u + 1}} {b : K ⟶ B} {b' : K' ⟶ B} {r : M ⟶ B} (f : K' ⟶ K)
  (hf : f ≫ b = b')

/-- A map of pairs along a map over the base. -/
def fibreProductLeft : (fibreProduct b' r : SSet.{u + 1}) ⟶ fibreProduct b r :=
  Subcomplex.lift ((fibreProduct b' r).ι ≫ f ▷ _) (by
    rintro d _ ⟨x, rfl⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hf d) x.1.1).trans
      (show b'.app d x.1.1 = r.app d x.1.2 from x.2))

/-- Its values. -/
theorem fibreProductLeft_app {d : SimplexCategoryᵒᵖ}
    (x : (fibreProduct b' r : SSet.{u + 1}).obj d) :
    ((fibreProductLeft f hf).app d x).1 = (f.app d x.1.1, x.1.2) :=
  rfl

end

/-- The pairs of a chain of tuples of D-modules and a chain of points of its last scheme. -/
abbrev dPointPairs :
    (nerve (DModuleTuple P) ⊗ diagramMappingSimplex (affinePointsDiagram P)).Subcomplex :=
  fibreProduct (operatorToBase (DModuleTuple.proj (P := P))) (diagramMappingSimplex.base _)

namespace dPointPairs

/-- The underlying tuples have the same schemes. -/
theorem forget_base :
    nerveMap (DModuleTuple.forget (P := P)) ≫ operatorToBase Scheme.KFlatTuple.proj =
      operatorToBase DModuleTuple.proj := by
  ext d x
  rfl

/-- Forgetting the action. -/
def forget : (dPointPairs P : SSet.{u + 1}) ⟶ (pointPairs P : SSet.{u + 1}) :=
  fibreProductLeft (nerveMap DModuleTuple.forget) (forget_base P)

variable {P} (hP : P ≤ qcsSchemes k) {n : ℕ}

/-- The chain of strict points. -/
def chain (σ : ComposableArrows (DModuleTuple P) n)
    (s : ComposableArrows ((Scheme.schemePoints (CommRingCat.of k)).obj
      ((σ ⋙ DModuleTuple.forget).obj (Fin.last n)).base.obj).Elements n) :
    ComposableArrows (DTuplePoint hP) n :=
  commaPreLeftLift σ (s ⋙ CategoryOfElements.π _)
    (pointPairs.pointsAt hP (σ ⋙ DModuleTuple.forget) s)

/-- The chain of strict points, at a chain of schemes equal to that of the tuples. -/
def chainAt (σ : ComposableArrows (DModuleTuple P) n) (c : ComposableArrows P.FullSubcategoryᵒᵖ n)
    (e : σ ⋙ DModuleTuple.proj ⋙ CategoryTheory.Prod.fst _ _ = c)
    (t : ComposableArrows
      ((Scheme.schemePoints (CommRingCat.of k)).obj (c.obj (Fin.last n)).unop.obj).Elements n) :
    ComposableArrows (DTuplePoint hP) n :=
  Eq.ndrec (motive := fun c => ComposableArrows
      ((Scheme.schemePoints (CommRingCat.of k)).obj (c.obj (Fin.last n)).unop.obj).Elements n →
        ComposableArrows (DTuplePoint hP) n)
    (fun t => chain hP σ t) e t

/-- The chains keep the tuples. -/
theorem chainAt_fst (σ : ComposableArrows (DModuleTuple P) n)
    (c : ComposableArrows P.FullSubcategoryᵒᵖ n)
    (e : σ ⋙ DModuleTuple.proj ⋙ CategoryTheory.Prod.fst _ _ = c) (t) :
    chainAt hP σ c e t ⋙ Comma.fst _ _ = σ := by
  subst e
  exact commaPreLeftLift_fst σ _ _

/-- The underlying chains are the chains of tuples with points. -/
theorem chainAt_forget (σ : ComposableArrows (DModuleTuple P) n)
    (c : ComposableArrows P.FullSubcategoryᵒᵖ n)
    (e : σ ⋙ DModuleTuple.proj ⋙ CategoryTheory.Prod.fst _ _ = c) (t) :
    chainAt hP σ c e t ⋙ DTuplePoint.forget hP =
      pointPairs.chainAt hP (σ ⋙ DModuleTuple.forget) c e t := by
  subst e
  exact commaPreLeftLift_preLeft σ _ _ (pointPairs.chain hP (σ ⋙ DModuleTuple.forget) t) rfl

variable (P)

/-- The chain of tuples with points of a pair, by its parts. -/
theorem toTuplePoint_app_of_eq {d : SimplexCategoryᵒᵖ} (y : (pointPairs P : SSet.{u + 1}).obj d)
    (σ : ComposableArrows (Scheme.KFlatTuple P) d.unop.len)
    (t : (diagramMappingSimplex (affinePointsDiagram P)).obj d) (h : y.1 = (σ, t))
    (m : σ ⋙ Scheme.KFlatTuple.proj ⋙ CategoryTheory.Prod.fst _ _ = t.1) :
    (pointPairs.toTuplePoint P hP).app d y = pointPairs.chainAt hP σ t.1 m t.2 := by
  obtain ⟨⟨a, b⟩, hy⟩ := y
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  rfl

/-- The chains of strict points have the chains of tuples with points as images. -/
theorem chainAt_map {d : SimplexCategoryᵒᵖ} (x : (dPointPairs P : SSet.{u + 1}).obj d) :
    chainAt hP x.1.1 x.1.2.1 x.2 x.1.2.2 ⋙
        Comma.preLeft DModuleTuple.forget (tupleSchemes hP) (affineSchemes k) =
      (forget P ≫ pointPairs.toTuplePoint P hP).app d x :=
  (chainAt_forget hP _ _ x.2 _).trans ((toTuplePoint_app_of_eq P hP _ _ _
    (fibreProductLeft_app (nerveMap DModuleTuple.forget) (forget_base P) x) _).symm.trans
      (comp_app_of_eq (f := forget P) (g := pointPairs.toTuplePoint P hP) x).symm)

/-- **The map to chains of strict points.** -/
def toDTuplePoint : (dPointPairs P : SSet.{u + 1}) ⟶ nerve (DTuplePoint hP) :=
  nervePreLeftLift ((dPointPairs P).ι ≫ fst _ _) (forget P ≫ pointPairs.toTuplePoint P hP)
    (fun _ x => chainAt hP x.1.1 x.1.2.1 x.2 x.1.2.2) (fun _ x => chainAt_fst hP _ _ x.2 _)
    (fun _ x => chainAt_map P hP x)

/-- Forgetting the action commutes with the maps to chains. -/
theorem toDTuplePoint_forget :
    toDTuplePoint P hP ≫ nerveMap (DTuplePoint.forget hP) =
      forget P ≫ pointPairs.toTuplePoint P hP :=
  nervePreLeftLift_map _ _ _ _ _

end dPointPairs

end SatakeTheory.RankOne.DerivedGeometry

end
