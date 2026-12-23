import Canon.DerivedGeometry.DG.ModuleFamily
import Canon.Lemmas.InfinityCat.CoherentTriangle
import Canon.Lemmas.SatakeTheory.Existence.Scalars.ScaledModules

/-!
# Multiples of maps to the family of modules

Let a map to the family of modules be given, and scalars at the positions of the end of each arrow
of its source, which in a composite are multiplied along the maps of positions.  Each arrow followed
by multiplication by its scalars gives a second map with the same values at vertices.

## Main definitions and results

* `SatakeTheory.scaledMap s g h`: the second map.
* `SatakeTheory.scaledMap_proj`: it lies over the same base.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  SimplicialCategory InfinityCat DerivedGeometry CoherentNerve SSet

noncomputable section

namespace SatakeTheory

variable {k : Type u} [CommRing k] {J : Type u} [LinearOrder J]

/-- The map of positions of an arrow. -/
@[reducible]
def positions {p q : ℕ} (f : Fin p → Option (Fin q)) : Σ p q : ℕ, (Fin p → Option (Fin q)) :=
  ⟨p, q, f⟩

/-- The scalars of the arrows of an order belong to the maps of positions of a functor of the
thickened order. -/
def IsScaledBy (S : EnrichedFunctor SSet.{u} (SimplicialThickening J) (moduleTuples k).Obj)
    (g : J ⥤ ScaledSet.{u + 1} k) : Prop :=
  ∀ (i j : SimplicialThickening J) (d : SimplexCategoryᵒᵖ) (σ : (i ⟶[SSet] j).obj d)
    (n : SimplexCategoryᵒᵖ) (θ : d ⟶ n) (h : i.as ≤ j.as),
    positions (((S.map i j).app d σ).1.app n θ).indexHom = positions (g.map (homOfLE h)).map

/-- The scalars of an arrow, at the positions of a tuple of modules. -/
def scalarsAt (g : J ⥤ ScaledSet.{u + 1} k) {i j : J} (h : i ≤ j) {p : ℕ} (a : Fin p) : k :=
  extendScalars (g.map (homOfLE h)).scalar a

/-- The scalars of an identity. -/
theorem scalarsAt_refl (g : J ⥤ ScaledSet.{u + 1} k) (i : J) {p : ℕ} :
    (scalarsAt g (le_refl i) : Fin p → k) = 1 := by
  funext a
  refine (congrArg (fun f : ScaledSet.Hom _ _ => extendScalars f.scalar a) (g.map_id i)).trans ?_
  exact extendScalars_one _

/-- The products of the scalars of an arrow along the next one. -/
def pushedScalars (g : J ⥤ ScaledSet.{u + 1} k) {i j l : J} (h : i ≤ j) (h' : j ≤ l) {q : ℕ}
    (a : Fin q) : k :=
  extendScalars (pushScalars (g.map (homOfLE h')).map (g.map (homOfLE h)).scalar) a

theorem pushScalars_scalarsAt (g : J ⥤ ScaledSet.{u + 1} k) {i j l : J} (h : i ≤ j) (h' : j ≤ l)
    {p q : ℕ} {f : Fin p → Option (Fin q)} (hf : positions f = positions (g.map (homOfLE h')).map) :
    pushScalars f (scalarsAt g h) = pushedScalars g h h' :=
  pushScalars_extendScalars hf _

/-- The scalars of a composite. -/
theorem scalarsAt_trans (g : J ⥤ ScaledSet.{u + 1} k) {i j l : J} (h : i ≤ j) (h' : j ≤ l)
    {q : ℕ} : (scalarsAt g (h.trans h') : Fin q → k) = pushedScalars g h h' * scalarsAt g h' := by
  have e : g.map (homOfLE (h.trans h')) = g.map (homOfLE h) ≫ g.map (homOfLE h') := by
    rw [← g.map_comp]
    rfl
  funext a
  refine (congrArg (fun f : ScaledSet.Hom _ _ => extendScalars f.scalar a) e).trans ?_
  exact extendScalars_mul _ _ _

/-- Multiples commute with the simplices of maps of tuples. -/
theorem sHomComp_scaleHom {X Y : (moduleTuples k).Obj} {d : SimplexCategoryᵒᵖ}
    (F : (sHom X Y).obj d) (c : Fin (SemifreeTuple.index X).card → k)
    (c' : Fin (SemifreeTuple.index Y).card → k)
    (h : ∀ n θ, pushScalars (F.1.app n θ).indexHom c = c') :
    (sHomComp X Y Y).app d (F, constSimplex (scaleHom Y c') d) =
      (sHomComp X X Y).app d (constSimplex (scaleHom X c) d, F) := by
  refine Subtype.ext (Functor.functorHom_ext fun n θ => ?_)
  exact ((scaleTuple_comp (SemifreeTuple.level X n) c (F.1.app n θ)).trans
    (congrArg (fun e => F.1.app n θ ≫ scaleTuple (SemifreeTuple.level Y n) e) (h n θ))).symm

/-- Multiples by one. -/
theorem scaleHom_one (X : (moduleTuples k).Obj) : scaleHom X 1 = 𝟙 X :=
  Subtype.ext (NatTrans.ext (funext fun n => scaleTuple_one (SemifreeTuple.level X n)))

/-- Multiples of multiples. -/
theorem scaleHom_mul (X : (moduleTuples k).Obj) (c d : Fin (SemifreeTuple.index X).card → k) :
    scaleHom X c ≫ scaleHom X d = scaleHom X (c * d) :=
  Subtype.ext (NatTrans.ext (funext fun n => scaleTuple_mul (SemifreeTuple.level X n) c d))

variable (S : EnrichedFunctor SSet.{u} (SimplicialThickening J) (moduleTuples k).Obj)
  (g : J ⥤ ScaledSet.{u + 1} k)

/-- The simplices of one mapping object followed by multiplication by the scalars. -/
def scaledMaps (i j : SimplicialThickening J) :
    (i ⟶[SSet] j) ⟶ sHom (S.obj i) (S.obj j) where
  app d := ↾fun (σ : ComposableArrows (i ⟶ j) d.unop.len) =>
    (sHomComp _ _ _).app d ((S.map i j).app d σ,
      constSimplex (scaleHom (S.obj j) (scalarsAt g (SimplicialThickening.Path.le (σ.obj 0)))) d)
  naturality d d' f := by
    ext σ
    have h : i.as ≤ j.as :=
      SimplicialThickening.Path.le ((show ComposableArrows (i ⟶ j) d.unop.len from σ).obj 0)
    change (sHomComp _ _ _).app d' ((S.map i j).app d' ((i ⟶[SSet] j).map f σ),
        constSimplex (scaleHom (S.obj j) (scalarsAt g h)) d') =
      (sHom (S.obj i) (S.obj j)).map f ((sHomComp _ _ _).app d ((S.map i j).app d σ,
        constSimplex (scaleHom (S.obj j) (scalarsAt g h)) d))
    rw [map_sHomComp, map_constSimplex, NatTrans.naturality_apply]

variable {S g}

/-- A functor of the thickened order with its arrows followed by multiplication by scalars. -/
def scaledFunctor (hS : IsScaledBy S g) :
    EnrichedFunctor SSet.{u} (SimplicialThickening J) (moduleTuples k).Obj where
  obj := S.obj
  map := scaledMaps S g
  map_id i := by
    apply (SSet.unitHomEquiv _).injective
    have h : (S.map i i).app (op ⦋0⦌) ((eId SSet i).app (op ⦋0⦌) PUnit.unit) =
        (eId SSet (S.obj i)).app (op ⦋0⦌) PUnit.unit :=
      ConcreteCategory.congr_hom (congr_app (S.map_id i) (op ⦋0⦌)) PUnit.unit
    change (sHomComp _ _ _).app (op ⦋0⦌)
      ((S.map i i).app (op ⦋0⦌) ((eId SSet i).app (op ⦋0⦌) PUnit.unit),
        constSimplex (scaleHom (S.obj i) (scalarsAt g (le_refl i.as))) (op ⦋0⦌)) = _
    rw [h, scalarsAt_refl, scaleHom_one, sHomComp_constSimplex_id_right]
    rfl
  map_comp i j l := by
    ext d ⟨σ, τ⟩
    have hij : i.as ≤ j.as := SimplicialThickening.Path.le (σ.obj 0)
    have hjl : j.as ≤ l.as := SimplicialThickening.Path.le (τ.obj 0)
    have h : (S.map i l).app d ((eComp SSet i j l).app d (σ, τ)) =
        (sHomComp _ _ _).app d ((S.map i j).app d σ, (S.map j l).app d τ) :=
      ConcreteCategory.congr_hom (congr_app (S.map_comp i j l) d)
        ((σ, τ) : (i ⟶[SSet] j).obj d × (j ⟶[SSet] l).obj d)
    change (sHomComp _ _ _).app d ((S.map i l).app d ((eComp SSet i j l).app d (σ, τ)),
        constSimplex (scaleHom (S.obj l) (scalarsAt g (hij.trans hjl))) d) =
      (sHomComp _ _ _).app d
        ((sHomComp _ _ _).app d ((S.map i j).app d σ,
          constSimplex (scaleHom (S.obj j) (scalarsAt g hij)) d),
        (sHomComp _ _ _).app d ((S.map j l).app d τ,
          constSimplex (scaleHom (S.obj l) (scalarsAt g hjl)) d))
    rw [h, scalarsAt_trans g hij hjl, ← scaleHom_mul, ← sHomComp_constSimplex, sHomComp_assoc,
      sHomComp_assoc]
    refine congrArg (fun a => (sHomComp _ _ _).app d ((S.map i j).app d σ, a)) ?_
    rw [← sHomComp_assoc, ← sHomComp_assoc]
    refine congrArg (fun a => (sHomComp _ _ _).app d
      (a, constSimplex (scaleHom (S.obj l) (scalarsAt g hjl)) d)) ?_
    exact sHomComp_scaleHom _ _ _ fun n θ =>
      pushScalars_scalarsAt g hij hjl (hS j l d τ n θ hjl)

/-- The map of positions of a simplex of a mapping object is the one of the arrow below it. -/
theorem positions_indexHom {n : ℕ}
    (T : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1))))
      (moduleTuples k).Obj) {i j : SimplicialThickening (ULift.{u} (Fin (n + 1)))}
    {d m : SimplexCategoryᵒᵖ} (σ : (i ⟶[SSet] j).obj d) (θ : d ⟶ m) (h : i.as ≤ j.as) :
    positions (((T.map i j).app d σ).1.app m θ).indexHom =
      positions ((toNerveApp (isConstantOnEdges_moduleTuplesToFinPtd k) n T).map
        (homOfLE (show i.as.down ≤ j.as.down from h))) := by
  let G := moduleTuplesToFinPtd k
  let v : d ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ d.unop 0).op
  let F := ((T.map i j).app d σ).1
  have hv : (F.app m θ).indexHom = (F.app (op ⦋0⦌) v).indexHom := by
    have h₁ := indexHom_restrict k F (𝟙 d) θ
    have h₂ := indexHom_restrict k F (𝟙 d) v
    rw [Category.id_comp] at h₁ h₂
    exact h₁.trans h₂.symm
  let P : i ⟶ j := ((i ⟶[SSet] j).map v σ : ComposableArrows (i ⟶ j) 0).obj 0
  have hP : (F.app (op ⦋0⦌) v).indexHom = G.map ((CoherentNerve.underlying T).map P) := by
    have h₁ : (sHom (T.obj i) (T.obj j)).map v ((T.map i j).app d σ) =
        homEquiv' (T.obj i) (T.obj j) ((CoherentNerve.underlying T).map P) := by
      rw [CoherentNerve.underlying_map, Equiv.apply_symm_apply, ← NatTrans.naturality_apply]
      exact congrArg ((T.map i j).app _) (ComposableArrows.ext₀ rfl)
    have h₂ := (congrArg (fun z => G.map ((homEquiv' (T.obj i) (T.obj j)).symm z)) h₁).trans
      (congrArg G.map ((homEquiv' (T.obj i) (T.obj j)).symm_apply_apply _))
    refine Eq.trans ?_ h₂
    change _ = ((((sHom (T.obj i) (T.obj j)).map v ((T.map i j).app d σ)).1).app (op ⦋0⦌)
      (𝟙 (op ⦋0⦌))).indexHom
    change _ = (F.app (op ⦋0⦌) (v ≫ 𝟙 _)).indexHom
    rw [Category.comp_id]
  have hG : G.map ((CoherentNerve.underlying T).map P) =
      G.map ((CoherentNerve.underlying T).map (edgePath i.as j.as h)) := by
    refine (map_underlying_eq_of_hom (isConstantOnEdges_moduleTuplesToFinPtd k) T
      (p := edgePath i.as j.as h) (q := P) ⟨⟨⟨?_⟩⟩⟩).symm
    rintro t (rfl | rfl)
    · exact P.left
    · exact P.right
  exact congrArg positions (hv.trans (hP.trans hG))

/-- The arrows below a scaled functor. -/
theorem underlying_scaledFunctor_map (hS : IsScaledBy S g) {i j : SimplicialThickening J}
    (p : i ⟶ j) : (CoherentNerve.underlying (scaledFunctor hS)).map p =
      (CoherentNerve.underlying S).map p ≫
        scaleHom (S.obj j) (scalarsAt g (SimplicialThickening.Path.le p)) := by
  change _ = (show S.obj i ⟶ S.obj j from (CoherentNerve.underlying S).map p) ≫
    scaleHom (S.obj j) (scalarsAt g (SimplicialThickening.Path.le p))
  rw [CoherentNerve.underlying_map]
  refine (homEquiv' (S.obj i) (S.obj j)).symm_apply_eq.2 ?_
  rw [homEquiv'_comp, CoherentNerve.underlying_map, Equiv.apply_symm_apply, ← constSimplex_zero]
  rfl

/-- A map of simplices keeps the scaled functors. -/
theorem scaledFunctor_comp {J' : Type u} [LinearOrder J'] (f : J' →o J) (hS : IsScaledBy S g)
    (hS' : IsScaledBy ((SimplicialThickening.functor f).comp SSet S) (f.monotone.functor ⋙ g)) :
    scaledFunctor hS' = (SimplicialThickening.functor f).comp SSet (scaledFunctor hS) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  refine (Category.comp_id _).trans ?_
  rfl

/-- The pointed finite sets below chains of maps with scalars. -/
def ScaledSet.toNFin (K : Type u) [CommMonoid K] :
    (nerve (ScaledSet.{u + 1} K) : SSet.{u + 1}) ⟶ NFin.{u + 1} where
  app _ := ↾fun x => x ⋙ ScaledSet.forget K
  naturality _ _ _ := rfl

variable {A : SSet.{u + 1}} (s : A ⟶ moduleFamily k)
  (g : A ⟶ (nerve (ScaledSet.{u + 1} k) : SSet.{u + 1}))
  (h : g ≫ ScaledSet.toNFin k = s ≫ moduleFamilyToNFin k)

/-- The scalars of the arrows of a simplex, on the order of its vertices. -/
@[reducible] def scalarsOf {d : SimplexCategoryᵒᵖ} (a : A.obj d) :
    ULift.{u} (Fin (d.unop.len + 1)) ⥤ ScaledSet.{u + 1} k :=
  CoherentNerve.down.{u} _ ⋙ (show ComposableArrows (ScaledSet.{u + 1} k) d.unop.len from g.app d a)

include h in
/-- The scalars belong to the maps of positions. -/
theorem isScaledBy_app {d : SimplexCategoryᵒᵖ} (a : A.obj d) :
    IsScaledBy (s.app d a) (scalarsOf g a) := by
  intro i j d' σ n θ hij
  refine (positions_indexHom (n := d.unop.len) (s.app d a) σ θ hij).trans ?_
  have e : (show ComposableArrows (ScaledSet.{u + 1} k) d.unop.len from g.app d a) ⋙
      ScaledSet.forget k = toNerveApp (isConstantOnEdges_moduleTuplesToFinPtd k) d.unop.len
        (s.app d a) := ConcreteCategory.congr_hom (NatTrans.congr_app h d) a
  rw [← e]
  rfl

/-- **Multiples of a map to the family of modules** by scalars of the arrows of its source. -/
def scaledMap : A ⟶ moduleFamily k where
  app d := ↾fun a => scaledFunctor (isScaledBy_app s g h a)
  naturality d d' f := by
    ext a
    have key : ∀ (T : EnrichedFunctor SSet.{u}
        (SimplicialThickening (ULift.{u} (Fin (d'.unop.len + 1)))) (moduleTuples k).Obj)
        (g' : ULift.{u} (Fin (d'.unop.len + 1)) ⥤ ScaledSet.{u + 1} k) (hT : IsScaledBy T g'),
        T = (SimplicialThickening.functor f.unop.toOrderHom.uliftMap).comp SSet (s.app d a) →
        g' = f.unop.toOrderHom.uliftMap.monotone.functor ⋙ scalarsOf g a →
          scaledFunctor hT = (SimplicialThickening.functor f.unop.toOrderHom.uliftMap).comp SSet
            (scaledFunctor (isScaledBy_app s g h a)) := by
      rintro T g' hT rfl rfl
      exact scaledFunctor_comp _ _ hT
    refine key _ _ (isScaledBy_app s g h _) (NatTrans.naturality_apply s f a) ?_
    change CoherentNerve.down.{u} _ ⋙ g.app d' (A.map f a) = _
    rw [NatTrans.naturality_apply]
    rfl

/-- Multiplication by scalars keeps the algebras. -/
theorem scaledMap_comp_algebra :
    scaledMap s g h ≫ moduleFamilyToAlgebra k = s ≫ moduleFamilyToAlgebra k := by
  ext d a
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  refine (Category.comp_id _).trans ?_
  ext d' σ
  exact Subtype.ext (Functor.functorHom_ext fun n θ => Category.comp_id _)

/-- Multiplication by scalars keeps the positions. -/
theorem scaledMap_comp_nFin :
    scaledMap s g h ≫ moduleFamilyToNFin k = s ≫ moduleFamilyToNFin k := by
  ext d a
  let T : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
    (moduleTuples k).Obj := s.app d a
  refine congrArg (CoherentNerve.up.{u} _ ⋙ ·) ?_
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j hij => heq_of_eq ?_
  change (moduleTuplesToFinPtd k).map ((CoherentNerve.underlying
      (scaledFunctor (isScaledBy_app s g h a))).map (edgePath i j (leOfHom hij))) =
    (moduleTuplesToFinPtd k).map ((CoherentNerve.underlying T).map (edgePath i j (leOfHom hij)))
  refine (congrArg (moduleTuplesToFinPtd k).map
    (underlying_scaledFunctor_map (isScaledBy_app s g h a) _)).trans ?_
  exact ((moduleTuplesToFinPtd k).map_comp _ _).trans (Category.comp_id _)

/-- Multiplication by scalars keeps the base. -/
theorem scaledMap_proj : scaledMap s g h ≫ moduleFamilyProj k = s ≫ moduleFamilyProj k :=
  (comp_lift _ _ _).trans ((congrArg₂ lift (scaledMap_comp_algebra s g h)
    (scaledMap_comp_nFin s g h)).trans (comp_lift _ _ _).symm)

/-- Multiplication by scalars is natural in the source. -/
theorem comp_scaledMap {A' : SSet.{u + 1}} (f : A' ⟶ A) (h' : (f ≫ g) ≫ ScaledSet.toNFin k =
    (f ≫ s) ≫ moduleFamilyToNFin k) : scaledMap (f ≫ s) (f ≫ g) h' = f ≫ scaledMap s g h :=
  rfl

/-- Equal maps and scalars have equal multiples. -/
theorem scaledMap_congr {s' : A ⟶ moduleFamily k}
    {g' : A ⟶ (nerve (ScaledSet.{u + 1} k) : SSet.{u + 1})}
    (h' : g' ≫ ScaledSet.toNFin k = s' ≫ moduleFamilyToNFin k) (hs : s = s') (hg : g = g') :
    scaledMap s g h = scaledMap s' g' h' := by
  subst hs hg
  rfl

/-- Maps with the same scalars have the same multiples. -/
theorem scaledMap_ext {g' : A ⟶ (nerve (ScaledSet.{u + 1} k) : SSet.{u + 1})}
    (h' : g' ≫ ScaledSet.toNFin k = s ≫ moduleFamilyToNFin k)
    (hg : ∀ {d : SimplexCategoryᵒᵖ} (a : A.obj d) {i j : ULift.{u} (Fin (d.unop.len + 1))}
      (hij : i ≤ j), extendScalars ((scalarsOf g a).map (homOfLE hij)).scalar =
        extendScalars ((scalarsOf g' a).map (homOfLE hij)).scalar) :
    scaledMap s g h = scaledMap s g' h' := by
  ext d a
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  refine (Category.comp_id _).trans ?_
  ext d' σ
  let σ' : ComposableArrows (i ⟶ j) d'.unop.len := σ
  have e : ∀ {p : ℕ}, (scalarsAt (scalarsOf g a) (SimplicialThickening.Path.le (σ'.obj 0)) :
      Fin p → k) = scalarsAt (scalarsOf g' a) (SimplicialThickening.Path.le (σ'.obj 0)) :=
    funext fun p => congrFun (hg a _) p
  exact congrArg (fun c => (sHomComp _ _ _).app d' ((EnrichedFunctor.map (s.app d a) i j).app d' σ,
    constSimplex (scaleHom _ c) d')) e

/-- Where all scalars of a simplex are one, it is kept. -/
theorem scaledMap_app_of_forall {d : SimplexCategoryᵒᵖ} (a : A.obj d)
    (ha : ∀ {i j : ULift.{u} (Fin (d.unop.len + 1))} (hij : i ≤ j),
      ((scalarsOf g a).map (homOfLE hij)).scalar = 1) :
    (scaledMap s g h).app d a = s.app d a := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  refine (Category.comp_id _).trans ?_
  ext d' σ
  let σ' : ComposableArrows (i ⟶ j) d'.unop.len := σ
  have e : ∀ {p : ℕ}, (scalarsAt (scalarsOf g a) (SimplicialThickening.Path.le (σ'.obj 0)) :
      Fin p → k) = 1 := funext fun p => by
    rw [scalarsAt, ha]
    exact extendScalars_one _
  change (sHomComp _ _ _).app d' ((EnrichedFunctor.map (s.app d a) i j).app d' σ, constSimplex
    (scaleHom _ (scalarsAt (scalarsOf g a) (SimplicialThickening.Path.le (σ'.obj 0)))) d') = _
  rw [e, scaleHom_one, sHomComp_constSimplex_id_right]
  rfl

end SatakeTheory

end
