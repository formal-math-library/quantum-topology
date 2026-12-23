import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Adjoints
import Canon.Lemmas.Supplements.LiftedAlgebras.Proofs.Restrictions
import Canon.Lemmas.Supplements.PresentableMorita.Duals.SegalFamily
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.LiftedComparison

/-!
# The simplicial infinity-categories of algebras

Composite algebras of all shapes form a family of infinity-categories, with the restrictions as
maps, and the uple simplicial space of algebras consists of the chains in its members. In the last
two directions only the shapes `(1, …, 1, k)` occur. So the simplicial infinity-category of algebras
is the part of the family at these shapes, and its spaces of chains are the spaces of algebras. The
same holds for algebras with points.

## Main definitions

* `Supplements.lastShape n`: the shapes `(1, …, 1, k)`.
* `Supplements.familyChains n`: the uple simplicial space of chains in the members of a family.
* `Supplements.restrAlgFunctor h`: the family of infinity-categories of algebras.

## Main results

* `Supplements.PointedMorita.exists_family_iso`
* `Supplements.PointedMorita.exists_chains_iso`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.Bridge InfinityCat
open AdditionalLemmas.InfinityTwo (homValue homValue_ext homValue_pre homValue_naturality)
open AdditionalLemmas.SegalCompletion (classifyingFunctor constantFamily constantFamily_mem_core)
open CobordismLurie.AnyUniverse (cellsFunctor)

noncomputable section

namespace Supplements

/-! ## The points of spaces of chains -/

/-- The simplicial set of points of a simplicial space. -/
abbrev pointsOf : SimplicialObject SSet.{u} ⥤ SSet.{u} :=
  (Functor.whiskeringRight _ _ _).obj ((evaluation _ _).obj (op ⦋0⦌))

/-- The points of the spaces of chains of a simplicial set are its simplices. -/
def chainSimplex : classifyingFunctor.{u} ⋙ pointsOf ≅ 𝟭 SSet.{u} :=
  NatIso.ofComponents (fun C => NatIso.ofComponents (fun b =>
    { hom := ↾fun x => homValue (K := SSet.stdSimplex.obj b.unop) (X := C) x.1
        (SimplexCategory.const b.unop ⦋0⦌ 0).op (SSet.stdSimplex.objEquiv.symm (𝟙 b.unop))
      inv := ↾fun σ => ⟨constantFamily σ (op ⦋0⦌), constantFamily_mem_core σ _⟩
      hom_inv_id := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext <| homValue_ext fun _ _ c =>
        (homValue_naturality (K := SSet.stdSimplex.obj b.unop) (X := C) x.1
          (SSet.stdSimplex.objEquiv c).op _ _).symm.trans
            (congrArg₂ (homValue (K := SSet.stdSimplex.obj b.unop) (X := C) x.1)
              (Quiver.Hom.unop_inj (Subsingleton.elim _ _)) (SSet.stdSimplex.objEquiv.injective
                (Category.comp_id (SSet.stdSimplex.objEquiv c))))
      inv_hom_id := ConcreteCategory.hom_ext _ _ fun σ => SSet.yonedaEquiv.apply_symm_apply σ })
      fun {b _} φ => ConcreteCategory.hom_ext _ _ fun x =>
        (homValue_pre (SSet.stdSimplex.map φ.unop) (X := C) x.1 _ _).trans (Eq.trans
          (congrArg₂ (homValue (K := SSet.stdSimplex.obj b.unop) (X := C) x.1)
            (Quiver.Hom.unop_inj (Subsingleton.elim _ _)) (congrArg SSet.stdSimplex.objEquiv.symm
              ((Category.id_comp φ.unop).trans (Category.comp_id φ.unop).symm)))
          (homValue_naturality (K := SSet.stdSimplex.obj b.unop) (X := C) x.1 φ _ _))) fun _ => rfl

variable {X X' : SimplicialObject (SimplicialObject SSet.{u})} {A A' : SimplicialObject SSet.{u}}

/-- If `X` consists of the spaces of chains of `A`, then its points are the simplices of `A`. -/
def pointsOfChainsIso (θ : X ≅ chains A) : X ⋙ pointsOf ≅ A :=
  Functor.isoWhiskerRight θ pointsOf ≪≫ Functor.isoWhiskerLeft A chainSimplex

/-- If `X` consists of spaces of chains, then of those of its points. -/
def chainsOfPointsIso (θ : X ≅ chains A) : chains (X ⋙ pointsOf) ≅ X :=
  Functor.isoWhiskerRight (pointsOfChainsIso θ) classifyingFunctor ≪≫ θ.symm

/-- A point of `X` is the chain that it gives. -/
theorem chainsOfPointsIso_chainPoint (θ : X ≅ chains A) {k : ℕ} (x : ((X _⦋k⦌) _⦋0⦌) _⦋0⦌) :
    (((chainsOfPointsIso θ).hom.app (op ⦋k⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (chainPoint (Φ := X ⋙ pointsOf) x) = x := by
  let y : ((chains A _⦋k⦌) _⦋0⦌) _⦋0⦌ := ((θ.hom.app (op ⦋k⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) x
  have h : ((classifyingFunctor.map ((pointsOfChainsIso θ).hom.app (op ⦋k⦌))).app (op ⦋0⦌)).app
      (op ⦋0⦌) (chainPoint (Φ := X ⋙ pointsOf) x) = y :=
    (Subtype.ext (homValue_ext fun _ _ c => NatTrans.naturality_apply
      ((pointsOfChainsIso θ).hom.app (op ⦋k⦌)) (SSet.stdSimplex.objEquiv c).op x)).trans
        (((chainSimplex.app (A _⦋k⦌)).app (op ⦋0⦌)).hom_inv_id_apply y)
  exact (congrArg (((θ.inv.app (op ⦋k⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) h).trans
    ((((θ.app (op ⦋k⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)).hom_inv_id_apply x)

section Naturality

variable {θ : X ≅ chains A} {θ' : X' ≅ chains A'} {f : X ⟶ X'} {g : A ⟶ A'}
  (h : θ.hom ≫ Functor.whiskerRight g classifyingFunctor = f ≫ θ'.hom)

include h

/-- The simplices that the points are depend naturally on the spaces of chains. -/
theorem pointsOfChainsIso_naturality :
    (pointsOfChainsIso θ).hom ≫ g = Functor.whiskerRight f pointsOf ≫
      (pointsOfChainsIso θ').hom := by
  refine NatTrans.ext (funext fun a => ?_)
  have e₁ : chainSimplex.hom.app (A.obj a) ≫ g.app a =
      pointsOf.map (classifyingFunctor.map (g.app a)) ≫ chainSimplex.hom.app (A'.obj a) :=
    (chainSimplex.hom.naturality (g.app a)).symm
  have e₂ : pointsOf.map (θ.hom.app a) ≫ pointsOf.map (classifyingFunctor.map (g.app a)) =
      pointsOf.map (f.app a) ≫ pointsOf.map (θ'.hom.app a) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg pointsOf.map (NatTrans.congr_app h a)
  show (pointsOf.map (θ.hom.app a) ≫ chainSimplex.hom.app (A.obj a)) ≫ g.app a =
    pointsOf.map (f.app a) ≫ pointsOf.map (θ'.hom.app a) ≫ chainSimplex.hom.app (A'.obj a)
  rw [Category.assoc, e₁, reassoc_of% e₂]

/-- The chains that the points give depend naturally on the spaces of chains. -/
theorem chainsOfPointsIso_naturality : (chainsOfPointsIso θ).hom ≫ f =
    Functor.whiskerRight (Functor.whiskerRight f pointsOf) classifyingFunctor ≫
      (chainsOfPointsIso θ').hom := by
  refine (cancel_mono θ'.hom).1 ?_
  show ((Functor.whiskerRight (pointsOfChainsIso θ).hom classifyingFunctor ≫ θ.inv) ≫ f) ≫ θ'.hom =
    (Functor.whiskerRight (Functor.whiskerRight f pointsOf) classifyingFunctor ≫
      Functor.whiskerRight (pointsOfChainsIso θ').hom classifyingFunctor ≫ θ'.inv) ≫ θ'.hom
  rw [Category.assoc, ← h, Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, ← Functor.whiskerRight_comp, ← Functor.whiskerRight_comp]
  exact congrArg (fun t => Functor.whiskerRight t classifyingFunctor)
    (pointsOfChainsIso_naturality h)

end Naturality

/-! ## The shapes of the last two directions -/

/-- The shapes `(1, …, 1, k)`. -/
def lastShape (n : ℕ) : SimplexCategory ⥤ (Fin n → SimplexCategory) :=
  Functor.pi' fun i => if (i : ℕ) + 1 < n then (Functor.const _).obj ⦋1⦌ else 𝟭 _

/-- The uple simplicial space of chains in the members of a family. -/
def familyChains (n : ℕ) :
    ((Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) ⥤ NUpleSimplicialSpace.{u} (n + 1) :=
  (Functor.whiskeringRight _ _ _).obj classifyingFunctor ⋙ Functor.uncurry ⋙
    (Functor.whiskeringLeft _ _ _).obj
      (Functor.prod' (initFunctor n).op (Pi.eval (fun _ => SimplexCategory) (Fin.last n)).op)

/-- The first directions of the cells in the last two directions. -/
theorem cellIndexFunctor_comp_initFunctor (n : ℕ) :
    cellIndexFunctor n (n + 1) ⋙ initFunctor n = CategoryTheory.Prod.fst _ _ ⋙ lastShape n := by
  refine Functor.pi_ext _ _ fun i => (Functor.pi'_eval (fun i : Fin (n + 1) =>
    if (i : ℕ) + 1 < n then (Functor.const _).obj ⦋1⦌
    else if (i : ℕ) + 1 = n then CategoryTheory.Prod.fst SimplexCategory SimplexCategory
    else if (i : ℕ) = n then CategoryTheory.Prod.snd _ _
    else (Functor.const _).obj ⦋0⦌) i.castSucc).trans (Eq.trans ?_
      (congrArg (CategoryTheory.Prod.fst _ _ ⋙ ·) (Functor.pi'_eval (fun i : Fin n =>
        if (i : ℕ) + 1 < n then (Functor.const _).obj ⦋1⦌ else 𝟭 SimplexCategory) i)).symm)
  have := i.2
  rw [Fin.val_castSucc]
  split_ifs <;> first | rfl | omega

/-- The last direction of the cells in the last two directions. -/
theorem cellIndexFunctor_comp_eval_last (n : ℕ) :
    cellIndexFunctor n (n + 1) ⋙ Pi.eval (fun _ => SimplexCategory) (Fin.last n) =
      CategoryTheory.Prod.snd _ _ :=
  (Functor.pi'_eval _ _).trans (by simp)

/-- The cells in the last two directions have the shapes `(1, …, 1, k)`. -/
def cellShapesIso (n : ℕ) : (prodOpEquiv SimplexCategory).inverse ⋙
    (cellIndexFunctor n (n + 1)).op ⋙ Functor.prod' (initFunctor n).op
      (Pi.eval (fun _ => SimplexCategory) (Fin.last n)).op ≅ (lastShape n).op.prod (𝟭 _) :=
  eqToIso (congrArg₂ (fun F G => (prodOpEquiv SimplexCategory).inverse ⋙ Functor.prod' F.op G.op)
    (cellIndexFunctor_comp_initFunctor n) (cellIndexFunctor_comp_eval_last n))

/-- The cells in the last two directions are the chains in the members of the shapes
`(1, …, 1, k)`. -/
def familyChainsCellsIso (n : ℕ) : familyChains.{u} n ⋙ cellsFunctor n ≅
    (Functor.whiskeringLeft _ _ _).obj (lastShape n).op ⋙
      (Functor.whiskeringRight _ _ _).obj classifyingFunctor :=
  NatIso.ofComponents (fun 𝒜 => Functor.curry.mapIso (Functor.isoWhiskerRight (cellShapesIso n)
    (Functor.uncurry.obj (𝒜 ⋙ classifyingFunctor))) ≪≫ NatIso.ofComponents fun a =>
      NatIso.ofComponents fun b => Iso.refl _) fun {𝒜 𝒜'} f =>
        NatTrans.ext <| funext fun a => NatTrans.ext <| funext fun b => by
          let τ := Functor.uncurry.map (Functor.whiskerRight f classifyingFunctor)
          let g := (cellShapesIso n).hom.app (a, b)
          show τ.app _ ≫ (Functor.uncurry.obj (𝒜' ⋙ classifyingFunctor)).map g ≫ 𝟙 _ =
            ((Functor.uncurry.obj (𝒜 ⋙ classifyingFunctor)).map g ≫ 𝟙 _) ≫ τ.app _
          rw [Category.comp_id, Category.comp_id]
          exact (τ.naturality g).symm

variable {n : ℕ}

section Cells

variable {Y Y' : NUpleSimplicialSpace.{u} (n + 1)} {𝒜 𝒜' : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}

/-- The cells of an uple simplicial space of chains in its last two directions. -/
def cellsChainsIso (c : Y ≅ (familyChains n).obj 𝒜) : Y.cells n ≅ chains ((lastShape n).op ⋙ 𝒜) :=
  (cellsFunctor n).mapIso c ≪≫ (familyChainsCellsIso n).app 𝒜

/-- The cells depend naturally on the uple simplicial space. -/
theorem cellsChainsIso_naturality {c : Y ≅ (familyChains n).obj 𝒜}
    {c' : Y' ≅ (familyChains n).obj 𝒜'} {f : Y ⟶ Y'} {g : 𝒜 ⟶ 𝒜'}
    (h : c.hom ≫ (familyChains n).map g = f ≫ c'.hom) :
    (cellsChainsIso c).hom ≫ Functor.whiskerRight (Functor.whiskerLeft _ g) classifyingFunctor =
      (cellsFunctor n).map f ≫ (cellsChainsIso c').hom := by
  have e := congrArg (cellsFunctor n).map h
  rw [Functor.map_comp, Functor.map_comp] at e
  exact (CommSq.horiz_comp ⟨e⟩ ⟨((familyChainsCellsIso n).hom.naturality g).symm⟩).w

end Cells

/-! ## Families of algebras -/

section Algebras

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} n}
  {P : ∀ I : Fin n → SimplexCategory, (NDelta.over.{u} I ⟶ C) → Prop}

/-- The infinity-categories of algebras with a stable property, with their restrictions. -/
def restrAlgFunctor (h : PredStable p P) : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u} where
  obj I := predAlg p P I.unop
  map f := restrAlg h f.unop
  map_id _ := FurtherTheory.restrAlg_id h _
  map_comp _ _ := FurtherTheory.restrAlg_comp h _ _

/-- The uple simplicial space of algebras consists of the chains in their family. -/
def predUpleIso (h : PredStable p P) : predUple h ≅ (familyChains n).obj (restrAlgFunctor h) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => (Category.comp_id _).trans
    ((coreMap_comp _ _).trans (Category.id_comp _).symm)

end Algebras

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V}

namespace IsMonoidalFibration

variable (h : IsMonoidalFibration q w) (hn : 1 ≤ n) (k : SegalGamma)

/-- The infinity-categories of lifted algebras, with their restrictions. -/
abbrev liftedFamily : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u} :=
  restrAlgFunctor (h.predStable_isLifted hn k)

/-- The infinity-categories of composite algebras, with their restrictions. -/
abbrev compositeFamily : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u} :=
  restrAlgFunctor ((exists_predStable_deltaPower h.base hn h.good).1 k)

/-- The map that forgets the points of lifted algebras. -/
def forgetFamily : h.liftedFamily hn k ⟶ h.compositeFamily hn k where
  app I := h.forgetAlg k I.unop
  naturality _ _ f := restrAlg_comp_forgetAlg h hn f.unop

/-- Forgetting points acts on the chains of lifted algebras. -/
theorem predUpleIso_naturality :
    (predUpleIso (h.predStable_isLifted hn k)).hom ≫ (familyChains n).map (h.forgetFamily hn k) =
      (h.forget hn).app k ≫
        (predUpleIso ((exists_predStable_deltaPower h.base hn h.good).1 k)).hom :=
  NatTrans.ext (funext fun _ => (Category.id_comp _).trans (Category.comp_id _).symm)

end IsMonoidalFibration

namespace PointedMorita

variable (P : PointedMorita q w n) (h : IsPointing q w) (hn : 1 ≤ n) (k : SegalGamma)

include h hn

/-- The algebras with and without points are the chains of lifted and of composite algebras. -/
theorem exists_familyChains_iso :
    ∃ (a : P.pointed.obj k ≅ (familyChains n).obj (h.isMonoidalFibration.liftedFamily hn k))
      (b : P.plain.obj k ≅ (familyChains n).obj (h.isMonoidalFibration.compositeFamily hn k)),
      a.hom ≫ (familyChains n).map (h.isMonoidalFibration.forgetFamily hn k) =
        P.forget.app k ≫ b.hom := by
  obtain ⟨a, b, hab⟩ := P.exists_iso_liftedAlgebras h hn
  exact ⟨a.app k ≪≫ predUpleIso _, b.app k ≪≫ predUpleIso _, (CommSq.horiz_comp
    ⟨NatTrans.congr_app hab k⟩ ⟨h.isMonoidalFibration.predUpleIso_naturality hn k⟩).w⟩

/-- **The simplicial infinity-categories of algebras with and without points** are the lifted and
the composite algebras of the shapes `(1, …, 1, k)`, with their restrictions. -/
theorem exists_family_iso :
    ∃ (α : lastFamily (P.pointed.obj k) ≅
        (lastShape n).op ⋙ h.isMonoidalFibration.liftedFamily hn k)
      (β : lastFamily (P.plain.obj k) ≅
        (lastShape n).op ⋙ h.isMonoidalFibration.compositeFamily hn k),
      α.hom ≫ Functor.whiskerLeft _ (h.isMonoidalFibration.forgetFamily hn k) =
        Functor.whiskerRight ((cellsFunctor n).map (P.forget.app k)) pointsOf ≫ β.hom :=
  have ⟨a, b, hab⟩ := P.exists_familyChains_iso h hn k
  ⟨pointsOfChainsIso (cellsChainsIso a), pointsOfChainsIso (cellsChainsIso b),
    pointsOfChainsIso_naturality (cellsChainsIso_naturality hab)⟩

/-- **The spaces of chains** of the simplicial infinity-categories of algebras with and without
points are the spaces of such algebras. -/
theorem exists_chains_iso :
    ∃ (e : chains (lastFamily (P.pointed.obj k)) ≅ (P.pointed.obj k).cells n)
      (e' : chains (lastFamily (P.plain.obj k)) ≅ (P.plain.obj k).cells n),
      (∀ (r : ℕ) (x : lastFamily (P.pointed.obj k) _⦋r⦌ _⦋0⦌),
        ((e.hom.app (op ⦋r⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (chainPoint x) = x) ∧
      (∀ (r : ℕ) (x : lastFamily (P.plain.obj k) _⦋r⦌ _⦋0⦌),
        ((e'.hom.app (op ⦋r⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (chainPoint x) = x) ∧
      e.hom ≫ (cellsFunctor n).map (P.forget.app k) =
        Functor.whiskerRight (Functor.whiskerRight ((cellsFunctor n).map (P.forget.app k)) pointsOf)
          classifyingFunctor ≫ e'.hom :=
  have ⟨a, b, hab⟩ := P.exists_familyChains_iso h hn k
  ⟨chainsOfPointsIso (cellsChainsIso a), chainsOfPointsIso (cellsChainsIso b),
    fun _ => chainsOfPointsIso_chainPoint _, fun _ => chainsOfPointsIso_chainPoint _,
    chainsOfPointsIso_naturality (cellsChainsIso_naturality hab)⟩

end PointedMorita

end Supplements

end
