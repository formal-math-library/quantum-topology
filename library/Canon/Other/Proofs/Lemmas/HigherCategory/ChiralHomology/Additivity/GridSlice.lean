import Canon.Other.Proofs.HigherCategory.FactorizationHomology.Algebra
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.PartialGrid
import Canon.Other.Proofs.Lemmas.HigherCategory.FactorizationHomology.LittleDiscsKan
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.Opposite
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.SliceAlong
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Arrows from discs into partial grids

In the opposite category of little discs the slice over `m` discs, pulled back to partial grids, is
a right fibration over them whose vertices are the arrows from `m` discs into the discs of partial
grids. Their maps of pointed sets send it to the nerve of the pointed maps out of `m` into occupied
cells, and those with an inert map form its inert part.

## Main definitions

* `Canon.PartialGrid.gridSlice`, with `toPointedMaps` and `inertSlice`

## Main results

* `Canon.PartialGrid.isRightFibration_toPointedMaps`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd)

namespace Canon

/-- The simplicial functor of opposite categories to an ordinary category. -/
def CoherentProjection.op {C : Type} [EnrichedCategory SSet.{0} C] {D : Type} [Category.{0} D]
    (P : CoherentProjection C D) : CoherentProjection Cᵒᵖ Dᵒᵖ where
  obj x := Opposite.op (P.obj x.unop)
  map f := (P.map f).op
  map_restrict u f := congrArg Quiver.Hom.op (P.map_restrict u f)
  map_id x L := congrArg Quiver.Hom.op (P.map_id x.unop L)
  map_comp f g := congrArg Quiver.Hom.op (P.map_comp g f)

namespace coherentNerve

variable {C : Type} [EnrichedCategory SSet.{0} C]

/-- An object, on the category with one map. -/
def objInclusion (A : C) : CoherentInclusion C (Discrete PUnit) where
  obj _ := A
  map _ L := (eId SSet.{0} A).app L PUnit.unit
  map_restrict _ _ _ u := (NatTrans.naturality_apply (eId SSet.{0} A) u PUnit.unit).symm
  map_id _ _ := rfl
  map_comp _ _ _ := (coherentTriangle.eId_comp_apply _).symm

/-- An object as a vertex of the coherent nerve. -/
noncomputable def objVertexOf (A : C) :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌) :=
  (objInclusion A).ofNerve.app _ (ComposableArrows.mk₀ ⟨PUnit.unit⟩)

end coherentNerve

namespace LittleDiscs

variable {n : ℕ}

instance kanComplex_op_hom (X Y : (LittleDiscs n)ᵒᵖ) : SSet.KanComplex (X ⟶[SSet.{0}] Y) :=
  kanComplex_homSpace n Y.unop.index X.unop.index

instance quasicategory_op_nerve :
    SSet.Quasicategory (SimplicialNerve (ForgetEnrichment SSet.{0} (LittleDiscs n)ᵒᵖ)) := by
  have : ∀ X Y : ForgetEnrichment SSet.{0} (LittleDiscs n)ᵒᵖ,
      SSet.KanComplex (X ⟶[SSet.{0}] Y) := fun X Y ↦
    kanComplex_op_hom (ForgetEnrichment.to _ X) (ForgetEnrichment.to _ Y)
  exact SimplicialNerve.quasicategory

end LittleDiscs

namespace PartialGrid

open coherentNerve

variable (n : ℕ) (m : SegalGamma)

/-- The object `m` of the opposite category of little discs, as a vertex. -/
noncomputable abbrev discsVertex :
    (SimplicialNerve (ForgetEnrichment SSet.{0} (LittleDiscs n)ᵒᵖ)).obj (op ⦋0⦌) :=
  objVertexOf (op (LittleDiscs.of m))

/-- The arrows from `m` discs into the discs of partial grids, over the opposite of partial
grids. -/
noncomputable abbrev gridSlice :
    (SSet.overVertex (discsVertex n m) ⊗ nerve (PartialGrid n)ᵒᵖ).Subcomplex :=
  sliceAlong (toLittleDiscs n).op (discsVertex n m)

/-- The projection to partial grids. -/
noncomputable abbrev gridSliceBase : (gridSlice n m : SSet.{0}) ⟶ nerve (PartialGrid n)ᵒᵖ :=
  sliceAlongBase (toLittleDiscs n).op (discsVertex n m)

/-- The pointed maps out of `m` into the occupied cells, opposite. -/
abbrev PointedMaps : Type := (StructuredArrow m (occupied n))ᵒᵖ

/-- Forgetting the pointed map. -/
noncomputable abbrev pointedMapsBase : PointedMaps n m ⥤ (PartialGrid n)ᵒᵖ :=
  (StructuredArrow.proj m (occupied n)).op

/-- The projection of little discs, opposite, as a map of nerves. -/
noncomputable abbrev toGammaOp :
    SimplicialNerve (ForgetEnrichment SSet.{0} (LittleDiscs n)ᵒᵖ) ⟶ nerve SegalGammaᵒᵖ :=
  (LittleDiscs.projection n).op.toNerve

/-- On partial grids the pointed sets are those of occupied cells. -/
theorem ofNerve_toGammaOp :
    (toLittleDiscs n).op.ofNerve ≫ toGammaOp n = nerveMap (occupied n).op :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
      ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {n m} {k k' : SimplexCategoryᵒᵖ}

/-- The pointed maps under a simplex. -/
noncomputable def gammaChain (x : (gridSlice n m : SSet.{0}).obj k) :
    ComposableArrows SegalGammaᵒᵖ (k.unop.len + 1) :=
  (toGammaOp n).app _ x.1.1.1

theorem gammaChain_comp_castSucc (x : (gridSlice n m : SSet.{0}).obj k) :
    (SSet.overVertex.initialFace k.unop).toOrderHom.monotone.functor ⋙ gammaChain x =
      x.1.2 ⋙ (occupied n).op := by
  have h : (SSet.overVertex.forget (discsVertex n m)).app k x.1.1 =
      (toLittleDiscs n).op.ofNerve.app k x.1.2 := x.2
  exact ((NatTrans.naturality_apply (toGammaOp n) (SSet.overVertex.initialFace k.unop).op
      x.1.1.1).symm.trans (congrArg ((toGammaOp n).app k) h)).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (ofNerve_toGammaOp n) k) x.1.2)

theorem gammaChain_castSucc (x : (gridSlice n m : SSet.{0}).obj k) (i : Fin (k.unop.len + 1)) :
    (gammaChain x).obj i.castSucc = op (x.1.2.obj i).unop.size :=
  Functor.congr_obj (gammaChain_comp_castSucc x) i

theorem gammaChain_last (x : (gridSlice n m : SSet.{0}).obj k) :
    (gammaChain x).obj (Fin.last _) = op m :=
  (congrArg (fun c : ComposableArrows SegalGammaᵒᵖ 0 ↦ c.obj 0)
    ((NatTrans.naturality_apply (toGammaOp n)
      (SimplexCategory.const ⦋0⦌ ⦋k.unop.len + 1⦌ (Fin.last _)).op x.1.1.1).symm.trans
        (congrArg ((toGammaOp n).app _) x.1.1.2)) :)

/-- The pointed map of the arrow at a vertex of a simplex. -/
noncomputable def pointedMap (x : (gridSlice n m : SSet.{0}).obj k) (i : Fin (k.unop.len + 1)) :
    m ⟶ (x.1.2.obj i).unop.size :=
  (eqToHom (gammaChain_castSucc x i).symm ≫ (gammaChain x).map (homOfLE (Fin.le_last _)) ≫
    eqToHom (gammaChain_last x)).unop

theorem pointedMap_comp (x : (gridSlice n m : SSet.{0}).obj k) {i j : Fin (k.unop.len + 1)}
    (u : i ⟶ j) : pointedMap x j ≫ (occupied n).map (x.1.2.map u).unop = pointedMap x i := by
  refine Quiver.Hom.op_inj ?_
  show ((occupied n).map (x.1.2.map u).unop).op ≫
    (eqToHom (gammaChain_castSucc x j).symm ≫ (gammaChain x).map (homOfLE (Fin.le_last _)) ≫
      eqToHom (gammaChain_last x)) =
    eqToHom (gammaChain_castSucc x i).symm ≫ (gammaChain x).map (homOfLE (Fin.le_last _)) ≫
      eqToHom (gammaChain_last x)
  have h : (gammaChain x).map (homOfLE (Fin.castSucc_le_castSucc_iff.2 u.le)) =
      eqToHom (gammaChain_castSucc x i) ≫ ((occupied n).map (x.1.2.map u).unop).op ≫
        eqToHom (gammaChain_castSucc x j).symm :=
    Functor.congr_hom (gammaChain_comp_castSucc x) u
  rw [show homOfLE (Fin.le_last i.castSucc) =
      homOfLE (Fin.castSucc_le_castSucc_iff.2 u.le) ≫ homOfLE (Fin.le_last j.castSucc) from rfl,
    Functor.map_comp, h]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact (Category.assoc _ _ _).symm

/-- Chains of pointed maps are known by the chains of partial grids and the maps. -/
theorem pointedMaps_ext {J : Type} [Category J] {F F' : J ⥤ PointedMaps n m}
    (hobj : ∀ j, F.obj j = F'.obj j)
    (hmap : ∀ {i j : J} (u : i ⟶ j), (F.map u).unop.right ≍ (F'.map u).unop.right) : F = F' := by
  refine Functor.hext hobj fun i j u ↦ ?_
  have key : ∀ {A A' B B' : StructuredArrow m (occupied n)} (_ : A = A') (_ : B = B')
      (a : A ⟶ B) (a' : A' ⟶ B'), a.right ≍ a'.right → a.op ≍ a'.op := by
    rintro A _ B _ rfl rfl a a' h
    rw [StructuredArrow.hom_ext a a' (eq_of_heq h)]
  exact key (congrArg unop (hobj j)) (congrArg unop (hobj i)) _ _ (hmap u)

/-- The chain of pointed maps of a simplex. -/
noncomputable def pointedChain (x : (gridSlice n m : SSet.{0}).obj k) :
    Fin (k.unop.len + 1) ⥤ PointedMaps n m where
  obj i := op (StructuredArrow.mk (pointedMap x i))
  map {i j} u := (StructuredArrow.homMk (x.1.2.map u).unop (pointedMap_comp x u)).op
  map_id i := by exact Quiver.Hom.unop_inj (StructuredArrow.hom_ext _ _
    (congrArg Quiver.Hom.unop (x.1.2.map_id i)))
  map_comp u u' := by exact Quiver.Hom.unop_inj (StructuredArrow.hom_ext _ _
    (congrArg Quiver.Hom.unop (x.1.2.map_comp u u')))

/-- Restricted simplices have the restricted pointed maps. -/
theorem pointedMap_map (g : k ⟶ k') (x : (gridSlice n m : SSet.{0}).obj k)
    (i : Fin (k'.unop.len + 1)) :
    pointedMap ((gridSlice n m : SSet.{0}).map g x) i ≍
      pointedMap x (g.unop.toOrderHom i) := by
  have hg : gammaChain ((gridSlice n m : SSet.{0}).map g x) =
      (SSet.overVertex.extendLast g.unop).toOrderHom.monotone.functor ⋙ gammaChain x :=
    NatTrans.naturality_apply (toGammaOp n) (SSet.overVertex.extendLast g.unop).op x.1.1.1
  have key : ∀ (c : ComposableArrows SegalGammaᵒᵖ (k'.unop.len + 1)),
      c = (SSet.overVertex.extendLast g.unop).toOrderHom.monotone.functor ⋙ gammaChain x →
      c.map (homOfLE (Fin.le_last i.castSucc)) ≍
        (gammaChain x).map (homOfLE (Fin.le_last (g.unop.toOrderHom i).castSucc)) := by
    rintro _ rfl
    have hh : ∀ {a a' b b' : Fin (k.unop.len + 1 + 1)} (u : a ⟶ b) (u' : a' ⟶ b'),
        a = a' → b = b' → (gammaChain x).map u ≍ (gammaChain x).map u' := by
      rintro a _ b _ u u' rfl rfl
      rw [Subsingleton.elim u u']
    exact hh ((SSet.overVertex.extendLast g.unop).toOrderHom.monotone.functor.map
      (homOfLE (Fin.le_last i.castSucc))) _ (SSet.overVertex.extendLast_castSucc g.unop i)
      (SSet.overVertex.extendLast_last g.unop)
  have unop_heq : ∀ {A A' B B' : SegalGammaᵒᵖ} (_ : A = A') (_ : B = B') (a : A ⟶ B)
      (a' : A' ⟶ B'), a ≍ a' → a.unop ≍ a'.unop := by
    rintro A _ B _ rfl rfl a a' h
    rw [eq_of_heq h]
  refine unop_heq rfl rfl _ _ ?_
  refine ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans
    ((key _ hg).trans ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm)

variable (n m) in
/-- The pointed maps of the arrows. -/
noncomputable def toPointedMaps : (gridSlice n m : SSet.{0}) ⟶ nerve (PointedMaps n m) where
  app k := ↾pointedChain
  naturality k k' g := ConcreteCategory.hom_ext _ _ fun x ↦ by
    refine pointedMaps_ext (F := pointedChain ((gridSlice n m : SSet.{0}).map g x))
      (F' := g.unop.toOrderHom.monotone.functor ⋙ pointedChain x) (fun i ↦ ?_) fun _ ↦ HEq.rfl
    exact congrArg (fun q ↦ op (StructuredArrow.mk (T := occupied n) q))
      (eq_of_heq (pointedMap_map g x i))

theorem toPointedMaps_proj :
    toPointedMaps n m ≫ nerveMap (pointedMapsBase n m) = gridSliceBase n m :=
  SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    show pointedChain x ⋙ pointedMapsBase n m = x.1.2
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
      ((Category.id_comp _).trans (Category.comp_id _)).symm

variable (n m) in
/-- The pointed maps whose map is inert. -/
noncomputable def inertMaps : (nerve (PointedMaps n m)).Subcomplex :=
  (nerve (PointedMaps n m)).fullSubcomplex_o fun t ↦ SegalGamma.IsInert (t.obj 0).unop.hom

variable (n m) in
/-- The arrows with an inert map. -/
noncomputable def inertSlice : (gridSlice n m : SSet.{0}).Subcomplex :=
  (inertMaps n m).preimage (toPointedMaps n m)

/-- A simplex is in the inert part when its pointed maps are inert. -/
theorem mem_inertSlice_iff (x : (gridSlice n m : SSet.{0}).obj k) :
    x ∈ (inertSlice n m).obj k ↔ ∀ i, SegalGamma.IsInert (pointedMap x i) :=
  ⟨fun h i ↦ h i, fun h i ↦ h i⟩

/-- The arrows are a right fibration over their pointed maps. -/
theorem isRightFibration_toPointedMaps : SSet.IsRightFibration_o (toPointedMaps n m) := by
  intro l i hi
  refine ⟨fun {f g} sq ↦ ?_⟩
  have := isRightFibration_sliceAlong (toLittleDiscs n).op (discsVertex n m) l i hi
  have sq' : CommSq f Λ[l + 1, i].ι (gridSliceBase n m) (g ≫ nerveMap (pointedMapsBase n m)) :=
    ⟨by rw [← toPointedMaps_proj, reassoc_of% sq.w]⟩
  refine ⟨⟨⟨sq'.lift, sq'.fac_left, SSet.yonedaEquiv.injective ?_⟩⟩⟩
  let a := SSet.yonedaEquiv (sq'.lift ≫ toPointedMaps n m)
  let b := SSet.yonedaEquiv g
  have hproj : a ⋙ pointedMapsBase n m = b ⋙ pointedMapsBase n m := by
    have h₀ : (sq'.lift ≫ toPointedMaps n m) ≫ nerveMap (pointedMapsBase n m) =
        g ≫ nerveMap (pointedMapsBase n m) :=
      (Category.assoc _ _ _).trans
        ((congrArg (sq'.lift ≫ ·) toPointedMaps_proj).trans sq'.fac_right)
    have h := congrArg SSet.yonedaEquiv h₀
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at h
    exact h
  -- both have the pointed map of the last vertex, which determines the others
  obtain ⟨z, hz⟩ : ∃ z : (Λ[l + 1, i] : SSet.{0}) _⦋0⦌,
      z.1 = SSet.stdSimplex.obj₀Equiv.symm (Fin.last _) := by
    refine ⟨⟨_, ?_⟩, rfl⟩
    rw [SSet.mem_horn_iff]
    intro h
    have h0 := Set.eq_univ_iff_forall.1 h 0
    simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff] at h0
    rcases h0 with ⟨q, hq⟩ | hq
    · exact absurd hq (Fin.last_pos).ne'
    · exact absurd hq hi.ne
  have hlast : a.obj (Fin.last _) = b.obj (Fin.last _) := by
    have hw : ∀ w : (Δ[l + 1] : SSet.{0}) ⟶ nerve (PointedMaps n m),
        (w.app _ z.1).obj 0 = (SSet.yonedaEquiv w).obj (Fin.last _) := fun w ↦ by
      have e : w.app _ z.1 = (nerve (PointedMaps n m)).map
          (SimplexCategory.const ⦋0⦌ ⦋l + 1⦌ (Fin.last _)).op (SSet.yonedaEquiv w) := by
        rw [hz]
        refine Eq.trans ?_ (NatTrans.naturality_apply w
          (SimplexCategory.const ⦋0⦌ ⦋l + 1⦌ (Fin.last _)).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 _)))
        refine congrArg (w.app _) (SSet.stdSimplex.objEquiv.injective ?_)
        ext x : 3
        rfl
      rw [e]
      rfl
    refine (hw _).symm.trans (Eq.trans ?_ (hw g))
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (sq'.fac_left) (op ⦋0⦌)) z
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋0⦌)) z
    exact congrArg (fun c : ComposableArrows _ 0 ↦ c.obj 0)
      ((congrArg ((toPointedMaps n m).app _) h₁).trans h₂)
  have hobj : ∀ j, a.obj j = b.obj j := fun j ↦ by
    have e : ∀ (A B A' B' : StructuredArrow m (occupied n)) (u : B ⟶ A) (u' : B' ⟶ A'),
        B = B' → A.right = A'.right → u.right ≍ u'.right → op A = op A' := by
      intro A B A' B' u u' hB hA hu
      subst hB
      obtain ⟨⟨⟩, Ar, Ah⟩ := A
      obtain ⟨⟨⟩, Ar', Ah'⟩ := A'
      obtain rfl : Ar = Ar' := hA
      obtain rfl : Ah = Ah' :=
        (StructuredArrow.w u).symm.trans (by rw [eq_of_heq hu]; exact StructuredArrow.w u')
      rfl
    refine e _ _ _ _ (a.map (homOfLE (Fin.le_last j))).unop (b.map (homOfLE (Fin.le_last j))).unop
      (congrArg unop hlast) (congrArg unop (Functor.congr_obj hproj j)) ?_
    exact heq_of_unop (Functor.congr_obj hproj j) (Functor.congr_obj hproj (Fin.last _))
      (Functor.hcongr_hom hproj _)
  exact pointedMaps_ext hobj fun {p q} u ↦ heq_of_unop (Functor.congr_obj hproj p)
    (Functor.congr_obj hproj q) (Functor.hcongr_hom hproj u)
where
  /-- Heterogeneously equal maps have heterogeneously equal opposites. -/
  heq_of_unop {A A' B B' : (PartialGrid n)ᵒᵖ} (hA : A = A') (hB : B = B') {a : A ⟶ B}
      {a' : A' ⟶ B'} (h : a ≍ a') : a.unop ≍ a'.unop := by
    subst hA hB
    rw [eq_of_heq h]

end PartialGrid

end Canon
