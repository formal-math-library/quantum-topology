import Canon.Bridge.Proofs.InfinityCat.Presheaves.Limits
import Canon.Lemmas.DerivedGeometry.AnimatedDG.AlgebraLimits
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductDiagrams
import Canon.Lemmas.DerivedGeometry.Sieves.EtaleCobaseChange
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.FlatDescent.ProductHomology

/-!
# Products of animated algebras are detected on the homology of models

Let `k` be a `ℚ`-algebra over which semifree dg algebras model all animated algebras.  A diagram
of the shape of a finite product, whose legs have models `φᵢ : R → Sᵢ`, is a product exactly when
in every degree the homology of `R` is the product of the homologies of the `Sᵢ`.

## Main results

* `DerivedGeometry.isProductDiagram_iff_bijective_homologyModuleMap`: the criterion.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SimplicialCategory MonoidalCategory InfinityCat
  InfinityCat.LeftLocalization CommDGAlgCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat

/-- Edges with one simplex give one morphism, up to the equalities of their ends. -/
theorem homMk_comp_eqToHom {C : SSet.{u}} {x y x' y' : C _⦋0⦌} (e : SSet.Edge x y)
    (e' : SSet.Edge x' y') (hx : x = x') (hy : y = y') (h : e.edge = e'.edge) :
    HomotopyCategory.homMk (V := (SSet.truncation 2).obj C) e.toTruncated ≫
        eqToHom (congrArg (HomotopyCategory.mk (V := (SSet.truncation 2).obj C)) hy) =
      eqToHom (congrArg (HomotopyCategory.mk (V := (SSet.truncation 2).obj C)) hx) ≫
        HomotopyCategory.homMk (V := (SSet.truncation 2).obj C) e'.toTruncated := by
  subst hx hy
  rw [SSet.Edge.ext h, eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

/-- The edges of a final cone on a discrete diagram, with named ends, form a product in the
homotopy category. -/
theorem DiscreteDiagram.isHomotopyProduct_edgeAt {S : Type u} {C : SSet.{u}} [SSet.Quasicategory C]
    {x : C _⦋0⦌} {a : S → C _⦋0⦌} {h : DiscreteDiagram.sset S ⊗ Δ[1] ⟶ C}
    (h₀ : SSet.ι₀ ≫ h = SSet.const x) (h₁ : SSet.ι₁ ≫ h = DiscreteDiagram.hom a)
    (hh : IsFinalCone h x) :
    DiscreteDiagram.IsHomotopyProduct fun s => DiscreteDiagram.edgeAt h s (a := x) (b := a s)
      (by rw [h₀, SSet.const_app_vertex]) (by rw [h₁]; exact DiscreteDiagram.hom_app_zero a s) :=
  DiscreteDiagram.isHomotopyProduct_of_isFinalCone (h₀ := h₀) (h₁ := h₁) (fun _ => rfl) hh

end SatakeTheory.RankOne.InfinityCat

namespace SatakeTheory.RankOne.CategoryTheory.Limits

/-- Fans with isomorphic legs are limits together. -/
theorem nonempty_isLimit_fan_iff_of_iso {C : Type*} [Category C] {ι : Type*} {x y : ι → C}
    {a b : C} {f : ∀ i, a ⟶ x i} {g : ∀ i, b ⟶ y i} (e : a ≅ b) (e' : ∀ i, x i ≅ y i)
    (h : ∀ i, f i ≫ (e' i).hom = e.hom ≫ g i) :
    Nonempty (IsLimit (Fan.mk a f)) ↔ Nonempty (IsLimit (Fan.mk b g)) :=
  (IsLimit.equivOfNatIsoOfIso (Discrete.natIso fun i => e' i.as : Discrete.functor x ≅
    Discrete.functor y) (Fan.mk a f) (Fan.mk b g)
    (Cone.ext e fun i => by simpa using h i.as)).nonempty_congr

end SatakeTheory.RankOne.CategoryTheory.Limits

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

-- Classes of maps from spheres unfold slowly.
set_option maxHeartbeats 1000000 in
/-- Maps with one class of animated algebras induce one map on homology. -/
theorem homologyModuleMap_eq_of_modelledMap_eq {X Y : (semifreeAlgebras k).Obj} {p q : X.1 ⟶ Y.1}
    (h : modelledMap p = modelledMap q) (d : ℤ) (c : X.1.homologyModule d) :
    homologyModuleMap p d c = homologyModuleMap q d c := by
  rcases lt_or_ge d 0 with hd | hd
  · have := subsingleton_homologyModule_of_neg Y hd
    exact Subsingleton.elim _ _
  obtain ⟨n, rfl⟩ : ∃ m : ℕ, d = (m : ℤ) := ⟨d.toNat, (Int.toNat_of_nonneg hd).symm⟩
  have := animatedAlgebras.quasicategory k
  let Φ : animatedAlgebras k ⟶ (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) := invariantAlgebra
    (isProductInvariant_homotopyClassesFunctor (animatedAlgebras.sphere.{u} n))
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff ((algebraEdge p).map (toAnimated k))
    (SSet.Edge.id _) ((algebraEdge q).map (toAnimated k))).2
      (((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).trans h)
  have hΦ : nerve.homEquiv (((algebraEdge p).map (toAnimated k)).map Φ) =
      nerve.homEquiv (((algebraEdge q).map (toAnimated k)).map Φ) := by
    refine Eq.trans ?_ (nerve.homEquiv_comp (s.map Φ))
    exact ((congrArg (_ ≫ ·) ((congrArg nerve.homEquiv (SSet.Edge.map_id _ Φ)).trans
      (nerve.homEquiv_id _))).trans (Category.comp_id _)).symm
  obtain ⟨c, rfl⟩ := toHomologyModule_surjective _ c
  rw [homologyModuleMap_toHomologyModule, homologyModuleMap_toHomologyModule]
  exact ((pairClass_eq_iff Y _ _ _ _).1 ((invariantAlgebra_map_pairClass p n 0 c).symm.trans
    ((congrArg (fun t => t.hom (pairClass X.1 n 0 c)) hΦ).trans
      (invariantAlgebra_map_pairClass q n 0 c)))).2

variable (hE : InfinityCat.IsEquivalence (toAnimated k))

include hE

/-- Models with homology the product of the homologies form a product of animated algebras. -/
theorem nonempty_isLimit_fan_modelledMap {n : ℕ} {R : (semifreeAlgebras k).Obj}
    {S : Fin n → (semifreeAlgebras k).Obj} (φ : ∀ i, R.1 ⟶ (S i).1)
    (h : ∀ d : ℤ, Function.Bijective fun (c : R.1.homologyModule d) i =>
      homologyModuleMap (φ i) d c) :
    Nonempty (IsLimit (Fan.mk _ fun i => modelledMap (φ i))) := by
  have := animatedAlgebras.quasicategory k
  let x : ULift.{u + 1} (Fin n) → (animatedAlgebras k) _⦋0⦌ := fun i =>
    (toAnimated k).app _ (CoherentNerve.vertexOf (S i.down))
  obtain ⟨c, y, c₁, c₀, hc, -⟩ := animatedAlgebras.exists_isFinalCone
    (fun _ => inferInstanceAs (Small.{u} (ULift.{u + 1} (Fin n)))) (DiscreteDiagram.hom x)
  let e : ∀ i, SSet.Edge y (x i) := fun i => DiscreteDiagram.edgeAt c i
    (by rw [c₀, SSet.const_app_vertex]) (by rw [c₁]; exact DiscreteDiagram.hom_app_zero x i)
  have hp : DiscreteDiagram.IsHomotopyProduct e :=
    InfinityCat.DiscreteDiagram.isHomotopyProduct_edgeAt c₀ c₁ hc
  obtain ⟨Z, ⟨z⟩⟩ := exists_model hE y
  choose ρ hρ using fun i : Fin n => exists_modelledMap_eq hE (X := Z) (Y := S i)
    (z.inv ≫ homotopyHom (e ⟨i⟩))
  have key : ∀ t : Fan fun i => modelled (S i), ∃! m, ∀ i, m ≫ modelledMap (ρ i) = t.proj i := by
    rintro ⟨pt, g⟩
    obtain ⟨w, rfl⟩ := HomotopyCategory.mk_surjective pt
    obtain ⟨v, hv⟩ := (hp w).2 fun i => g.app ⟨i.down⟩
    refine ⟨v ≫ z.hom, fun i => ?_, fun m hm => ?_⟩
    · refine ((congrArg (_ ≫ ·) (hρ i)).trans (Category.assoc _ _ _)).trans ?_
      exact (congrArg (v ≫ ·) (z.hom_inv_id_assoc _)).trans (congrFun hv ⟨i⟩)
    · rw [← Iso.comp_inv_eq]
      refine (hp w).1 (funext fun i => Eq.trans ?_ (congrFun hv i).symm)
      exact (Category.assoc _ _ _).trans
        ((congrArg (m ≫ ·) (hρ i.down).symm).trans (hm i.down))
  let L : IsLimit (Fan.mk _ fun i => modelledMap (ρ i)) :=
    Fan.IsLimit.mk _ (fun t => (key t).choose) (fun t i => (key t).choose_spec.1 i)
      (fun t m hm => (key t).choose_spec.2 m hm)
  have hb := bijective_homologyModuleMap_of_isLimit_animatedFan ρ ⟨L⟩
  obtain ⟨w, hw⟩ := exists_modelledMap_eq hE (X := R) (Y := Z)
    (L.lift (Fan.mk _ fun i => modelledMap (φ i)))
  have hwi : ∀ i, modelledMap (w ≫ ρ i) = modelledMap (φ i) := fun i => by
    rw [modelledMap_comp, hw]
    exact L.fac _ ⟨i⟩
  have hwb : ∀ d : ℤ, Function.Bijective (homologyModuleMap w d) := fun d => by
    refine (Function.Bijective.of_comp_iff' (hb d) _).1 ?_
    refine (iff_of_eq (congrArg Function.Bijective (funext fun c => funext fun i => ?_))).1 (h d)
    rw [← homologyModuleMap_eq_of_modelledMap_eq (hwi i) d c]
    obtain ⟨c, rfl⟩ := toHomologyModule_surjective _ c
    rfl
  have hi : IsIso (modelledMap (k := k) (X := R) (Y := Z) w) := by
    have := quasicategory_dgAlgebra k
    have := (isInvertibleEdge_iff_isIso_class (X := DGAlgebra k)
      (DerivedGeometry.edgeOfHom R Z (homOfMap w))).1
        (isHomologyBijective_of_bijective_homologyModuleMap w hwb).isInvertibleEdge
    exact Functor.map_isIso (hoToAnimated k) _
  exact (CategoryTheory.Limits.nonempty_isLimit_fan_iff_of_iso (@asIso _ _ _ _ _ hi) (fun i =>
    Iso.refl _) fun i =>
    (Category.comp_id _).trans ((hwi i).symm.trans (modelledMap_comp w (ρ i)))).2 ⟨L⟩

/-- **Products of animated algebras are detected on the homology of models.** -/
theorem isProductDiagram_iff_bijective_homologyModuleMap {n : ℕ}
    (F : nerve (ProductShape.{u} n)ᵒᵖ ⟶ animatedAlgebras k) {R : (semifreeAlgebras k).Obj}
    {S : Fin n → (semifreeAlgebras k).Obj}
    (r : homotopyObj (F.app _ (nerveEquiv.symm (op (WithTerminal.star : ProductShape.{u} n)))) ≅
      modelled R)
    (s : ∀ i, homotopyObj (F.app _ (nerveEquiv.symm
      (op (WithTerminal.incl.obj (Discrete.mk ⟨i⟩) : ProductShape.{u} n)))) ≅ modelled (S i))
    (φ : ∀ i, R.1 ⟶ (S i).1)
    (hφ : ∀ i, homotopyHom (productLeg F ⟨i⟩) ≫ (s i).hom = r.hom ≫ modelledMap (φ i)) :
    IsProductDiagram F ↔ ∀ d : ℤ, Function.Bijective fun (c : R.1.homologyModule d) i =>
      homologyModuleMap (φ i) d c := by
  have := animatedAlgebras.quasicategory k
  have hiff := CategoryTheory.Limits.nonempty_isLimit_fan_iff_of_iso r s hφ
  refine ⟨fun hF d => ?_, fun h => ?_⟩
  · obtain ⟨L⟩ := nonempty_isLimit_fan_productLeg hF
    exact bijective_homologyModuleMap_of_isLimit_animatedFan φ (hiff.1
      ⟨L.whiskerEquivalence (Discrete.equivalence Equiv.ulift.symm) |>.ofIsoLimit
        (Cone.ext (Iso.refl _) fun _ => (Category.id_comp _).symm)⟩) d
  · obtain ⟨L⟩ := hiff.2 (nonempty_isLimit_fan_modelledMap hE φ h)
    refine isProductDiagram_of_isLimit_fan (fun q => ?_)
      ⟨L.whiskerEquivalence (Discrete.equivalence Equiv.ulift) |>.ofIsoLimit
        (Cone.ext (Iso.refl _) fun _ => (Category.id_comp _).symm)⟩
    obtain ⟨c, y, c₁, c₀, hc, -⟩ := animatedAlgebras.exists_isFinalCone
      (fun _ => inferInstanceAs (Small.{u} (ULift.{u + 1} (Fin n)))) q
    exact ⟨c, y, c₁, c₀, hc⟩

end SatakeTheory.RankOne.DerivedGeometry

end
