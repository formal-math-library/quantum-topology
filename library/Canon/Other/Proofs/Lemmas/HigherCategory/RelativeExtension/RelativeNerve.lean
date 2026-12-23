import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.RelativeNerve
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Sections

/-!
# Partial sections and maps into a relative nerve

A map over the nerve of `I` from part of `X` into the relative nerve of `F` gives a partial section
on that part, by pushing the last components forward. A section on all of `X` gives such a map on
`X`, and it restricts to the map it extends.

## Main definitions

* `Canon.RelativeExtension.PartialSection.ofMap`
* `Canon.RelativeExtension.PartialSection.toMap`

## Main results

* `Canon.RelativeExtension.PartialSection.ι_toMap`
-/

open CategoryTheory Simplicial Opposite
open Canon.RelativeNerve (lastValue lastValue_congr initialSegment initialIncl)

universe u

namespace Canon.RelativeNerve

variable {I : Type} [SmallCategory I]

/-- The projection of a relative nerve to the nerve of the base. -/
def baseNerve (G : I ⥤ SSet.{u}) :
    relativeNerve G ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve I) where
  app _ := ↾fun s ↦ ⟨s.base⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

end Canon.RelativeNerve

namespace Canon.RelativeExtension

variable {I : Type} [SmallCategory I] {X : SSet.{u}}
  {p : X ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve I)} {F : I ⥤ SSet.{u}}

theorem comp_eqToHom_eqToHom_heq {a b c d : I} (f : a ⟶ b) (h : b = c) (h' : c = d) :
    HEq (f ≫ eqToHom h ≫ eqToHom h') f := by
  subst h h'
  simp

theorem id_heq_eqToHom {a b c : I} (h : a = b) (h' : b = c) : HEq (𝟙 c) (eqToHom h) := by
  subst h h'
  rfl

theorem map_heq_map {N : ℕ} (b : ComposableArrows I N) {i i' j j' : Fin (N + 1)} (hi : i = i')
    (hj : j = j') (f : i ⟶ j) (g : i' ⟶ j') : HEq (b.map f) (b.map g) := by
  subst hi hj
  rw [Subsingleton.elim f g]

namespace PartialSection

section OfMap

variable {W : X.Subcomplex} (Ψ : (W : SSet.{u}) ⟶ relativeNerve F)
  (hΨ : ∀ {m} (σ : (W : SSet.{u}).obj m), (Ψ.app m σ).base = baseChain p σ.1)

/-- The value given by a map into a relative nerve at a simplex over an object. -/
def ofMapVal (c : I) {m : SimplexCategoryᵒᵖ} (x : (over p c : SSet.{u}).obj m)
    (h : under x ∈ W.obj m) : (F.obj c).obj m :=
  (F.map (lastHom x)).app m
    (lastValue (Ψ.app m ⟨under x, h⟩) (Functor.congr_obj (hΨ ⟨under x, h⟩) _))

theorem ofMapVal_mk {c : I} {m : SimplexCategoryᵒᵖ} (σ : X.obj m)
    (φ : (baseChain p σ).obj (Fin.last m.unop.len) ⟶ c) (h : σ ∈ W.obj m) :
    ofMapVal Ψ hΨ c (RelativeExtension.mk p σ φ) h =
      (F.map φ).app m (lastValue (Ψ.app m ⟨σ, h⟩) (Functor.congr_obj (hΨ ⟨σ, h⟩) _)) :=
  congrArg (fun ψ ↦ (F.map ψ).app m
    (lastValue (Ψ.app m ⟨σ, h⟩) (Functor.congr_obj (hΨ ⟨σ, h⟩) _))) (lastHom_mk σ φ)

theorem ofMapVal_congr {c : I} {m : SimplexCategoryᵒᵖ} {x y : (over p c : SSet.{u}).obj m}
    (e : x = y) (h : under x ∈ W.obj m) (h' : under y ∈ W.obj m) :
    ofMapVal Ψ hΨ c x h = ofMapVal Ψ hΨ c y h' := by
  subst e
  rfl

theorem ofMapVal_map {c : I} {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m') (σ : X.obj m)
    (φ : (baseChain p σ).obj (Fin.last m.unop.len) ⟶ c) (h : σ ∈ W.obj m)
    (h' : X.map g σ ∈ W.obj m') :
    ofMapVal Ψ hΨ c ((over p c : SSet.{u}).map g (RelativeExtension.mk p σ φ)) h' =
      (F.obj c).map g (ofMapVal Ψ hΨ c (RelativeExtension.mk p σ φ) h) := by
  let t : (relativeNerve F).obj m := Ψ.app m ⟨σ, h⟩
  have ht : Ψ.app m' ⟨X.map g σ, h'⟩ = RelativeNerve.Simplex.pull g.unop t :=
    NatTrans.naturality_apply Ψ g ⟨σ, h⟩
  have hB : t.base = baseChain p σ := hΨ ⟨σ, h⟩
  have hc : (RelativeNerve.Simplex.pull g.unop t).base.obj (Fin.last m'.unop.len) =
      (baseChain p (X.map g σ)).obj (Fin.last m'.unop.len) :=
    Functor.congr_obj ((congrArg RelativeNerve.Simplex.base ht).symm.trans
      (hΨ ⟨X.map g σ, h'⟩)) _
  refine (ofMapVal_congr Ψ hΨ (map_mk g σ φ) h' h').trans ((ofMapVal_mk Ψ hΨ _ _ h').trans ?_)
  refine (congrArg ((F.map (restrictHom p g σ ≫ φ)).app m') (lastValue_congr ht _ hc)).trans ?_
  refine Eq.trans ?_ (congrArg ((F.obj c).map g) (ofMapVal_mk Ψ hΨ σ φ h)).symm
  rw [Functor.map_comp]
  show (F.map φ).app m' ((F.map (restrictHom p g σ)).app m' _) = _
  refine (congrArg ((F.map φ).app m')
    (RelativeNerve.map_lastValue_pull g.unop t hB hc (restrictHom p g σ) ?_)).trans
      (NatTrans.naturality_apply (F.map φ) g _)
  rfl

/-- The partial section given by a map into a relative nerve over the nerve of `I`. -/
def ofMap : PartialSection p F fun {m} σ ↦ σ ∈ W.obj m where
  val c _ x h := ofMapVal Ψ hΨ c x h
  val_map {c m m'} g x h h' := by
    obtain ⟨σ, φ, rfl⟩ : ∃ σ φ, x = RelativeExtension.mk p σ φ := ⟨_, _, eq_mk x⟩
    exact ofMapVal_map Ψ hΨ g σ φ h h'
  val_push {c c'} a m x h := by
    obtain ⟨σ, φ, rfl⟩ : ∃ σ φ, x = RelativeExtension.mk p σ φ := ⟨_, _, eq_mk x⟩
    refine (ofMapVal_congr Ψ hΨ (overMap_mk a σ φ) h h).trans ((ofMapVal_mk Ψ hΨ _ _ h).trans ?_)
    refine Eq.trans ?_ (congrArg ((F.map a).app m) (ofMapVal_mk Ψ hΨ σ φ h)).symm
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp φ a) m) _

end OfMap

section ToMap

variable (Φ : PartialSection p F fun {m} (_ : X.obj m) ↦ True)

/-- The component of the map of a section at a vertex of a simplex. -/
def toMapFibre {m : SimplexCategoryᵒᵖ} (σ : X.obj m) (j : Fin (m.unop.len + 1)) :
    (F.obj ((baseChain p σ).obj j)).obj (op ⦋(j : ℕ)⦌) :=
  Φ.val _ (RelativeExtension.mk p (X.map (initialSegment j).op σ)
    (eqToHom (Functor.congr_obj (baseChain_map p (initialSegment j).op σ) _))) trivial

theorem toMapFibre_compat {m : SimplexCategoryᵒᵖ} (σ : X.obj m) (i j : Fin (m.unop.len + 1))
    (hij : i ≤ j) : (F.map ((baseChain p σ).map (homOfLE hij))).app _ (toMapFibre Φ σ i) =
      (F.obj ((baseChain p σ).obj j)).map (initialIncl hij).op (toMapFibre Φ σ j) := by
  refine (Φ.val_push _ _ trivial).symm.trans (Eq.trans ?_ (Φ.val_map _ _ trivial trivial))
  refine Φ.val_congr ?_ _ _
  rw [overMap_mk, map_mk]
  have e : X.map (initialIncl hij).op (X.map (initialSegment j).op σ) =
      X.map (initialSegment i).op σ := by
    rw [← X.map_comp_apply]
    exact congrArg (fun k ↦ X.map k σ) (Quiver.Hom.unop_inj
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)))
  have key : ∀ {y y' : X.obj (op ⦋(i : ℕ)⦌)} (_ : y = y')
      (φ : (baseChain p y).obj (Fin.last (i : ℕ)) ⟶ (baseChain p σ).obj j)
      (φ' : (baseChain p y').obj (Fin.last (i : ℕ)) ⟶ (baseChain p σ).obj j),
      HEq φ φ' → RelativeExtension.mk p y φ = RelativeExtension.mk p y' φ' := by
    rintro y _ rfl φ φ' h
    rw [eq_of_heq h]
  refine key e.symm _ _ ?_
  simp only [restrictHom]
  rw [Functor.congr_hom (baseChain_map p (initialSegment j).op σ)]
  simp only [ComposableArrows.whiskerLeft, Functor.comp_map, Category.assoc]
  refine ((eqToHom_comp_heq _ _).trans ((eqToHom_comp_heq _ _).trans ?_)).symm
  refine ((comp_eqToHom_eqToHom_heq _ _ _).trans ?_).trans (eqToHom_comp_heq _ _).symm
  exact map_heq_map _ (Fin.ext rfl) (Fin.ext rfl) _ _

/-- The map into the relative nerve given by a section. -/
def toMap : X ⟶ relativeNerve F where
  app m := ↾fun σ ↦
    { base := baseChain p σ
      fibre := toMapFibre Φ σ
      compat := toMapFibre_compat Φ σ }
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun σ ↦ by
    refine RelativeNerve.Simplex.ext (baseChain_map p g σ) ?_
    refine Function.hfunext rfl fun j j' e ↦ ?_
    obtain rfl : j = j' := eq_of_heq e
    show HEq (toMapFibre Φ (X.map g σ) j)
      ((F.obj _).map (RelativeNerve.initialRestrict g.unop j).op
        (toMapFibre Φ σ (g.unop.toOrderHom j)))
    have hobj : (baseChain p (X.map g σ)).obj j =
        (baseChain p σ).obj (g.unop.toOrderHom j) := Functor.congr_obj (baseChain_map p g σ) j
    have hy : X.map (initialSegment j).op (X.map g σ) =
        X.map (RelativeNerve.initialRestrict g.unop j).op
          (X.map (initialSegment (g.unop.toOrderHom j)).op σ) := by
      rw [← X.map_comp_apply, ← X.map_comp_apply]
      exact congrArg (fun k ↦ X.map k σ) (Quiver.Hom.unop_inj
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)))
    refine HEq.trans ?_ (heq_of_eq (Φ.val_map _ _ trivial trivial))
    rw [map_mk]
    have key : ∀ {c c' : I} (_ : c = c') {y y' : X.obj (op ⦋(j : ℕ)⦌)} (_ : y = y')
        (φ : (baseChain p y).obj (Fin.last (j : ℕ)) ⟶ c)
        (φ' : (baseChain p y').obj (Fin.last (j : ℕ)) ⟶ c'),
        HEq φ φ' → HEq (Φ.val c (RelativeExtension.mk p y φ) trivial) (Φ.val c'
          (RelativeExtension.mk p y' φ') trivial) := by
      rintro c _ rfl y _ rfl φ φ' h
      rw [eq_of_heq h]
    refine key hobj hy _ _ ?_
    simp only [restrictHom]
    rw [Functor.congr_hom (baseChain_map p (initialSegment (g.unop.toOrderHom j)).op σ)]
    simp only [ComposableArrows.whiskerLeft, Functor.comp_map, Category.assoc]
    refine ((eqToHom_comp_heq _ _).trans ?_).symm
    refine (eqToHom_comp_heq _ _).trans ((comp_eqToHom_eqToHom_heq _ _ _).trans ?_)
    refine (map_heq_map _ (Fin.ext rfl) (Fin.ext rfl) _
      (𝟙 (g.unop.toOrderHom j))).trans ?_
    rw [CategoryTheory.Functor.map_id]
    exact id_heq_eqToHom _ hobj

theorem toMap_base {m : SimplexCategoryᵒᵖ} (σ : X.obj m) :
    ((toMap Φ).app m σ).base = baseChain p σ :=
  rfl

/-- A section which extends that of a map restricts to the map. -/
theorem ι_toMap {W : X.Subcomplex} (Ψ : (W : SSet.{u}) ⟶ relativeNerve F)
    (hΨ : ∀ {m} (σ : (W : SSet.{u}).obj m), (Ψ.app m σ).base = baseChain p σ.1)
    (hΦ : ∀ (c : I) {m} (x : (over p c : SSet.{u}).obj m) (h : under x ∈ W.obj m),
      Φ.val c x trivial = (ofMap Ψ hΨ).val c x h) :
    W.ι ≫ toMap Φ = Ψ := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
  refine RelativeNerve.Simplex.ext (hΨ σ).symm (Function.hfunext rfl fun j j' e ↦ ?_)
  obtain rfl : j = j' := eq_of_heq e
  show HEq (toMapFibre Φ σ.1 j) _
  rw [toMapFibre, hΦ _ _ (show under (RelativeExtension.mk p (X.map (initialSegment j).op σ.1) _)
    ∈ W.obj _ from W.map (initialSegment j).op σ.2)]
  show HEq ((F.map (lastHom (RelativeExtension.mk p _ _))).app _ (lastValue _ _)) _
  rw [lastHom_mk]
  have ht : Ψ.app _ ⟨X.map (initialSegment j).op σ.1, W.map (initialSegment j).op σ.2⟩ =
      RelativeNerve.Simplex.pull (initialSegment j) (Ψ.app m σ) :=
    NatTrans.naturality_apply Ψ (initialSegment j).op σ
  have hc := (congrArg RelativeNerve.Simplex.base ht).symm.trans
    (hΨ ⟨X.map (initialSegment j).op σ.1, W.map (initialSegment j).op σ.2⟩)
  refine HEq.trans (heq_of_eq (congrArg ((F.map _).app _)
    (lastValue_congr ht _ (Functor.congr_obj hc _)))) ?_
  show HEq ((F.map _).app _ ((F.map (eqToHom _)).app _ _)) _
  refine HEq.trans ?_ (heq_of_eq ((F.obj _).map_id_apply _ ((Ψ.app m σ).fibre j)))
  have hid : RelativeNerve.initialRestrict (initialSegment j) (Fin.last (j : ℕ)) = 𝟙 ⦋(j : ℕ)⦌ :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
  refine HEq.trans (heq_of_eq (RelativeNerve.map_eqToHom_map_eqToHom _ _ _)) ?_
  have heqT : ∀ {c c' : I} (h : c = c') (z : (F.obj c).obj (op ⦋(j : ℕ)⦌)),
      HEq ((F.map (eqToHom h)).app _ z) z := by
    rintro c _ rfl z
    simp
  refine (heqT _ _).trans ?_
  show HEq ((F.obj _).map (RelativeNerve.initialRestrict _ _).op _) _
  rw [hid]
  rfl

end ToMap

end PartialSection

end Canon.RelativeExtension
