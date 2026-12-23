import Canon.Lemmas.SatakeTheory.GroundLinear.TensorEntry
import Canon.Lemmas.SatakeTheory.GroundLinear.TensorTuple

/-!
# Tensor products in the operator category of an action

Over a field, let a pointed map out of the positions of a tuple send at most one complex of
`A`-modules to each position.  Then the tuple maps to the tensor products over the fibres, with
their action of `A`, and this map is universal among all multilinear maps of complexes of vector
spaces, so strongly coCartesian in the operator category.

## Main results

* `SatakeTheory.ActionTuple.exists_universal`
* `SatakeTheory.ActionTuple.isUniversalMap_of_isStronglyCocartesian`
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry DerivedGeometry.Koszul

namespace SatakeTheory.ActionTuple

section Universal

variable {k : Type u} [CommRing k] {A : Type u} [Ring A] [Algebra k A] {X T : ActionTuple k A}

/-- A map of tuples is *universal* if every multilinear map of complexes of `k`-modules over a
multiple of its map of positions factors through it in exactly one way. -/
def IsUniversalMap (u : X ⟶ T) : Prop :=
  ∀ (Z : ModuleTuple.{u} k) (β : T.index ⟶ Z.index) (F : X.toModuleTuple ⟶ Z),
    F.indexHom = u.1.indexHom ≫ β →
      ∃! G : T.toModuleTuple ⟶ Z, G.indexHom = β ∧ u.1 ≫ G = F

/-- Maps of tuples factor through universal maps in exactly one way. -/
theorem IsUniversalMap.existsUnique_comp {u : X ⟶ T} (hu : IsUniversalMap u) {Z : ActionTuple k A}
    (β : T.index ⟶ Z.index) (F : X ⟶ Z) (hF : F.1.indexHom = u.1.indexHom ≫ β) :
    ∃! G : T ⟶ Z, G.1.indexHom = β ∧ u ≫ G = F := by
  obtain ⟨G, ⟨hG, hcomp⟩, huniq⟩ := hu Z.toModuleTuple β F.1 hF
  have hscale : ∀ b : A, scaleTuple b T ≫ G = G ≫ scaleTuple b Z := fun b => by
    refine (hu Z.toModuleTuple β (u.1 ≫ scaleTuple b T ≫ G) ?_).unique ⟨?_, rfl⟩ ⟨?_, ?_⟩
    · exact congrArg (u.1.indexHom ≫ ·) ((Category.id_comp _).trans hG)
    · exact (Category.id_comp _).trans hG
    · exact (Category.comp_id _).trans hG
    · rw [← Category.assoc, hcomp, ← ((isActionMap_iff F.1).1 F.2).2 b, ← hcomp,
        ← Category.assoc, ((isActionMap_iff u.1).1 u.2).2 b, Category.assoc]
  have hcount : ∀ l, ∑ j ∈ fibre G.indexHom l, (T.obj j).isRight.toNat =
      (Z.obj l).isRight.toNat := fun l => by
    rw [← (F.2 l).1, hF, hG]
    exact (Finset.sum_congr rfl fun j _ => ((u.2 j).1).symm).trans
      ((isPreimage_fibre u.1.indexHom β l).sum fun a => (X.obj a).isRight.toNat)
  exact ⟨⟨G, (isActionMap_iff G).2 ⟨hcount, hscale⟩⟩, ⟨hG, Subtype.ext hcomp⟩,
    fun G' h => Subtype.ext (huniq G'.1 ⟨h.1, congrArg Subtype.val h.2⟩)⟩

/-- Universal maps are strongly coCartesian. -/
theorem IsUniversalMap.isStronglyCocartesian {u : X ⟶ T} (hu : IsUniversalMap u) :
    (toFinPtd k A).IsStronglyCocartesian ((toFinPtd k A).map u) u := by
  refine { toIsHomLift := IsHomLift.map (toFinPtd k A) u,
           universal_property' := fun {Z} g F hF => ?_ }
  have h : F.1.indexHom = u.1.indexHom ≫ g :=
    (IsHomLift.eq_of_isHomLift (toFinPtd k A) ((toFinPtd k A).map u ≫ g) F).symm
  obtain ⟨G, ⟨hG, hcomp⟩, huniq⟩ := hu.existsUnique_comp g F h
  refine ⟨G, ⟨?_, hcomp⟩, fun G' h' => huniq G' ⟨?_, h'.2⟩⟩
  · rw [show g = (toFinPtd k A).map G from hG.symm]
    exact IsHomLift.map (toFinPtd k A) G
  · have := h'.1
    exact (@IsHomLift.eq_of_isHomLift _ _ _ _ (toFinPtd k A) T Z g G' this).symm

/-- A universal map followed by an isomorphism is universal. -/
theorem IsUniversalMap.comp_iso {u : X ⟶ T} (hu : IsUniversalMap u) {T' : ActionTuple k A}
    (e : T ≅ T') : IsUniversalMap (u ≫ e.hom) := fun Z β F hF => by
  have h₁ : e.hom.1 ≫ e.inv.1 = 𝟙 _ := congrArg Subtype.val e.hom_inv_id
  have h₂ : e.inv.1 ≫ e.hom.1 = 𝟙 _ := congrArg Subtype.val e.inv_hom_id
  have h₂' : e.inv.1.indexHom ≫ e.hom.1.indexHom = 𝟙 _ := congrArg ModuleTuple.Hom.indexHom h₂
  obtain ⟨G, ⟨hG, hcomp⟩, huniq⟩ := hu Z (e.hom.1.indexHom ≫ β) F
    (hF.trans (Category.assoc _ _ _))
  refine ⟨e.inv.1 ≫ G, ⟨?_, ?_⟩, fun G' ⟨hG', hcomp'⟩ => ?_⟩
  · exact (congrArg (e.inv.1.indexHom ≫ ·) hG).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ β) h₂').trans (Category.id_comp β)))
  · change (u.1 ≫ e.hom.1) ≫ e.inv.1 ≫ G = F
    rw [Category.assoc, ← Category.assoc e.hom.1, h₁, Category.id_comp, hcomp]
  · rw [← huniq (e.hom.1 ≫ G') ⟨congrArg (e.hom.1.indexHom ≫ ·) hG',
      (Category.assoc _ _ _).symm.trans hcomp'⟩, ← Category.assoc, h₂, Category.id_comp]

end Universal

variable {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A] (X : ActionTuple k A) {m : ℕ}
  (α : X.index ⟶ FinPtd.of.{u} m)

/-- **Tensor products exist**: along a pointed map that sends at most one complex of `A`-modules to
each position there is a universal map. -/
theorem exists_universal (h : ∀ j, ∑ a ∈ fibre α j, (X.obj a).isRight.toNat ≤ 1) :
    ∃ (T : Fin m → ActionEntry k A) (u : X ⟶ ⟨FinPtd.of m, T⟩),
      u.1.indexHom = α ∧ IsUniversalMap u := by
  choose L i using fun a => exists_iso_semifree (X.obj a).toDGModule
  replace i := fun a => (i a).some
  choose T e hT he using fun j => exists_tensorEntry X i (h j)
  let c := familyIso i
  let w := familyIso e
  let τ := toTensorTuple L α
  let u : X.toModuleTuple ⟶ (⟨FinPtd.of m, T⟩ : ActionTuple k A).toModuleTuple :=
    c.hom ≫ τ ≫ w.hom
  have hu : u.indexHom = α := (Category.id_comp (α ≫ 𝟙 _)).trans (Category.comp_id α)
  have hmaps : ∀ j x, (u.maps j).toFun x = (e j).hom.toLinearMap (tensorValue X i x) :=
    fun j x => (familyHom_comp_maps _ _ j x).trans (comp_familyHom_maps τ _ j _)
  refine ⟨T, ⟨u, fun j => ⟨?_, fun b x => ?_⟩⟩, hu, fun Z β F hF => ?_⟩
  · rw [hu]
    exact hT j
  · rw [hmaps, hmaps]
    exact he j b x
  have hF' : F.indexHom = α ≫ β := hF.trans (congrArg (· ≫ β) hu)
  obtain ⟨G, ⟨hG, hcomp⟩, huniq⟩ := existsUnique_toTensorTuple_comp L α β (c.inv ≫ F)
    ((Category.id_comp _).trans hF')
  refine ⟨w.inv ≫ G, ⟨(Category.id_comp _).trans hG, ?_⟩, fun G' ⟨hG', hcomp'⟩ => ?_⟩
  · change (c.hom ≫ τ ≫ w.hom) ≫ w.inv ≫ G = F
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, hcomp, Iso.hom_inv_id_assoc]
  · rw [Iso.eq_inv_comp]
    refine huniq _ ⟨(Category.id_comp _).trans hG', ?_⟩
    rw [Iso.eq_inv_comp, ← hcomp']
    simp only [u, Category.assoc]
    rfl

variable {X} in
/-- **Strongly coCartesian maps are universal** among all multilinear maps. -/
theorem isUniversalMap_of_isStronglyCocartesian {Y : ActionTuple k A} (φ : X ⟶ Y)
    [(toFinPtd k A).IsStronglyCocartesian ((toFinPtd k A).map φ) φ] : IsUniversalMap φ := by
  obtain ⟨T, u, hu, huniv⟩ := exists_universal X (m := Y.index.card) φ.1.indexHom fun j => by
    rw [(φ.2 j).1]
    exact Bool.toNat_le _
  let f : (toFinPtd k A).obj X ⟶ (toFinPtd k A).obj Y := (toFinPtd k A).map φ
  have hf : (toFinPtd k A).map u = f := hu
  have hu' : (toFinPtd k A).IsStronglyCocartesian f u := hf ▸ huniv.isStronglyCocartesian
  have hφ : (toFinPtd k A).IsStronglyCocartesian f φ := inferInstance
  let e := Functor.IsCocartesian.codomainUniqueUpToIso (toFinPtd k A) f u φ
  have he : u ≫ e.hom = φ := Functor.IsCocartesian.fac (toFinPtd k A) f u φ
  exact he ▸ huniv.comp_iso e

end SatakeTheory.ActionTuple
