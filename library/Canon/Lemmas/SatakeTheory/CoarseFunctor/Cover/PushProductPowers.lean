import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.PushPowers
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PowerPush

/-!
# Products of pushforwards with tensor powers

Let `D` have the convolution product of the objects over a commutative monoid object `U`.  The
products of a pushforward with tensor powers of another one are pushforwards from products of the
bases, and permutations of the factors are maps of these products.

## Main definitions and results

* `CategoryTheory.HasPush.prodPowIso`: products with tensor powers are pushforwards.
* `CategoryTheory.HasPush.exists_pushMap_comp_prodPowIso`: permutations of the factors.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory CartesianMonoidalCategory BraidRep CategoryTheory.GradedSystem

noncomputable section

namespace CategoryTheory

open SatakeTheory.CoarseFunctor

attribute [local instance] Hom.monoid Hom.commMonoid

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  [CartesianMonoidalCategory S] {U T B B' : S} [MonObj U] {d : T ⟶ U} {c : 𝒜 T} {b : B ⟶ U}
  {a : 𝒜 B} {b' : B' ⟶ U} {n : ℕ} {q : B' ⟶ B} {p : Fin n → (B' ⟶ T)}

variable (F d c a q p) in
/-- The exterior product with an exterior power. -/
abbrev prodPow : 𝒜 B' :=
  (F.map q).obj a ⊗ (tensorPow (placed F d c) n).obj (powIndex F d c n p)

variable
  (hp : ∀ {Z : S} (f : Z ⟶ B) (g : Fin n → (Z ⟶ T)), ∃! s : Z ⟶ B', s ≫ q = f ∧ ∀ i, s ≫ p i = g i)

include hp in
theorem isUniversal_prodPow : (placed F b a ⊗ tensorPow (placed F d c) n).IsUniversal (E := B')
    (q, powIndex F d c n p) := fun {Z} i => by
  obtain ⟨f, l⟩ := i
  obtain ⟨g, rfl⟩ := (bijective_powIndex Z n).2 l
  obtain ⟨s, ⟨hs, hs'⟩, hs''⟩ := hp f g
  refine ⟨s, Prod.ext hs ((restrict_powIndex s n p).trans (congrArg _ (funext hs'))),
    fun t ht => hs'' t ⟨(Prod.ext_iff.1 ht).1, ?_⟩⟩
  exact congrFun ((bijective_powIndex Z n).1 ((restrict_powIndex t n p).symm.trans
    (Prod.ext_iff.1 ht).2))

variable [BraidedCategory S] [IsCommMonObj U] {D : Type*} [Category* D] {E : D ⥤ 𝒜 U}
  [E.IsEquivalence] [HasConvolution F U] (hd : (q ≫ b) * ∏ i, p i ≫ d = b')

namespace HasPush

variable (h : HasPush F d c E) (hb : HasPush F b a E)

/-- The exterior product with an exterior power as a product of graded systems. -/
def prodPowSystemIso : placed F b' (prodPow F d c a q p) ≅
    ((tensorReflected (E ⋙ overBase F U)).ι ⋙ (represented F U).ι).obj
      (hb.obj ⊗ tensorPow h.obj n) :=
  placedIsoOfIndex (isUniversal_prodPow hp)
      ((congrArg (q ≫ b * ·) (degree_powIndex_eq_prod n p)).trans hd) (Iso.refl _) ≪≫
    whiskerLeftIso (placed F b a) (tensorPowIso ((tensorReflected (E ⋙ overBase F U)).ι ⋙
      (represented F U).ι) h.obj n)

variable (h' : HasPush F b' (prodPow F d c a q p) E)

/-- **Products with tensor powers** are pushforwards. -/
def prodPowIso :
    letI := convolution F E
    h'.push ≅ hb.push ⊗ tensorPow h.push n :=
  letI := convolution F E
  let G := Reflected.reflection (E ⋙ overBase F U)
  G.mapIso (X := h'.obj) (Y := hb.obj ⊗ tensorPow h.obj n)
      (ObjectProperty.isoMk _ (ObjectProperty.isoMk _ (h.prodPowSystemIso hp hd hb))) ≪≫
    (Functor.Monoidal.μIso G hb.obj (tensorPow h.obj n)).symm ≪≫
      whiskerLeftIso (G.obj hb.obj) (tensorPowIso G h.obj n).symm

/-- **Permutations of the factors** are maps of the base. -/
theorem exists_pushMap_comp_prodPowIso (σ : Equiv.Perm (Fin n)) :
    letI := convolution F E
    letI := symmetricConvolution F E
    ∃ (s : B' ⟶ B') (_ : s ≫ q = q) (_ : ∀ i, s ≫ p i = p (σ.symm i)) (w : s ≫ b' = b')
      (f : prodPow F d c a q p ⟶ (F.map s).obj (prodPow F d c a q p)),
      h'.pushMap h' s w f ≫ (h.prodPowIso hp hd hb h').hom =
        (h.prodPowIso hp hd hb h').hom ≫ hb.push ◁ (permPow h.push n σ).hom := by
  let := convolution F E
  let := symmetricConvolution F E
  let J := (tensorReflected (E ⋙ overBase F U)).ι ⋙ (represented F U).ι
  let G := Reflected.reflection (E ⋙ overBase F U)
  let i := placedIsoOfIndex (isUniversal_prodPow (F := F) (d := d) (c := c) (b := b) (a := a) hp)
    ((congrArg (q ≫ b * ·) (degree_powIndex_eq_prod n p)).trans hd) (Iso.refl _)
  let e := h.prodPowSystemIso hp hd hb
  let g := hb.obj ◁ (permPow h.obj n σ).hom
  let φ := e.hom ≫ J.map g ≫ e.inv
  obtain ⟨w, f, hf⟩ := exists_placedMap φ rfl
  have aux {X Y Z : GradedSystem F U} (i : X ≅ Y) (j : Y ≅ Z) {g : Y ⟶ Y} {g' : Z ⟶ Z}
      (hg : g ≫ j.hom = j.hom ≫ g') :
      ((i ≪≫ j).hom ≫ g' ≫ (i ≪≫ j).inv) ≫ i.hom = i.hom ≫ g ∧
        ((i ≪≫ j).hom ≫ g' ≫ (i ≪≫ j).inv) ≫ (i ≪≫ j).hom = (i ≪≫ j).hom ≫ g' :=
    ⟨by simp [← reassoc_of% hg], by simp⟩
  obtain ⟨h₁, h₀⟩ := aux i (whiskerLeftIso (placed F b a) (tensorPowIso J h.obj n)) (g' := J.map g)
    ((whiskerLeft_comp _ _ _).symm.trans ((congrArg _ (permPow_comp_tensorPowIso J h.obj n σ)).trans
      (whiskerLeft_comp _ _ _)))
  have h₂ : (placed F b a ⊗ tensorPow (placed F d c) n).restrict (φ.index (𝟙 B'))
      (q, powIndex F d c n p) = (𝟙 B' ≫ q, (permPow (placed F d c) n σ).hom.index
        ((tensorPow (placed F d c) n).restrict (𝟙 B') (powIndex F d c n p))) :=
    congrArg (fun ψ => ψ.index (𝟙 B')) h₁
  have h₃ := congrFun ((bijective_powIndex B' n).1 ((restrict_powIndex _ n p).symm.trans
    ((Prod.ext_iff.1 h₂).2.trans ((congrArg (permPow (placed F d c) n σ).hom.index
      (restrict_powIndex (𝟙 B') n p)).trans (permPow_powIndex n σ _)))))
  refine ⟨φ.index (𝟙 B'), (Prod.ext_iff.1 h₂).1.trans (Category.id_comp q),
    fun i => (h₃ i).trans (Category.id_comp _), w, f, ?_⟩
  have h₄ : G.map (h'.map h' _ w f) ≫ G.map (ObjectProperty.homMk (ObjectProperty.homMk e.hom) :
      h'.obj ⟶ hb.obj ⊗ tensorPow h.obj n) =
        G.map (ObjectProperty.homMk (ObjectProperty.homMk e.hom)) ≫ G.map g := by
    rw [← G.map_comp, ← G.map_comp]
    exact congrArg G.map (ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
      ((congrArg (· ≫ e.hom) hf.symm).trans h₀)))
  have h₅ : G.map g ≫ Functor.OplaxMonoidal.δ G hb.obj (tensorPow h.obj n) =
      Functor.OplaxMonoidal.δ G hb.obj _ ≫ G.obj hb.obj ◁ G.map (permPow h.obj n σ).hom :=
    (Functor.OplaxMonoidal.δ_natural_right G hb.obj (permPow h.obj n σ).hom).symm
  have h₆ : G.obj hb.obj ◁ G.map (permPow h.obj n σ).hom ≫
      G.obj hb.obj ◁ (tensorPowIso G h.obj n).inv =
        G.obj hb.obj ◁ (tensorPowIso G h.obj n).inv ≫
          G.obj hb.obj ◁ (permPow (G.obj h.obj) n σ).hom := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp]
    exact congrArg (G.obj hb.obj ◁ ·) ((Iso.comp_inv_eq _).2 ((Category.assoc _ _ _).trans
      ((Iso.inv_comp_eq _).2 (permPow_comp_tensorPowIso G h.obj n σ))).symm)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₄).trans
    ((Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₅).trans
    ((Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) h₆) (Category.assoc _ _ _).symm)))

end HasPush

end CategoryTheory

end
