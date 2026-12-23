import Canon.Models.CondensationRelComp

universe w v u

namespace KarCondensation

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [HomSplitting B]

namespace CondBimod

variable {P Q R S : KarObj B}

/-- The underlying 2-morphism of `compWhiskerLeft M g` is `ι ≫ M.X ◁ g ≫ π`. -/
theorem compWhiskerLeft_hom (M : CondBimod P Q) {N N' : CondBimod Q R} (g : N ⟶ N') :
    (compWhiskerLeft M g).hom = compι M N ≫ M.X ◁ g.hom ≫ compπ M N' :=
  rfl

/-- The underlying 2-morphism of `compWhiskerRight f N` is `ι ≫ f ▷ N.X ≫ π`. -/
theorem compWhiskerRight_hom {M M' : CondBimod P Q} (f : M ⟶ M') (N : CondBimod Q R) :
    (compWhiskerRight f N).hom = compι M N ≫ f.hom ▷ N.X ≫ compπ M' N :=
  rfl

/-- Projection then inclusion is `relIdem M N`, followed by any `h`. -/
theorem compπ_compι_assoc (M : CondBimod P Q) (N : CondBimod Q R) {Z : P.obj ⟶ R.obj}
    (h : M.X ≫ N.X ⟶ Z) : compπ M N ≫ compι M N ≫ h = relIdem M N ≫ h := by
  rw [← Category.assoc, compπ_compι]

/-- `relIdem M N` fixes the inclusion of the composite, followed by any `h`. -/
theorem compι_relIdem_assoc (M : CondBimod P Q) (N : CondBimod Q R) {Z : P.obj ⟶ R.obj}
    (h : M.X ≫ N.X ⟶ Z) : compι M N ≫ relIdem M N ≫ h = compι M N ≫ h := by
  rw [← Category.assoc, compι_relIdem]

/-- The projection onto the composite absorbs `relIdem M N`, followed by any `h`. -/
theorem relIdem_compπ_assoc (M : CondBimod P Q) (N : CondBimod Q R) {Z : P.obj ⟶ R.obj}
    (h : compX M N ⟶ Z) : relIdem M N ≫ compπ M N ≫ h = compπ M N ≫ h := by
  rw [← Category.assoc, relIdem_compπ]

/-- Ext for 2-cells between composites, with the underlying 2-morphisms typed between the
chosen images `compX`. -/
theorem comp_hom_ext {Q' : KarObj B} {M : CondBimod P Q} {N : CondBimod Q R}
    {M' : CondBimod P Q'} {N' : CondBimod Q' R} {f g : comp M N ⟶ comp M' N'}
    (h : @Eq (compX M N ⟶ compX M' N') f.hom g.hom) : f = g :=
  hom_ext h

/-- The underlying 2-morphism of a composite of 2-cells between composites, typed between the
chosen images `compX`. -/
theorem comp_comp_hom {Q' Q'' : KarObj B} {M : CondBimod P Q} {N : CondBimod Q R}
    {M' : CondBimod P Q'} {N' : CondBimod Q' R} {M'' : CondBimod P Q''} {N'' : CondBimod Q'' R}
    (f : comp M N ⟶ comp M' N') (g : comp M' N' ⟶ comp M'' N'') :
    @Eq (compX M N ⟶ compX M'' N'') (f ≫ g).hom
      (@CategoryStruct.comp _ _ (compX M N) (compX M' N') (compX M'' N'') f.hom g.hom) :=
  rfl

/-- A 2-cell of `Kar(𝓑)` whose underlying 2-morphism has a two-sided inverse `g` is an
isomorphism; `g` then commutes with both actions. -/
def isoOfHom {M N : CondBimod P Q} (f : M ⟶ N) (g : N.X ⟶ M.X) (h₁ : f.hom ≫ g = 𝟙 M.X)
    (h₂ : g ≫ f.hom = 𝟙 N.X) : M ≅ N where
  hom := f
  inv :=
    { hom := g
      actL := by
        calc N.actL ≫ g = P.e ◁ (g ≫ f.hom) ≫ N.actL ≫ g := by
              rw [h₂, whiskerLeft_id, Category.id_comp]
          _ = P.e ◁ g ≫ (P.e ◁ f.hom ≫ N.actL) ≫ g := by
              rw [whiskerLeft_comp, Category.assoc, Category.assoc]
          _ = P.e ◁ g ≫ M.actL := by
              rw [← f.actL, Category.assoc, h₁, Category.comp_id]
      actR := by
        calc N.actR ≫ g = (g ≫ f.hom) ▷ Q.e ≫ N.actR ≫ g := by
              rw [h₂, id_whiskerRight, Category.id_comp]
          _ = g ▷ Q.e ≫ (f.hom ▷ Q.e ≫ N.actR) ≫ g := by
              rw [comp_whiskerRight, Category.assoc, Category.assoc]
          _ = g ▷ Q.e ≫ M.actR := by
              rw [← f.actR, Category.assoc, h₁, Category.comp_id] }
  hom_inv_id := hom_ext h₁
  inv_hom_id := hom_ext h₂

/-- Left whiskering by `M` preserves identities: `M ◁ 𝟙 N = 𝟙 (M ∘ N)`. -/
theorem compWhiskerLeft_id (M : CondBimod P Q) (N : CondBimod Q R) :
    compWhiskerLeft M (𝟙 N) = 𝟙 (comp M N) := by
  apply comp_hom_ext
  rw [compWhiskerLeft_hom, id_hom, whiskerLeft_id, Category.id_comp, compι_compπ]
  rfl

/-- Left whiskering by `M` preserves composition: `M ◁ (g ≫ g') = M ◁ g ≫ M ◁ g'`. -/
theorem compWhiskerLeft_comp (M : CondBimod P Q) {N N' N'' : CondBimod Q R} (g : N ⟶ N')
    (g' : N' ⟶ N'') :
    compWhiskerLeft M (g ≫ g') = compWhiskerLeft M g ≫ compWhiskerLeft M g' := by
  apply comp_hom_ext
  rw [comp_comp_hom, compWhiskerLeft_hom, compWhiskerLeft_hom, compWhiskerLeft_hom, comp_hom,
    Category.assoc, Category.assoc, compπ_compι_assoc, ← reassoc_of% relIdem_whiskerLeft,
    compι_relIdem_assoc, whiskerLeft_comp, Category.assoc]

/-- Right whiskering by `N` preserves identities: `𝟙 M ▷ N = 𝟙 (M ∘ N)`. -/
theorem compWhiskerRight_id (M : CondBimod P Q) (N : CondBimod Q R) :
    compWhiskerRight (𝟙 M) N = 𝟙 (comp M N) := by
  apply comp_hom_ext
  rw [compWhiskerRight_hom, id_hom, id_whiskerRight, Category.id_comp, compι_compπ]
  rfl

/-- Right whiskering by `N` preserves composition: `(f ≫ f') ▷ N = f ▷ N ≫ f' ▷ N`. -/
theorem compWhiskerRight_comp {M M' M'' : CondBimod P Q} (f : M ⟶ M') (f' : M' ⟶ M'')
    (N : CondBimod Q R) :
    compWhiskerRight (f ≫ f') N = compWhiskerRight f N ≫ compWhiskerRight f' N := by
  apply comp_hom_ext
  rw [comp_comp_hom, compWhiskerRight_hom, compWhiskerRight_hom, compWhiskerRight_hom, comp_hom,
    Category.assoc, Category.assoc, compπ_compι_assoc, reassoc_of% relIdem_whiskerRight,
    compι_relIdem_assoc, comp_whiskerRight, Category.assoc]

/-- The exchange law: for `f : M ⟶ M'` and `g : N ⟶ N'`, whiskering `g` on the left then `f` on
the right equals whiskering `f` on the right then `g` on the left. -/
theorem compWhisker_exchange {M M' : CondBimod P Q} {N N' : CondBimod Q R} (f : M ⟶ M')
    (g : N ⟶ N') :
    compWhiskerLeft M g ≫ compWhiskerRight f N' =
      compWhiskerRight f N ≫ compWhiskerLeft M' g := by
  apply comp_hom_ext
  rw [comp_comp_hom, comp_comp_hom, compWhiskerLeft_hom, compWhiskerLeft_hom, compWhiskerRight_hom,
    compWhiskerRight_hom, Category.assoc, Category.assoc, compπ_compι_assoc,
    Category.assoc, Category.assoc, compπ_compι_assoc, ← reassoc_of% relIdem_whiskerLeft,
    compι_relIdem_assoc, reassoc_of% relIdem_whiskerRight, compι_relIdem_assoc,
    whisker_exchange_assoc]

section Assoc

variable (M : CondBimod P Q) (N : CondBimod Q R) (L : CondBimod R S)

/-- `relIdem (M ∘ N) L`, typed on `compX M N ≫ L.X` and written with the induced right coaction
of `M ∘ N`. -/
noncomputable def relIdemL : compX M N ≫ L.X ⟶ compX M N ≫ L.X :=
  compCoactR M N ▷ L.X ≫ (α_ (compX M N) R.e L.X).hom ≫ compX M N ◁ L.actL

/-- `relIdem M (N ∘ L)`, typed on `M.X ≫ compX N L` and written with the induced left action of
`N ∘ L`. -/
noncomputable def relIdemR : M.X ≫ compX N L ⟶ M.X ≫ compX N L :=
  M.coactR ▷ compX N L ≫ (α_ M.X Q.e (compX N L)).hom ≫ M.X ◁ compActL N L

/-- The inclusion of `(M ∘ N) ∘ L` into `compX M N ≫ L.X`. -/
noncomputable def assocLι : compX (comp M N) L ⟶ compX M N ≫ L.X :=
  compι (comp M N) L

/-- The projection of `compX M N ≫ L.X` onto `(M ∘ N) ∘ L`. -/
noncomputable def assocLπ : compX M N ≫ L.X ⟶ compX (comp M N) L :=
  compπ (comp M N) L

/-- The inclusion of `M ∘ (N ∘ L)` into `M.X ≫ compX N L`. -/
noncomputable def assocRι : compX M (comp N L) ⟶ M.X ≫ compX N L :=
  compι M (comp N L)

/-- The projection of `M.X ≫ compX N L` onto `M ∘ (N ∘ L)`. -/
noncomputable def assocRπ : M.X ≫ compX N L ⟶ compX M (comp N L) :=
  compπ M (comp N L)

/-- `assocLι` is a section of `assocLπ`. -/
@[reassoc]
theorem assocLι_assocLπ : assocLι M N L ≫ assocLπ M N L = 𝟙 (compX (comp M N) L) :=
  compι_compπ (comp M N) L

/-- `assocLπ ≫ assocLι` is `relIdemL`. -/
@[reassoc]
theorem assocLπ_assocLι : assocLπ M N L ≫ assocLι M N L = relIdemL M N L :=
  compπ_compι (comp M N) L

/-- `assocRι` is a section of `assocRπ`. -/
@[reassoc]
theorem assocRι_assocRπ : assocRι M N L ≫ assocRπ M N L = 𝟙 (compX M (comp N L)) :=
  compι_compπ M (comp N L)

/-- `assocRπ ≫ assocRι` is `relIdemR`. -/
@[reassoc]
theorem assocRπ_assocRι : assocRπ M N L ≫ assocRι M N L = relIdemR M N L :=
  compπ_compι M (comp N L)

/-- `relIdemR` is absorbed by `assocRπ`. -/
@[reassoc]
theorem relIdemR_assocRπ : relIdemR M N L ≫ assocRπ M N L = assocRπ M N L :=
  relIdem_compπ M (comp N L)

/-- `relIdemL` fixes `assocLι`. -/
@[reassoc]
theorem assocLι_relIdemL : assocLι M N L ≫ relIdemL M N L = assocLι M N L :=
  compι_relIdem (comp M N) L

/-- `relIdemL` is absorbed by `assocLπ`. -/
@[reassoc]
theorem relIdemL_assocLπ : relIdemL M N L ≫ assocLπ M N L = assocLπ M N L :=
  relIdem_compπ (comp M N) L

/-- `relIdemR` fixes `assocRι`. -/
@[reassoc]
theorem assocRι_relIdemR : assocRι M N L ≫ relIdemR M N L = assocRι M N L :=
  compι_relIdem M (comp N L)

/-- Pushed along `ι_{MN} ▷ L`, the idempotent `relIdem (M ∘ N) L` becomes `M ◁ relIdem N L`. -/
@[reassoc]
theorem relIdemL_compι : relIdemL M N L ≫ compι M N ▷ L.X =
    compι M N ▷ L.X ≫ (α_ M.X N.X L.X).hom ≫ M.X ◁ relIdem N L ≫ (α_ M.X N.X L.X).inv := by
  calc relIdemL M N L ≫ compι M N ▷ L.X
      = (compι M N ≫ M.X ◁ N.coactR ≫ (α_ M.X N.X R.e).inv) ▷ L.X ≫
          (compπ M N ▷ R.e) ▷ L.X ≫ (α_ (compX M N) R.e L.X).hom ≫
          (compX M N ◁ L.actL ≫ compι M N ▷ L.X) := by
        unfold relIdemL compCoactR
        bicategory
    _ = (compι M N ≫ M.X ◁ N.coactR ≫ (α_ M.X N.X R.e).inv) ▷ L.X ≫
          (compπ M N ▷ R.e) ▷ L.X ≫ (α_ (compX M N) R.e L.X).hom ≫
          (compι M N ▷ (R.e ≫ L.X) ≫ (M.X ≫ N.X) ◁ L.actL) := by
        rw [whisker_exchange]
    _ = (compι M N ≫ M.X ◁ N.coactR ≫ (α_ M.X N.X R.e).inv ≫ relIdem M N ▷ R.e) ▷ L.X ≫
          (α_ (M.X ≫ N.X) R.e L.X).hom ≫ (M.X ≫ N.X) ◁ L.actL := by
        rw [← compπ_compι M N]
        bicategory
    _ = (compι M N ≫ M.X ◁ N.coactR ≫ (α_ M.X N.X R.e).inv) ▷ L.X ≫
          (α_ (M.X ≫ N.X) R.e L.X).hom ≫ (M.X ≫ N.X) ◁ L.actL := by
        rw [← relIdem_coactR, compι_relIdem_assoc]
    _ = compι M N ▷ L.X ≫ (α_ M.X N.X L.X).hom ≫ M.X ◁ relIdem N L ≫
          (α_ M.X N.X L.X).inv := by
        unfold relIdem
        bicategory

/-- Pulled back along `π_{MN} ▷ L`, the idempotent `relIdem (M ∘ N) L` is `M ◁ relIdem N L`. -/
@[reassoc]
theorem compπ_relIdemL : compπ M N ▷ L.X ≫ relIdemL M N L =
    (α_ M.X N.X L.X).hom ≫ M.X ◁ relIdem N L ≫ (α_ M.X N.X L.X).inv ≫ compπ M N ▷ L.X := by
  calc compπ M N ▷ L.X ≫ relIdemL M N L
      = (relIdem M N ≫ M.X ◁ N.coactR ≫ (α_ M.X N.X R.e).inv ≫ compπ M N ▷ R.e) ▷ L.X ≫
          (α_ (compX M N) R.e L.X).hom ≫ compX M N ◁ L.actL := by
        rw [← compπ_compι M N]
        unfold relIdemL compCoactR
        bicategory
    _ = (M.X ◁ N.coactR ≫ (α_ M.X N.X R.e).inv) ▷ L.X ≫ (α_ (M.X ≫ N.X) R.e L.X).hom ≫
          (relIdem M N ≫ compπ M N) ▷ (R.e ≫ L.X) ≫ compX M N ◁ L.actL := by
        rw [reassoc_of% relIdem_coactR]
        bicategory
    _ = (M.X ◁ N.coactR ≫ (α_ M.X N.X R.e).inv) ▷ L.X ≫ (α_ (M.X ≫ N.X) R.e L.X).hom ≫
          (compπ M N ▷ (R.e ≫ L.X) ≫ compX M N ◁ L.actL) := by
        rw [relIdem_compπ]
    _ = (M.X ◁ N.coactR ≫ (α_ M.X N.X R.e).inv) ▷ L.X ≫ (α_ (M.X ≫ N.X) R.e L.X).hom ≫
          ((M.X ≫ N.X) ◁ L.actL ≫ compπ M N ▷ L.X) := by
        rw [whisker_exchange]
    _ = (α_ M.X N.X L.X).hom ≫ M.X ◁ relIdem N L ≫ (α_ M.X N.X L.X).inv ≫
          compπ M N ▷ L.X := by
        unfold relIdem
        bicategory

/-- Pushed along `M ◁ ι_{NL}`, the idempotent `relIdem M (N ∘ L)` becomes `relIdem M N ▷ L`. -/
@[reassoc]
theorem relIdemR_compι : relIdemR M N L ≫ M.X ◁ compι N L =
    M.X ◁ compι N L ≫ (α_ M.X N.X L.X).inv ≫ relIdem M N ▷ L.X ≫ (α_ M.X N.X L.X).hom := by
  calc relIdemR M N L ≫ M.X ◁ compι N L
      = M.coactR ▷ compX N L ≫ (α_ M.X Q.e (compX N L)).hom ≫
          M.X ◁ (Q.e ◁ compι N L ≫ (α_ Q.e N.X L.X).inv ≫ N.actL ▷ L.X ≫ relIdem N L) := by
        rw [← compπ_compι N L]
        unfold relIdemR compActL
        bicategory
    _ = M.coactR ▷ compX N L ≫ (α_ M.X Q.e (compX N L)).hom ≫
          M.X ◁ (Q.e ◁ (compι N L ≫ relIdem N L) ≫ (α_ Q.e N.X L.X).inv ≫
            N.actL ▷ L.X) := by
        rw [← relIdem_actL]
        bicategory
    _ = (M.coactR ▷ compX N L ≫ (M.X ≫ Q.e) ◁ compι N L) ≫ (α_ M.X Q.e (N.X ≫ L.X)).hom ≫
          M.X ◁ ((α_ Q.e N.X L.X).inv ≫ N.actL ▷ L.X) := by
        rw [compι_relIdem]
        bicategory
    _ = (M.X ◁ compι N L ≫ M.coactR ▷ (N.X ≫ L.X)) ≫ (α_ M.X Q.e (N.X ≫ L.X)).hom ≫
          M.X ◁ ((α_ Q.e N.X L.X).inv ≫ N.actL ▷ L.X) := by
        rw [← whisker_exchange]
    _ = M.X ◁ compι N L ≫ (α_ M.X N.X L.X).inv ≫ relIdem M N ▷ L.X ≫
          (α_ M.X N.X L.X).hom := by
        unfold relIdem
        bicategory

/-- Pulled back along `M ◁ π_{NL}`, the idempotent `relIdem M (N ∘ L)` is `relIdem M N ▷ L`. -/
@[reassoc]
theorem compπ_relIdemR : M.X ◁ compπ N L ≫ relIdemR M N L =
    (α_ M.X N.X L.X).inv ≫ relIdem M N ▷ L.X ≫ (α_ M.X N.X L.X).hom ≫ M.X ◁ compπ N L := by
  calc M.X ◁ compπ N L ≫ relIdemR M N L
      = (M.X ◁ compπ N L ≫ M.coactR ▷ compX N L) ≫ (α_ M.X Q.e (compX N L)).hom ≫
          M.X ◁ compActL N L := by
        unfold relIdemR
        rw [Category.assoc]
    _ = (M.coactR ▷ (N.X ≫ L.X) ≫ (M.X ≫ Q.e) ◁ compπ N L) ≫ (α_ M.X Q.e (compX N L)).hom ≫
          M.X ◁ compActL N L := by
        rw [whisker_exchange]
    _ = M.coactR ▷ (N.X ≫ L.X) ≫ (α_ M.X Q.e (N.X ≫ L.X)).hom ≫
          M.X ◁ (Q.e ◁ relIdem N L ≫ (α_ Q.e N.X L.X).inv ≫ N.actL ▷ L.X ≫ compπ N L) := by
        rw [← compπ_compι N L]
        unfold compActL
        bicategory
    _ = M.coactR ▷ (N.X ≫ L.X) ≫ (α_ M.X Q.e (N.X ≫ L.X)).hom ≫
          M.X ◁ ((α_ Q.e N.X L.X).inv ≫ N.actL ▷ L.X ≫ relIdem N L ≫ compπ N L) := by
        rw [reassoc_of% relIdem_actL]
    _ = (α_ M.X N.X L.X).inv ≫ relIdem M N ▷ L.X ≫ (α_ M.X N.X L.X).hom ≫
          M.X ◁ compπ N L := by
        rw [relIdem_compπ]
        unfold relIdem
        bicategory

/-- The core of the associator, `ι_{MN} ▷ L ≫ α ≫ M ◁ π_{NL} : (M ∘ N) ≫ L ⟶ M ≫ (N ∘ L)`. -/
noncomputable def assocCore : compX M N ≫ L.X ⟶ M.X ≫ compX N L :=
  compι M N ▷ L.X ≫ (α_ M.X N.X L.X).hom ≫ M.X ◁ compπ N L

/-- The core of the inverse associator,
`M ◁ ι_{NL} ≫ α⁻¹ ≫ π_{MN} ▷ L : M ≫ (N ∘ L) ⟶ (M ∘ N) ≫ L`. -/
noncomputable def assocCoreInv : M.X ≫ compX N L ⟶ compX M N ≫ L.X :=
  M.X ◁ compι N L ≫ (α_ M.X N.X L.X).inv ≫ compπ M N ▷ L.X

/-- `relIdem (M ∘ N) L` is absorbed by the core of the associator on its left. -/
@[reassoc]
theorem relIdemL_assocCore : relIdemL M N L ≫ assocCore M N L = assocCore M N L := by
  unfold assocCore
  rw [relIdemL_compι_assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, relIdem_compπ]

/-- `relIdem M (N ∘ L)` is absorbed by the core of the associator on its right. -/
@[reassoc]
theorem assocCore_relIdemR : assocCore M N L ≫ relIdemR M N L = assocCore M N L := by
  unfold assocCore
  rw [Category.assoc, Category.assoc, compπ_relIdemR, Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc, compι_relIdem]

/-- `relIdem M (N ∘ L)` is absorbed by the core of the inverse associator on its left. -/
@[reassoc]
theorem relIdemL_assocCoreInv :
    relIdemR M N L ≫ assocCoreInv M N L = assocCoreInv M N L := by
  unfold assocCoreInv
  rw [relIdemR_compι_assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight,
    relIdem_compπ]

/-- `relIdem (M ∘ N) L` is absorbed by the core of the inverse associator on its right. -/
@[reassoc]
theorem assocCoreInv_relIdemL :
    assocCoreInv M N L ≫ relIdemL M N L = assocCoreInv M N L := by
  unfold assocCoreInv
  rw [Category.assoc, Category.assoc, compπ_relIdemL, Iso.inv_hom_id_assoc,
    ← whiskerLeft_comp_assoc, compι_relIdem]

/-- The core followed by the inverse core is `relIdem (M ∘ N) L`. -/
@[reassoc]
theorem assocCore_assocCoreInv :
    assocCore M N L ≫ assocCoreInv M N L = relIdemL M N L := by
  calc assocCore M N L ≫ assocCoreInv M N L
      = compι M N ▷ L.X ≫ (α_ M.X N.X L.X).hom ≫ M.X ◁ relIdem N L ≫
          (α_ M.X N.X L.X).inv ≫ compπ M N ▷ L.X := by
        unfold assocCore assocCoreInv
        rw [← compπ_compι N L]
        bicategory
    _ = compι M N ▷ L.X ≫ compπ M N ▷ L.X ≫ relIdemL M N L := by
        rw [compπ_relIdemL]
    _ = relIdemL M N L := by
        rw [← comp_whiskerRight_assoc, compι_compπ, id_whiskerRight, Category.id_comp]

/-- The inverse core followed by the core is `relIdem M (N ∘ L)`. -/
@[reassoc]
theorem assocCoreInv_assocCore :
    assocCoreInv M N L ≫ assocCore M N L = relIdemR M N L := by
  calc assocCoreInv M N L ≫ assocCore M N L
      = M.X ◁ compι N L ≫ (α_ M.X N.X L.X).inv ≫ relIdem M N ▷ L.X ≫
          (α_ M.X N.X L.X).hom ≫ M.X ◁ compπ N L := by
        unfold assocCore assocCoreInv
        rw [← compπ_compι M N]
        bicategory
    _ = relIdemR M N L ≫ M.X ◁ compι N L ≫ M.X ◁ compπ N L := by
        rw [relIdemR_compι_assoc]
    _ = relIdemR M N L := by
        rw [← whiskerLeft_comp, compι_compπ, whiskerLeft_id, Category.comp_id]

/-- The left action of `M` commutes with `relIdemR`. -/
@[reassoc]
theorem relIdemR_actL : P.e ◁ relIdemR M N L ≫ (α_ P.e M.X (compX N L)).inv ≫
    M.actL ▷ compX N L = (α_ P.e M.X (compX N L)).inv ≫ M.actL ▷ compX N L ≫ relIdemR M N L :=
  relIdem_actL M (comp N L)

/-- The right action of `L` commutes with `relIdemL`. -/
@[reassoc]
theorem relIdemL_actR : relIdemL M N L ▷ S.e ≫ (α_ (compX M N) L.X S.e).hom ≫
    compX M N ◁ L.actR = (α_ (compX M N) L.X S.e).hom ≫ compX M N ◁ L.actR ≫ relIdemL M N L :=
  relIdem_actR (comp M N) L

/-- The right action of `N ∘ L` commutes with `relIdemR`. -/
@[reassoc]
theorem relIdemR_actR : relIdemR M N L ▷ S.e ≫ (α_ M.X (compX N L) S.e).hom ≫
    M.X ◁ compActR N L = (α_ M.X (compX N L) S.e).hom ≫ M.X ◁ compActR N L ≫ relIdemR M N L :=
  relIdem_actR M (comp N L)

/-- The left action of `(M ∘ N) ∘ L`, written with `assocLι` and `assocLπ`. -/
theorem compActL_compLeft_eq : compActL (comp M N) L = P.e ◁ assocLι M N L ≫
    (α_ P.e (compX M N) L.X).inv ≫ compActL M N ▷ L.X ≫ assocLπ M N L :=
  rfl

/-- The left action of `M ∘ (N ∘ L)`, written with `assocRι` and `assocRπ`. -/
theorem compActL_compRight_eq : compActL M (comp N L) = P.e ◁ assocRι M N L ≫
    (α_ P.e M.X (compX N L)).inv ≫ M.actL ▷ compX N L ≫ assocRπ M N L :=
  rfl

/-- The right action of `(M ∘ N) ∘ L`, written with `assocLι` and `assocLπ`. -/
theorem compActR_compLeft_eq : compActR (comp M N) L = assocLι M N L ▷ S.e ≫
    (α_ (compX M N) L.X S.e).hom ≫ compX M N ◁ L.actR ≫ assocLπ M N L :=
  rfl

/-- The right action of `M ∘ (N ∘ L)`, written with `assocRι` and `assocRπ`. -/
theorem compActR_compRight_eq : compActR M (comp N L) = assocRι M N L ▷ S.e ≫
    (α_ M.X (compX N L) S.e).hom ≫ M.X ◁ compActR N L ≫ assocRπ M N L :=
  rfl

/-- The core of the associator carries the left action of `M ∘ N` to that of `M`. -/
@[reassoc]
theorem actL_assocCore : (α_ P.e (compX M N) L.X).inv ≫ compActL M N ▷ L.X ≫ assocCore M N L =
    P.e ◁ assocCore M N L ≫ (α_ P.e M.X (compX N L)).inv ≫ M.actL ▷ compX N L := by
  calc (α_ P.e (compX M N) L.X).inv ≫ compActL M N ▷ L.X ≫ assocCore M N L
      = (α_ P.e (compX M N) L.X).inv ≫
          (P.e ◁ compι M N ≫ (α_ P.e M.X N.X).inv ≫ M.actL ▷ N.X ≫ relIdem M N) ▷ L.X ≫
          (α_ M.X N.X L.X).hom ≫ M.X ◁ compπ N L := by
        rw [← compπ_compι M N]
        unfold compActL assocCore
        bicategory
    _ = (α_ P.e (compX M N) L.X).inv ≫
          (P.e ◁ (compι M N ≫ relIdem M N) ≫ (α_ P.e M.X N.X).inv ≫ M.actL ▷ N.X) ▷ L.X ≫
          (α_ M.X N.X L.X).hom ≫ M.X ◁ compπ N L := by
        rw [← relIdem_actL]
        bicategory
    _ = (α_ P.e (compX M N) L.X).inv ≫ (P.e ◁ compι M N ≫ (α_ P.e M.X N.X).inv) ▷ L.X ≫
          (α_ (P.e ≫ M.X) N.X L.X).hom ≫ (M.actL ▷ (N.X ≫ L.X) ≫ M.X ◁ compπ N L) := by
        rw [compι_relIdem]
        bicategory
    _ = (α_ P.e (compX M N) L.X).inv ≫ (P.e ◁ compι M N ≫ (α_ P.e M.X N.X).inv) ▷ L.X ≫
          (α_ (P.e ≫ M.X) N.X L.X).hom ≫
          ((P.e ≫ M.X) ◁ compπ N L ≫ M.actL ▷ compX N L) := by
        rw [← whisker_exchange]
    _ = P.e ◁ assocCore M N L ≫ (α_ P.e M.X (compX N L)).inv ≫ M.actL ▷ compX N L := by
        unfold assocCore
        bicategory

/-- The core of the associator carries the right action of `L` to that of `N ∘ L`. -/
@[reassoc]
theorem assocCore_actR : assocCore M N L ▷ S.e ≫ (α_ M.X (compX N L) S.e).hom ≫
    M.X ◁ compActR N L =
      (α_ (compX M N) L.X S.e).hom ≫ compX M N ◁ L.actR ≫ assocCore M N L := by
  calc assocCore M N L ▷ S.e ≫ (α_ M.X (compX N L) S.e).hom ≫ M.X ◁ compActR N L
      = (compι M N ▷ L.X ≫ (α_ M.X N.X L.X).hom) ▷ S.e ≫ (α_ M.X (N.X ≫ L.X) S.e).hom ≫
          M.X ◁ (relIdem N L ▷ S.e ≫ (α_ N.X L.X S.e).hom ≫ N.X ◁ L.actR ≫ compπ N L) := by
        rw [← compπ_compι N L]
        unfold assocCore compActR
        bicategory
    _ = (compι M N ▷ L.X ≫ (α_ M.X N.X L.X).hom) ▷ S.e ≫ (α_ M.X (N.X ≫ L.X) S.e).hom ≫
          M.X ◁ ((α_ N.X L.X S.e).hom ≫ N.X ◁ L.actR ≫ compπ N L) := by
        rw [reassoc_of% relIdem_actR, relIdem_compπ]
    _ = (α_ (compX M N) L.X S.e).hom ≫ (compX M N ◁ L.actR ≫ compι M N ▷ L.X) ≫
          (α_ M.X N.X L.X).hom ≫ M.X ◁ compπ N L := by
        rw [whisker_exchange]
        bicategory
    _ = (α_ (compX M N) L.X S.e).hom ≫ compX M N ◁ L.actR ≫ assocCore M N L := by
        unfold assocCore
        bicategory

/-- The associator as a 2-cell `(M ∘ N) ∘ L ⟶ M ∘ (N ∘ L)`: `ι ≫ ι ▷ L ≫ α ≫ M ◁ π ≫ π`. -/
noncomputable def compAssocHom : comp (comp M N) L ⟶ comp M (comp N L) where
  hom := assocLι M N L ≫ assocCore M N L ≫ assocRπ M N L
  actL := by
    change compActL (comp M N) L ≫ _ = _ ≫ compActL M (comp N L)
    rw [compActL_compLeft_eq, compActL_compRight_eq]
    calc (P.e ◁ assocLι M N L ≫ (α_ P.e (compX M N) L.X).inv ≫ compActL M N ▷ L.X ≫
          assocLπ M N L) ≫ assocLι M N L ≫ assocCore M N L ≫ assocRπ M N L
        = P.e ◁ assocLι M N L ≫ ((α_ P.e (compX M N) L.X).inv ≫ compActL M N ▷ L.X ≫
            assocCore M N L) ≫ assocRπ M N L := by
          simp only [Category.assoc, assocLπ_assocLι_assoc, relIdemL_assocCore_assoc]
      _ = P.e ◁ assocLι M N L ≫ P.e ◁ assocCore M N L ≫
            (α_ P.e M.X (compX N L)).inv ≫ M.actL ▷ compX N L ≫ relIdemR M N L ≫
            assocRπ M N L := by
          rw [actL_assocCore, relIdemR_assocRπ]
          simp only [Category.assoc]
      _ = P.e ◁ (assocLι M N L ≫ assocCore M N L ≫ assocRπ M N L) ≫
            P.e ◁ assocRι M N L ≫ (α_ P.e M.X (compX N L)).inv ≫ M.actL ▷ compX N L ≫
            assocRπ M N L := by
          rw [← relIdemR_actL_assoc, ← assocRπ_assocRι]
          simp only [whiskerLeft_comp, Category.assoc]
  actR := by
    change compActR (comp M N) L ≫ _ = _ ≫ compActR M (comp N L)
    rw [compActR_compLeft_eq, compActR_compRight_eq]
    calc (assocLι M N L ▷ S.e ≫ (α_ (compX M N) L.X S.e).hom ≫ compX M N ◁ L.actR ≫
          assocLπ M N L) ≫ assocLι M N L ≫ assocCore M N L ≫ assocRπ M N L
        = assocLι M N L ▷ S.e ≫ ((α_ (compX M N) L.X S.e).hom ≫ compX M N ◁ L.actR ≫
            assocCore M N L) ≫ assocRπ M N L := by
          simp only [Category.assoc, assocLπ_assocLι_assoc, relIdemL_assocCore_assoc]
      _ = assocLι M N L ▷ S.e ≫ assocCore M N L ▷ S.e ≫ relIdemR M N L ▷ S.e ≫
            (α_ M.X (compX N L) S.e).hom ≫ M.X ◁ compActR N L ≫ assocRπ M N L := by
          rw [← assocCore_actR, relIdemR_actR_assoc, relIdemR_assocRπ]
          simp only [Category.assoc]
      _ = (assocLι M N L ≫ assocCore M N L ≫ assocRπ M N L) ▷ S.e ≫
            assocRι M N L ▷ S.e ≫ (α_ M.X (compX N L) S.e).hom ≫ M.X ◁ compActR N L ≫
            assocRπ M N L := by
          rw [← assocRπ_assocRι]
          simp only [comp_whiskerRight, Category.assoc]

/-- The associator of `Kar(𝓑)`: `(M ∘ N) ∘ L ≅ M ∘ (N ∘ L)`, with hom
`ι ≫ ι ▷ L ≫ α ≫ M ◁ π ≫ π` and inverse `ι ≫ M ◁ ι ≫ α⁻¹ ≫ π ▷ L ≫ π`. -/
noncomputable def compAssoc : comp (comp M N) L ≅ comp M (comp N L) :=
  isoOfHom (compAssocHom M N L) (assocRι M N L ≫ assocCoreInv M N L ≫ assocLπ M N L)
    (by
      change (assocLι M N L ≫ assocCore M N L ≫ assocRπ M N L) ≫ assocRι M N L ≫
        assocCoreInv M N L ≫ assocLπ M N L = 𝟙 (compX (comp M N) L)
      rw [Category.assoc, Category.assoc, assocRπ_assocRι_assoc, assocCore_relIdemR_assoc,
        assocCore_assocCoreInv_assoc, relIdemL_assocLπ, assocLι_assocLπ])
    (by
      change (assocRι M N L ≫ assocCoreInv M N L ≫ assocLπ M N L) ≫ assocLι M N L ≫
        assocCore M N L ≫ assocRπ M N L = 𝟙 (compX M (comp N L))
      rw [Category.assoc, Category.assoc, assocLπ_assocLι_assoc, assocCoreInv_relIdemL_assoc,
        assocCoreInv_assocCore_assoc, relIdemR_assocRπ, assocRι_assocRπ])

/-- The underlying 2-morphism of the associator. -/
theorem compAssoc_hom_hom : @Eq (compX (comp M N) L ⟶ compX M (comp N L))
    (compAssoc M N L).hom.hom (assocLι M N L ≫ assocCore M N L ≫ assocRπ M N L) :=
  rfl

/-- The underlying 2-morphism of the inverse associator. -/
theorem compAssoc_inv_hom : @Eq (compX M (comp N L) ⟶ compX (comp M N) L)
    (compAssoc M N L).inv.hom (assocRι M N L ≫ assocCoreInv M N L ≫ assocLπ M N L) :=
  rfl

end Assoc

/-- The associator is natural as soon as its core is: if `W ≫ K' = K ≫ V` for the cores `K`,
`K'`, then the 2-cells induced by `W` and `V` commute with the associators. -/
theorem assoc_natural_of_core {Q' R' : KarObj B} {M : CondBimod P Q} {N : CondBimod Q R}
    {L : CondBimod R S} {M' : CondBimod P Q'} {N' : CondBimod Q' R'} {L' : CondBimod R' S}
    (W : compX M N ≫ L.X ⟶ compX M' N' ≫ L'.X) (V : M.X ≫ compX N L ⟶ M'.X ≫ compX N' L')
    (h : W ≫ assocCore M' N' L' = assocCore M N L ≫ V) :
    @Eq (compX (comp M N) L ⟶ compX M' (comp N' L'))
      ((assocLι M N L ≫ W ≫ assocLπ M' N' L') ≫
        assocLι M' N' L' ≫ assocCore M' N' L' ≫ assocRπ M' N' L')
      ((assocLι M N L ≫ assocCore M N L ≫ assocRπ M N L) ≫
        assocRι M N L ≫ V ≫ assocRπ M' N' L') := by
  simp only [Category.assoc, assocLπ_assocLι_assoc, relIdemL_assocCore_assoc,
    assocRπ_assocRι_assoc, assocCore_relIdemR_assoc, reassoc_of% h]

/-- The core of the associator is natural in the first variable. -/
theorem assocCore_naturality_left {M M' : CondBimod P Q} (f : M ⟶ M') (N : CondBimod Q R)
    (L : CondBimod R S) :
    (compι M N ≫ f.hom ▷ N.X ≫ compπ M' N) ▷ L.X ≫ assocCore M' N L =
      assocCore M N L ≫ f.hom ▷ compX N L := by
  unfold assocCore
  calc (compι M N ≫ f.hom ▷ N.X ≫ compπ M' N) ▷ L.X ≫ compι M' N ▷ L.X ≫
        (α_ M'.X N.X L.X).hom ≫ M'.X ◁ compπ N L
      = (compι M N ≫ f.hom ▷ N.X ≫ relIdem M' N) ▷ L.X ≫ (α_ M'.X N.X L.X).hom ≫
          M'.X ◁ compπ N L := by
        rw [← compπ_compι M' N]
        bicategory
    _ = (compι M N ≫ f.hom ▷ N.X) ▷ L.X ≫ (α_ M'.X N.X L.X).hom ≫ M'.X ◁ compπ N L := by
        rw [relIdem_whiskerRight, compι_relIdem_assoc]
    _ = (compι M N ▷ L.X ≫ (α_ M.X N.X L.X).hom ≫ M.X ◁ compπ N L) ≫
          f.hom ▷ compX N L := by
        rw [Category.assoc, Category.assoc, whisker_exchange]
        bicategory

/-- The core of the associator is natural in the middle variable. -/
theorem assocCore_naturality_middle (M : CondBimod P Q) {N N' : CondBimod Q R} (g : N ⟶ N')
    (L : CondBimod R S) :
    (compι M N ≫ M.X ◁ g.hom ≫ compπ M N') ▷ L.X ≫ assocCore M N' L =
      assocCore M N L ≫ M.X ◁ (compι N L ≫ g.hom ▷ L.X ≫ compπ N' L) := by
  unfold assocCore
  calc (compι M N ≫ M.X ◁ g.hom ≫ compπ M N') ▷ L.X ≫ compι M N' ▷ L.X ≫
        (α_ M.X N'.X L.X).hom ≫ M.X ◁ compπ N' L
      = (compι M N ≫ M.X ◁ g.hom ≫ relIdem M N') ▷ L.X ≫ (α_ M.X N'.X L.X).hom ≫
          M.X ◁ compπ N' L := by
        rw [← compπ_compι M N']
        bicategory
    _ = (compι M N ≫ M.X ◁ g.hom) ▷ L.X ≫ (α_ M.X N'.X L.X).hom ≫ M.X ◁ compπ N' L := by
        rw [← relIdem_whiskerLeft, compι_relIdem_assoc]
    _ = compι M N ▷ L.X ≫ (α_ M.X N.X L.X).hom ≫
          M.X ◁ (relIdem N L ≫ g.hom ▷ L.X ≫ compπ N' L) := by
        rw [← reassoc_of% relIdem_whiskerRight, relIdem_compπ]
        bicategory
    _ = (compι M N ▷ L.X ≫ (α_ M.X N.X L.X).hom ≫ M.X ◁ compπ N L) ≫
          M.X ◁ (compι N L ≫ g.hom ▷ L.X ≫ compπ N' L) := by
        rw [← compπ_compι N L]
        bicategory

/-- The core of the associator is natural in the last variable. -/
theorem assocCore_naturality_right (M : CondBimod P Q) (N : CondBimod Q R) {L L' : CondBimod R S}
    (h : L ⟶ L') :
    compX M N ◁ h.hom ≫ assocCore M N L' =
      assocCore M N L ≫ M.X ◁ (compι N L ≫ N.X ◁ h.hom ≫ compπ N L') := by
  unfold assocCore
  calc compX M N ◁ h.hom ≫ compι M N ▷ L'.X ≫ (α_ M.X N.X L'.X).hom ≫ M.X ◁ compπ N L'
      = compι M N ▷ L.X ≫ (M.X ≫ N.X) ◁ h.hom ≫ (α_ M.X N.X L'.X).hom ≫
          M.X ◁ compπ N L' := by
        rw [whisker_exchange_assoc]
    _ = compι M N ▷ L.X ≫ (α_ M.X N.X L.X).hom ≫
          M.X ◁ (relIdem N L ≫ N.X ◁ h.hom ≫ compπ N L') := by
        rw [reassoc_of% relIdem_whiskerLeft, relIdem_compπ]
        bicategory
    _ = (compι M N ▷ L.X ≫ (α_ M.X N.X L.X).hom ≫ M.X ◁ compπ N L) ≫
          M.X ◁ (compι N L ≫ N.X ◁ h.hom ≫ compπ N L') := by
        rw [← compπ_compι N L]
        bicategory

/-- The associator is natural in the first variable (`associator_naturality_left`):
`((f ▷ N) ▷ L) ≫ α = α ≫ f ▷ (N ∘ L)`. -/
theorem compAssoc_naturality_left {M M' : CondBimod P Q} (f : M ⟶ M') (N : CondBimod Q R)
    (L : CondBimod R S) :
    compWhiskerRight (compWhiskerRight f N) L ≫ (compAssoc M' N L).hom =
      (compAssoc M N L).hom ≫ compWhiskerRight f (comp N L) := by
  apply comp_hom_ext
  rw [comp_comp_hom, comp_comp_hom]
  exact assoc_natural_of_core _ _ (assocCore_naturality_left f N L)

/-- The associator is natural in the middle variable (`associator_naturality_middle`):
`((M ◁ g) ▷ L) ≫ α = α ≫ M ◁ (g ▷ L)`. -/
theorem compAssoc_naturality_middle (M : CondBimod P Q) {N N' : CondBimod Q R} (g : N ⟶ N')
    (L : CondBimod R S) :
    compWhiskerRight (compWhiskerLeft M g) L ≫ (compAssoc M N' L).hom =
      (compAssoc M N L).hom ≫ compWhiskerLeft M (compWhiskerRight g L) := by
  apply comp_hom_ext
  rw [comp_comp_hom, comp_comp_hom]
  exact assoc_natural_of_core _ _ (assocCore_naturality_middle M g L)

/-- The associator is natural in the last variable (`associator_naturality_right`):
`((M ∘ N) ◁ h) ≫ α = α ≫ M ◁ (N ◁ h)`. -/
theorem compAssoc_naturality_right (M : CondBimod P Q) (N : CondBimod Q R)
    {L L' : CondBimod R S} (h : L ⟶ L') :
    compWhiskerLeft (comp M N) h ≫ (compAssoc M N L').hom =
      (compAssoc M N L).hom ≫ compWhiskerLeft M (compWhiskerLeft N h) := by
  apply comp_hom_ext
  rw [comp_comp_hom, comp_comp_hom]
  exact assoc_natural_of_core _ _ (assocCore_naturality_right M N h)

/-- Mathlib's `whiskerRight_comp` for `Kar(𝓑)`:
`f ▷ (N ∘ L) = α⁻¹ ≫ (f ▷ N) ▷ L ≫ α`. -/
theorem compWhiskerRight_comp_eq {M M' : CondBimod P Q} (f : M ⟶ M') (N : CondBimod Q R)
    (L : CondBimod R S) :
    compWhiskerRight f (comp N L) =
      (compAssoc M N L).inv ≫ compWhiskerRight (compWhiskerRight f N) L ≫
        (compAssoc M' N L).hom := by
  rw [compAssoc_naturality_left, Iso.inv_hom_id_assoc]

/-- Mathlib's `whisker_assoc` for `Kar(𝓑)`:
`(M ◁ g) ▷ L = α ≫ M ◁ (g ▷ L) ≫ α⁻¹`. -/
theorem compWhisker_assoc (M : CondBimod P Q) {N N' : CondBimod Q R} (g : N ⟶ N')
    (L : CondBimod R S) :
    compWhiskerRight (compWhiskerLeft M g) L =
      (compAssoc M N L).hom ≫ compWhiskerLeft M (compWhiskerRight g L) ≫
        (compAssoc M N' L).inv := by
  rw [← reassoc_of% compAssoc_naturality_middle, Iso.hom_inv_id, Category.comp_id]

/-- Mathlib's `comp_whiskerLeft` for `Kar(𝓑)`:
`(M ∘ N) ◁ h = α ≫ M ◁ (N ◁ h) ≫ α⁻¹`. -/
theorem compWhiskerLeft_comp_eq (M : CondBimod P Q) (N : CondBimod Q R)
    {L L' : CondBimod R S} (h : L ⟶ L') :
    compWhiskerLeft (comp M N) h =
      (compAssoc M N L).hom ≫ compWhiskerLeft M (compWhiskerLeft N h) ≫
        (compAssoc M N L').inv := by
  rw [← reassoc_of% compAssoc_naturality_right, Iso.hom_inv_id, Category.comp_id]

section Pentagon

variable {U : KarObj B} (M : CondBimod P Q) (N : CondBimod Q R) (L : CondBimod R S)
  (T : CondBimod S U)

/-- `relIdem (M ∘ N) (L ∘ T)`, typed on `compX M N ≫ compX L T`. -/
noncomputable def relIdemLR : compX M N ≫ compX L T ⟶ compX M N ≫ compX L T :=
  compCoactR M N ▷ compX L T ≫ (α_ (compX M N) R.e (compX L T)).hom ≫
    compX M N ◁ compActL L T

/-- The projection onto `(M ∘ N) ∘ (L ∘ T)` followed by the inclusion is `relIdemLR`. -/
@[reassoc]
theorem assocRπ_assocLι :
    @Eq (compX M N ≫ compX L T ⟶ compX M N ≫ compX L T)
      (assocRπ (comp M N) L T ≫ assocLι M N (comp L T)) (relIdemLR M N L T) :=
  compπ_compι (comp M N) (comp L T)

/-- Pushed along `ι_{MN} ▷ (L ∘ T)`, `relIdemLR` becomes `M ◁ relIdem N (L ∘ T)`. -/
@[reassoc]
theorem relIdemLR_compι : relIdemLR M N L T ≫ compι M N ▷ compX L T =
    compι M N ▷ compX L T ≫ (α_ M.X N.X (compX L T)).hom ≫ M.X ◁ relIdemR N L T ≫
      (α_ M.X N.X (compX L T)).inv :=
  relIdemL_compι M N (comp L T)

/-- The core of the associator of `M ∘ N`, `L`, `T`, written with the wrappers. -/
theorem assocCore_compLeft_eq :
    @Eq (compX (comp M N) L ≫ T.X ⟶ compX M N ≫ compX L T) (assocCore (comp M N) L T)
      (assocLι M N L ▷ T.X ≫ (α_ (compX M N) L.X T.X).hom ≫ compX M N ◁ compπ L T) :=
  rfl

/-- The core of the associator of `M`, `N`, `L ∘ T`, written with the wrappers. -/
theorem assocCore_compRight_eq :
    @Eq (compX M N ≫ compX L T ⟶ M.X ≫ compX N (comp L T)) (assocCore M N (comp L T))
      (compι M N ▷ compX L T ≫ (α_ M.X N.X (compX L T)).hom ≫ M.X ◁ assocRπ N L T) :=
  rfl

/-- The core of the associator of `M`, `N ∘ L`, `T`, written with the wrappers. -/
theorem assocCore_compMid_eq :
    @Eq (compX M (comp N L) ≫ T.X ⟶ M.X ≫ compX (comp N L) T) (assocCore M (comp N L) T)
      (assocRι M N L ▷ T.X ≫ (α_ M.X (compX N L) T.X).hom ≫ M.X ◁ assocLπ N L T) :=
  rfl

/-- The common value of the two sides of the pentagon, between the outer images:
`(ι ≫ ι ▷ L) ▷ T ≫ α ≫ α ≫ M ◁ N ◁ π ≫ M ◁ π`. -/
noncomputable def pentagonCore : compX (comp M N) L ≫ T.X ⟶ M.X ≫ compX N (comp L T) :=
  (assocLι M N L ≫ compι M N ▷ L.X) ▷ T.X ≫ (α_ (M.X ≫ N.X) L.X T.X).hom ≫
    (α_ M.X N.X (L.X ≫ T.X)).hom ≫ M.X ◁ N.X ◁ compπ L T ≫ M.X ◁ assocRπ N L T

/-- The projection onto `N ∘ (L ∘ T)` absorbs `relIdem N L ▷ T`. -/
theorem relIdem_whiskerRight_assocRπ : relIdem N L ▷ T.X ≫ (α_ N.X L.X T.X).hom ≫
    N.X ◁ compπ L T ≫ assocRπ N L T =
      (α_ N.X L.X T.X).hom ≫ N.X ◁ compπ L T ≫ assocRπ N L T := by
  calc relIdem N L ▷ T.X ≫ (α_ N.X L.X T.X).hom ≫ N.X ◁ compπ L T ≫ assocRπ N L T
      = (α_ N.X L.X T.X).hom ≫ ((α_ N.X L.X T.X).inv ≫ relIdem N L ▷ T.X ≫
          (α_ N.X L.X T.X).hom ≫ N.X ◁ compπ L T) ≫ assocRπ N L T := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = (α_ N.X L.X T.X).hom ≫ (N.X ◁ compπ L T ≫ relIdemR N L T) ≫ assocRπ N L T := by
        rw [compπ_relIdemR]
    _ = (α_ N.X L.X T.X).hom ≫ N.X ◁ compπ L T ≫ assocRπ N L T := by
        rw [Category.assoc, relIdemR_assocRπ]

/-- The left side of the pentagon, between the outer images, is `pentagonCore`. -/
@[reassoc]
theorem pentagon_left_core :
    @Eq (compX (comp M N) L ≫ T.X ⟶ M.X ≫ compX N (comp L T))
      ((assocLι M N L ≫ assocCore M N L ≫ assocRπ M N L) ▷ T.X ≫ assocLπ M (comp N L) T ≫
        assocLι M (comp N L) T ≫ assocCore M (comp N L) T ≫ assocRπ M (comp N L) T ≫
        assocRι M (comp N L) T ≫ M.X ◁ (assocLι N L T ≫ assocCore N L T ≫ assocRπ N L T))
      (pentagonCore M N L T) := by
  rw [assocLπ_assocLι_assoc, relIdemL_assocCore_assoc, assocRπ_assocRι_assoc,
    assocCore_relIdemR_assoc, assocCore_compMid_eq]
  calc (assocLι M N L ≫ assocCore M N L ≫ assocRπ M N L) ▷ T.X ≫
        (assocRι M N L ▷ T.X ≫ (α_ M.X (compX N L) T.X).hom ≫ M.X ◁ assocLπ N L T) ≫
        M.X ◁ (assocLι N L T ≫ assocCore N L T ≫ assocRπ N L T)
      = (assocLι M N L ≫ assocCore M N L ≫ relIdemR M N L) ▷ T.X ≫
          (α_ M.X (compX N L) T.X).hom ≫
          M.X ◁ (relIdemL N L T ≫ assocCore N L T ≫ assocRπ N L T) := by
        rw [← assocRπ_assocRι M N L, ← assocLπ_assocLι N L T]
        bicategory
    _ = (assocLι M N L ≫ assocCore M N L) ▷ T.X ≫ (α_ M.X (compX N L) T.X).hom ≫
          M.X ◁ (assocCore N L T ≫ assocRπ N L T) := by
        rw [assocCore_relIdemR, relIdemL_assocCore_assoc]
    _ = (assocLι M N L ≫ compι M N ▷ L.X) ▷ T.X ≫ (α_ M.X N.X L.X).hom ▷ T.X ≫
          (α_ M.X (N.X ≫ L.X) T.X).hom ≫ M.X ◁ (relIdem N L ▷ T.X ≫
            (α_ N.X L.X T.X).hom ≫ N.X ◁ compπ L T ≫ assocRπ N L T) := by
        rw [← compπ_compι N L]
        unfold assocCore
        bicategory
    _ = pentagonCore M N L T := by
        rw [relIdem_whiskerRight_assocRπ]
        unfold pentagonCore
        bicategory

/-- The right side of the pentagon with its cores unfolded, all typed between the chosen
images, is `pentagonCore`. -/
theorem pentagon_right_core_unfolded :
    (assocLι M N L ▷ T.X ≫ (α_ (compX M N) L.X T.X).hom ≫ compX M N ◁ compπ L T) ≫
        relIdemLR M N L T ≫ compι M N ▷ compX L T ≫ (α_ M.X N.X (compX L T)).hom ≫
        M.X ◁ assocRπ N L T =
      pentagonCore M N L T := by
  rw [relIdemLR_compι_assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, relIdemR_assocRπ,
    Category.assoc, Category.assoc, whisker_exchange_assoc]
  unfold pentagonCore
  bicategory

/-- The right side of the pentagon, between the outer images, is `pentagonCore`. -/
theorem pentagon_right_core :
    @Eq (compX (comp M N) L ≫ T.X ⟶ M.X ≫ compX N (comp L T))
      (assocCore (comp M N) L T ≫ assocRπ (comp M N) L T ≫ assocLι M N (comp L T) ≫
        assocCore M N (comp L T))
      (pentagonCore M N L T) := by
  have h : assocRπ (comp M N) L T ≫ assocLι M N (comp L T) ≫ assocCore M N (comp L T) =
      relIdemLR M N L T ≫ compι M N ▷ compX L T ≫ (α_ M.X N.X (compX L T)).hom ≫
        M.X ◁ assocRπ N L T :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (fun x => x ≫ assocCore M N (comp L T)) (assocRπ_assocLι M N L T))
  rw [h]
  exact pentagon_right_core_unfolded M N L T

/-- `pentagon_right_core` followed by any `h`. -/
theorem pentagon_right_core_assoc {Z : P.obj ⟶ U.obj} (h : M.X ≫ compX N (comp L T) ⟶ Z) :
    assocCore (comp M N) L T ≫ assocRπ (comp M N) L T ≫ assocLι M N (comp L T) ≫
        assocCore M N (comp L T) ≫ h = pentagonCore M N L T ≫ h := by
  rw [← pentagon_right_core]
  simp only [Category.assoc]

/-- The pentagon identity for the associator of `Kar(𝓑)`:
`(α_{M,N,L} ▷ T) ≫ α_{M,N∘L,T} ≫ (M ◁ α_{N,L,T}) = α_{M∘N,L,T} ≫ α_{M,N,L∘T}`. -/
theorem compAssoc_pentagon :
    compWhiskerRight (compAssoc M N L).hom T ≫ (compAssoc M (comp N L) T).hom ≫
        compWhiskerLeft M (compAssoc N L T).hom =
      (compAssoc (comp M N) L T).hom ≫ (compAssoc M N (comp L T)).hom := by
  apply comp_hom_ext
  change @Eq (compX (comp (comp M N) L) T ⟶ compX M (comp N (comp L T)))
    ((assocLι (comp M N) L T ≫ (assocLι M N L ≫ assocCore M N L ≫ assocRπ M N L) ▷ T.X ≫
        assocLπ M (comp N L) T) ≫
      (assocLι M (comp N L) T ≫ assocCore M (comp N L) T ≫ assocRπ M (comp N L) T) ≫
      assocRι M (comp N L) T ≫ M.X ◁ (assocLι N L T ≫ assocCore N L T ≫ assocRπ N L T) ≫
        assocRπ M N (comp L T))
    ((assocLι (comp M N) L T ≫ assocCore (comp M N) L T ≫ assocRπ (comp M N) L T) ≫
      assocLι M N (comp L T) ≫ assocCore M N (comp L T) ≫ assocRπ M N (comp L T))
  simp only [Category.assoc]
  rw [pentagon_left_core_assoc, pentagon_right_core_assoc]

end Pentagon

end CondBimod

end KarCondensation
