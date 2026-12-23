import Canon.Models.CondensationRelComp

universe w v u

namespace KarCondensation

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

namespace CondBimod

variable {P Q R S : KarObj B}

/-- A 2-cell of `Kar(𝓑)` whose underlying 2-morphism has a two-sided inverse `g` is an
isomorphism; `g` commutes with the actions. -/
def isoOfInv {M N : CondBimod P Q} (f : M ⟶ N) (g : N.X ⟶ M.X) (h₁ : f.hom ≫ g = 𝟙 M.X)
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

/-- The diagram chase behind the triangle, for 2-morphisms of `𝓑` with all 1-morphisms
free. The hypotheses are the facts about `π`, `ι`, `relIdem` and the unit splittings that the
triangle uses. -/
theorem triangle_chase {a b c : B} {X : a ⟶ b} {L : b ⟶ b} {N : b ⟶ c} {Cml : a ⟶ b}
    {Cln : b ⟶ c} {Cmn D D' : a ⟶ c} {ιml : Cml ⟶ X ≫ L} {ι₁ : D ⟶ Cml ≫ N}
    {πln : L ≫ N ⟶ Cln} {ιln : Cln ⟶ L ≫ N} {π₂ : X ≫ Cln ⟶ D'} {ι₂ : D' ⟶ X ≫ Cln}
    {πmn : X ≫ N ⟶ Cmn} {eml : X ≫ L ⟶ X ≫ L} {eln : L ≫ N ⟶ L ≫ N} {emn : X ≫ N ⟶ X ≫ N}
    {e₂ : X ≫ Cln ⟶ X ≫ Cln} {rr : X ≫ L ⟶ X} {sr : X ⟶ X ≫ L} {rl : L ≫ N ⟶ N}
    (h₁ : ιml ≫ eml = ιml) (h₂ : π₂ ≫ ι₂ = e₂)
    (h₃ : e₂ ≫ X ◁ (ιln ≫ rl) = X ◁ (ιln ≫ rl) ≫ emn) (h₄ : πln ≫ ιln = eln)
    (h₅ : eln ≫ rl = rl) (h₆ : emn ≫ πmn = πmn) (h₇ : rr ≫ sr = eml)
    (h : sr ▷ N ≫ (α_ X L N).hom ≫ X ◁ rl = emn) :
    (ι₁ ≫ ιml ▷ N ≫ (α_ X L N).hom ≫ X ◁ πln ≫ π₂) ≫ ι₂ ≫ X ◁ (ιln ≫ rl) ≫ πmn =
      ι₁ ≫ (ιml ≫ rr) ▷ N ≫ πmn := by
  calc (ι₁ ≫ ιml ▷ N ≫ (α_ X L N).hom ≫ X ◁ πln ≫ π₂) ≫ ι₂ ≫ X ◁ (ιln ≫ rl) ≫ πmn
      = ι₁ ≫ ιml ▷ N ≫ (α_ X L N).hom ≫ X ◁ πln ≫ (e₂ ≫ X ◁ (ιln ≫ rl)) ≫ πmn := by
        rw [← h₂]
        simp only [Category.assoc]
    _ = ι₁ ≫ (ιml ≫ eml) ▷ N ≫ (α_ X L N).hom ≫ X ◁ ((πln ≫ ιln) ≫ rl) ≫ emn ≫ πmn := by
        rw [h₃, h₁]
        simp only [Category.assoc, whiskerLeft_comp]
    _ = ι₁ ≫ (ιml ≫ rr) ▷ N ≫ (sr ▷ N ≫ (α_ X L N).hom ≫ X ◁ rl) ≫ πmn := by
        rw [h₄, h₅, h₆, ← h₇]
        simp only [Category.assoc, comp_whiskerRight]
    _ = ι₁ ≫ (ιml ≫ rr) ▷ N ≫ πmn := by
        rw [h, h₆]

/-- A splitting of `relIdem M N` through the bimodule `K`: `r : M.X ≫ N.X ⟶ K.X` and
`s : K.X ⟶ M.X ≫ N.X` with `s ≫ r = 𝟙` and `r ≫ s = relIdem M N`. The map `r` carries the left
action of `M` to that of `K` and the right action of `N` to that of `K`. -/
structure RelImage (M : CondBimod P Q) (N : CondBimod Q R) (K : CondBimod P R) where
  /-- The projection onto `K.X`. -/
  r : M.X ≫ N.X ⟶ K.X
  /-- The inclusion of `K.X`. -/
  s : K.X ⟶ M.X ≫ N.X
  /-- The inclusion is a section of the projection. -/
  s_r : s ≫ r = 𝟙 K.X
  /-- Projection then inclusion is `relIdem M N`. -/
  r_s : r ≫ s = relIdem M N
  /-- The projection carries the left action of `M` to the left action of `K`. -/
  actL : (α_ P.e M.X N.X).inv ≫ M.actL ▷ N.X ≫ r = P.e ◁ r ≫ K.actL
  /-- The projection carries the right action of `N` to the right action of `K`. -/
  actR : (α_ M.X N.X R.e).hom ≫ M.X ◁ N.actR ≫ r = r ▷ R.e ≫ K.actR

namespace RelImage

variable {M : CondBimod P Q} {N : CondBimod Q R} {K : CondBimod P R}

attribute [reassoc] s_r

/-- The projection of a `RelImage` absorbs `relIdem M N`. -/
theorem relIdem_r (h : RelImage M N K) : relIdem M N ≫ h.r = h.r := by
  rw [← h.r_s, Category.assoc, h.s_r, Category.comp_id]

/-- `relIdem M N` fixes the inclusion of a `RelImage`. -/
theorem s_relIdem (h : RelImage M N K) : h.s ≫ relIdem M N = h.s := by
  rw [← h.r_s, h.s_r_assoc]

variable [HomSplitting B]

/-- The 2-cell `comp M N ⟶ K` of a `RelImage`: `compι M N ≫ r`. -/
noncomputable def fromComp (h : RelImage M N K) : comp M N ⟶ K where
  hom := compι M N ≫ h.r
  actL := by
    change compActL M N ≫ _ = _
    calc compActL M N ≫ compι M N ≫ h.r
        = P.e ◁ compι M N ≫ (α_ P.e M.X N.X).inv ≫ M.actL ▷ N.X ≫ relIdem M N ≫ h.r := by
          rw [← compπ_compι]
          unfold compActL
          simp only [Category.assoc]
      _ = P.e ◁ (compι M N ≫ h.r) ≫ K.actL := by
          rw [h.relIdem_r, h.actL, whiskerLeft_comp, Category.assoc]
  actR := by
    change compActR M N ≫ _ = _
    calc compActR M N ≫ compι M N ≫ h.r
        = compι M N ▷ R.e ≫ (α_ M.X N.X R.e).hom ≫ M.X ◁ N.actR ≫ relIdem M N ≫ h.r := by
          rw [← compπ_compι]
          unfold compActR
          simp only [Category.assoc]
      _ = (compι M N ≫ h.r) ▷ R.e ≫ K.actR := by
          rw [h.relIdem_r, h.actR, comp_whiskerRight, Category.assoc]

/-- A `RelImage M N K` makes `K` isomorphic to the composite `comp M N`: hom `compι ≫ r`,
inverse `s ≫ compπ`. -/
noncomputable def iso (h : RelImage M N K) : comp M N ≅ K :=
  isoOfInv h.fromComp (h.s ≫ compπ M N)
    (by
      change (compι M N ≫ h.r) ≫ h.s ≫ compπ M N = _
      rw [Category.assoc, reassoc_of% h.r_s, relIdem_compπ, compι_compπ]
      rfl)
    (by
      change (h.s ≫ compπ M N) ≫ compι M N ≫ h.r = _
      rw [Category.assoc, reassoc_of% compπ_compι, h.relIdem_r, h.s_r])

/-- The underlying 2-morphism of the hom of `RelImage.iso` is `compι M N ≫ r`. -/
theorem iso_hom_hom (h : RelImage M N K) : h.iso.hom.hom = compι M N ≫ h.r :=
  rfl

/-- The underlying 2-morphism of the inverse of `RelImage.iso` is `s ≫ compπ M N`. -/
theorem iso_inv_hom (h : RelImage M N K) : h.iso.inv.hom = h.s ≫ compπ M N :=
  rfl

/-- Naturality of `RelImage.iso` in the left factor: if `f ▷ N.X ≫ r' = r ≫ g`, then
`compWhiskerRight f N ≫ iso' = iso ≫ g`. -/
theorem whiskerRight_iso_hom {M' : CondBimod P Q} {K' : CondBimod P R} (h : RelImage M N K)
    (h' : RelImage M' N K') (f : M ⟶ M') (g : K ⟶ K') (hfg : f.hom ▷ N.X ≫ h'.r = h.r ≫ g.hom) :
    compWhiskerRight f N ≫ h'.iso.hom = h.iso.hom ≫ g := by
  apply hom_ext
  change (compι M N ≫ f.hom ▷ N.X ≫ compπ M' N) ≫ compι M' N ≫ h'.r = (compι M N ≫ h.r) ≫ g.hom
  rw [Category.assoc, Category.assoc, reassoc_of% compπ_compι, h'.relIdem_r, hfg,
    Category.assoc]

/-- Naturality of `RelImage.iso` in the right factor: if `M.X ◁ f ≫ r' = r ≫ g`, then
`compWhiskerLeft M f ≫ iso' = iso ≫ g`. -/
theorem whiskerLeft_iso_hom {N' : CondBimod Q R} {K' : CondBimod P R} (h : RelImage M N K)
    (h' : RelImage M N' K') (f : N ⟶ N') (g : K ⟶ K') (hfg : M.X ◁ f.hom ≫ h'.r = h.r ≫ g.hom) :
    compWhiskerLeft M f ≫ h'.iso.hom = h.iso.hom ≫ g := by
  apply hom_ext
  change (compι M N ≫ M.X ◁ f.hom ≫ compπ M N') ≫ compι M N' ≫ h'.r = (compι M N ≫ h.r) ≫ g.hom
  rw [Category.assoc, Category.assoc, reassoc_of% compπ_compι, h'.relIdem_r, hfg,
    Category.assoc]

end RelImage

/-- At a regular bimodule on the right, `relIdem` is the right action then coaction of `M`. -/
theorem relIdem_regular_right (M : CondBimod P Q) :
    relIdem M (regular Q) = M.actR ≫ M.coactR :=
  M.actR_coactR.symm

/-- At a regular bimodule on the left, `relIdem` is the left action then coaction of `M`. -/
theorem relIdem_regular_left (M : CondBimod P Q) :
    relIdem (regular P) M = M.actL ≫ M.coactL :=
  (actL_coactL_comul M).symm

/-- The right action and coaction of `M` split `relIdem M (regular Q)` through `M`. -/
def rightUnit (M : CondBimod P Q) : RelImage M (regular Q) M where
  r := M.actR
  s := M.coactR
  s_r := M.coactR_actR
  r_s := (relIdem_regular_right M).symm
  actL := by
    show (α_ P.e M.X Q.e).inv ≫ M.actL ▷ Q.e ≫ M.actR = P.e ◁ M.actR ≫ M.actL
    rw [← M.actL_actR, Iso.inv_hom_id_assoc]
  actR := by
    show (α_ M.X Q.e Q.e).hom ≫ M.X ◁ Q.m.mul ≫ M.actR = M.actR ▷ Q.e ≫ M.actR
    rw [M.actR_mul, Iso.hom_inv_id_assoc]

/-- The left action and coaction of `M` split `relIdem (regular P) M` through `M`. -/
def leftUnit (M : CondBimod P Q) : RelImage (regular P) M M where
  r := M.actL
  s := M.coactL
  s_r := M.coactL_actL
  r_s := (relIdem_regular_left M).symm
  actL := by
    show (α_ P.e P.e M.X).inv ≫ P.m.mul ▷ M.X ≫ M.actL = P.e ◁ M.actL ≫ M.actL
    rw [M.mul_actL, Iso.inv_hom_id_assoc]
  actR := M.actL_actR

variable [HomSplitting B]

/-- The right unitor `M ∘ 1_Q ≅ M`. Its hom is `compι ≫ M.actR` and its inverse is
`M.coactR ≫ compπ`. -/
noncomputable def compRightUnitor (M : CondBimod P Q) : comp M (regular Q) ≅ M :=
  (rightUnit M).iso

/-- The left unitor `1_P ∘ M ≅ M`. Its hom is `compι ≫ M.actL` and its inverse is
`M.coactL ≫ compπ`. -/
noncomputable def compLeftUnitor (M : CondBimod P Q) : comp (regular P) M ≅ M :=
  (leftUnit M).iso

/-- The underlying 2-morphism of the hom of the right unitor is `compι ≫ M.actR`. -/
theorem compRightUnitor_hom_hom (M : CondBimod P Q) :
    (compRightUnitor M).hom.hom = compι M (regular Q) ≫ M.actR :=
  rfl

/-- The underlying 2-morphism of the inverse of the right unitor is `M.coactR ≫ compπ`. -/
theorem compRightUnitor_inv_hom (M : CondBimod P Q) :
    (compRightUnitor M).inv.hom = M.coactR ≫ compπ M (regular Q) :=
  rfl

/-- The underlying 2-morphism of the hom of the left unitor is `compι ≫ M.actL`. -/
theorem compLeftUnitor_hom_hom (M : CondBimod P Q) :
    (compLeftUnitor M).hom.hom = compι (regular P) M ≫ M.actL :=
  rfl

/-- The underlying 2-morphism of the inverse of the left unitor is `M.coactL ≫ compπ`. -/
theorem compLeftUnitor_inv_hom (M : CondBimod P Q) :
    (compLeftUnitor M).inv.hom = M.coactL ≫ compπ (regular P) M :=
  rfl

/-- The right unitor is natural: `f ▷ 1 ≫ ρ_{M'} = ρ_M ≫ f`. -/
theorem rightUnitor_naturality {M M' : CondBimod P Q} (f : M ⟶ M') :
    compWhiskerRight f (regular Q) ≫ (compRightUnitor M').hom = (compRightUnitor M).hom ≫ f :=
  RelImage.whiskerRight_iso_hom (rightUnit M) (rightUnit M') f f f.actR.symm

/-- The left unitor is natural: `1 ◁ f ≫ λ_{M'} = λ_M ≫ f`. -/
theorem leftUnitor_naturality {M M' : CondBimod P Q} (f : M ⟶ M') :
    compWhiskerLeft (regular P) f ≫ (compLeftUnitor M').hom = (compLeftUnitor M).hom ≫ f :=
  RelImage.whiskerLeft_iso_hom (leftUnit M) (leftUnit M') f f f.actL.symm

/-- Whiskering on the left by the identity 1-cell is conjugation by the left unitors. -/
theorem id_whiskerLeft {M M' : CondBimod P Q} (f : M ⟶ M') :
    compWhiskerLeft (regular P) f = (compLeftUnitor M).hom ≫ f ≫ (compLeftUnitor M').inv := by
  rw [← Category.assoc, ← leftUnitor_naturality, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- Whiskering on the right by the identity 1-cell is conjugation by the right unitors. -/
theorem whiskerRight_id {M M' : CondBimod P Q} (f : M ⟶ M') :
    compWhiskerRight f (regular Q) = (compRightUnitor M).hom ≫ f ≫ (compRightUnitor M').inv := by
  rw [← Category.assoc, ← rightUnitor_naturality, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- At the identity 1-cell `regular P`, the left and right unitors are equal. -/
theorem unitors_equal : compLeftUnitor (regular P) = compRightUnitor (regular P) :=
  Iso.ext (hom_ext rfl)

/-- The underlying 2-morphism of the associator `(M ∘ L) ∘ N ⟶ M ∘ (L ∘ N)`:
`ι ≫ ι ▷ N.X ≫ α ≫ M.X ◁ π ≫ π`. -/
noncomputable def assocHom (M : CondBimod P Q) (L : CondBimod Q R) (N : CondBimod R S) :
    compX (comp M L) N ⟶ compX M (comp L N) :=
  compι (comp M L) N ≫ compι M L ▷ N.X ≫ (α_ M.X L.X N.X).hom ≫ M.X ◁ compπ L N ≫
    compπ M (comp L N)

/-- The triangle on underlying 2-morphisms, for splittings `hr` of `relIdem M L` through `M`
and `hl` of `relIdem L N` through `N` such that `hr.s ▷ N.X ≫ α ≫ M.X ◁ hl.r = relIdem M N`. -/
theorem RelImage.triangle_hom {M : CondBimod P Q} {L : CondBimod Q Q} {N : CondBimod Q R}
    (hr : RelImage M L M) (hl : RelImage L N N)
    (h : hr.s ▷ N.X ≫ (α_ M.X L.X N.X).hom ≫ M.X ◁ hl.r = relIdem M N) :
    assocHom M L N ≫ (compWhiskerLeft M hl.iso.hom).hom =
      (compWhiskerRight hr.iso.hom N).hom := by
  have hw : relIdem M (comp L N) ≫ M.X ◁ (compι L N ≫ hl.r) =
      M.X ◁ (compι L N ≫ hl.r) ≫ relIdem M N := relIdem_whiskerLeft M hl.iso.hom
  exact triangle_chase (compι_relIdem M L) (compπ_compι M (comp L N)) hw (compπ_compι L N)
    hl.relIdem_r (relIdem_compπ M N) hr.r_s h

/-- The triangle on underlying 2-morphisms: `assocHom M 1 N ≫ M ◁ λ_N = ρ_M ▷ N`. -/
theorem triangle_hom (M : CondBimod P Q) (N : CondBimod Q R) :
    assocHom M (regular Q) N ≫ (compWhiskerLeft M (compLeftUnitor N).hom).hom =
      (compWhiskerRight (compRightUnitor M).hom N).hom :=
  RelImage.triangle_hom (rightUnit M) (leftUnit N) rfl

/-- The triangle for any 2-cell `a` whose underlying 2-morphism is `assocHom M 1 N`:
`a ≫ M ◁ λ_N = ρ_M ▷ N`. -/
theorem triangle_of_hom_eq (M : CondBimod P Q) (N : CondBimod Q R)
    (a : comp (comp M (regular Q)) N ⟶ comp M (comp (regular Q) N))
    (ha : a.hom = assocHom M (regular Q) N) :
    a ≫ compWhiskerLeft M (compLeftUnitor N).hom = compWhiskerRight (compRightUnitor M).hom N :=
  hom_ext (by rw [comp_hom, ha]; exact triangle_hom M N)

end CondBimod

end KarCondensation
