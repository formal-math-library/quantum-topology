import Canon.Models.KarBicategory
import Canon.Models.CondensationStar

universe w v u

namespace KarCondensation

open CategoryTheory Bicategory CondBimod

variable {B : Type u} [Bicategory.{w, v} B]

namespace CondBimod

section Chase

variable {a : B}

/-- The left side of the multiplication law of `factors`, on representatives, for free
1-morphisms. -/
theorem mul_chase_left {X C D1 D2 D3 D4 D5 D6 D7 C' : a ⟶ a} {π : X ≫ X ⟶ C} {πL : C ≫ C ⟶ D1}
    {A : D1 ⟶ D3} {π₂ : X ≫ C ⟶ D2} {π₃ : X ≫ D2 ⟶ D3} {b1 : D3 ⟶ D5} {a' : D2 ⟶ D4}
    {π₅ : X ≫ D4 ⟶ D5} {π' : X ≫ X ⟶ C'} {π₄ : C' ≫ X ⟶ D4} {b2 : D5 ⟶ D7} {b2' : D4 ⟶ D6}
    {π₇ : X ≫ D6 ⟶ D7} {m : C' ⟶ X} {π₆ : X ≫ X ⟶ D6} {b3 : D7 ⟶ C} {l : D6 ⟶ X}
    {φ : C ⟶ X} {μ : X ≫ X ⟶ X}
    (h3 : π ▷ C ≫ πL ≫ A = (α_ X X C).hom ≫ X ◁ π₂ ≫ π₃)
    (h1 : π₃ ≫ b1 = X ◁ a' ≫ π₅)
    (h4 : X ◁ π ≫ π₂ ≫ a' = (α_ X X X).inv ≫ π' ▷ X ≫ π₄)
    (h1' : π₅ ≫ b2 = X ◁ b2' ≫ π₇) (h2 : π₄ ≫ b2' = m ▷ X ≫ π₆)
    (h1'' : π₇ ≫ b3 = X ◁ l ≫ π) (h5 : π₆ ≫ l = μ) (hμ : π' ≫ m = μ) (hφ : π ≫ φ = μ) :
    ((X ≫ X) ◁ π ≫ π ▷ C ≫ πL) ≫ (A ≫ b1 ≫ b2 ≫ b3) ≫ φ =
      (α_ X X (X ≫ X)).hom ≫ X ◁ ((α_ X X X).inv ≫ μ ▷ X ≫ μ) ≫ μ := by
  calc ((X ≫ X) ◁ π ≫ π ▷ C ≫ πL) ≫ (A ≫ b1 ≫ b2 ≫ b3) ≫ φ
      = (X ≫ X) ◁ π ≫ (π ▷ C ≫ πL ≫ A) ≫ b1 ≫ b2 ≫ b3 ≫ φ := by
        simp only [Category.assoc]
    _ = (α_ X X (X ≫ X)).hom ≫ X ◁ (X ◁ π ≫ π₂ ≫ a') ≫ π₅ ≫ b2 ≫ b3 ≫ φ := by
        rw [h3]
        simp only [Category.assoc]
        rw [reassoc_of% h1, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
          ← whiskerLeft_comp_assoc]
        simp only [Category.assoc]
    _ = (α_ X X (X ≫ X)).hom ≫ X ◁ ((α_ X X X).inv ≫ π' ▷ X ≫ π₄ ≫ b2') ≫ π₇ ≫ b3 ≫ φ := by
        rw [h4, reassoc_of% h1']
        simp only [Category.assoc, whiskerLeft_comp]
    _ = (α_ X X (X ≫ X)).hom ≫ X ◁ ((α_ X X X).inv ≫ μ ▷ X ≫ μ) ≫ μ := by
        rw [h2, reassoc_of% h1'', hφ, ← comp_whiskerRight_assoc, hμ]
        simp only [Category.assoc, whiskerLeft_comp]
        rw [← whiskerLeft_comp_assoc X π₆ l, h5]

/-- The right side of the multiplication law of `factors`, on representatives, for free
1-morphisms. -/
theorem mul_chase_right {X C D1 D8 CE : a ⟶ a} {π : X ≫ X ⟶ C} {πL : C ≫ C ⟶ D1}
    {c1 : D1 ⟶ D8} {π₈ : X ≫ C ⟶ D8} {c2 : D8 ⟶ CE} {πE : X ≫ X ⟶ CE} {m : CE ⟶ X}
    {φ : C ⟶ X} {μ : X ≫ X ⟶ X}
    (h2 : πL ≫ c1 = φ ▷ C ≫ π₈) (h1 : π₈ ≫ c2 = X ◁ φ ≫ πE) (hm : πE ≫ m = μ)
    (hφ : π ≫ φ = μ) :
    ((X ≫ X) ◁ π ≫ π ▷ C ≫ πL) ≫ (c1 ≫ c2) ≫ m = μ ▷ (X ≫ X) ≫ X ◁ μ ≫ μ := by
  simp only [Category.assoc]
  rw [reassoc_of% h2, reassoc_of% h1, hm, ← comp_whiskerRight_assoc, hφ,
    ← whisker_exchange_assoc, ← whiskerLeft_comp_assoc, hφ, whisker_exchange_assoc]

/-- The associativity of `μ` turns the left side of the multiplication law into the right. -/
theorem mul_chase_assoc {X : a ⟶ a} {μ : X ≫ X ⟶ X}
    (h : (α_ X X X).inv ≫ μ ▷ X ≫ μ = X ◁ μ ≫ μ) :
    (α_ X X (X ≫ X)).hom ≫ X ◁ ((α_ X X X).inv ≫ μ ▷ X ≫ μ) ≫ μ =
      μ ▷ (X ≫ X) ≫ X ◁ μ ≫ μ := by
  have h' : μ ▷ X ≫ μ = (α_ X X X).hom ≫ X ◁ μ ≫ μ := by
    rw [← h, Iso.hom_inv_id_assoc]
  rw [h, whiskerLeft_comp_assoc, ← associator_naturality_right_assoc, ← h', whisker_exchange_assoc]

/-- A threefold projection is a split epi. -/
theorem three_split {X C D1 : a ⟶ a} {π : X ≫ X ⟶ C} {ι : C ⟶ X ≫ X} {πL : C ≫ C ⟶ D1}
    {ιL : D1 ⟶ C ≫ C} (h : ι ≫ π = 𝟙 C) (hL : ιL ≫ πL = 𝟙 D1) :
    (ιL ≫ ι ▷ C ≫ (X ≫ X) ◁ ι) ≫ ((X ≫ X) ◁ π ≫ π ▷ C ≫ πL) = 𝟙 D1 := by
  simp only [Category.assoc]
  rw [← whiskerLeft_comp_assoc, h, whiskerLeft_id, Category.id_comp, ← comp_whiskerRight_assoc,
    h, id_whiskerRight, Category.id_comp, hL]

/-- The left side of the comultiplication law of `factors`, on representatives, for free
1-morphisms. -/
theorem comul_chase_left {X C D1 D2 D3 D4 D5 D6 D7 D8 CE C' : a ⟶ a} {π : X ≫ X ⟶ C}
    {b1 : C ⟶ D7} {lInv : X ⟶ D6} {π₇ : X ≫ D6 ⟶ D7} {δ : X ⟶ X ≫ X} {π₆ : X ≫ X ⟶ D6}
    {b2 : D7 ⟶ D5} {iG : D6 ⟶ D4} {π₅ : X ≫ D4 ⟶ D5} {ih : X ⟶ C'} {π₄ : C' ≫ X ⟶ D4}
    {π' : X ≫ X ⟶ C'} {b3 : D5 ⟶ D3} {aG : D4 ⟶ D2} {π₃ : X ≫ D2 ⟶ D3} {π₂ : X ≫ C ⟶ D2}
    {b4 : D3 ⟶ D1} {πL : C ≫ C ⟶ D1} {c1 : D1 ⟶ D8} {φ : C ⟶ X} {π₈ : X ≫ C ⟶ D8}
    {c2 : D8 ⟶ CE} {πE : X ≫ X ⟶ CE} {ιE : CE ⟶ X ≫ X} {μ : X ≫ X ⟶ X}
    (h1 : π ≫ b1 = X ◁ lInv ≫ π₇) (hl : lInv = δ ≫ π₆) (h2 : π₇ ≫ b2 = X ◁ iG ≫ π₅)
    (h2' : π₆ ≫ iG = ih ▷ X ≫ π₄) (hδ : δ ≫ π' = ih) (h3 : π₅ ≫ b3 = X ◁ aG ≫ π₃)
    (h4 : π' ▷ X ≫ π₄ ≫ aG = (α_ X X X).hom ≫ X ◁ π ≫ π₂)
    (h5 : X ◁ π₂ ≫ π₃ ≫ b4 = (α_ X X C).inv ≫ π ▷ C ≫ πL)
    (h6 : πL ≫ c1 = φ ▷ C ≫ π₈) (h7 : π₈ ≫ c2 = X ◁ φ ≫ πE) (hφ : π ≫ φ = μ) :
    (π ≫ (b1 ≫ b2 ≫ b3 ≫ b4) ≫ (c1 ≫ c2)) ≫ ιE =
      X ◁ (δ ≫ δ ▷ X ≫ (α_ X X X).hom) ≫ (α_ X X (X ≫ X)).inv ≫ μ ▷ (X ≫ X) ≫ X ◁ μ ≫
        πE ≫ ιE := by
  calc (π ≫ (b1 ≫ b2 ≫ b3 ≫ b4) ≫ (c1 ≫ c2)) ≫ ιE
      = X ◁ (δ ≫ π₆ ≫ iG ≫ aG) ≫ π₃ ≫ b4 ≫ c1 ≫ c2 ≫ ιE := by
        simp only [Category.assoc]
        rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, hl]
        simp only [Category.assoc, whiskerLeft_comp]
    _ = X ◁ (δ ≫ δ ▷ X ≫ (α_ X X X).hom) ≫ X ◁ (X ◁ π) ≫ (X ◁ π₂ ≫ π₃ ≫ b4) ≫ c1 ≫ c2 ≫
          ιE := by
        rw [reassoc_of% h2', ← hδ, comp_whiskerRight_assoc, h4]
        simp only [Category.assoc, whiskerLeft_comp]
    _ = X ◁ (δ ≫ δ ▷ X ≫ (α_ X X X).hom) ≫ (α_ X X (X ≫ X)).inv ≫ μ ▷ (X ≫ X) ≫ X ◁ μ ≫
          πE ≫ ιE := by
        rw [h5]
        simp only [Category.assoc]
        rw [reassoc_of% h6, reassoc_of% h7, ← comp_whiskerRight_assoc, hφ,
          associator_inv_naturality_right_assoc, whisker_exchange_assoc,
          ← whiskerLeft_comp_assoc X π φ, hφ]

/-- Coassociativity and the Frobenius law turn the left side of the comultiplication law into
`μ ≫ δ`. -/
theorem comul_chase_final {X : a ⟶ a} {δ : X ⟶ X ≫ X} {μ : X ≫ X ⟶ X} {r : X ≫ X ⟶ X ≫ X}
    (hc : δ ≫ X ◁ δ = δ ≫ δ ▷ X ≫ (α_ X X X).hom) (hs : δ ≫ μ = 𝟙 X)
    (hr : X ◁ δ ≫ (α_ X X X).inv ≫ μ ▷ X ≫ r = X ◁ δ ≫ (α_ X X X).inv ≫ μ ▷ X)
    (hf : X ◁ δ ≫ (α_ X X X).inv ≫ μ ▷ X = μ ≫ δ) :
    X ◁ (δ ≫ δ ▷ X ≫ (α_ X X X).hom) ≫ (α_ X X (X ≫ X)).inv ≫ μ ▷ (X ≫ X) ≫ X ◁ μ ≫ r =
      μ ≫ δ := by
  rw [← hc, whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, ← whiskerLeft_comp_assoc X δ μ, hs, whiskerLeft_id,
    Category.id_comp, hr, hf]

/-- The right side of the comultiplication law of `factors`, on representatives. -/
theorem comul_chase_right {X C CE : a ⟶ a} {π : X ≫ X ⟶ C} {φ : C ⟶ X} {ch : X ⟶ CE}
    {ιE : CE ⟶ X ≫ X} {μ : X ≫ X ⟶ X} (hφ : π ≫ φ = μ) :
    (π ≫ φ ≫ ch) ≫ ιE = μ ≫ ch ≫ ιE := by
  simp only [Category.assoc]
  rw [reassoc_of% hφ]

end Chase

variable [HomSplitting B] {P Q R S : KarObj B}

/-- On representatives, left whiskering is `M.X ◁ g`. -/
@[reassoc]
theorem compπ_whiskerLeft_hom (M : CondBimod P Q) {N N' : CondBimod Q R} (g : N ⟶ N') :
    @Eq (M.X ≫ N.X ⟶ compX M N') (compπ M N ≫ (compWhiskerLeft M g).hom)
      (M.X ◁ g.hom ≫ compπ M N') := by
  rw [compWhiskerLeft_hom, compπ_compι_assoc, reassoc_of% relIdem_whiskerLeft, relIdem_compπ]

/-- On representatives, right whiskering is `f ▷ N.X`. -/
@[reassoc]
theorem compπ_whiskerRight_hom {M M' : CondBimod P Q} (f : M ⟶ M') (N : CondBimod Q R) :
    @Eq (M.X ≫ N.X ⟶ compX M' N) (compπ M N ≫ (compWhiskerRight f N).hom)
      (f.hom ▷ N.X ≫ compπ M' N) := by
  rw [compWhiskerRight_hom, compπ_compι_assoc, ← reassoc_of% relIdem_whiskerRight,
    relIdem_compπ]

/-- On representatives, the associator is the associator of `𝓑`. -/
@[reassoc]
theorem compπ_compAssoc_hom (M : CondBimod P Q) (N : CondBimod Q R) (L : CondBimod R S) :
    @Eq ((M.X ≫ N.X) ≫ L.X ⟶ compX M (comp N L))
      (compπ M N ▷ L.X ≫ assocLπ M N L ≫ (compAssoc M N L).hom.hom)
      ((α_ M.X N.X L.X).hom ≫ M.X ◁ compπ N L ≫ assocRπ M N L) := by
  rw [compAssoc_hom_hom, assocLπ_assocLι_assoc, relIdemL_assocCore_assoc, assocCore]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, compπ_compι, relIdem_whiskerRight_assocRπ]

/-- On representatives, the inverse associator is the inverse associator of `𝓑`. -/
@[reassoc]
theorem compπ_compAssoc_inv (M : CondBimod P Q) (N : CondBimod Q R) (L : CondBimod R S) :
    @Eq (M.X ≫ N.X ≫ L.X ⟶ compX (comp M N) L)
      (M.X ◁ compπ N L ≫ assocRπ M N L ≫ (compAssoc M N L).inv.hom)
      ((α_ M.X N.X L.X).inv ≫ compπ M N ▷ L.X ≫ assocLπ M N L) := by
  rw [compAssoc_inv_hom, assocRπ_assocRι_assoc, relIdemL_assocCoreInv_assoc, assocCoreInv]
  simp only [Category.assoc]
  rw [← whiskerLeft_comp_assoc, compπ_compι]
  conv_rhs => rw [← relIdemL_assocLπ, compπ_relIdemL_assoc]
  rw [Iso.inv_hom_id_assoc]

/-- On representatives, the iso of a `RelImage` is its projection `r`. -/
@[reassoc]
theorem RelImage.compπ_iso_hom {M : CondBimod P Q} {N : CondBimod Q R} {K : CondBimod P R}
    (h : RelImage M N K) : compπ M N ≫ h.iso.hom.hom = h.r := by
  rw [RelImage.iso_hom_hom, compπ_compι_assoc, h.relIdem_r]

/-- On representatives, the left unitor is the left action. -/
@[reassoc]
theorem compπ_compLeftUnitor_hom (M : CondBimod P Q) :
    compπ (regular P) M ≫ (compLeftUnitor M).hom.hom = M.actL :=
  (leftUnit M).compπ_iso_hom

/-- On representatives, the right unitor is the right action. -/
@[reassoc]
theorem compπ_compRightUnitor_hom (M : CondBimod P Q) :
    compπ M (regular Q) ≫ (compRightUnitor M).hom.hom = M.actR :=
  (rightUnit M).compπ_iso_hom

/-- A split epimorphism can be cancelled on the left. -/
theorem cancel_split_epi {C : Type*} [Category C] {X Y Z : C} {p : X ⟶ Y} (s : Y ⟶ X)
    (hs : s ≫ p = 𝟙 Y) {a b : Y ⟶ Z} (h : p ≫ a = p ≫ b) : a = b := by
  rw [← Category.id_comp a, ← Category.id_comp b, ← hs, Category.assoc, Category.assoc, h]

/-- A split monomorphism can be cancelled on the right. -/
theorem cancel_split_mono {C : Type*} [Category C] {X Y Z : C} {i : Y ⟶ Z} (r : Z ⟶ Y)
    (hr : i ≫ r = 𝟙 Y) {a b : X ⟶ Y} (h : a ≫ i = b ≫ i) : a = b := by
  rw [← Category.comp_id a, ← Category.comp_id b, ← hr, ← Category.assoc, ← Category.assoc, h]

end CondBimod

variable [HomSplitting B]

namespace Condensate

variable {P : KarObj B} (E : CondBimod P P) (Em : CondensationMonad (B := KarObj B) (X := P) E)

/-- The underlying 2-morphism `compX E E ⟶ E.X` of the multiplication of `Em`. -/
noncomputable def mulH : compX E E ⟶ E.X :=
  Hom.hom Em.mul

/-- The underlying 2-morphism `E.X ⟶ compX E E` of the comultiplication of `Em`. -/
noncomputable def comulH : E.X ⟶ compX E E :=
  Hom.hom Em.comul

/-- The multiplication of `Em` commutes with the left actions. -/
theorem mulH_actL : compActL E E ≫ mulH E Em = P.e ◁ mulH E Em ≫ E.actL :=
  Hom.actL Em.mul

/-- The multiplication of `Em` commutes with the right actions. -/
theorem mulH_actR : compActR E E ≫ mulH E Em = mulH E Em ▷ P.e ≫ E.actR :=
  Hom.actR Em.mul

/-- The multiplication of `Em` commutes with the right coactions. -/
theorem mulH_coactR : mulH E Em ≫ E.coactR = compCoactR E E ≫ mulH E Em ▷ P.e :=
  Hom.coactR Em.mul

/-- The comultiplication of `Em` commutes with the left actions. -/
theorem comulH_actL : E.actL ≫ comulH E Em = P.e ◁ comulH E Em ≫ compActL E E :=
  Hom.actL Em.comul

/-- The comultiplication of `Em` commutes with the right coactions. -/
theorem comulH_coactR : comulH E Em ≫ compCoactR E E = E.coactR ≫ comulH E Em ▷ P.e :=
  Hom.coactR Em.comul

/-- The comultiplication of `Em` is a section of its multiplication. -/
theorem comulH_mulH : comulH E Em ≫ mulH E Em = 𝟙 E.X :=
  congrArg Hom.hom Em.comul_mul

/-- The multiplication `E.X ≫ E.X ⟶ E.X` in `𝓑` induced by `Em`: `compπ ≫ mul`. -/
noncomputable def mulB : E.X ≫ E.X ⟶ E.X :=
  compπ E E ≫ mulH E Em

/-- The comultiplication `E.X ⟶ E.X ≫ E.X` in `𝓑` induced by `Em`: `comul ≫ compι`. -/
noncomputable def comulB : E.X ⟶ E.X ≫ E.X :=
  comulH E Em ≫ compι E E

/-- `mulB` absorbs the relative idempotent. -/
@[reassoc]
theorem relIdem_mulB : relIdem E E ≫ mulB E Em = mulB E Em := by
  rw [mulB, relIdem_compπ_assoc]

/-- `comulB` is fixed by the relative idempotent. -/
@[reassoc]
theorem comulB_relIdem : comulB E Em ≫ relIdem E E = comulB E Em := by
  rw [comulB, Category.assoc, compι_relIdem]

/-- `comulB` is a section of `mulB`. -/
@[reassoc]
theorem comulB_mulB : comulB E Em ≫ mulB E Em = 𝟙 E.X := by
  rw [comulB, mulB, Category.assoc, compι_compπ_assoc, comulH_mulH]

/-- `mulB` commutes with the right coaction of its second factor. -/
theorem mulB_coactR : mulB E Em ≫ E.coactR =
    E.X ◁ E.coactR ≫ (α_ E.X E.X P.e).inv ≫ mulB E Em ▷ P.e := by
  calc mulB E Em ≫ E.coactR
      = compπ E E ≫ compCoactR E E ≫ mulH E Em ▷ P.e := by
        rw [mulB, Category.assoc, mulH_coactR]
    _ = relIdem E E ≫ E.X ◁ E.coactR ≫ (α_ E.X E.X P.e).inv ≫ compπ E E ▷ P.e ≫
          mulH E Em ▷ P.e := by
        rw [compCoactR]
        simp only [Category.assoc]
        rw [compπ_compι_assoc]
    _ = E.X ◁ E.coactR ≫ (α_ E.X E.X P.e).inv ≫ mulB E Em ▷ P.e := by
        rw [reassoc_of% relIdem_coactR, ← comp_whiskerRight_assoc, relIdem_compπ,
          ← comp_whiskerRight, mulB]

/-- `mulB` commutes with the left action of its first factor. -/
theorem mulB_actL : (α_ P.e E.X E.X).inv ≫ E.actL ▷ E.X ≫ mulB E Em =
    P.e ◁ mulB E Em ≫ E.actL := by
  calc (α_ P.e E.X E.X).inv ≫ E.actL ▷ E.X ≫ mulB E Em
      = P.e ◁ relIdem E E ≫ (α_ P.e E.X E.X).inv ≫ E.actL ▷ E.X ≫ compπ E E ≫
          mulH E Em := by
        rw [reassoc_of% relIdem_actL, relIdem_compπ_assoc, mulB]
    _ = P.e ◁ compπ E E ≫ compActL E E ≫ mulH E Em := by
        rw [compActL, ← compπ_compι, whiskerLeft_comp]
        simp only [Category.assoc]
    _ = P.e ◁ mulB E Em ≫ E.actL := by
        rw [mulH_actL, ← whiskerLeft_comp_assoc, mulB]

/-- `mulB` commutes with the right action of its second factor. -/
theorem mulB_actR : (α_ E.X E.X P.e).hom ≫ E.X ◁ E.actR ≫ mulB E Em =
    mulB E Em ▷ P.e ≫ E.actR := by
  calc (α_ E.X E.X P.e).hom ≫ E.X ◁ E.actR ≫ mulB E Em
      = relIdem E E ▷ P.e ≫ (α_ E.X E.X P.e).hom ≫ E.X ◁ E.actR ≫ compπ E E ≫
          mulH E Em := by
        rw [reassoc_of% relIdem_actR, relIdem_compπ_assoc, mulB]
    _ = compπ E E ▷ P.e ≫ compActR E E ≫ mulH E Em := by
        rw [compActR, ← compπ_compι, comp_whiskerRight]
        simp only [Category.assoc]
    _ = mulB E Em ▷ P.e ≫ E.actR := by
        rw [mulH_actR, ← comp_whiskerRight_assoc, mulB]

/-- `comulB` commutes with the right coaction of its first factor. -/
theorem comulB_coactR : E.coactR ≫ comulB E Em ▷ P.e =
    comulB E Em ≫ E.X ◁ E.coactR ≫ (α_ E.X E.X P.e).inv := by
  calc E.coactR ≫ comulB E Em ▷ P.e
      = comulH E Em ≫ compCoactR E E ≫ compι E E ▷ P.e := by
        rw [comulB, comp_whiskerRight, reassoc_of% comulH_coactR]
    _ = comulB E Em ≫ E.X ◁ E.coactR ≫ (α_ E.X E.X P.e).inv ≫ relIdem E E ▷ P.e := by
        rw [compCoactR, comulB, ← compπ_compι, comp_whiskerRight]
        simp only [Category.assoc]
    _ = comulB E Em ≫ E.X ◁ E.coactR ≫ (α_ E.X E.X P.e).inv := by
        rw [← relIdem_coactR, reassoc_of% comulB_relIdem]

/-- `comulB` commutes with the left action of its first factor. -/
theorem comulB_actL : E.actL ≫ comulB E Em =
    P.e ◁ comulB E Em ≫ (α_ P.e E.X E.X).inv ≫ E.actL ▷ E.X := by
  calc E.actL ≫ comulB E Em
      = P.e ◁ comulH E Em ≫ compActL E E ≫ compι E E := by
        rw [comulB, reassoc_of% comulH_actL]
    _ = P.e ◁ comulB E Em ≫ (α_ P.e E.X E.X).inv ≫ E.actL ▷ E.X ≫ relIdem E E := by
        rw [compActL, comulB, ← compπ_compι, whiskerLeft_comp]
        simp only [Category.assoc]
    _ = P.e ◁ comulB E Em ≫ (α_ P.e E.X E.X).inv ≫ E.actL ▷ E.X := by
        rw [← relIdem_actL, ← whiskerLeft_comp_assoc, comulB_relIdem]

/-- The relative idempotent on the last two factors passes through `mulB` on the first two. -/
theorem mulB_relIdem_right : E.X ◁ relIdem E E ≫ (α_ E.X E.X E.X).inv ≫ mulB E Em ▷ E.X =
    (α_ E.X E.X E.X).inv ≫ mulB E Em ▷ E.X ≫ relIdem E E := by
  symm
  calc (α_ E.X E.X E.X).inv ≫ mulB E Em ▷ E.X ≫ relIdem E E
      = E.X ◁ E.coactR ▷ E.X ≫ E.X ◁ (α_ E.X P.e E.X).hom ≫
          (α_ E.X E.X (P.e ≫ E.X)).inv ≫ mulB E Em ▷ (P.e ≫ E.X) ≫ E.X ◁ E.actL := by
        rw [relIdem, ← comp_whiskerRight_assoc, mulB_coactR]
        bicategory
    _ = E.X ◁ E.coactR ▷ E.X ≫ E.X ◁ (α_ E.X P.e E.X).hom ≫
          (α_ E.X E.X (P.e ≫ E.X)).inv ≫ (E.X ≫ E.X) ◁ E.actL ≫ mulB E Em ▷ E.X := by
        rw [whisker_exchange]
    _ = E.X ◁ relIdem E E ≫ (α_ E.X E.X E.X).inv ≫ mulB E Em ▷ E.X := by
        rw [relIdem]
        bicategory

/-- The relative idempotent on the first two factors passes through `mulB` on the last two. -/
theorem mulB_relIdem_left : relIdem E E ▷ E.X ≫ (α_ E.X E.X E.X).hom ≫ E.X ◁ mulB E Em =
    (α_ E.X E.X E.X).hom ≫ E.X ◁ mulB E Em ≫ relIdem E E := by
  symm
  calc (α_ E.X E.X E.X).hom ≫ E.X ◁ mulB E Em ≫ relIdem E E
      = (α_ E.X E.X E.X).hom ≫ E.coactR ▷ (E.X ≫ E.X) ≫ (E.X ≫ P.e) ◁ mulB E Em ≫
          (α_ E.X P.e E.X).hom ≫ E.X ◁ E.actL := by
        rw [relIdem, whisker_exchange_assoc]
    _ = (α_ E.X E.X E.X).hom ≫ E.coactR ▷ (E.X ≫ E.X) ≫ (α_ E.X P.e (E.X ≫ E.X)).hom ≫
          E.X ◁ (P.e ◁ mulB E Em ≫ E.actL) := by
        bicategory
    _ = (α_ E.X E.X E.X).hom ≫ E.coactR ▷ (E.X ≫ E.X) ≫ (α_ E.X P.e (E.X ≫ E.X)).hom ≫
          E.X ◁ ((α_ P.e E.X E.X).inv ≫ E.actL ▷ E.X ≫ mulB E Em) := by
        rw [mulB_actL]
    _ = relIdem E E ▷ E.X ≫ (α_ E.X E.X E.X).hom ≫ E.X ◁ mulB E Em := by
        rw [relIdem]
        bicategory

/-- The relative idempotent on the first two factors passes through `comulB` on the first. -/
theorem comulB_relIdem_right : relIdem E E ≫ comulB E Em ▷ E.X ≫ (α_ E.X E.X E.X).hom =
    comulB E Em ▷ E.X ≫ (α_ E.X E.X E.X).hom ≫ E.X ◁ relIdem E E := by
  calc relIdem E E ≫ comulB E Em ▷ E.X ≫ (α_ E.X E.X E.X).hom
      = E.coactR ▷ E.X ≫ (α_ E.X P.e E.X).hom ≫ comulB E Em ▷ (P.e ≫ E.X) ≫
          (E.X ≫ E.X) ◁ E.actL ≫ (α_ E.X E.X E.X).hom := by
        rw [relIdem]
        simp only [Category.assoc]
        rw [whisker_exchange_assoc]
    _ = (E.coactR ≫ comulB E Em ▷ P.e) ▷ E.X ≫ (α_ (E.X ≫ E.X) P.e E.X).hom ≫
          (E.X ≫ E.X) ◁ E.actL ≫ (α_ E.X E.X E.X).hom := by
        bicategory
    _ = (comulB E Em ≫ E.X ◁ E.coactR ≫ (α_ E.X E.X P.e).inv) ▷ E.X ≫
          (α_ (E.X ≫ E.X) P.e E.X).hom ≫ (E.X ≫ E.X) ◁ E.actL ≫ (α_ E.X E.X E.X).hom := by
        rw [comulB_coactR]
    _ = comulB E Em ▷ E.X ≫ (α_ E.X E.X E.X).hom ≫ E.X ◁ relIdem E E := by
        rw [relIdem]
        bicategory

/-- The relative idempotent on the first two factors passes through `comulB` on the second. -/
theorem comulB_relIdem_left : relIdem E E ≫ E.X ◁ comulB E Em ≫ (α_ E.X E.X E.X).inv =
    E.X ◁ comulB E Em ≫ (α_ E.X E.X E.X).inv ≫ relIdem E E ▷ E.X := by
  symm
  calc E.X ◁ comulB E Em ≫ (α_ E.X E.X E.X).inv ≫ relIdem E E ▷ E.X
      = E.X ◁ comulB E Em ≫ E.coactR ▷ (E.X ≫ E.X) ≫ (α_ E.X P.e (E.X ≫ E.X)).hom ≫
          E.X ◁ (α_ P.e E.X E.X).inv ≫ E.X ◁ (E.actL ▷ E.X) ≫ (α_ E.X E.X E.X).inv := by
        rw [relIdem]
        bicategory
    _ = E.coactR ▷ E.X ≫ (E.X ≫ P.e) ◁ comulB E Em ≫ (α_ E.X P.e (E.X ≫ E.X)).hom ≫
          E.X ◁ (α_ P.e E.X E.X).inv ≫ E.X ◁ (E.actL ▷ E.X) ≫ (α_ E.X E.X E.X).inv := by
        rw [whisker_exchange_assoc]
    _ = E.coactR ▷ E.X ≫ (α_ E.X P.e E.X).hom ≫
          E.X ◁ (P.e ◁ comulB E Em ≫ (α_ P.e E.X E.X).inv ≫ E.actL ▷ E.X) ≫
          (α_ E.X E.X E.X).inv := by
        bicategory
    _ = E.coactR ▷ E.X ≫ (α_ E.X P.e E.X).hom ≫ E.X ◁ (E.actL ≫ comulB E Em) ≫
          (α_ E.X E.X E.X).inv := by
        rw [comulB_actL]
    _ = relIdem E E ≫ E.X ◁ comulB E Em ≫ (α_ E.X E.X E.X).inv := by
        rw [relIdem]
        bicategory

/-- The relative idempotent on both ends of `comulB ▷ X ≫ α ≫ X ◁ mulB` is absorbed. -/
theorem relIdem_frobR_relIdem : relIdem E E ≫ comulB E Em ▷ E.X ≫ (α_ E.X E.X E.X).hom ≫
    E.X ◁ mulB E Em ≫ relIdem E E =
      comulB E Em ▷ E.X ≫ (α_ E.X E.X E.X).hom ≫ E.X ◁ mulB E Em := by
  rw [reassoc_of% comulB_relIdem_right, ← whiskerLeft_comp_assoc, relIdem_mulB,
    ← mulB_relIdem_left, ← comp_whiskerRight_assoc, comulB_relIdem]

/-- The relative idempotent on both ends of `X ◁ comulB ≫ α⁻¹ ≫ mulB ▷ X` is absorbed. -/
theorem relIdem_frobL_relIdem : relIdem E E ≫ E.X ◁ comulB E Em ≫ (α_ E.X E.X E.X).inv ≫
    mulB E Em ▷ E.X ≫ relIdem E E =
      E.X ◁ comulB E Em ≫ (α_ E.X E.X E.X).inv ≫ mulB E Em ▷ E.X := by
  rw [reassoc_of% comulB_relIdem_left, ← comp_whiskerRight_assoc, relIdem_mulB,
    ← mulB_relIdem_right, ← whiskerLeft_comp_assoc, comulB_relIdem]

/-- `relIdem E (E ∘ E)` passes through the multiplication of `Em` on the right factor. -/
@[reassoc]
theorem relIdemR_mulH :
    relIdemR E E E ≫ E.X ◁ mulH E Em = E.X ◁ mulH E Em ≫ relIdem E E :=
  relIdem_whiskerLeft E Em.mul

/-- `mulB` is associative. -/
theorem mulB_assoc : (α_ E.X E.X E.X).inv ≫ mulB E Em ▷ E.X ≫ mulB E Em =
    E.X ◁ mulB E Em ≫ mulB E Em := by
  have h : @Eq (compX E (comp E E) ⟶ E.X)
      ((assocRι E E E ≫ assocCoreInv E E E ≫ assocLπ E E E) ≫
        (assocLι E E E ≫ mulH E Em ▷ E.X ≫ compπ E E) ≫ mulH E Em)
      ((assocRι E E E ≫ E.X ◁ mulH E Em ≫ compπ E E) ≫ mulH E Em) :=
    congrArg Hom.hom Em.mul_assoc
  have h1 : E.X ◁ compπ E E ≫ assocRπ E E E ≫ (assocRι E E E ≫ assocCoreInv E E E ≫
      assocLπ E E E) ≫ (assocLι E E E ≫ mulH E Em ▷ E.X ≫ compπ E E) ≫ mulH E Em =
      (α_ E.X E.X E.X).inv ≫ mulB E Em ▷ E.X ≫ mulB E Em := by
    simp only [Category.assoc]
    rw [assocRπ_assocRι_assoc, relIdemL_assocCoreInv_assoc, assocLπ_assocLι_assoc,
      assocCoreInv_relIdemL_assoc, assocCoreInv]
    simp only [Category.assoc]
    rw [← whiskerLeft_comp_assoc, compπ_compι, ← comp_whiskerRight_assoc,
      show compπ E E ≫ mulH E Em = mulB E Em from rfl, reassoc_of% mulB_relIdem_right,
      relIdem_mulB]
  have h2 : E.X ◁ compπ E E ≫ assocRπ E E E ≫
      (assocRι E E E ≫ E.X ◁ mulH E Em ≫ compπ E E) ≫ mulH E Em =
      E.X ◁ mulB E Em ≫ mulB E Em := by
    simp only [Category.assoc]
    rw [assocRπ_assocRι_assoc, relIdemR_mulH_assoc, relIdem_compπ_assoc,
      ← whiskerLeft_comp_assoc]
    rfl
  rw [← h1, ← h2, h]

/-- `comulB` is a map of right modules (the first Frobenius law). -/
theorem comulB_frobenius_right : comulB E Em ▷ E.X ≫ (α_ E.X E.X E.X).hom ≫
    E.X ◁ mulB E Em = mulB E Em ≫ comulB E Em := by
  have h : @Eq (compX E E ⟶ compX E E)
      ((compι E E ≫ comulH E Em ▷ E.X ≫ assocLπ E E E) ≫
        (assocLι E E E ≫ assocCore E E E ≫ assocRπ E E E) ≫
        (assocRι E E E ≫ E.X ◁ mulH E Em ≫ compπ E E))
      (mulH E Em ≫ comulH E Em) :=
    congrArg Hom.hom Em.frobenius_right
  have h1 : compπ E E ≫ ((compι E E ≫ comulH E Em ▷ E.X ≫ assocLπ E E E) ≫
      (assocLι E E E ≫ assocCore E E E ≫ assocRπ E E E) ≫
      (assocRι E E E ≫ E.X ◁ mulH E Em ≫ compπ E E)) ≫ compι E E =
      comulB E Em ▷ E.X ≫ (α_ E.X E.X E.X).hom ≫ E.X ◁ mulB E Em := by
    simp only [Category.assoc]
    rw [compπ_compι_assoc, assocLπ_assocLι_assoc, relIdemL_assocCore_assoc,
      assocRπ_assocRι_assoc, assocCore_relIdemR_assoc, compπ_compι, assocCore]
    simp only [Category.assoc]
    rw [← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc,
      show comulH E Em ≫ compι E E = comulB E Em from rfl,
      show compπ E E ≫ mulH E Em = mulB E Em from rfl, relIdem_frobR_relIdem]
  rw [← h1, h, mulB, comulB]
  simp only [Category.assoc]

/-- `comulB` is a map of left modules (the second Frobenius law). -/
theorem comulB_frobenius_left : E.X ◁ comulB E Em ≫ (α_ E.X E.X E.X).inv ≫
    mulB E Em ▷ E.X = mulB E Em ≫ comulB E Em := by
  have h : @Eq (compX E E ⟶ compX E E)
      ((compι E E ≫ E.X ◁ comulH E Em ≫ assocRπ E E E) ≫
        (assocRι E E E ≫ assocCoreInv E E E ≫ assocLπ E E E) ≫
        (assocLι E E E ≫ mulH E Em ▷ E.X ≫ compπ E E))
      (mulH E Em ≫ comulH E Em) :=
    congrArg Hom.hom Em.frobenius_left
  have h1 : compπ E E ≫ ((compι E E ≫ E.X ◁ comulH E Em ≫ assocRπ E E E) ≫
      (assocRι E E E ≫ assocCoreInv E E E ≫ assocLπ E E E) ≫
      (assocLι E E E ≫ mulH E Em ▷ E.X ≫ compπ E E)) ≫ compι E E =
      E.X ◁ comulB E Em ≫ (α_ E.X E.X E.X).inv ≫ mulB E Em ▷ E.X := by
    simp only [Category.assoc]
    rw [compπ_compι_assoc, assocRπ_assocRι_assoc, relIdemL_assocCoreInv_assoc,
      assocLπ_assocLι_assoc, assocCoreInv_relIdemL_assoc, compπ_compι, assocCoreInv]
    simp only [Category.assoc]
    rw [← whiskerLeft_comp_assoc, ← comp_whiskerRight_assoc,
      show comulH E Em ≫ compι E E = comulB E Em from rfl,
      show compπ E E ≫ mulH E Em = mulB E Em from rfl, relIdem_frobL_relIdem]
  rw [← h1, h, mulB, comulB]
  simp only [Category.assoc]

/-- (a) The condensation monad on `E.X` in `𝓑` induced by a condensation monad `Em` on `E` in
`Kar(𝓑)`: multiplication `mulB` and comultiplication `comulB`. -/
noncomputable def monadB : CondensationMonad E.X where
  mul := mulB E Em
  comul := comulB E Em
  mul_assoc := mulB_assoc E Em
  frobenius_right := comulB_frobenius_right E Em
  frobenius_left := comulB_frobenius_left E Em
  comul_mul := comulB_mulB E Em

/-- (a) The object `Q = (P.obj, E.X, monadB)` of `Kar(𝓑)`: the condensate of `Em`. -/
noncomputable def condensateObj : KarObj B :=
  ⟨P.obj, E.X, monadB E Em⟩

/-- `comulB` is coassociative, in the shape of a right coaction. -/
theorem comulB_coassoc_right : comulB E Em ≫ comulB E Em ▷ E.X =
    comulB E Em ≫ E.X ◁ comulB E Em ≫ (α_ E.X E.X E.X).inv := by
  have h : comulB E Em ≫ E.X ◁ comulB E Em =
      comulB E Em ≫ comulB E Em ▷ E.X ≫ (α_ E.X E.X E.X).hom :=
    comul_coassoc (monadB E Em)
  rw [reassoc_of% h]
  bicategory

/-- `mulB` is associative, in the shape of a left action. -/
theorem mulB_assoc_left : mulB E Em ▷ E.X ≫ mulB E Em =
    (α_ E.X E.X E.X).hom ≫ E.X ◁ mulB E Em ≫ mulB E Em := by
  rw [← mulB_assoc, Iso.hom_inv_id_assoc]

/-- The left action of `E` and `mulB` commute. -/
theorem actL_mulB : (α_ P.e E.X E.X).hom ≫ P.e ◁ mulB E Em ≫ E.actL =
    E.actL ▷ E.X ≫ mulB E Em := by
  rw [← mulB_actL, Iso.hom_inv_id_assoc]

/-- (b) The bimodule `f : P ⟶ Q` on `E.X`: the left structure of `E`, and `mulB`, `comulB` on
the right. -/
noncomputable def toCondensate : CondBimod P (condensateObj E Em) where
  X := E.X
  actL := E.actL
  coactL := E.coactL
  actR := mulB E Em
  coactR := comulB E Em
  coactL_actL := E.coactL_actL
  coactR_actR := comulB_mulB E Em
  mul_actL := E.mul_actL
  actR_mul := (mulB_assoc E Em).symm
  coactL_comul := E.coactL_comul
  coactR_comul := comulB_coassoc_right E Em
  actL_coactL := E.actL_coactL
  actR_coactR := (comulB_frobenius_right E Em).symm
  actL_actR := actL_mulB E Em

/-- (b) The bimodule `g : Q ⟶ P` on `E.X`: `mulB`, `comulB` on the left, and the right
structure of `E`. -/
noncomputable def fromCondensate : CondBimod (condensateObj E Em) P where
  X := E.X
  actL := mulB E Em
  coactL := comulB E Em
  actR := E.actR
  coactR := E.coactR
  coactL_actL := comulB_mulB E Em
  coactR_actR := E.coactR_actR
  mul_actL := mulB_assoc_left E Em
  actR_mul := E.actR_mul
  coactL_comul := comul_coassoc (monadB E Em)
  coactR_comul := E.coactR_comul
  actL_coactL := (comulB_frobenius_left E Em).symm
  actR_coactR := E.actR_coactR
  actL_actR := mulB_actR E Em

/-- `compι E E` is a split mono, so it can be cancelled on the right. -/
theorem cancel_compι {Z : P.obj ⟶ P.obj} {a b : Z ⟶ compX E E}
    (h : a ≫ compι E E = b ≫ compι E E) : a = b := by
  have h' := congrArg (· ≫ compπ E E) h
  simpa only [Category.assoc, compι_compπ, Category.comp_id] using h'

/-- `E.X ◁ compπ E E` is a split epi, so it can be cancelled on the left. -/
theorem cancel_whiskerLeft_compπ {Z : P.obj ⟶ P.obj} {a b : E.X ≫ compX E E ⟶ Z}
    (h : E.X ◁ compπ E E ≫ a = E.X ◁ compπ E E ≫ b) : a = b := by
  have h' := congrArg (E.X ◁ compι E E ≫ ·) h
  simpa only [← whiskerLeft_comp_assoc, compι_compπ, whiskerLeft_id, Category.id_comp] using h'

/-- `compπ E E ▷ E.X` is a split epi, so it can be cancelled on the left. -/
theorem cancel_compπ_whiskerRight {Z : P.obj ⟶ P.obj} {a b : compX E E ≫ E.X ⟶ Z}
    (h : compπ E E ▷ E.X ≫ a = compπ E E ▷ E.X ≫ b) : a = b := by
  have h' := congrArg (compι E E ▷ E.X ≫ ·) h
  simpa only [← comp_whiskerRight_assoc, compι_compπ, id_whiskerRight, Category.id_comp]
    using h'

/-- `X ◁ comulB ≫ α⁻¹ ≫ mulB ▷ X` is fixed by the relative idempotent on its right. -/
theorem frobL_relIdem : E.X ◁ comulB E Em ≫ (α_ E.X E.X E.X).inv ≫ mulB E Em ▷ E.X ≫
    relIdem E E = E.X ◁ comulB E Em ≫ (α_ E.X E.X E.X).inv ≫ mulB E Em ▷ E.X := by
  rw [← mulB_relIdem_right, ← whiskerLeft_comp_assoc, comulB_relIdem]

/-- `comulB ▷ X ≫ α ≫ X ◁ mulB` is fixed by the relative idempotent on its right. -/
theorem frobR_relIdem : comulB E Em ▷ E.X ≫ (α_ E.X E.X E.X).hom ≫ E.X ◁ mulB E Em ≫
    relIdem E E = comulB E Em ▷ E.X ≫ (α_ E.X E.X E.X).hom ≫ E.X ◁ mulB E Em := by
  rw [← mulB_relIdem_left, ← comp_whiskerRight_assoc, comulB_relIdem]

/-- The comultiplication of `Em` carries `mulB` to the left action of `g ∘ f`. -/
theorem comulH_actL_gf : mulB E Em ≫ comulH E Em = E.X ◁ comulH E Em ≫
    E.X ◁ compι E E ≫ (α_ E.X E.X E.X).inv ≫ mulB E Em ▷ E.X ≫ compπ E E := by
  apply cancel_compι
  rw [Category.assoc, show comulH E Em ≫ compι E E = comulB E Em from rfl]
  simp only [Category.assoc]
  rw [compπ_compι, ← whiskerLeft_comp_assoc,
    show comulH E Em ≫ compι E E = comulB E Em from rfl, frobL_relIdem, comulB_frobenius_left]

/-- The comultiplication of `Em` carries `mulB` to the right action of `g ∘ f`. -/
theorem comulH_actR_gf : mulB E Em ≫ comulH E Em = comulH E Em ▷ E.X ≫
    compι E E ▷ E.X ≫ (α_ E.X E.X E.X).hom ≫ E.X ◁ mulB E Em ≫ compπ E E := by
  apply cancel_compι
  rw [Category.assoc, show comulH E Em ≫ compι E E = comulB E Em from rfl]
  simp only [Category.assoc]
  rw [compπ_compι, ← comp_whiskerRight_assoc,
    show comulH E Em ≫ compι E E = comulB E Em from rfl, frobR_relIdem, comulB_frobenius_right]

/-- The multiplication of `Em` carries the left action of `g ∘ f` to `mulB`. -/
theorem mulH_actL_gf : (E.X ◁ compι E E ≫ (α_ E.X E.X E.X).inv ≫ mulB E Em ▷ E.X ≫
    compπ E E) ≫ mulH E Em = E.X ◁ mulH E Em ≫ mulB E Em := by
  apply cancel_whiskerLeft_compπ
  simp only [Category.assoc]
  rw [← whiskerLeft_comp_assoc, compπ_compι, show compπ E E ≫ mulH E Em = mulB E Em from rfl,
    reassoc_of% mulB_relIdem_right, relIdem_mulB, mulB_assoc, ← whiskerLeft_comp_assoc]
  rfl

/-- The multiplication of `Em` carries the right action of `g ∘ f` to `mulB`. -/
theorem mulH_actR_gf : (compι E E ▷ E.X ≫ (α_ E.X E.X E.X).hom ≫ E.X ◁ mulB E Em ≫
    compπ E E) ≫ mulH E Em = mulH E Em ▷ E.X ≫ mulB E Em := by
  apply cancel_compπ_whiskerRight
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, compπ_compι, show compπ E E ≫ mulH E Em = mulB E Em from rfl,
    reassoc_of% mulB_relIdem_left, relIdem_mulB, ← comp_whiskerRight_assoc,
    show compπ E E ≫ mulH E Em = mulB E Em from rfl, mulB_assoc_left]

/-- (c) The 2-cell `𝟙 Q ⟶ g ∘ f` of `Kar(𝓑)` given by the comultiplication of `Em`. -/
noncomputable def retractI :
    regular (condensateObj E Em) ⟶ comp (fromCondensate E Em) (toCondensate E Em) where
  hom := comulH E Em
  actL := comulH_actL_gf E Em
  actR := comulH_actR_gf E Em

/-- (c) The 2-cell `g ∘ f ⟶ 𝟙 Q` of `Kar(𝓑)` given by the multiplication of `Em`. -/
noncomputable def retractR :
    comp (fromCondensate E Em) (toCondensate E Em) ⟶ regular (condensateObj E Em) where
  hom := mulH E Em
  actL := mulH_actL_gf E Em
  actR := mulH_actR_gf E Em

/-- (c) The condensation `P ↪ Q` in `Kar(𝓑)`: `f`, `g`, and `𝟙 Q` a retract of `g ∘ f` by the
comultiplication and the multiplication of `Em`. -/
noncomputable def condensation : Condensation (B := KarObj B) P (condensateObj E Em) where
  f := toCondensate E Em
  g := fromCondensate E Em
  retract :=
    { i := retractI E Em
      r := retractR E Em
      retract := hom_ext (comulH_mulH E Em) }

/-- `mulB` and `comulB` split the relative idempotent of `f ∘ g` through `E`. -/
noncomputable def relImageFG : RelImage (toCondensate E Em) (fromCondensate E Em) E where
  r := mulB E Em
  s := comulB E Em
  s_r := comulB_mulB E Em
  r_s := (comulB_frobenius_right E Em).symm
  actL := mulB_actL E Em
  actR := mulB_actR E Em

/-- (d) The iso `f ∘ g ≅ E` in `Kar(𝓑)`: hom `compι ≫ mulB`, inverse `comulB ≫ compπ`. -/
noncomputable def condensationIso :
    comp (toCondensate E Em) (fromCondensate E Em) ≅ E :=
  (relImageFG E Em).iso

/-- (d) The iso `f ∘ g ≅ E` carries the multiplication induced by the condensation to that
of `Em`. -/
theorem condensation_mul :
    (condensation E Em).mul ≫ (condensationIso E Em).hom =
      ((condensationIso E Em).hom ▷ ((condensation E Em).f ≫ (condensation E Em).g) ≫
        (E : P ⟶ P) ◁ (condensationIso E Em).hom) ≫ Em.mul := by
  apply hom_ext
  apply cancel_split_epi _ (three_split (compι_compπ (toCondensate E Em) (fromCondensate E Em))
    (compι_compπ (comp (toCondensate E Em) (fromCondensate E Em))
      (comp (toCondensate E Em) (fromCondensate E Em))))
  refine (mul_chase_left
    (compπ_compAssoc_hom (toCondensate E Em) (fromCondensate E Em)
      (comp (toCondensate E Em) (fromCondensate E Em)))
    (compπ_whiskerLeft_hom (toCondensate E Em)
      (compAssoc (fromCondensate E Em) (toCondensate E Em) (fromCondensate E Em)).inv)
    (compπ_compAssoc_inv (fromCondensate E Em) (toCondensate E Em) (fromCondensate E Em))
    (compπ_whiskerLeft_hom (toCondensate E Em)
      (compWhiskerRight (retractR E Em) (fromCondensate E Em)))
    (compπ_whiskerRight_hom (retractR E Em) (fromCondensate E Em))
    (compπ_whiskerLeft_hom (toCondensate E Em) (compLeftUnitor (fromCondensate E Em)).hom)
    (compπ_compLeftUnitor_hom (fromCondensate E Em)) rfl
    (relImageFG E Em).compπ_iso_hom).trans ?_
  refine (mul_chase_assoc (mulB_assoc E Em)).trans ?_
  exact (mul_chase_right
    (compπ_whiskerRight_hom (condensationIso E Em).hom
      (comp (toCondensate E Em) (fromCondensate E Em)))
    (compπ_whiskerLeft_hom E (condensationIso E Em).hom) rfl
    (relImageFG E Em).compπ_iso_hom).symm

/-- `comulB` followed by the projection is the comultiplication of `Em`. -/
theorem comulB_compπ : comulB E Em ≫ compπ E E = comulH E Em := by
  rw [comulB, Category.assoc, compι_compπ, Category.comp_id]

/-- `X ◁ comulB ≫ α⁻¹ ≫ mulB ▷ X` is fixed by projecting to `compX E E` and back. -/
theorem frobL_compπ_compι : E.X ◁ comulB E Em ≫ (α_ E.X E.X E.X).inv ≫ mulB E Em ▷ E.X ≫
    compπ E E ≫ compι E E = E.X ◁ comulB E Em ≫ (α_ E.X E.X E.X).inv ≫ mulB E Em ▷ E.X := by
  rw [compπ_compι, frobL_relIdem]

/-- `comulB` is coassociative. -/
theorem comulB_coassoc : comulB E Em ≫ E.X ◁ comulB E Em =
    comulB E Em ≫ comulB E Em ▷ E.X ≫ (α_ E.X E.X E.X).hom :=
  comul_coassoc (monadB E Em)

/-- (d) The iso `f ∘ g ≅ E` carries the comultiplication induced by the condensation to that
of `Em`. -/
theorem condensation_comul :
    (condensation E Em).comul ≫ (condensationIso E Em).hom ▷
        ((condensation E Em).f ≫ (condensation E Em).g) ≫
        (E : P ⟶ P) ◁ (condensationIso E Em).hom =
      (condensationIso E Em).hom ≫ Em.comul := by
  apply hom_ext
  apply cancel_split_epi (compι (toCondensate E Em) (fromCondensate E Em))
    (compι_compπ (toCondensate E Em) (fromCondensate E Em))
  apply cancel_split_mono (compπ E E) (compι_compπ E E)
  refine (comul_chase_left
    (compπ_whiskerLeft_hom (toCondensate E Em) (compLeftUnitor (fromCondensate E Em)).inv)
    (compLeftUnitor_inv_hom (fromCondensate E Em))
    (compπ_whiskerLeft_hom (toCondensate E Em)
      (compWhiskerRight (retractI E Em) (fromCondensate E Em)))
    (compπ_whiskerRight_hom (retractI E Em) (fromCondensate E Em))
    (comulB_compπ E Em)
    (compπ_whiskerLeft_hom (toCondensate E Em)
      (compAssoc (fromCondensate E Em) (toCondensate E Em) (fromCondensate E Em)).hom)
    (compπ_compAssoc_hom (fromCondensate E Em) (toCondensate E Em) (fromCondensate E Em))
    (compπ_compAssoc_inv (toCondensate E Em) (fromCondensate E Em)
      (comp (toCondensate E Em) (fromCondensate E Em)))
    (compπ_whiskerRight_hom (condensationIso E Em).hom
      (comp (toCondensate E Em) (fromCondensate E Em)))
    (compπ_whiskerLeft_hom E (condensationIso E Em).hom)
    (relImageFG E Em).compπ_iso_hom).trans ?_
  refine (comul_chase_final (comulB_coassoc E Em) (comulB_mulB E Em)
    (frobL_compπ_compι E Em) (comulB_frobenius_left E Em)).trans ?_
  exact (comul_chase_right (relImageFG E Em).compπ_iso_hom).symm

end Condensate

/-- `Kar(𝓑)` is Karoubi complete, at both levels of the class.
- Objects: every condensation monad `Em` on a 1-cell `E : P ⟶ P` of `Kar(𝓑)` is induced,
  compatibly with `mul` and `comul`, by the condensation `P ↪ (P.obj, E.X, monadB)` of
  `Condensate.condensation`. The print's `(X, eE)` (Gaiotto–Johnson-Freyd, Theorem 2.3.11) is
  `printedCondensate` of `Canon.Models.KarPrinted`; ours is a monad retract of it, and
  equivalent to it in `Kar(𝓑)`: `printedCondensateEquiv` of `Canon.Models.KarPrintedEquiv`.
- 1-cells: every hom category `CondBimod P Q` is idempotent complete
  (`CondBimod.homIdempotentComplete`); the idempotents of `𝓑`'s hom categories split by the
  chosen splittings `HomSplitting.split`. -/
instance karIsKaroubiComplete : Bicategory.IsKaroubiComplete (KarObj B) where
  factors {_} {E} Em := ⟨Condensate.condensateObj E Em, Condensate.condensation E Em,
    Condensate.condensationIso E Em, Condensate.condensation_mul E Em,
    Condensate.condensation_comul E Em⟩
  homIdempotentComplete P Q :=
    haveI : ∀ a b : B, IsIdempotentComplete (a ⟶ b) := fun _ _ =>
      ⟨fun _ p hp => let s := HomSplitting.split p hp; ⟨s.Y, s.ι, s.π, s.ι_π, s.π_ι⟩⟩
    CondBimod.homIdempotentComplete P Q

end KarCondensation
