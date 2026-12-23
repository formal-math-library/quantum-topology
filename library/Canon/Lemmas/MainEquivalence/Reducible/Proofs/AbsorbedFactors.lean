import Canon.Lemmas.MainEquivalence.Reducible.Proofs.TwistedWords

/-!
# Further factors that absorb labels

Let the label at a point be the product of a further factor `K'` with a label that comes from
another category.  If `K' ⊗ D L` is `K`, then a factor `L` of the second label joins the further
factor.

## Main definition and result

* `MainEquivalence.LabelWord.absorb`: a factor of the label joins the further factor.
* `MainEquivalence.LabelWord.twist_comp_absorb`: this is natural for maps of words.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  Functor.OplaxMonoidal

open SatakeTheory.Tori (entryPoint)

namespace MainEquivalence

section Factors

variable {𝒰 𝒱 : Type*} [Category* 𝒰] [MonoidalCategory 𝒰] [Category* 𝒱] [MonoidalCategory 𝒱]
  (D : 𝒱 ⥤ 𝒰) [D.Monoidal] {K K' : 𝒰} {L : 𝒱} (c : K' ⊗ D.obj L ≅ K)

/-- A factor of the second label that joins the first one. -/
abbrev absorbFirst (U : 𝒱) : K' ⊗ D.obj (L ⊗ U) ≅ K ⊗ D.obj U :=
  whiskerLeftIso K' (Functor.Monoidal.μIso D L U).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso c _

/-- This is natural in the second label. -/
theorem whiskerLeft_comp_absorbFirst {U U' : 𝒱} (f : U ⟶ U') :
    K' ◁ D.map (L ◁ f) ≫ (absorbFirst D c U').hom = (absorbFirst D c U).hom ≫ K ◁ D.map f := by
  have h : D.map (L ◁ f) ≫ δ D L U' = δ D L U ≫ D.obj L ◁ D.map f := (δ_natural_right D L f).symm
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
    whiskerRightIso_hom, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange]

/-- Further factors of the second label do not change this. -/
theorem whiskerLeft_comp_absorbFirst_whiskerRight (U W : 𝒱) :
    K' ◁ D.map (α_ L U W).inv ≫ K' ◁ δ D (L ⊗ U) W ≫ (α_ _ _ _).inv ≫
        (absorbFirst D c U).hom ▷ D.obj W =
      (absorbFirst D c (U ⊗ W)).hom ≫ K ◁ δ D U W ≫ (α_ _ _ _).inv := by
  have h : δ D L (U ⊗ W) ≫ D.obj L ◁ δ D U W = D.map (α_ L U W).inv ≫ δ D (L ⊗ U) W ≫
      δ D L U ▷ D.obj W ≫ (α_ _ _ _).hom := by
    rw [associativity, ← D.map_comp_assoc, Iso.inv_hom_id, D.map_id, Category.id_comp]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
    whiskerRightIso_hom, Category.assoc, comp_whiskerRight]
  have h' := congrArg (K' ◁ ·) h
  simp only [MonoidalCategory.whiskerLeft_comp] at h'
  rw [← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc, reassoc_of% h']
  simp

end Factors

/-- Composites with maps of a functor. -/
private theorem map_comp_square {𝒵 𝒮 : Type*} [Category* 𝒵] [Category* 𝒮] (G : 𝒵 ⥤ 𝒮)
    {A A' A₁ A₂ A₃ A₄ : 𝒵} {S T : 𝒮} {a : A ⟶ A₂} {a' : A ⟶ A₁} {b : A₁ ⟶ A₂} {c : A₁ ⟶ A₃}
    {r : A ⟶ A'} {d : A' ⟶ A₄} {d' : A' ⟶ A₃} {b' : A₃ ⟶ A₄} {w : G.obj A₂ ⟶ S} {y : S ⟶ T}
    {z : G.obj A₄ ⟶ T} (h₁ : a = a' ≫ b) (h₂ : d = d' ≫ b')
    (h : (G.map b ≫ w) ≫ y = G.map c ≫ G.map b' ≫ z) (h₃ : a' ≫ c = r ≫ d') :
    (G.map a ≫ w) ≫ y = G.map r ≫ G.map d ≫ z := by
  subst h₁ h₂
  simp only [Functor.map_comp, Category.assoc] at h ⊢
  rw [h, ← G.map_comp_assoc, h₃, G.map_comp_assoc]

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {x : point k ⟶ schemeDeRham X} {B : Prestack k} {𝒰 𝒱 : Type*} [Category* 𝒰]
  [MonoidalCategory 𝒰] [Category* 𝒱] [MonoidalCategory 𝒱] (V : 𝒰 ⥤ sheafColours B)
  (D : 𝒱 ⥤ 𝒰) [V.Monoidal] [D.Monoidal]

namespace LabelWord

omit [V.Monoidal] in
/-- A factor of the label at `x` joins the further factor. -/
def absorb {K K' : 𝒰} {L : 𝒱} (c : K' ⊗ D.obj L ≅ K) (a : LabelWord x 𝒱) :
    ((mul L).obj a).twist V D K' ≅ a.twist V D K :=
  (labelWords x V D a.length).mapIso (firstIso (absorbFirst D c a.labels.1) a.labels.2 a.crystal)

omit [V.Monoidal] in
variable {V D} in
/-- The map of words that `absorb` gives. -/
theorem absorb_hom {K K' : 𝒰} {L : 𝒱} (c : K' ⊗ D.obj L ≅ K) (a : LabelWord x 𝒱) :
    (a.absorb V D c).hom = (labelWords x V D a.length).map (Prod.mkHom (Prod.mkHom
      (absorbFirst D c a.labels.1).hom (𝟙 a.labels.2)) (𝟙 a.crystal)) :=
  rfl

variable {V D} in
/-- **A factor joins the further factor** naturally for maps of words. -/
theorem twist_comp_absorb {K K' : 𝒰} {L : 𝒱} (c : K' ⊗ D.obj L ≅ K) {a b : LabelWord x 𝒱}
    (i : a ⟶ b) : Hom.twist (V := V) (D := D) K' ((mul L).map i) ≫ (b.absorb V D c).hom =
      (a.absorb V D c).hom ≫ Hom.twist K i := by
  rw [absorb_hom, absorb_hom]
  change a.Hom b at i
  cases i with
  | map f =>
    refine ((labelWords x V D _).map_comp _ _).symm.trans
      ((congrArg (labelWords x V D _).map ?_).trans ((labelWords x V D _).map_comp _ _))
    exact Prod.ext (Prod.ext (whiskerLeft_comp_absorbFirst D c f.1.1)
      ((Category.comp_id _).trans (Category.id_comp _).symm))
        ((Category.comp_id _).trans (Category.id_comp _).symm)
  | exchange i hs U W p =>
    exact crystalMap_naturality
      (exchangeValues_naturality i hs (absorbFirst D c U).hom fun _ => 𝟙 _) p
  | @move n f h₀ hf U U' W₀ u W P P' p =>
    have h := crystalMap_naturality (moveValues_naturality (x := x) (V := V) (E := D) h₀ hf
      (absorbFirst D c U').hom (𝟙 W₀) (𝟙 W)) p
    rw [consHom_id] at h
    dsimp only [mul, Hom.twist, twist]
    refine map_comp_square (labelWords x V D n)
      (a' := Prod.mkHom (Prod.mkHom (K' ◁ (D.map (L ◁ u ≫ (α_ L U' W₀).inv) ≫
        δ D (L ⊗ U') W₀) ≫ (α_ _ _ _).inv) (𝟙 W)) (𝟙 P))
      (d' := Prod.mkHom (Prod.mkHom (K ◁ (D.map u ≫ δ D U' W₀) ≫ (α_ _ _ _).inv) (𝟙 W)) (𝟙 P))
      (Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm)
      (Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm) h
      (Prod.ext (Prod.ext ?_ rfl) rfl)
    have h₁ := whiskerLeft_comp_absorbFirst D c u
    have h₂ := whiskerLeft_comp_absorbFirst_whiskerRight D c U' W₀
    change (K' ◁ (D.map (L ◁ u ≫ (α_ L U' W₀).inv) ≫ δ D (L ⊗ U') W₀) ≫ (α_ _ _ _).inv) ≫
      ((absorbFirst D c U').hom ⊗ₘ D.map (𝟙 W₀)) = (absorbFirst D c U).hom ≫
        K ◁ (D.map u ≫ δ D U' W₀) ≫ (α_ _ _ _).inv
    rw [D.map_id, tensorHom_id, D.map_comp, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [h₂, reassoc_of% h₁]
  | join h₀ hf U W₀ W p =>
    have h := crystalMap_naturality (joinValues_naturality (x := x) (V := V) (E := D) h₀ hf
      (absorbFirst D c U).hom (𝟙 W₀) fun j => 𝟙 (W j)) p
    have e₁ : consHom (𝟙 W₀ ⊗ₘ 𝟙 (W 0)) (fun j : Fin _ => 𝟙 (W j.succ)) = 𝟙 _ :=
      (congrArg (consHom · _) (id_tensorHom_id _ _)).trans (consHom_id _ _)
    have e₂ : consHom (𝟙 W₀) (fun j => 𝟙 (W j)) = 𝟙 _ := consHom_id W₀ W
    rw [e₁, e₂] at h
    dsimp only [mul, Hom.twist, twist]
    exact h

end LabelWord

end MainEquivalence

end
