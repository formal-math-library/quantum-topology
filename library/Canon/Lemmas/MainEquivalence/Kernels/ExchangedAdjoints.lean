import Canon.Lemmas.CategoryTheory.NaturalUniversalArrows

/-!
# Right adjoints and left adjoints of the sides of a square

In a square of functors, two opposite sides have right adjoints and the other two have left
adjoints.  These commute if the right adjoints keep universal arrows.

## Main results

* `CategoryTheory.exists_rightAdjoint_comp_iso`: right adjoints change base.
* `CategoryTheory.nonempty_rightAdjoint_comp_iso`: the right adjoints commute with the left ones.
* `CategoryTheory.nonempty_rightAdjoint_comp_iso_of_equivalences`: isomorphic squares.
* `CategoryTheory.nonempty_leftAdjoint_comp_tensorLeft_iso`: the projection formula.
-/

open CategoryTheory Functor MonoidalCategory

namespace CategoryTheory

variable {C₀ C₁ D₀ D₁ : Type*} [Category* C₀] [Category* C₁] [Category* D₀] [Category* D₁]
  {p : D₀ ⥤ C₀} {p' : D₁ ⥤ C₁} {s : C₀ ⥤ C₁} {t : D₀ ⥤ D₁}

/-- **Right adjoints change base** along squares that keep their counits couniversal. -/
theorem exists_rightAdjoint_comp_iso (e : p ⋙ s ≅ t ⋙ p') {S : C₁ ⥤ C₀} (hS : s ⊣ S) {T : D₁ ⥤ D₀}
    (hT : t ⊣ T) (h : ∀ F N, Function.Bijective fun φ : N ⟶ p.obj (T.obj F) =>
      s.map φ ≫ e.hom.app _ ≫ p'.map (hT.counit.app F)) :
    ∃ θ : T ⋙ p ≅ p' ⋙ S, ∀ F,
      s.map (θ.hom.app F) ≫ hS.counit.app _ = e.hom.app _ ≫ p'.map (hT.counit.app F) := by
  let θ : T ⋙ p ⟶ p' ⋙ S := (mateEquiv hT hS (.mk _ _ _ _ e.hom)).natTrans
  have hθ (F : D₁) : s.map (θ.app F) ≫ hS.counit.app _ = e.hom.app _ ≫ p'.map (hT.counit.app F) :=
    mateEquiv_counit hT hS _ F
  have (F : D₁) : IsIso (θ.app F) := isIso_of_yoneda_map_bijective _ fun N => by
    refine ((hS.homEquiv N (p'.obj F)).symm.bijective.of_comp_iff' _).1 ?_
    refine Eq.mp (congrArg Function.Bijective (funext fun φ => ?_)) (h F N)
    simp [Adjunction.homEquiv_counit, hθ]
  have : IsIso θ := NatIso.isIso_of_isIso_app _
  exact ⟨asIso θ, hθ⟩

/-- **Right adjoints that keep universal arrows** commute with left adjoints. -/
theorem nonempty_rightAdjoint_comp_iso (e : p ⋙ s ≅ t ⋙ p') {S : C₁ ⥤ C₀} (hS : s ⊣ S)
    {T : D₁ ⥤ D₀} (hT : t ⊣ T) {L : C₀ ⥤ D₀} (hL : L ⊣ p) {L' : C₁ ⥤ D₁} (hL' : L' ⊣ p')
    (h₁ : ∀ F N, Function.Bijective fun φ : N ⟶ p.obj (T.obj F) =>
      s.map φ ≫ e.hom.app _ ≫ p'.map (hT.counit.app F))
    (h₂ : ∀ N {u : S.obj N ⟶ p.obj (T.obj (L'.obj N))},
      s.map u ≫ e.hom.app _ ≫ p'.map (hT.counit.app _) = hS.counit.app N ≫ hL'.unit.app N →
        p.IsUniversalArrowTo u) : Nonempty (S ⋙ L ≅ L' ⋙ T) := by
  obtain ⟨θ, hθ⟩ := exists_rightAdjoint_comp_iso e hS hT h₁
  obtain ⟨i, -⟩ := IsUniversalArrowTo.exists_natIso (G := p) (Iso.refl S) (J := S ⋙ L)
    (J' := L' ⋙ T) (η := whiskerLeft S hL.unit) (fun N => hL.isUniversalArrowTo_unit _)
    (η' := whiskerRight hL'.unit S ≫ whiskerLeft L' θ.inv) fun N => h₂ N <| by
      have := s.congr_map (θ.inv_hom_id_app (L'.obj N))
      rw [s.map_comp] at this
      simp [← hθ, reassoc_of% this]
  exact ⟨i⟩

/-- Right adjoints commute with left adjoints in isomorphic squares. -/
theorem nonempty_rightAdjoint_comp_iso_of_equivalences {C₂ D₂ : Type*} [Category* C₂] [Category* D₂]
    {s₂ : C₀ ⥤ C₂} {t₂ : D₀ ⥤ D₂} {p₂ : D₂ ⥤ C₂} {x : C₁ ⥤ C₂} [x.IsEquivalence] {y : D₁ ⥤ D₂}
    [y.IsEquivalence] (a : s ⋙ x ≅ s₂) (b : t ⋙ y ≅ t₂) (c : p' ⋙ x ≅ y ⋙ p₂) {L : C₀ ⥤ D₀}
    (H : ∀ {S T L'}, (s ⊣ S) → (t ⊣ T) → (L' ⊣ p') → Nonempty (S ⋙ L ≅ L' ⋙ T)) {S : C₂ ⥤ C₀}
    (hS : s₂ ⊣ S) {T : D₂ ⥤ D₀} (hT : t₂ ⊣ T) {L' : C₂ ⥤ D₂} (hL' : L' ⊣ p₂) :
    Nonempty (S ⋙ L ≅ L' ⋙ T) := by
  let X := x.asEquivalence
  let Y := y.asEquivalence
  let a' : s₂ ⋙ x.inv ≅ s := isoWhiskerRight a.symm x.inv ≪≫ isoWhiskerLeft s X.unitIso.symm
  let b' : t₂ ⋙ y.inv ≅ t := isoWhiskerRight b.symm y.inv ≪≫ isoWhiskerLeft t Y.unitIso.symm
  let c' : y ⋙ p₂ ⋙ x.inv ≅ p' := isoWhiskerRight c.symm x.inv ≪≫ isoWhiskerLeft p' X.unitIso.symm
  obtain ⟨i⟩ := H ((hS.comp X.symm.toAdjunction).ofNatIsoLeft a')
    ((hT.comp Y.symm.toAdjunction).ofNatIsoLeft b')
    (((X.toAdjunction.comp hL').comp Y.symm.toAdjunction).ofNatIsoRight c')
  let j : x ⋙ S ⋙ L ≅ x ⋙ L' ⋙ T := i ≪≫ isoWhiskerLeft (x ⋙ L') (isoWhiskerRight Y.counitIso T)
  exact ⟨isoWhiskerRight X.counitIso.symm (S ⋙ L) ≪≫ isoWhiskerLeft x.inv j ≪≫
    isoWhiskerRight X.counitIso (L' ⋙ T)⟩

/-- **The projection formula** for left adjoints of monoidal functors. -/
theorem nonempty_leftAdjoint_comp_tensorLeft_iso {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] {G : D ⥤ C} [G.Monoidal] {L : C ⥤ D} (hL : L ⊣ G)
    {K : D}
    (h : ∀ N, G.IsUniversalArrowTo (G.obj K ◁ hL.unit.app N ≫ LaxMonoidal.μ G K (L.obj N))) :
    Nonempty (L ⋙ tensorLeft K ≅ tensorLeft (G.obj K) ⋙ L) := by
  let T := tensorLeft (G.obj K)
  obtain ⟨i, -⟩ := Functor.IsUniversalArrowTo.exists_natIso (G := G) (Iso.refl T)
    (J := L ⋙ tensorLeft K) (J' := T ⋙ L) (η := Functor.whiskerRight hL.unit T ≫
      Functor.whiskerLeft L (Functor.Monoidal.commTensorLeft G K).hom) h
    (η' := Functor.whiskerLeft T hL.unit) fun N => hL.isUniversalArrowTo_unit _
  exact ⟨i⟩

end CategoryTheory
