import Canon.Lemmas.MainEquivalence.Reducible.LiftedLabels
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LabelIntegrals

/-!
# Lifts of values at a point

The value of the universal local system at a point `x` of the curve in a representation `N` lifts to
products of labels, if `N` maps to a product of a label and a power of a label `J`, such that the
value for a function of `J` is the identity.  At `x` the factors of this power begin to move.

## Main results

* `SatakeTheory.MainEquivalence.hasLift_fixedLabel`: the general statement, for monoidal functors.
* `SatakeTheory.MainEquivalence.exists_hasLift_value`: values at `x` lift to products of labels.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory BraidRep AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral SatakeTheory.CoarseFunctor
  Functor.OplaxMonoidal _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

section Functors

variable {𝒟 𝒲 𝒥 𝒜 𝒜₀ 𝒞 𝒞₀ : Type*} [Category* 𝒟] [Category* 𝒲] [Category* 𝒥] [Category* 𝒜]
  [Category* 𝒜₀] [Category* 𝒞] [Category* 𝒞₀] {C : 𝒲 ⥤ 𝒞} {e : 𝒥 ⥤ 𝒟} {j : 𝒥 ⥤ 𝒲} {E : 𝒜 ⥤ 𝒞}
  {d : 𝒜 ⥤ 𝒜₀} {E₀ : 𝒜₀ ⥤ 𝒞₀} {D : 𝒞 ⥤ 𝒞₀}

/-- Composites of identifications. -/
private theorem map_comp_eq_eqToHom {θ : E ⋙ D ≅ d ⋙ E₀} (hθ : ∀ A, ∃ h, θ.hom.app A = eqToHom h)
    {Q A B : 𝒜} {T : 𝒞} {N : 𝒜₀} (c : T = E.obj Q) {a : Q ⟶ A} {f : A ⟶ B} {v : d.obj B ⟶ N}
    {h₁ : N = d.obj Q} (H : eqToHom h₁ ≫ d.map (a ≫ f) ≫ v = 𝟙 N) (h₂ : D.obj T = E₀.obj N) :
    D.map (eqToHom c ≫ E.map a) ≫ θ.hom.app A ≫ E₀.map (d.map f ≫ v) = eqToHom h₂ := by
  subst c h₁
  have h : D.map (E.map a) ≫ θ.hom.app A = θ.hom.app Q ≫ E₀.map (d.map a) := θ.hom.naturality a
  obtain ⟨_, h'⟩ := hθ Q
  rw [eqToHom_refl, Category.id_comp, d.map_comp, Category.assoc] at H
  rw [eqToHom_refl, Category.id_comp, reassoc_of% h, ← E₀.map_comp, H, E₀.map_id, h']
  exact Category.comp_id _

variable [MonoidalCategory 𝒟] [MonoidalCategory 𝒲] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]
  [MonoidalCategory 𝒞₀] [C.OplaxMonoidal] [D.Monoidal]

/-- The factors of a power of a label begin to move, and their values are multiplied. -/
private theorem exists_map_comp_movingPowerValue_eq {Ψ : 𝒟 ⥤ 𝒞} [Ψ.Monoidal] (ι : e ⋙ Ψ ⟶ j ⋙ C)
    {J : 𝒥} (γ : D.obj (C.obj (j.obj J)) ⟶ 𝟙_ _) (s : ℕ) :
    ∃ f : Ψ.obj (tensorPow (e.obj J) s) ⟶ labelProduct Ψ C (movingPower (j.obj J) s),
      IsLabelMap ι (s := fixedLabel _) f ∧
        D.map f ≫ movingPowerValue γ s = functionPower (Ψ ⋙ D) (D.map (ι.app J) ≫ γ) s := by
  induction s with
  | zero =>
    refine ⟨η Ψ, .counit, ?_⟩
    rw [movingPowerValue_zero, functionPower_zero, comp_η]
    rfl
  | succ s ih =>
    obtain ⟨f, hf, h⟩ := ih
    have h' {X Y : 𝒟} {A B : 𝒞} (a : Ψ.obj X ⟶ A) (b : Ψ.obj Y ⟶ B) (f : D.obj A ⟶ 𝟙_ _)
        (g : D.obj B ⟶ 𝟙_ _) : D.map (δ Ψ X Y ≫ (a ⊗ₘ b)) ≫ functionMul D f g =
          functionMul (Ψ ⋙ D) (D.map a ≫ f) (D.map b ≫ g) := by
      rw [functionMul_comp, MonoidalCategory.tensorHom_def, D.map_comp, D.map_comp, Category.assoc,
        Category.assoc, map_whiskerLeft_comp_functionMul, map_whiskerRight_comp_functionMul]
    refine ⟨δ Ψ _ _ ≫ (ι.app J ⊗ₘ f), .comp (.comul _ _) (.tensor (.insert J) hf), ?_⟩
    rw [functionPower_eq_functionMul, ← h]
    exact (_ ≫= movingPowerValue_succ s).trans (h' _ _ _ _)

variable [MonoidalCategory 𝒜] [MonoidalCategory 𝒜₀] {V : 𝒟 ⥤ 𝒜} [V.Monoidal] [E.Monoidal]
  [d.Monoidal] [E₀.Monoidal] {ι : e ⋙ V ⋙ E ⟶ j ⋙ C}

/-- **Labels at the point lift** to products of labels. -/
theorem hasLift_fixedLabel {θ : E ⋙ D ≅ d ⋙ E₀} [NatTrans.IsMonoidal θ.hom]
    (hθ : ∀ A, ∃ h, θ.hom.app A = eqToHom h) {q : 𝒞₀ ⥤ 𝒞} {i : q ⋙ D ≅ 𝟭 𝒞₀}
    (hi : ∀ N, ∃ h, i.hom.app N = eqToHom h) {J : 𝒥} {g : (V ⋙ d).obj (e.obj J) ⟶ 𝟙_ 𝒜₀}
    {γ : D.obj (C.obj (j.obj J)) ⟶ 𝟙_ 𝒞₀}
    (hγ : D.map (ι.app J) ≫ γ = θ.hom.app (V.obj (e.obj J)) ≫ E₀.map g ≫ η E₀) {N : 𝒜₀} {Q : 𝒜}
    (c : q.obj (E₀.obj N) = E.obj Q) {K K' : 𝒟} (a : Q ≅ V.obj K) {b : (V ⋙ d).obj K' ⟶ N} {s : ℕ}
    {f : K ⟶ K' ⊗ tensorPow (e.obj J) s} {h : N = d.obj Q} (H : eqToHom h ≫
      d.map (a.hom ≫ V.map f) ≫ vectorMul (V ⋙ d) b (functionPower (V ⋙ d) g s) = 𝟙 N) :
    HasLift ι i γ (t := fixedLabel K') (θ.hom.app (V.obj K') ≫ E₀.map b) := by
  let θ' : (V ⋙ E) ⋙ D ≅ (V ⋙ d) ⋙ E₀ :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft V θ ≪≫ (Functor.associator _ _ _).symm
  have : NatTrans.IsMonoidal θ'.hom := by
    dsimp only [θ', Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom]
    infer_instance
  have hθ' (K : 𝒟) : θ'.hom.app K = θ.hom.app (V.obj K) := by simp [θ']
  obtain ⟨f', hf', h⟩ := exists_map_comp_movingPowerValue_eq ι γ s
  rw [hγ, ← hθ', app_comp_functionPower θ'.hom, functionPower_comp] at h
  have h₁ {Y : 𝒟} {S B : 𝒞} (p : S ⟶ E.obj (V.obj K)) {f : K ⟶ K' ⊗ Y} {f' : (V ⋙ E).obj Y ⟶ B}
      {v : D.obj B ⟶ 𝟙_ _} {w : (V ⋙ d).obj Y ⟶ 𝟙_ _}
      (h : D.map f' ≫ v = θ'.hom.app Y ≫ E₀.map w ≫ η E₀) :
      D.map (p ≫ (V ⋙ E).map f ≫ δ (V ⋙ E) K' Y ≫ (V ⋙ E).obj K' ◁ f') ≫
        vectorMul D (θ'.hom.app K' ≫ E₀.map b) v =
          D.map p ≫ θ'.hom.app K ≫ E₀.map (d.map (V.map f) ≫ vectorMul (V ⋙ d) b w) := by
    have h' : D.map ((V ⋙ E).map f) ≫ θ'.hom.app _ = θ'.hom.app K ≫ E₀.map (d.map (V.map f)) :=
      θ'.hom.naturality f
    rw [E₀.map_comp, ← reassoc_of% h', map_vectorMul, app_comp_vectorMul θ'.hom, ← h,
      comp_vectorMul]
    simp only [D.map_comp, Category.assoc, map_whiskerLeft_comp_vectorMul]
    rfl
  have h₂ := map_comp_eq_eqToHom hθ c H (hi (E₀.obj N)).choose
  rw [← hθ'] at h₂ ⊢
  exact ⟨fixedLabel K, eqToIso c ≪≫ E.mapIso a, s, _, .comp (.fixed f) (.comp (.comul _ _)
    (.whiskerLeft (fixedLabel K') hf')), (h₁ _ h).trans (h₂.trans (hi _).choose_spec.symm)⟩

end Functors

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {x : point k ⟶ schemeDeRham X} {BG BM : Prestack k} {d : BG ⟶ BM} {𝒱₀ 𝒱 𝒲 𝒥 : Type*}
  [Category* 𝒱₀] [Category* 𝒱] [MonoidalCategory 𝒱] [Category* 𝒲] [MonoidalCategory 𝒲] [Category* 𝒥]
  (V₀ : 𝒱₀ ⥤ sheafColours BG) {V : 𝒱 ⥤ sheafColours BM} [V.Monoidal] {E : 𝒲 ⥤ 𝒱} [E.Monoidal]
  {e : 𝒥 ⥤ 𝒱} {j : 𝒥 ⥤ 𝒲 × sheafColours (schemeDeRham X)}
  (ι : e ⋙ V ⋙ colourPullback (evaluationAt x BM) ⟶ j ⋙ labelIntegrals V E)

/-- **Values at `x` lift** to products of labels. -/
theorem exists_hasLift_value {J : 𝒥} {g : (V ⋙ colourPullback d).obj (e.obj J) ⟶ 𝟙_ _}
    {γ : (colourPullback (localSystemsMap X d)).obj ((labelIntegrals V E).obj (j.obj J)) ⟶ 𝟙_ _}
    (hγ : (colourPullback (localSystemsMap X d)).map (ι.app J) ≫ γ =
      restrictFunctions (localSystemsMap_comp_evaluationAt x d).symm g)
    {U : 𝒱₀} {K' : 𝒱} (b : (V ⋙ colourPullback d).obj K' ≅ V₀.obj U) :
    ∃ h : (colourPullback (localSystemsMap X d)).obj
        ((V ⋙ colourPullback (evaluationAt x BM)).obj K') ≅
          (V₀ ⋙ colourPullback (evaluationAt x BG)).obj U,
      ∀ {q : BM ⟶ BG} (hq : d ≫ q = 𝟙 BG) {i : colourPullback (localSystemsMap X q) ⋙
          colourPullback (localSystemsMap X d) ≅ 𝟭 _}
        (_ : ∀ N, ∃ h, i.hom.app N = eqToHom h) {K : 𝒱}
        (a : (colourPullback q).obj (V₀.obj U) ≅ V.obj K) {s : ℕ}
        (f : K ⟶ K' ⊗ tensorPow (e.obj J) s),
        eqToHom (colourPullback_obj_eq_self hq (V₀.obj U)).symm ≫
          (colourPullback d).map (a.hom ≫ V.map f) ≫ vectorMul (V ⋙ colourPullback d) b.hom
            (functionPower (V ⋙ colourPullback d) g s) = 𝟙 (V₀.obj U) →
        HasLift ι i γ (t := fixedLabel K') h.hom := by
  obtain ⟨θ, _, hθ⟩ := exists_colourPullback_square (localSystemsMap_comp_evaluationAt x d)
  exact ⟨θ.app (V.obj K') ≪≫ (colourPullback (evaluationAt x BG)).mapIso b,
    fun {q} hq {i} hi {K} a {s} f H => hasLift_fixedLabel (fun A => ⟨_, hθ A⟩) hi
      (hγ.trans (congrArg (· ≫ _) (hθ _).symm))
      (colourPullback_obj_eq (localSystemsMap_comp_evaluationAt x q) (V₀.obj U)) a H⟩

end SatakeTheory.MainEquivalence

end
