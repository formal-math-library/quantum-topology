import Canon.Lemmas.CategoryTheory.EqToHomIdentification
import Canon.Lemmas.MainEquivalence.Deformations.ClassOperators
import Canon.Lemmas.MainEquivalence.Deformations.CommutingOperators
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.FormPairing

/-!
# Sections and coefficients on pulled back objects

The class of a deformation that an operator gives is a map with coefficients.  These coefficients
live on a first-order thickening, and a section that they kill there is killed before the pullback.

## Main results

* `SatakeTheory.MainEquivalence.app_eq_withCoefficients_of_iso`: natural maps with coefficients on
  isomorphic functors.
* `SatakeTheory.MainEquivalence.GivesClass.isDeformationClass_comp`: the class of the image of an
  object.
* `SatakeTheory.MainEquivalence.comp_eq_zero_of_restrict`: pulled back sections that are killed.
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Limits SatakeTheory.CoarseFunctor
open LanglandsSpectral.RankOne

namespace SatakeTheory.MainEquivalence

section Functors

variable {A B C D K K₁ P : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Category* K] [Category* K₁] [Category* P] [MonoidalCategory A] [MonoidalCategory B]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory K] [MonoidalCategory K₁]
  {W : A ⥤ B} [W.Monoidal] {V : B ⥤ K₁} [V.Monoidal] {R : K₁ ⥤ K} [R.Monoidal] {J : K ⥤ D}
  [J.Monoidal] {I : D ⥤ C} [I.Monoidal]

/-- **Natural maps with coefficients** on isomorphic functors. -/
theorem app_eq_withCoefficients_of_iso {U : B ⥤ D} [U.Monoidal] (v : V ⋙ R ⋙ J ≅ U)
    [NatTrans.IsMonoidal v.hom] {L : C} (κ : I ⟶ I ⋙ tensorRight L) {M Q : A} {w : M ⟶ M ⊗ Q}
    {a : (R ⋙ J ⋙ I).obj (V.obj (W.obj Q)) ⟶ L}
    (h : κ.app (J.obj (R.obj (V.obj (W.obj M)))) =
      withCoefficients ((W ⋙ V) ⋙ R ⋙ J ⋙ I) w a) :
    κ.app (U.obj (W.obj M)) = withCoefficients (W ⋙ U ⋙ I) w (I.map (v.inv.app _) ≫ a) := by
  let e : W ⋙ U ⋙ I ⟶ (W ⋙ V) ⋙ R ⋙ J ⋙ I := Functor.whiskerLeft W (Functor.whiskerRight v.inv I ≫
    (Functor.associator V (R ⋙ J) I).hom ≫ Functor.whiskerLeft V (Functor.associator R J I).hom) ≫
      (Functor.associator W V _).inv
  have he (M : A) : e.app M = I.map (v.inv.app (W.obj M)) := by simp [e]
  have h₁ := app_comp_withCoefficients e w a
  have h₂ : I.map (v.inv.app (W.obj M)) ≫ κ.app (J.obj (R.obj (V.obj (W.obj M)))) =
    κ.app (U.obj (W.obj M)) ≫ I.map (v.inv.app (W.obj M)) ▷ L := κ.naturality _
  rw [he, he] at h₁
  rw [← cancel_mono (I.map (v.inv.app (W.obj M)) ▷ L), ← h₂, h]
  exact h₁

/-- The class of the image of an object, in terms of the object. -/
theorem GivesClass.isDeformationClass_comp [Preadditive D] [HasShift D ℤ] [HasZeroObject D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {S : C ⥤ D} {adj : I ⊣ S}
    {T : UnitTriangle adj} {F : P ⥤ D} {M Q : B} {w : M ⟶ M ⊗ Q} {t : K₁} {γ : V.obj Q ⟶ t} {t' : K}
    {e : R.obj t ⟶ t'} {κ : (J ⋙ I).obj t' ⟶ T.degree}
    (h : GivesClass T F J κ (withCoefficients R (withCoefficients V w γ) e)) :
    IsDeformationClass T F (M := J.obj (R.obj (V.obj M))) (withCoefficients (V ⋙ R ⋙ J ⋙ I) w
      ((R ⋙ J ⋙ I).map γ ≫ (J ⋙ I).map e ≫ κ)) := by
  rwa [GivesClass, withCoefficients_comp, withCoefficients_comp] at h

end Functors

variable {𝒮 : Type*} [Category* 𝒮] {𝒜 : 𝒮 → Type*} [∀ A, Category* (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  (hF : F.IsStrict)

include hF

/-- Strict pullbacks along a composite are equal functors. -/
theorem pullback_comp_eq_of_isStrict {X Y Z : 𝒮} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (w : f ≫ g = h) : F.map g ⋙ F.map f = F.map h :=
  CategoryTheory.Functor.ext (fun c => (hF w c).choose) fun A B a => by
    obtain ⟨_, h₁⟩ := hF w A
    obtain ⟨e, h₂⟩ := hF w B
    have h := (F.comp w).hom.naturality a
    rw [h₁, h₂] at h
    rw [← cancel_mono (eqToHom e), h]
    simp

/-- **Sections that are killed by coefficients after pullback** are killed by them. -/
theorem comp_eq_zero_of_restrict {B Z S O₀ B₁ S₁ S' B' O' T' : 𝒮} {r : B₁ ⟶ B} {p : S₁ ⟶ B₁}
    {g : S' ⟶ S₁} {u' : T' ⟶ S'} {i : T' ⟶ O'} {j : O' ⟶ B'} {g' : B' ⟶ B₁} {m : S' ⟶ B}
    {d : O' ⟶ B} {q₁ : B₁ ⟶ Z} {q : S₁ ⟶ S} {q₀ : T' ⟶ O₀} {ρ : S ⟶ Z} {u : O₀ ⟶ S} {b : T' ⟶ S₁}
    [∀ A, HasZeroMorphisms (𝒜 A)] [(F.map b).Faithful] [(F.map b).PreservesZeroMorphisms]
    (hb : u' ≫ g = b) (w₁ : u' ≫ m = i ≫ d) (w₂ : g ≫ p ≫ r = m) (w₃ : b ≫ p = i ≫ j ≫ g')
    (w₄ : b ≫ q = q₀ ≫ u) {N : 𝒜 B} (s : 𝟙_ (𝒜 S₁) ⟶ (F.map p).obj ((F.map r).obj N)) {T : 𝒜 Z}
    {L : 𝒜 S} {γ : (F.map r).obj N ⟶ (F.map q₁).obj T} {κ : (F.map ρ).obj T ⟶ L}
    {x : (F.map p).obj ((F.map q₁).obj T) ⟶ (F.map q).obj ((F.map ρ).obj T)}
    (hx : ∃ e, x = eqToHom e) {y : (F.map i).obj ((F.map d).obj N) ⟶
      (F.map i).obj ((F.map j).obj ((F.map g').obj ((F.map r).obj N)))} (hy : ∃ e, y = eqToHom e)
    {z : (F.map i).obj ((F.map j).obj ((F.map g').obj ((F.map q₁).obj T))) ⟶
      (F.map q₀).obj ((F.map u).obj ((F.map ρ).obj T))} (hz : ∃ e, z = eqToHom e)
    {E : 𝒜 T'} (l : (F.map q₀).obj ((F.map u).obj L) ≅ E)
    (h : (restrictVector F w₁ (restrictVector F w₂ (s ≫ (F.comp rfl).hom.app N)) ≫
      (F.comp rfl).inv.app N) ≫ y ≫ (F.map g' ⋙ F.map j ⋙ F.map i).map γ ≫ z ≫
        (F.map u ⋙ F.map q₀).map κ ≫ l.hom = 0) :
    s ≫ (F.map p).map γ ≫ x ≫ (F.map q).map κ = 0 := by
  have w : b ≫ p ≫ r = i ≫ d := by rw [← hb, assoc, w₂, w₁]
  have h₁ : F.map g' ⋙ F.map j ⋙ F.map i = F.map p ⋙ F.map b := by
    rw [pullback_comp_eq_of_isStrict hF w₃, ← pullback_comp_eq_of_isStrict hF rfl,
      ← pullback_comp_eq_of_isStrict hF (rfl : j ≫ g' = _)]
    rfl
  have h₂ : F.map u ⋙ F.map q₀ = F.map q ⋙ F.map b := by
    rw [pullback_comp_eq_of_isStrict hF w₄, pullback_comp_eq_of_isStrict hF rfl]
  rw [restrictVector_restrictVector F hb w₂ w₁ w, restrictVector] at h
  obtain ⟨_, h₃⟩ := hF (rfl : p ≫ r = _) N
  obtain ⟨_, h₄⟩ := hF w N
  obtain ⟨_, h₅⟩ := exists_eqToHom_inv (i := (F.comp (rfl : i ≫ d = _)).app N) (hF rfl N)
  obtain ⟨_, rfl⟩ := hx
  obtain ⟨_, rfl⟩ := hy
  obtain ⟨_, rfl⟩ := hz
  rw [Iso.app_inv] at h₅
  rw [h₃, h₄, h₅, Functor.congr_hom h₁ γ, Functor.congr_hom h₂ κ] at h
  refine (F.map b).map_injective ?_
  rw [Functor.map_zero, ← cancel_epi (Functor.LaxMonoidal.ε (F.map b)),
    ← cancel_mono (eqToHom (Functor.congr_obj h₂ L).symm ≫ l.hom), comp_zero, zero_comp, ← h]
  simp [eqToHom_map]

end SatakeTheory.MainEquivalence
