import Canon.Lemmas.MainEquivalence.CompactValues.Telescope

/-!
# Direct images of couniversal arrows

Let `P` be a functor and `β : P y ⟶ z` a couniversal arrow.  Direct images along a composite with
`P` take `z` to the direct image of `y`.

## Main definitions and results

* `MainEquivalence.directImageArrow`: the map of direct images.
* `MainEquivalence.map_comp_directImageArrow`: it is natural.
* `MainEquivalence.isIso_directImageArrow`: it is invertible for couniversal arrows.
* `MainEquivalence.step_comp_telescope`: the maps to a telescope.
* `MainEquivalence.exists_telescope_of_iso`: telescopes with isomorphic terms.
* `MainEquivalence.exists_telescope_functor`: exact functors keep telescopes.
* `MainEquivalence.exists_telescope_natural`: the same for natural telescopes.
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated Triangulated.CompactThick

namespace MainEquivalence

section DirectImages

variable {B C D : Type*} [Category* B] [Category* C] [Category* D] {G : B ⥤ C} {P : C ⥤ D}
  {Q : B ⥤ D} (κ : G ⋙ P ≅ Q) {R : C ⥤ B} (aR : G ⊣ R) {S : D ⥤ B} (aS : Q ⊣ S)

/-- The map of direct images that is given by an arrow from an inverse image. -/
def directImageArrow {y : C} {z : D} (β : P.obj y ⟶ z) : R.obj y ⟶ S.obj z :=
  aS.homEquiv _ _ (κ.inv.app _ ≫ P.map (aR.counit.app y) ≫ β)

/-- Squares of arrows give squares of direct images. -/
theorem map_comp_directImageArrow {y y' : C} {z z' : D} {β : P.obj y ⟶ z} {β' : P.obj y' ⟶ z'}
    {φ : y ⟶ y'} {ψ : z ⟶ z'} (h : P.map φ ≫ β' = β ≫ ψ) :
    R.map φ ≫ directImageArrow κ aR aS β' = directImageArrow κ aR aS β ≫ S.map ψ := by
  have h₁ := κ.inv.naturality (R.map φ)
  rw [directImageArrow, directImageArrow, ← Adjunction.homEquiv_naturality_left,
    ← Adjunction.homEquiv_naturality_right]
  congr 1
  rw [reassoc_of% h₁]
  simp only [Category.assoc, ← h]
  rw [← P.map_comp_assoc, ← P.map_comp_assoc]
  exact congr(κ.inv.app _ ≫ P.map $(aR.counit_naturality φ) ≫ β')

/-- **Right adjoints take the source of a couniversal arrow to the direct image of its target.** -/
theorem isIso_directImageArrow {y : C} {z : D} {β : P.obj y ⟶ z}
    (hβ : ∀ N, Function.Bijective fun φ : N ⟶ y => P.map φ ≫ β) :
    IsIso (directImageArrow κ aR aS β) :=
  isIso_of_yoneda_map_bijective _ fun N => by
    refine Eq.mp (congrArg Function.Bijective (funext fun φ => ?_))
      ((aS.homEquiv N z).bijective.comp (((κ.app N).homFromEquiv (Z := z)).bijective.comp
        ((hβ _).comp (aR.homEquiv N y).symm.bijective)))
    have h := κ.inv.naturality φ
    simp only [Functor.comp_map] at h
    simp [directImageArrow, Adjunction.homEquiv_counit, ← Adjunction.homEquiv_naturality_left,
      reassoc_of% h]

end DirectImages

section Telescopes

variable {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{u} C] {E F : ℕ → C}
  {s : ∀ n, E n ⟶ E (n + 1)} {t : ∀ n, F n ⟶ F (n + 1)}

/-- The maps to a telescope agree with its steps. -/
theorem step_comp_telescope {Q : C} {a : (∐ fun n : ULift.{u} ℕ => E n.down) ⟶ Q}
    (ha : telescopeMap.{u} E s ≫ a = 0) (n : ℕ) :
    s n ≫ Sigma.ι (fun n : ULift.{u} ℕ => E n.down) ⟨n + 1⟩ ≫ a = Sigma.ι _ ⟨n⟩ ≫ a := by
  have h := congr(Sigma.ι (fun n : ULift.{u} ℕ => E n.down) ⟨n⟩ ≫ $ha)
  rw [telescopeMap, Sigma.ι_desc_assoc, Preadditive.sub_comp, Category.assoc, comp_zero] at h
  exact (sub_eq_zero.1 h).symm

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] {Q : C} {a : _ ⟶ Q} {b : Q ⟶ _}
  (hQ : Triangle.mk (telescopeMap.{u} E s) a b ∈ distTriang C)

include hQ

/-- **A telescope with isomorphic terms** and an isomorphic colimit. -/
theorem exists_telescope_of_iso (e : ∀ n, F n ≅ E n)
    (he : ∀ n, t n ≫ (e (n + 1)).hom = (e n).hom ≫ s n) {R : C} (i : Q ≅ R) :
    ∃ b', Triangle.mk (telescopeMap.{u} F t) (Sigma.desc fun n => (e n.down).hom ≫
      Sigma.ι (fun n : ULift.{u} ℕ => E n.down) n ≫ a ≫ i.hom) b' ∈ distTriang C := by
  let σ : (∐ fun n : ULift.{u} ℕ => F n.down) ≅ ∐ fun n : ULift.{u} ℕ => E n.down :=
    Sigma.mapIso fun n => e n.down
  have hσ (n : ULift.{u} ℕ) : Sigma.ι (fun n : ULift.{u} ℕ => F n.down) n ≫ σ.hom =
      (e n.down).hom ≫ Sigma.ι (fun n : ULift.{u} ℕ => E n.down) n :=
    Sigma.ι_map (fun n : ULift.{u} ℕ => (e n.down).hom) n
  have hσ' : (shiftFunctor C (1 : ℤ)).map σ.inv ≫ (shiftFunctor C (1 : ℤ)).map σ.hom = 𝟙 _ := by
    rw [← Functor.map_comp, σ.inv_hom_id, CategoryTheory.Functor.map_id]
  refine ⟨i.inv ≫ b ≫ (shiftFunctor C (1 : ℤ)).map σ.inv, isomorphic_distinguished _ hQ _
    (Triangle.isoMk _ _ σ σ i.symm (Sigma.hom_ext _ _ fun n => ?_) (Sigma.hom_ext _ _ fun n => ?_)
      ?_)⟩
  · change _ ≫ telescopeMap.{u} F t ≫ σ.hom = _ ≫ σ.hom ≫ telescopeMap.{u} E s
    rw [reassoc_of% hσ, telescopeMap, telescopeMap, Sigma.ι_desc_assoc, Sigma.ι_desc,
      Preadditive.sub_comp, Preadditive.comp_sub, hσ, Category.assoc, hσ, reassoc_of% he]
  · change _ ≫ Sigma.desc _ ≫ i.inv = _ ≫ σ.hom ≫ a
    rw [reassoc_of% hσ, Sigma.ι_desc_assoc]
    simp
  · change (i.inv ≫ b ≫ (shiftFunctor C (1 : ℤ)).map σ.inv) ≫ (shiftFunctor C (1 : ℤ)).map σ.hom =
      i.inv ≫ b
    rw [Category.assoc, Category.assoc, hσ', Category.comp_id]

/-- **Exact functors that keep coproducts** keep telescopes. -/
theorem exists_telescope_functor {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasCoproducts.{u} D]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    [PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) F] {R : D} (i : F.obj Q ≅ R) :
    ∃ b', Triangle.mk (telescopeMap.{u} (fun n => F.obj (E n)) fun n => F.map (s n))
      (Sigma.desc fun n => F.map (Sigma.ι (fun n : ULift.{u} ℕ => E n.down) n ≫ a) ≫ i.hom) b' ∈
        distTriang D := by
  obtain ⟨b', h⟩ := exists_telescope_of_iso
    (SatakeTheory.MainEquivalence.map_telescope_distinguished F hQ) (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) i
  refine ⟨b', ?_⟩
  convert h using 4 with n
  rw [Iso.refl_hom, Category.id_comp, Category.assoc, PreservesCoproduct.inv_hom,
    ι_comp_sigmaComparison_assoc, F.map_comp, Category.assoc]

end Telescopes

section Natural

variable {Y D : Type*} [Category* Y] [Category* D] [Preadditive D] [HasCoproducts.{u} D]
  [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- **Natural telescopes** with isomorphic terms and an isomorphic colimit. -/
theorem exists_telescope_natural {E F : ℕ → Y ⥤ D} {R S : Y ⥤ D}
    {s : ∀ n y, (E n).obj y ⟶ (E (n + 1)).obj y} {t : ∀ n y, (F n).obj y ⟶ (F (n + 1)).obj y}
    {c : ∀ n, E n ⟶ R} (hc : ∀ n y, s n y ≫ (c (n + 1)).app y = (c n).app y)
    (h : ∀ y, ∃ b, Triangle.mk (telescopeMap.{u} (fun n => (E n).obj y) fun n => s n y)
      (Sigma.desc fun n => (c n.down).app y) b ∈ distTriang D) (e : ∀ n, F n ≅ E n)
    (he : ∀ n y, t n y ≫ (e (n + 1)).hom.app y = (e n).hom.app y ≫ s n y) (i : R ≅ S) :
    ∃ c : ∀ n, F n ⟶ S, (∀ n y, t n y ≫ (c (n + 1)).app y = (c n).app y) ∧
      ∀ y, ∃ b, Triangle.mk (telescopeMap.{u} (fun n => (F n).obj y) fun n => t n y)
        (Sigma.desc fun n => (c n.down).app y) b ∈ distTriang D := by
  refine ⟨fun n => (e n).hom ≫ c n ≫ i.hom, fun n y => ?_, fun y => ?_⟩
  · simp [reassoc_of% he, reassoc_of% hc]
  · obtain ⟨b, h⟩ := h y
    obtain ⟨b', h'⟩ := exists_telescope_of_iso h (fun n => (e n).app y) (fun n => he n y) (i.app y)
    refine ⟨b', ?_⟩
    convert h' using 4 with n
    simp

end Natural

end MainEquivalence
