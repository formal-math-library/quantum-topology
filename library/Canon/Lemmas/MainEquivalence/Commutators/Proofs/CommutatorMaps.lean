import Canon.Lemmas.MainEquivalence.Commutators.Proofs.TripleMaps

/-!
# Commutators and maps of sheaves

Commutators of maps of colours of sheaves with a sheaf `V` are compatible with maps of sheaves on
either side, and do not change when `V` is replaced by an isomorphic sheaf.

## Main results

* `SatakeTheory.MainEquivalence.IsCommutator.comp_map`,
  `SatakeTheory.MainEquivalence.IsCommutator.map_comp`: composites with maps of sheaves.
* `SatakeTheory.MainEquivalence.IsCommutator.of_iso`: isomorphic sheaves.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement InfinityCat InfinityCat.Operators
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor FactorisationOperad
open CategoryTheory.Functor (BaseChange)
open CategoryTheory.Functor.LaxMonoidal
open LanglandsTheory.RanTuples (Labels wholeObj)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)
open FactorisationColour (whole)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {r s n : ℕ} {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} {R : SheafReading hm X W P O}
  {𝒳 : Type*} [Category* 𝒳] {Q : 𝒳 ⥤ FactorisationOperad.{u + 1}} {Φ : 𝒴 ⥤ 𝒳}
  {hΦ : KeepsOperations P Q Φ}
  {A A' A'' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))}
  {V V' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s))}
  {φ : Fin (r + 1) → Fin (n + 1)} {ψ : Fin (s + 1) → Fin (n + 1)}
  {h : AreJointlySurjective φ ψ} [Preadditive (Q.Fiber (wholeObj.{u} n))]
  {κ : (colourImage R hΦ r).obj A ⟶ (colourImage R hΦ r).obj A'}
  {d : (sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A ⟶
    (sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A'}

/-- The commutator of a map followed by a map of sheaves. -/
theorem IsCommutator.comp_map (hP : HasTuples P) (hd : IsCommutator hΦ V h κ d) (a : A' ⟶ A'') :
    IsCommutator hΦ V h (κ ≫ (colourImage R hΦ r).map a)
      (d ≫ (sheafRelabel ψ).obj V ◁ (sheafRelabel φ).map a) := by
  obtain ⟨E, E', f, g, hf, hg, e⟩ := hd
  obtain ⟨E''⟩ := SheafPair.nonempty R hP A'' V
  refine ⟨E, E'', _, _, hf.comp (E'.isMap_image hΦ hP h _ E'' a),
    hg.comp (E'.isMap_image hΦ hP h _ E'' a), ?_⟩
  rw [CategoryTheory.Functor.map_comp, e, Preadditive.sub_comp]
  rfl

/-- The commutator of a map after a map of sheaves. -/
theorem IsCommutator.map_comp (hP : HasTuples P) (hd : IsCommutator hΦ V h κ d) (a : A'' ⟶ A) :
    IsCommutator hΦ V h ((colourImage R hΦ r).map a ≫ κ)
      ((sheafRelabel ψ).obj V ◁ (sheafRelabel φ).map a ≫ d) := by
  obtain ⟨E, E', f, g, hf, hg, e⟩ := hd
  obtain ⟨E''⟩ := SheafPair.nonempty R hP A'' V
  refine ⟨E'', E', _, _, (E''.isMap_image hΦ hP h _ E a).comp hf,
    (E''.isMap_image hΦ hP h _ E a).comp hg, ?_⟩
  rw [CategoryTheory.Functor.map_comp, e, Preadditive.comp_sub]
  rfl

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] [Preadditive (Q.Fiber (wholeObj.{u} n))] in
private theorem comp_comp_eq {a a' a₁ a₁' c c' c₁ c₁' : 𝒴} {u : a₁ ⟶ a} {v : a' ⟶ a₁'}
    {τ : Φ.obj a ⟶ Φ.obj a'} {p : a ⟶ c} {p' : a' ⟶ c'} {p₁ : a₁ ⟶ c₁} {p₁' : a₁' ⟶ c₁'}
    {i : c₁ ⟶ c} {i' : c' ⟶ c₁'} {w : Φ.obj c ⟶ Φ.obj c'} {w' : Φ.obj c₁ ⟶ Φ.obj c₁'}
    (H : τ ≫ Φ.map p' = Φ.map p ≫ w) (h : u ≫ p = p₁ ≫ i) (h' : v ≫ p₁' = p' ≫ i')
    (hw : Φ.map i ≫ w ≫ Φ.map i' = w') :
    (Φ.map u ≫ τ ≫ Φ.map v) ≫ Φ.map p₁' = Φ.map p₁ ≫ w' := by
  rw [Category.assoc, Category.assoc, ← Φ.map_comp, h', Φ.map_comp, reassoc_of% H,
    ← Φ.map_comp_assoc, h, Φ.map_comp_assoc, hw]

omit [Preadditive (Q.Fiber (wholeObj.{u} n))] in
/-- Maps of joins with an isomorphic sheaf. -/
theorem SheafPair.isMap_image_of_iso (hP : HasTuples P) {E : SheafPair R A V}
    {E' : SheafPair R A' V} {o : Equiv.Perm (Fin 2)} {f}
    (hf : (E.image hΦ h o).IsMap (E'.image hΦ h o) κ f) (E₁ : SheafPair R A V')
    (E₁' : SheafPair R A' V') (i : V ≅ V') : (E₁.image hΦ h o).IsMap (E₁'.image hΦ h o) κ
      ((colourImage R hΦ n).map ((sheafRelabel ψ).map i.inv ▷ (sheafRelabel φ).obj A) ≫ f ≫
        (colourImage R hΦ n).map ((sheafRelabel ψ).map i.hom ▷ (sheafRelabel φ).obj A')) := by
  obtain ⟨u, hu, h₁, h₂, h₃⟩ := E₁.exists_map hP E (𝟙 A) i.inv
  obtain ⟨v, hv, h₁', h₂', h₃'⟩ := E'.exists_map hP E₁' (𝟙 A') i.hom
  obtain ⟨τ, ⟨hτ, e₁, e₂⟩, e⟩ := hf
  refine ⟨Φ.map u ≫ τ ≫ Φ.map v, ⟨isHomLift_comp (hΦ.isHomLift hu) (isHomLift_comp hτ
    (hΦ.isHomLift hv) (Category.comp_id _).symm) (Category.comp_id _).symm, ?_, fun b hb => ?_⟩, ?_⟩
  · refine comp_comp_eq e₁ h₁ h₁' ?_
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).trans (Category.comp_id _)
  · match b, hb with
    | 0, hb => exact absurd rfl hb
    | 1, hb =>
      refine (comp_comp_eq ((e₂ (1 : Fin 2) hb).trans (Category.comp_id _).symm) h₂ h₂' ?_).trans
        (Category.comp_id _)
      rw [Category.id_comp, ← Φ.map_comp, ← (R.colour s).map_comp, i.inv_hom_id,
        (R.colour s).map_id, Φ.map_id]
  · refine (comp_comp_eq (i := (R.colour n).map ((sheafRelabel ψ).map i.inv ▷ _))
      (i' := (R.colour n).map ((sheafRelabel ψ).map i.hom ▷ _)) e.symm
      ((h₃ h o).trans (congrArg (_ ≫ (R.colour n).map ·) ?_))
      ((h₃' h o).trans (congrArg (_ ≫ (R.colour n).map ·) ?_)) ?_).symm
    · exact (congrArg (_ ⊗ₘ ·) ((sheafRelabel φ).map_id A)).trans (tensorHom_id _ _)
    · exact (congrArg (_ ⊗ₘ ·) ((sheafRelabel φ).map_id A')).trans (tensorHom_id _ _)
    · rfl

/-- **Commutators** with isomorphic sheaves. -/
theorem IsCommutator.of_iso (hP : HasTuples P) (hd : IsCommutator hΦ V h κ d) (i : V ≅ V')
    {d' : (sheafRelabel ψ).obj V' ⊗ (sheafRelabel φ).obj A ⟶
      (sheafRelabel ψ).obj V' ⊗ (sheafRelabel φ).obj A'}
    (e : (sheafRelabel ψ).map i.hom ▷ (sheafRelabel φ).obj A ≫ d' =
      d ≫ (sheafRelabel ψ).map i.hom ▷ (sheafRelabel φ).obj A') :
    IsCommutator hΦ V' h κ d' := by
  obtain ⟨E, E', f, g, hf, hg, e'⟩ := hd
  obtain ⟨E₁⟩ := SheafPair.nonempty R hP A V'
  obtain ⟨E₁'⟩ := SheafPair.nonempty R hP A' V'
  refine ⟨E₁, E₁', _, _, SheafPair.isMap_image_of_iso hP hf E₁ E₁' i,
    SheafPair.isMap_image_of_iso hP hg E₁ E₁' i, ?_⟩
  have h : d' = (sheafRelabel ψ).map i.inv ▷ (sheafRelabel φ).obj A ≫ d ≫
      (sheafRelabel ψ).map i.hom ▷ (sheafRelabel φ).obj A' := by
    rw [← e, ← comp_whiskerRight_assoc, ← (sheafRelabel ψ).map_comp, i.inv_hom_id,
      (sheafRelabel ψ).map_id, id_whiskerRight, Category.id_comp]
  rw [h, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, e', Preadditive.sub_comp,
    Preadditive.comp_sub]
  rfl

end SatakeTheory.MainEquivalence
