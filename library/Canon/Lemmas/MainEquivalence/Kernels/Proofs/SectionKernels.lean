import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.PointImages
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.ExteriorColours

/-!
# Kernels on a section of a correspondence

Let the second projection of a correspondence have a section.  If a kernel vanishes off the section,
its functor is the restriction of the product with the kernel to the section.  Where the kernel is
the unit the functor is an inverse image along the first projection.

## Main results

* `SatakeTheory.MainEquivalence.HasKernel.nonempty_iso_of_section`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsSpectral

namespace CategoryTheory.Functor

/-- Products with an object that a monoidal functor takes to the unit. -/
def tensorRightIso {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] (S : C ⥤ D) [S.Monoidal] {K : C} (i : S.obj K ≅ 𝟙_ D) :
    tensorRight K ⋙ S ≅ S :=
  NatIso.ofComponents (fun A => (Monoidal.μIso S A K).symm ≪≫ whiskerLeftIso _ i ≪≫ ρ_ _)
    fun {A B} f => by
      have h := OplaxMonoidal.δ_natural_left S f K
      have h' := rightUnitor_naturality (S.map f)
      change S.map (f ▷ K) ≫ OplaxMonoidal.δ S B K ≫ S.obj B ◁ i.hom ≫ (ρ_ _).hom =
        (OplaxMonoidal.δ S A K ≫ S.obj A ◁ i.hom ≫ (ρ_ _).hom) ≫ S.map f
      rw [Category.assoc, Category.assoc, ← h', whisker_exchange_assoc, reassoc_of% h]

/-- **Universal arrows for a functor with a retraction**, in a family. -/
theorem nonempty_iso_comp_of_retraction {A C D : Type*} [Category* A] [Category* C] [Category* D]
    {G : D ⥤ C} {S : C ⥤ D} (e : G ⋙ S ≅ 𝟭 D) {F : A ⥤ C} {Φ : A ⥤ D} {η : F ⟶ Φ ⋙ G}
    (hη : ∀ x, G.IsUniversalArrowTo (η.app x))
    (h : ∀ x W, Function.Bijective (S.map : (F.obj x ⟶ G.obj W) → _)) : Nonempty (Φ ≅ F ⋙ S) :=
  let τ : F ⋙ S ⟶ Φ := whiskerRight η S ≫ whiskerLeft Φ e.hom
  have _ (x) : IsIso (τ.app x) := (hη x).isIso_map_comp e (h x)
  have : IsIso τ := NatIso.isIso_of_isIso_app τ
  ⟨(asIso τ).symm⟩

end CategoryTheory.Functor

namespace SatakeTheory.MainEquivalence

/-- **Functors with a kernel on a section** of the correspondence are inverse images where the
kernel is the unit. -/
theorem HasKernel.nonempty_iso_of_section {k : Type u} [Field k] [CharZero k]
    {X Y H W : Prestack k} {a : H ⟶ X} {b : H ⟶ Y} {s : Y ⟶ H} {K : sheafColours H}
    {Φ : sheafColours X ⥤ sheafColours Y} (hΦ : HasKernel a b K Φ) (hs : s ≫ b = 𝟙 Y)
    (h : ∀ A B, Function.Bijective
      ((colourPullback s).map : ((colourPullback a).obj A ⊗ K ⟶ (colourPullback b).obj B) → _))
    {w : W ⟶ Y} {v : W ⟶ H} (hv : w ≫ s = v) (i : (colourPullback v).obj K ≅ 𝟙_ _) {c : W ⟶ X}
    (hc : v ≫ a = c) : Nonempty (Φ ⋙ colourPullback w ≅ colourPullback c) := by
  obtain ⟨η, hη⟩ := hΦ
  obtain ⟨e, -, -⟩ := exists_colourPullback_id hs
  obtain ⟨j⟩ := Functor.nonempty_iso_comp_of_retraction e hη h
  exact ⟨Functor.isoWhiskerRight j _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (colourPullbackIso hv) ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (colourPullback a) ((colourPullback v).tensorRightIso i) ≪≫
    colourPullbackIso hc⟩

end SatakeTheory.MainEquivalence

end
