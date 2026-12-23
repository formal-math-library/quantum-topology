import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.EquivalenceSpan
import Canon.Lemmas.InfinityCat.FibrewiseEquivalenceSections
import Canon.Lemmas.InfinityCat.MarkedDescent.BaseChange
import Canon.Lemmas.InfinityCat.MarkedDescent.InvertibleSections

/-!
# Fibrewise equivalences over a map of bases, on coCartesian sections

A map of coCartesian fibrations over a map of their bases that keeps coCartesian edges and is an
equivalence on the fibres acts on the coCartesian sections over any map to the base by an
equivalence.

See more: Lurie, *Higher topos theory*, Corollary 3.3.1.2 and Proposition 3.3.1.5.

## Main results

* `SatakeTheory.isEquivalence_sectionsOver_map`: over one base.
* `SatakeTheory.isEquivalence_sectionsOver_map_over`: over a map of bases.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.MarkedPair

namespace SatakeTheory

variable {X Y B K : SSet.{u}} {F : X ⟶ Y} {q : Y ⟶ B} {v : K ⟶ B}

/-- **Fibrewise equivalences** act on coCartesian sections by equivalences. -/
theorem isEquivalence_sectionsOver_map [Quasicategory B] (hq : IsCoCartesianFibration q)
    (hp : IsCoCartesianFibration (F ≫ q))
    (hF : ∀ e, IsCoCartesianEdge (F ≫ q) e → IsCoCartesianEdge q (F.app _ e))
    (hfib : ∀ s, IsEquivalence (fibreMap F (rfl : F ≫ q = F ≫ q) s))
    {Φ : sectionsOver (F ≫ q) v ⟶ sectionsOver q v}
    (hΦ : K ◁ Φ ≫ familyOver q v = familyOver (F ≫ q) v ≫ F) : IsEquivalence Φ := by
  have := HomInitial.quasicategory_point.{u}
  let t : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let g : K ⊗ (Δ[0] : SSet.{u}) ⟶ B := fst K Δ[0] ≫ v
  obtain ⟨Ψ, hΨ⟩ := exists_coCartesianSections_map (g := g) hF
  have hE := isEquivalence_coCartesianSections_map hq hp hF hfib hΨ
  have := isIso_fibre_ι_point (coCartesianSectionsProj q g) t
  have := isIso_fibre_ι_point (coCartesianSectionsProj (F ≫ q) g) t
  have := quasicategory_sectionsOver hp.1 v
  have := quasicategory_sectionsOver hq.1 v
  have e : Φ ≫ (sectionsAt q g t).ι = (sectionsAt (F ≫ q) g t).ι ≫ Ψ := by
    have e₁ : MonoidalClosed.uncurry ((Φ ≫ (sectionsAt q g t).ι) ≫
        (coCartesianSections q g).ι ≫ fst _ _) = K ◁ Φ ≫ familyOver q v := by
      rw [Category.assoc, MonoidalClosed.uncurry_natural_left]
    have e₂ : MonoidalClosed.uncurry (((sectionsAt (F ≫ q) g t).ι ≫ Ψ) ≫
        (coCartesianSections q g).ι ≫ fst _ _) = familyOver (F ≫ q) v ≫ F := by
      rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, reassoc_of% hΨ, whiskerRight_fst]
      simp only [Category.assoc]
      rfl
    exact coCartesianSections_hom_ext (e₁.trans (hΦ.trans e₂.symm))
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h := (isEquivalence_of_isIso (sectionsAt (F ≫ q) g t).ι).comp hE
  rw [← e] at h
  exact .of_comp_right (isEquivalence_of_isIso (sectionsAt q g t).ι) h

/-- **Fibrewise equivalences over a map of bases** act on coCartesian sections by equivalences. -/
theorem isEquivalence_sectionsOver_map_over {R M S T : SSet.{u}} [Quasicategory S] [Quasicategory T]
    {p : R ⟶ S} {m : M ⟶ T} {t : S ⟶ T} (hp : IsCoCartesianFibration p)
    (hm : IsCoCartesianFibration m) {f : R ⟶ M} (hf : f ≫ m = p ≫ t)
    (hfc : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge m (f.app _ e))
    (hfib : ∀ s, ∃ φ : (fibre p s : SSet.{u}) ⟶ (fibre m (t.app _ s) : SSet.{u}),
      IsEquivalence φ ∧ φ ≫ (fibre m _).ι = (fibre p s).ι ≫ f) {v : K ⟶ S}
    {w : K ⟶ T} (hw : v ≫ t = w) {Φ : sectionsOver p v ⟶ sectionsOver m w}
    (hΦ : K ◁ Φ ≫ familyOver m w = familyOver p v ≫ f) : IsEquivalence Φ := by
  subst hw
  have sq := IsPullback.of_hasPullback m t
  obtain ⟨F, rfl, rfl⟩ : ∃ F : R ⟶ pullback m t,
      F ≫ pullback.fst _ _ = f ∧ F ≫ pullback.snd _ _ = p :=
    ⟨_, pullback.lift_fst _ _ hf, pullback.lift_snd _ _ hf⟩
  have hq := hm.of_isPullback sq
  obtain ⟨ψ, hψ, hψf⟩ := exists_isIso_sectionsOver_of_isPullback sq hm v
  have := hq.1
  have := quasicategory_sectionsOver hp.1 v
  have := quasicategory_sectionsOver hq.1 v
  have h : IsEquivalence (Φ ≫ inv ψ) := by
    refine isEquivalence_sectionsOver_map hq hp (fun e he => ?_) (fun s => ?_) ?_
    · exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hm sq _).1 (hfc e he)
    · obtain ⟨φ, hφ, hφf⟩ := hfib s
      obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sq (s := s) rfl
      have := quasicategory_fibre (pullback.snd m t) s
      have := hp.1
      have := quasicategory_fibre (F ≫ pullback.snd m t) s
      have h : fibreMap F (rfl : F ≫ pullback.snd m t = _) s ≫ e.hom = φ := by
        rw [← cancel_mono (fibre m _).ι, Category.assoc, he, hφf]
        exact (Category.assoc _ _ _).symm
      exact .of_comp_right (isEquivalence_of_isIso e.hom) (h ▸ hφ)
    · refine sq.hom_ext ?_ ?_
      · rw [Category.assoc, ← hψf, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc,
          IsIso.inv_hom_id, Category.comp_id]
        exact hΦ.trans (Category.assoc _ _ _).symm
      · rw [Category.assoc, Category.assoc, sectionFamily_comp, sectionFamily_comp,
          whiskerLeft_fst_assoc]
  have h' := h.comp (isEquivalence_of_isIso ψ)
  rwa [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at h'

end SatakeTheory
