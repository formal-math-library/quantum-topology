import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageProductPostcomp
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.SpanComparison
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.TuplePairing

/-!
# Complete spans pair along every splitting

The product of two complete spans compares with any complete span at the whole colour, so the
latter receives a Deligne product from the two that respects pure cells.

See more: Deligne, *Catégories tannakiennes*, Proposition 5.13; Douglas, Schommer-Pries, Snyder,
*Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory

namespace Canon

universe w

variable {k : Type w} [Field k] [PerfectField k] {m : ℕ} {P : Type} [Preorder P]
  {B : Fin m → Collage k P} {T U W : Fin m → Bool}

namespace CollageSpan

/-- Complete spans at the parts and at the whole of a splitting have a pairing. -/
theorem exists_pairing {X : CollageSpan B T} {Y : CollageSpan B U} {Z : CollageSpan B W}
    (d : IsColourSum T U W) (hX : X.IsComplete) (hY : Y.IsComplete) (hZ : Z.IsComplete) :
    Nonempty (Pairing d X Y Z) := by
  obtain ⟨C, Φ, hC, hD, hΦ⟩ := exists_collageProduct X.isMoritaDiagram Y.isMoritaDiagram
  obtain ⟨c⟩ := nonempty_comparison (isComplete_prod d Φ hC hΦ hX hY hD) hZ
  refine ⟨{
    prod := Φ.postcomp c.hom
    isDeligneProduct := fun i j h ↦ Φ.isDeligneProduct_postcomp c.hom (hD i j h)
      (c.isEquivalence i j h)
    ν := c.ψ
    ν_naturality := fun {i j} h {x y} f ↦ ?_
    ν_comp := fun {i j l} h h' x y ↦ ?_
    ν_unit := fun i ↦ ?_ }⟩
  · exact (congrArg (· ≫ _) (Φ.bimap_whiskeringRight c.hom h _ _)).trans (c.ψ_naturality h f)
  · refine Eq.trans ?_ (c.ψ_comp h h' x y)
    change (_ ≫ (c.hom.app i l (h.trans h')).map _) ≫
        bimap (Φ.functor i l _ ⋙ (Functor.whiskeringRight _ _ _).obj (c.hom.app i l _)) _ _ ≫ _ =
      _ ≫ (c.hom.app i l (h.trans h')).map (_ ≫ Φ.map (h.trans h') _ _) ≫ _
    refine (congrArg (fun t ↦ _ ≫ t ≫ _) (Φ.bimap_whiskeringRight c.hom _ _ _)).trans ?_
    exact (Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Functor.map_comp_assoc _ _ _ _).symm)
  · refine Eq.trans ?_ (c.ψ_unit i)
    change (_ ≫ (c.hom.app i i le_rfl).map _) ≫
        bimap (Φ.functor i i _ ⋙ (Functor.whiskeringRight _ _ _).obj (c.hom.app i i _)) _ _ ≫ _ =
      _ ≫ (c.hom.app i i le_rfl).map (_ ≫ Φ.map le_rfl _ _) ≫ _
    refine (congrArg (fun t ↦ _ ≫ t ≫ _) (Φ.bimap_whiskeringRight c.hom _ _ _)).trans ?_
    exact (Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Functor.map_comp_assoc _ _ _ _).symm)

end CollageSpan

end Canon

end
