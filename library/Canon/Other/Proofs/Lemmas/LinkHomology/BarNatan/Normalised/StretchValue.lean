import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.Lawful
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.Multiplies
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.NonzeroValues

/-!
# Normalised values of stretches of one sort

Over a stretch of time of a fine surface during which all elementary columns begin with arcs
alone over their discs a normalised value is the normalised class of a map with a value other than
zero that forces the colouring at its source; over one during which they all end so, of one that
forces it at its target.

## Main results

* `LinkCobordism.HasValueWithin.exists_sourceForced`,
  `LinkCobordism.HasValueWithin.exists_targetForced`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

open CategoryTheory BarNatan LinkHomology VirtualTangleDiagram

variable {κ : ∀ X : DrawnDiagram, PointColouring X.diagram}
  {B : ∀ X : DrawnDiagram, (ofLinkDiagram X.diagram).Layer 0}

variable {hκ : ∀ X, IsCanonicalColour X.diagram (B X).1 (κ X)} {L₀ L₁ : Link}
  {T : LinkCobordism L₀ L₁} {P : ℝ × ℝ → ℝ → ℝ → ℝ → Prop} {s t : ℝ} {X Y : DrawnDiagram}
  {ψ : (normalisedTheory (colouringCycles hκ)).obj X ⟶
    (normalisedTheory (colouringCycles hκ)).obj Y}

/-- For a property closed under composition that makes values multiply, normalised values of
columns with the property are normalised classes of formal values. -/
private theorem HasValueWithin.exists_representative
    (Q : ∀ X Y : DrawnDiagram, (drawnBracket X ⟶ drawnBracket Y) → Prop)
    (hid : ∀ X, Q X X (𝟙 _))
    (hcomp : ∀ {X Y Z f g}, Q X Y f → Q Y Z g → Q X Z (f ≫ g) ∧
      colourPairing (colouringCycles hκ X) (colouringCycles hκ Z) (f ≫ g) =
        colourPairing (colouringCycles hκ X) (colouringCycles hκ Y) f *
          colourPairing (colouringCycles hκ Y) (colouringCycles hκ Z) g)
    (hre : ∀ {X Y} {M : X.diagram.Relabelling Y.diagram}, IsRedrawing X Y M →
      ∀ {χ : drawnBracket X ⟶ drawnBracket Y}, (MovieStep.relabel M).IsFormalStepMap ℤ
        X.drawing.isPlanar_ofLinkDiagram Y.drawing.isPlanar_ofLinkDiagram χ → Q X Y χ)
    (hcol : ∀ {c : ℝ × ℝ} {r u v : ℝ} {d : ℤ}, T.IsElementaryColumn c r u v d →
      Icc u v ⊆ Icc s t → ∀ {X Y : DrawnDiagram}, T.IsSliceAt u X.link → T.IsSliceAt v Y.link →
        ∀ (K : T.ColumnCut c r u v X.drawing Y.drawing) g,
          IsDegreeGenerator (d + K.signShift) g → Q X Y (K.cut.map K.cut'
            X.drawing.isPlanar_ofLinkDiagram Y.drawing.isPlanar_ofLinkDiagram
            (slotFamily (hT := K.isPlanar) (hT' := K.isPlanar') K.discHole g)))
    (h : (normalisedTheory (colouringCycles hκ)).HasValueWithin T P s X t Y ψ) :
    ∃ f : drawnBracket X ⟶ drawnBracket Y,
      formalKhTheory.HasValueWithin T P s X t Y ((toKobUpToSign ℤ).map f) ∧
        ψ = normalised (colouringCycles hκ X) (colouringCycles hκ Y) f ∧ Q X Y f := by
  obtain ⟨_, hφ, f, hf, rfl, rfl⟩ := h.exists_related
    (Rel := fun {X Y} => IsNormalisedOf (colouringCycles hκ) Q)
    (fun X => ⟨𝟙 _, hid X, ((toKobUpToSign ℤ).map_id _).symm, (normalised_id X).symm⟩)
    (fun {X Y Z f g f' g'} hf hg => by
      obtain ⟨f₁, hf, rfl, rfl⟩ := hf
      obtain ⟨g₁, hg, rfl, rfl⟩ := hg
      exact ⟨f₁ ≫ g₁, (hcomp hf hg).1, (Functor.map_comp _ _ _).symm,
        (normalised_comp f₁ g₁ (hcomp hf hg).2).symm⟩)
    (fun hM _ ⟨χ, hχ, e⟩ => ⟨_, ⟨χ, hχ, rfl⟩, χ, hre hM hχ, rfl, e⟩)
    fun hel _ hsub _ _ hu hv K _ ⟨g, hg, e⟩ =>
      ⟨_, ⟨g, hg, rfl⟩, _, hcol hel hsub hu hv K g hg, rfl, e⟩
  exact ⟨f, hφ, rfl, hf⟩

/-- **Where all columns begin with arcs alone** values force the colouring at their source. -/
theorem HasValueWithin.exists_sourceForced (hout : IsKeptOutside κ) (hre : IsKeptByRedrawing κ)
    (hT : T.IsFine)
    (hstart : ∀ c r u v d, T.IsElementaryColumn c r u v d → Icc u v ⊆ Icc s t →
      T.IsSteadilyDescendingOver u c r 0)
    (h : (normalisedTheory (colouringCycles hκ)).HasValueWithin T P s X t Y ψ) :
    ∃ f : drawnBracket X ⟶ drawnBracket Y,
      formalKhTheory.HasValueWithin T P s X t Y ((toKobUpToSign ℤ).map f) ∧
        ψ = normalised (colouringCycles hκ X) (colouringCycles hκ Y) f ∧
          IsSourceForced (κ X) (κ Y) f ∧
            colourPairing (colouringCycles hκ X) (colouringCycles hκ Y) f ≠ 0 := by
  refine exists_representative (fun X Y f => IsSourceForced (κ X) (κ Y) f ∧
    colourPairing (colouringCycles hκ X) (colouringCycles hκ Y) f ≠ 0)
    (fun X => ⟨isSourceForced_id, by rw [colourPairing_id]; exact one_ne_zero⟩)
    (fun {X Y Z f g} hf hg => ?_)
    (fun hM _ hχ => ⟨(hM.isForced hre hχ).1, hM.colourPairing_ne_zero hre hκ hχ⟩)
    (fun {c r u v d} hel hsub {X Y} hu hv K g hg => ⟨?_, hT.colourPairing_ne_zero hκ hout hre K
        hel hu hv hg⟩) h
  · have hm := hg.1.colourPairing_comp (φ := f) (hκ X) (hκ Y) (hκ Z)
    exact ⟨⟨hf.1.comp hg.1, hm ▸ mul_ne_zero hf.2 hg.2⟩, hm⟩
  · obtain ⟨hfree, hrim⟩ := K.exists_rim_of_descending_start hel.toIsColumn hu
      (hstart _ _ _ _ _ hel hsub)
    exact K.isSourceForced hout hκ hel.toIsColumn hu hv hfree hrim g

/-- **Where all columns end with arcs alone** values force the colouring at their target. -/
theorem HasValueWithin.exists_targetForced (hout : IsKeptOutside κ) (hre : IsKeptByRedrawing κ)
    (hT : T.IsFine)
    (hend : ∀ c r u v d, T.IsElementaryColumn c r u v d → Icc u v ⊆ Icc s t →
      T.IsSteadilyDescendingOver v c r 0)
    (h : (normalisedTheory (colouringCycles hκ)).HasValueWithin T P s X t Y ψ) :
    ∃ f : drawnBracket X ⟶ drawnBracket Y,
      formalKhTheory.HasValueWithin T P s X t Y ((toKobUpToSign ℤ).map f) ∧
        ψ = normalised (colouringCycles hκ X) (colouringCycles hκ Y) f ∧
          IsTargetForced (κ X) (κ Y) f ∧
            colourPairing (colouringCycles hκ X) (colouringCycles hκ Y) f ≠ 0 := by
  refine exists_representative (fun X Y f => IsTargetForced (κ X) (κ Y) f ∧
    colourPairing (colouringCycles hκ X) (colouringCycles hκ Y) f ≠ 0)
    (fun X => ⟨isTargetForced_id, by rw [colourPairing_id]; exact one_ne_zero⟩)
    (fun {X Y Z f g} hf hg => ?_)
    (fun hM _ hχ => ⟨(hM.isForced hre hχ).2, hM.colourPairing_ne_zero hre hκ hχ⟩)
    (fun {c r u v d} hel hsub {X Y} hu hv K g hg => ⟨?_, hT.colourPairing_ne_zero hκ hout hre K
        hel hu hv hg⟩) h
  · have hm := hf.1.colourPairing_comp (ψ := g) (hκ X) (hκ Y) (hκ Z)
    exact ⟨⟨hf.1.comp hg.1, hm ▸ mul_ne_zero hf.2 hg.2⟩, hm⟩
  · obtain ⟨hfree, hrim⟩ := K.exists_rim_of_descending_end hel.toIsColumn hv
      (hend _ _ _ _ _ hel hsub)
    exact K.isTargetForced hout hκ hel.toIsColumn hu hv hfree hrim g

end Canon.LinkCobordism

end
