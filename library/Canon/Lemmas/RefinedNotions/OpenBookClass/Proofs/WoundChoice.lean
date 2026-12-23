/-
One choice of paths and of a family over the triangle for the wound triple of a winding frame.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.WoundTopGenerator
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Proofs.FallRigid

/-!
# A common choice for the wound triple

The wound triple of a winding frame consists of the lower circles, the wound family and the cores.
Let two regular paths for the lower circles with the two other families be near the complex
structure.  Then some path for the wound family and the cores has the distinguished point as a top
generator over the integers, and some regular family over the triangle of the three paths has one
triangle at the falling longitude.  Both may be chosen from given generic sets.

## Main result

* `RefinedNotions.OpenBookClass.exists_nhds_choice`
-/

open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery
  FloerAnalysis.Surgery.WindingFrame FloerAnalysis.Orientation FloerAnalysis.Degeneration
  Supplements.ContactIndependence FurtherProofs.ContactClass FurtherProofs.FloerNaturality
open FurtherTheory.FloerNaturality (holdsForGenericTriangleFamily_and)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace RefinedNotions.OpenBookClass

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [Nonempty S] {d : ℕ} {F : WindingFrame S d} {n : ℕ}
  {hw : F.bumpPoint n 1 ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core}

/-- **One choice for the wound triple.**  Let `J₀` and `J` be regular paths near the complex
structure, and let `Q` hold for generic families over the triangle, for a generic path of the wound
family and the cores and its top generators.  Then there are such a path `J₂`, with the
distinguished point as a top generator over the integers, and a regular family with `Q` over the
triangle of the three paths that has one triangle at the falling longitude. -/
theorem exists_nhds_choice (hn : 3 ≤ n)
    (hadm : IsAdmissibleDiagram univ F.lower F.core {F.bumpPoint n 1})
    (Δ : MultiAnalyticData (F.bumpTriple n hw)) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)),
      ∀ J₀ J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
      Δ.IsRegularPath 3 0 1 (by decide) J₀ → Δ.IsRegularPath 3 0 2 (by decide) J → J₀ ∈ O → J ∈ O →
      ∀ {Q : ((F.bumpTriple n hw).Generator 1 2 × ↥(Iic (0 : ℤ)) →₀ ZMod 2) →
        (F.bumpTriple n hw).FamilyOn → Prop},
      ((Δ.pairData 1 2 (by decide)).HoldsForGenericPath fun J₂ =>
        (∃ θ, IsTopGenerator (range ∘ (F.bumpTriple n hw).curve 1)
          (range ∘ (F.bumpTriple n hw).curve 2) (F.bumpPoint n 1) J₂ θ) ∧
        ∀ θ, IsTopGenerator (range ∘ (F.bumpTriple n hw).curve 1)
            (range ∘ (F.bumpTriple n hw).curve 2) (F.bumpPoint n 1) J₂ θ →
          HoldsForGenericTriangleFamily (range ∘ (F.bumpTriple n hw).curve 0)
            (range ∘ (F.bumpTriple n hw).curve 1) (range ∘ (F.bumpTriple n hw).curve 2) Δ.marked
            Δ.nearDiagonal Δ.metric J₀ J₂ J (Q θ)) →
      ∃ (J₂ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
        (o₂ : TamedOrientations ((F.bumpTriple n hw).pair 1 2 (by decide)))
        (L : (F.bumpTriple n hw).FamilyOn),
        Δ.IsRegularPath 3 1 2 (by decide) J₂ ∧
        IsSignedTop (j := 1) (l := 2) Δ (by decide) (0 : Fin 1) J₂
          ⟨F.woundTheta (bumpShift n), F.woundTheta_mem _⟩ o₂ ∧
        Δ.IsRegularFamily 3 (trianglePaths (0 : Fin 3) 2 J₀ J₂ J) 0 1 2 L ∧ F.HasOneFall hw L ∧
        Q (Finsupp.single (⟨F.woundTheta (bumpShift n), F.woundTheta_mem _⟩,
          ⟨0, mem_Iic.2 le_rfl⟩) 1) L := by
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have : CompactSpace (F.bumpTriple n hw).Surface := (F.bumpTriple n hw).isOfType.compactSpace
  obtain ⟨ht, -⟩ := bumpPoint_height (n := n) (j := 1) (by omega)
  have hb : F.bumpPoint n 1 ∈ F.band F.μ '' {p | |p.2| < 1} :=
    ⟨(F.s₀, _), abs_lt.2 ⟨lt_of_le_of_lt (by norm_num) ht.1, ht.2.trans_le (by norm_num)⟩, rfl⟩
  have hA := F.isAdmissible_bump (hw := hw) one_pos (by omega) hadm
  obtain ⟨V, hV, htop⟩ := exists_nhds_isIntegralTopGenerator (n := n) (hw := hw) hb hA Δ
  obtain ⟨O, hO, hfall⟩ := F.exists_nhds_hasOneFall_bump one_pos (by omega) hadm Δ
  refine ⟨O, hO, fun J₀ J h₀ h hJ₀ hJ Q hQ => ?_⟩
  obtain ⟨J₂, hJ₂, -, ⟨⟨-, hQ⟩, hθ⟩, h₂⟩ :=
    (Δ.pairData 1 2 h12).exists_generic_near_complexStructure ((hQ.and_of_compactSpace
      (holdsForGenericPath_isTopGenerator_iff hb hA Δ)).and_of_compactSpace htop)
        (Filter.inter_mem hV hO)
  obtain ⟨hreg, o₂, ho₂⟩ := h₂ hJ₂.1
  obtain ⟨L, ⟨hL, hQL⟩, hL'⟩ := hfall J₀ hJ₀ J₂ hJ₂.2 J hJ h₀.path hreg.path h.path _
    (holdsForGenericTriangleFamily_and (Δ.exists_isNearlySymmetric.imp fun _ h => h 0 1)
      (Δ.exists_isNearlySymmetric.imp fun _ h => h 1 2)
      (holdsForGenericTriangleFamily_isRegularFamily (p := 3) (J := trianglePaths
        (D := F.bumpTriple n hw) 0 2 J₀ J₂ J) h01 h12 h02 (by norm_num) ENNReal.ofNat_ne_top h₀.path
        hreg.path h.path) (hQ _ ((hθ _).2 rfl)))
  exact ⟨J₂, o₂, L, hreg, ho₂, hL, hL', hQL⟩

end RefinedNotions.OpenBookClass

end
