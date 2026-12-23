/-
The kernel of a diagram without ends and the bracket of its code, for any weights.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Kh.Assembly
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelAmbient.Cohomology
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelCut.DotExchange
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelModels.HasModels
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelModels.PureRuns
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelTransform.Layers

/-!
# The bracket of a diagram without ends, for any weights of the two blocks

The cube of the layers, the dots and their exchanges do not see the weights `w` of the first
vectors of the two blocks: two choices differ by a torus that commutes with `z`.  So for every `w`
the cohomology of the kernel of a diagram without ends is the shifted bracket of its code.

## Main results

* `FurtherProofs.KernelWeights.nonempty_bigradedCohomology_unorientedKernel`
* `FurtherProofs.KernelWeights.nonempty_bigradedCohomology_tangleKernel`
-/

open KernelCalculus

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram Diagram Diagram.Sliced FoamCat

open CautisKamnitzer StateLayers KhovanovStudies.KernelModels KhovanovB

open Function (update)

namespace FurtherProofs.KernelWeights

variable (w : Fin 2 → ℤ)

/-- **The unoriented kernel of a diagram without ends computes the bracket of its code**, for any
weights of the two blocks. -/
theorem nonempty_bigradedCohomology_unorientedKernel (D : CautisKamnitzer.TangleDiagram [] [])
    (N : ℕ) (hN : D.width ≤ N) (i j : ℤ) :
    Nonempty (bigradedCohomology w (unorientedKernel w D N (Nat.zero_le N) (Nat.zero_le N)) i j
      ≃ₗ[ℂ] bracketHomology ℂ (toPD D.toSliced) (i - j) (-j)) := by
  -- the ambient space of one more dimension
  have hD : D.width < N + 1 := Nat.lt_succ_of_le hN
  have h₀ : 0 < N + 1 := N.succ_pos
  have hlift : KhovanovStudies.KernelShift.LiftsExchange w (N + 1) := fun _ _ _ _ _ _ _ hP _ hA =>
    KhovanovStudies.KernelCut.exchangesDots_of_isKernelLift hP hA
  have hE : HasDotExchanges w (N + 1) := KhovanovStudies.KernelShift.hasDotExchanges_of_lifts hlift
  obtain ⟨δ, hδ⟩ := exists_hasCrossingCones w (N + 1)
  let F := layerFunctors w h₀
  let X := pointRow w (N + 1)
  have hX : F.IsModel (pointBase w h₀) 0 X :=
    .base ⟨0, 0, ⟨((shiftTwistZeroIso _).app _).symm⟩⟩ ⟨Iso.refl _⟩
  have hP := fun st : (toPD D.toSliced).State =>
    stateDegreePart_properties (X := X) h₀ hD (Iso.refl _) st
  -- the complex of the edges
  have hst : ∀ σ : (toPD D.toSliced).State, stateWord D.1 (stateBit σ) =
      stateWord D.1 (bit fun c => σ (Fin.cast (numCrossings_toPD D).symm c)) := fun σ =>
    stateWord_congr D.1 fun k hk => by simp [bit, stateBit, hk, numCrossings_toPD D]
  obtain ⟨B, ⟨T⟩, ⟨v⟩⟩ :=
    (KhovanovStudies.KernelTransform.built_unorientedKernel h₀ hδ D hD).congr h₀ (numCrossings_toPD D)
    (word' := fun σ : (toPD D.toSliced).State => stateWord D.1 (stateBit σ)) hst h₀
  rcases lt_or_ge i j with hij | hij
  · -- below the diagonal the kernel has nothing, as the runs are pure
    have := subsingleton_bracketHomology_of_neg (toPD D.toSliced) (j := -j)
      (show i - j < 0 by omega)
    obtain ⟨p⟩ := nonempty_pointPiece_transform w
      (unorientedKernel w D (N + 1) (Nat.zero_le _) (Nat.zero_le _)) i j
    obtain ⟨t⟩ :=
      KhovanovStudies.KernelAmbient.nonempty_bigradedCohomology_unorientedKernel_ambient w D N.le_succ
        hN i j
    have hz := isZero_pointPiece_of_lt h₀ T (fun σ => (hP σ).2.1) (-j) i (by omega)
    rw [neg_neg] at hz
    have := ModuleCat.subsingleton_of_isZero (hz.of_iso ((pointPiece w (N + 1) i j).mapIso v).symm)
    have := (t.trans p.symm).toEquiv.subsingleton
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = i - j := ⟨(i - j).toNat, by omega⟩
  obtain ⟨d, hsupp, hedge, hsq, hC⟩ := exists_edgeComplex h₀ T fun σ => (hP σ).2.1
  obtain ⟨Cx, iso, hiso, hhom⟩ := hC (-j)
  have hd : ∀ st c, st c = false → ∃ (A B : List LayerStep) (k i : ℕ) (b : Bool)
      (hW : stateWord D.1 (stateBit st) = A ++ .inr ((b, false), i) :: B)
      (hW' : stateWord D.1 (stateBit (update st c true)) = A ++ .inr ((!b, true), i) :: B)
      (hA : lastRow afterLayer A 0 = k) (r : ℂˣ),
      d st (update st c true) =
        (r : ℂ) • StepFunctors.liftMap (layerEdge δ h₀ B k i b) A hW hW' hA X := by
    intro st c hc
    obtain ⟨r, f, hf, hd⟩ := hedge st _ ⟨c, hc, rfl⟩
    obtain ⟨A, R, k, i, b, hs, hs', hA, hl⟩ := exists_liftMap_eq_edgeValue h₀ _ _ hf
    exact ⟨A, R, k, i, b, hs, hs', hA, r, hd.trans (congrArg ((r : ℂ) • ·) hl.symm)⟩
  have hkeep : ∀ st st' k, ∀ u ∈ stateDegreePart w h₀ D X st k,
      d st st' u ∈ stateDegreePart w h₀ D X st' k := by
    intro st st' k u hu
    by_cases h : ∃ c, st c = false ∧ st' = update st c true
    · obtain ⟨c, hc, rfl⟩ := h
      obtain ⟨A, R, k', i', b, hs, hs', hA, r, hd⟩ := hd st c hc
      rw [hd]
      exact Submodule.smul_mem _ _
        (liftMap_layerEdge_mem_stateDegreePart δ h₀ hs hs' hA k u hu)
    · have h0 : d st st' = 0 := by_contra fun h' => h (hsupp st st' h')
      rw [h0, LinearMap.zero_apply]
      exact zero_mem _
  -- marked spaces
  obtain ⟨y, b, hact, hb, hmark, hne⟩ :=
    exists_marking_of_layerEdges (layerFunctors_isCompatible w h₀)
      (KhovanovStudies.KernelModels.layerFunctors_hasModels h₀ hE hlift)
      (layerFunctors_hasRelations h₀ hE) hX
      (stateDegreePart w h₀ D X) (fun st => (hP st).1) (fun st => (hP st).2.1)
      (fun st k => ((hP st).2.2 k).1) (fun st k => ((hP st).2.2 k).2)
      (fun st g _ k u hu => endDot_mem_stateDegreePart h₀ st _ k u hu)
      (fun st => finrank_stateSpace (X := X) h₀ hD (Iso.refl _) st)
      (isLayerEdges_layerEdge δ h₀ hδ hE hlift)
      (fun h => isBoundedCoherent_of_isModel w h₀ hX h.down) d hd
  obtain ⟨f⟩ := nonempty_homology_linearEquiv_bracketHomology_of_maps (-j) y b hact
    (stateDegreePart w h₀ D X) (fun st => (hP st).1) hb d hsupp hkeep hmark hne hsq Cx iso hiso a
  -- back to the kernel
  obtain ⟨g⟩ := hhom a i (by omega)
  rw [neg_neg] at g
  obtain ⟨p⟩ := nonempty_pointPiece_transform w
    (unorientedKernel w D (N + 1) (Nat.zero_le _) (Nat.zero_le _)) i j
  obtain ⟨t⟩ :=
    KhovanovStudies.KernelAmbient.nonempty_bigradedCohomology_unorientedKernel_ambient w D N.le_succ
      hN i j
  have e : bigradedCohomology w (unorientedKernel w D N (Nat.zero_le N) (Nat.zero_le N)) i j
      ≃ₗ[ℂ] bracketHomology ℂ (toPD D.toSliced) (a : ℤ) (-j) :=
    t.trans ((p.symm ≪≫ₗ ((pointPiece w (N + 1) i j).mapIso v).toLinearEquiv.symm ≪≫ₗ
      g).trans f)
  rw [ha] at e
  exact ⟨e⟩

/-- **The kernel of a diagram without ends computes the shifted bracket of its code**, for any
weights of the two blocks. -/
theorem nonempty_bigradedCohomology_tangleKernel (D : CautisKamnitzer.TangleDiagram [] [])
    (N : ℕ) (hN : D.width ≤ N) (i j : ℤ) :
    Nonempty (bigradedCohomology w (tangleKernel w D N (Nat.zero_le N) (Nat.zero_le N)) i j
      ≃ₗ[ℂ] shiftedBracket D i j) := by
  obtain ⟨e⟩ := nonempty_tangleKernel_iso_shiftTwist w D (Nat.zero_le N) (Nat.zero_le N)
  set s := (numPositive D : ℤ) - numNegative D
  set t := 2 * (numNegative D : ℤ) - numPositive D
  obtain ⟨f⟩ := nonempty_bigradedCohomology_shiftTwist w
    (unorientedKernel w D N (Nat.zero_le N) (Nat.zero_le N)) s t i j
  obtain ⟨g⟩ := nonempty_bigradedCohomology_unorientedKernel w D N hN (i + s) (j - t)
  have g' : bigradedCohomology w
      ((shiftTwist _ s t).obj (unorientedKernel w D N (Nat.zero_le N) (Nat.zero_le N))) i j
        ≃ₗ[ℂ] _ := f.trans g
  rw [show i + s - (j - t) = i - j + numNegative D by simp only [s, t]; ring,
    show -(j - t) = -j - numPositive D + 2 * numNegative D by simp only [t]; ring] at g'
  exact ⟨(((evaluation _ _).obj (weightSite w N j)).mapIso
      ((ObjectProperty.ι _).mapIso
        ((DerivedCategory.homologyFunctor _ i).mapIso e))).toLinearEquiv.trans g'⟩

end FurtherProofs.KernelWeights

end
