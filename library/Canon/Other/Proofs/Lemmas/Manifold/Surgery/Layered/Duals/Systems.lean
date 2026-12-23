import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Duals.Crossings

/-!
# Systems dual to one system

Two systems dual to one system `y` differ by a word of positive twists along curves of `y` and
non-separating curves off `y`, followed by an isotopy; the word keeps every curve of `y`. One
curve after another is carried over, in the complement of the other curves of `y` and of those
already in place.

## Main results

* `Canon.CutVertex.exists_dualWord`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [ConnectedSpace F] {n : ℕ}

/-- Systems dual to one system differ by a word of positive twists along non-separating curves,
each equal to a curve of that system or off all of them, and an isotopy; the word keeps every
curve of that system. -/
theorem CutVertex.exists_dualWord (o : ManifoldOrientation (𝓡 2) F) {x x' y : CutVertex n F}
    (hx : ∀ i, (x.curve i).MeetsOnce (y.curve i))
    (hxd : ∀ i j, i ≠ j → Disjoint (x.curve i).range (y.curve j).range)
    (hx' : ∀ i, (x'.curve i).MeetsOnce (y.curve i))
    (hx'd : ∀ i j, i ≠ j → Disjoint (x'.curve i).range (y.curve j).range) :
    ∃ u : List (SignedBand F), (∀ b ∈ u, b.IsPositive o ∧ IsPreconnected b.core.rangeᶜ ∧
        ((∃ i, b.core.range = (y.curve i).range) ∨
          ∀ j, Disjoint b.core.range (y.curve j).range)) ∧
      (∀ i, TwistWord.toDiffeomorph u '' (y.curve i).range = (y.curve i).range) ∧
      (x.map (TwistWord.toDiffeomorph u)).IsNeutralStep x' := by
  suffices key : ∀ s : Finset (Fin n), ∃ u : List (SignedBand F),
      (∀ b ∈ u, b.IsPositive o ∧ IsPreconnected b.core.rangeᶜ ∧
        ((∃ i, b.core.range = (y.curve i).range) ∨
          ∀ j, Disjoint b.core.range (y.curve j).range)) ∧
      (∀ i, TwistWord.toDiffeomorph u '' (y.curve i).range = (y.curve i).range) ∧
      ∃ h, IsIsotopicToIdIn (𝓡 2) univ h ∧ (∀ i, h '' (y.curve i).range = (y.curve i).range) ∧
        ∀ i ∈ s, h '' (TwistWord.toDiffeomorph u '' (x.curve i).range) = (x'.curve i).range by
    obtain ⟨u, hu, huy, h, hh, -, him⟩ := key Finset.univ
    exact ⟨u, hu, huy, .inl ⟨h, Equiv.refl _, hh.isCompactlyIsotopicToId, fun i => by
      rw [CutVertex.range_map_curve, Equiv.refl_apply, him i (Finset.mem_univ i)]⟩⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨[], by simp, fun i => image_id _, id, .id, fun i => image_id _, by simp⟩
  | @insert i s his ih =>
    obtain ⟨u, hu, huy, h, hh, hhy, him⟩ := ih
    obtain ⟨k, rfl⟩ := hh.exists_diffeomorph
    set φ := (TwistWord.toDiffeomorph u).trans k
    have hφ : ∀ S : Set F, φ '' S = k '' (TwistWord.toDiffeomorph u '' S) := fun S => by
      rw [image_image]
      rfl
    have hφy : ∀ j, φ '' (y.curve j).range = (y.curve j).range := fun j => by
      rw [hφ, huy, hhy]
    set U : Set F := ((⋃ j ∈ {j | j ≠ i}, (y.curve j).range) ∪ ⋃ j ∈ s, (x'.curve j).range)ᶜ
    have hU : IsOpen U := ((toFinite _).isClosed_biUnion fun j _ =>
      (y.curve j).isCompact_range.isClosed).union (s.finite_toSet.isClosed_biUnion fun j _ =>
        (x'.curve j).isCompact_range.isClosed) |>.isOpen_compl
    have hsub : ∀ S : Set F, (∀ j, j ≠ i → Disjoint S (y.curve j).range) →
        (∀ j ∈ s, Disjoint S (x'.curve j).range) → S ⊆ U := fun S h₁ h₂ p hp => by
      simp only [U, mem_compl_iff, mem_union, mem_iUnion₂, not_or, not_exists]
      exact ⟨fun j hj => disjoint_left.1 (h₁ j hj) hp, fun j hj => disjoint_left.1 (h₂ j hj) hp⟩
    have hnei : ∀ j ∈ s, j ≠ i := fun j hj hji => his (hji ▸ hj)
    set a := (x.map φ).curve i
    have ha : a.range = φ '' (x.curve i).range := x.range_map_curve φ i
    have hay : a.MeetsOnce (y.curve i) := by
      refine ⟨((hx i).1.mapDiffeomorph φ).of_range_eq rfl
        (by rw [SimpleClosedCurve.range_mapDiffeomorph, hφy]), ?_⟩
      rw [ha, ← hφy, ← image_inter (f := ⇑φ) φ.injective]
      exact (ncard_image_of_injective _ φ.injective).trans (hx i).2
    obtain ⟨v, hv, g, hg, hgy, hgim⟩ := CarriedKeeping.of_meetsOnce o hU (a := a)
      (b := x'.curve i) (y := y.curve i)
      (hsub _ (fun j hj => y.isCutSystem.1 hj.symm) fun j hj => (hx'd j i (hnei j hj)).symm)
      (hsub _ (fun j hj => by
        rw [ha, ← hφy j]
        exact disjoint_image_of_injective φ.injective (hxd i j hj.symm)) fun j hj => by
        rw [ha, ← him j hj, ← hφ]
        exact disjoint_image_of_injective φ.injective (x.isCutSystem.1 (hnei j hj).symm))
      (hsub _ (fun j hj => hx'd i j hj.symm) fun j hj => x'.isCutSystem.1 (hnei j hj).symm)
      hay (hx' i)
    obtain ⟨hvfix, hvy⟩ := toDiffeomorph_keeps hv
    set T := TwistWord.toDiffeomorph v
    have hout : ∀ S : Set F, S ⊆ Uᶜ → T '' S = S ∧ g '' S = S := fun S hS =>
      ⟨(image_congr fun p hp => hvfix (hS hp)).trans (image_id' _),
        (image_congr fun p hp => hg.apply_of_notMem (hS hp)).trans (image_id' _)⟩
    have hyj : ∀ j, T '' (y.curve j).range = (y.curve j).range ∧
        g '' (y.curve j).range = (y.curve j).range := fun j => by
      rcases eq_or_ne j i with rfl | hj
      · exact ⟨hvy, hgy⟩
      · exact hout _ (fun p hp hpU => hpU (.inl (mem_biUnion hj hp)))
    refine ⟨u ++ v, fun b hb => ?_, fun j => ?_, g ∘ (T ∘ k ∘ T.symm),
      (hg.mono (subset_univ U)).comp (hh.conj T (image_univ_of_surjective T.surjective)),
      fun j => ?_, fun j hj => ?_⟩
    · rcases List.mem_append.1 hb with hb | hb
      · exact hu b hb
      · obtain ⟨hp, hns, -, -, hbU, hcore⟩ := hv b hb
        refine ⟨hp, hns, hcore.imp (fun h => ⟨i, h⟩) fun h j => ?_⟩
        rcases eq_or_ne j i with rfl | hj
        · exact h
        · exact disjoint_left.2 fun p hp hpj => hbU hp (.inl (mem_biUnion hj hpj))
    · rw [show ⇑(TwistWord.toDiffeomorph (u ++ v)) = T ∘ TwistWord.toDiffeomorph u from
        funext (TwistWord.toDiffeomorph_append u v), image_comp, huy, (hyj j).1]
    · rw [image_comp, image_comp, image_comp, image_symm_eq_of_image_eq T (hyj j).1, hhy,
        (hyj j).1, (hyj j).2]
    · have hval : (g ∘ (T ∘ k ∘ T.symm)) '' (TwistWord.toDiffeomorph (u ++ v) ''
          (x.curve j).range) = g '' (T '' (φ '' (x.curve j).range)) := by
        simp only [image_image, comp_apply, TwistWord.toDiffeomorph_append, T, φ,
          Diffeomorph.symm_apply_apply]
        rfl
      rw [hval]
      rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [← ha, hgim]
      · rw [hφ, him j hj]
        obtain ⟨h₁, h₂⟩ := hout (x'.curve j).range fun p hp hpU =>
          hpU (.inr (mem_biUnion hj hp))
        rw [h₁, h₂]

end Canon
