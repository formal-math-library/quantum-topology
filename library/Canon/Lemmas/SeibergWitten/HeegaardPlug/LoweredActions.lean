/-
The actions of the labels fall along trajectories.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FirstLabel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ThinTrajectories

/-!
# Trajectories lower the action

For fields with thin handles and large perturbations, a trajectory that leaves a set of pairs with a
label ends in such a set, too. The action of its label is smaller, or all slices have the same label
and the same phase.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_exists_lt`
-/

open Complex ContinuousLog Filter FloerAnalysis HeegaardFloer Manifold Metric Set
open SymmetricProductSpace Topology
open FurtherProofs.MonopoleKnot (IsFlowOn isSmoothField_slice)
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [ConnectedSpace S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}

/-- **Trajectories lower the action** of the labels, or they keep the label and the phase. -/
theorem exists_forall_exists_lt (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hA : IsShrinking F A) {d : M → Fin 3 → ℝ} (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d)
    (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    (hact : ∀ (y x : SymmetricProductSpace S g) u
      (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) y x u) (n : ℕ),
      IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u →
        HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
          (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩) n →
            (∀ w, u w = x) ∨ (F 0).action y < (F 0).action x + n)
    {J : Type*} {q : J → SymmetricProductSpace S g}
    (hqT : ∀ j, q j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hqd : ∀ (y : SymmetricProductSpace S g) j u, IsWhitneyDisk (torus fun j => range (a j))
      (torus fun j => range (b j)) y (q j) u → y ∈ range q) :
    ∃ ε₁ > 0, ∀ ε < ε₁, (F 0).IsFine ε → ∀ K : Set S, IsClosed K →
      Disjoint K (c.symm '' closedBall 0 1) →
      (∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint K (chartDisc p ε)) →
        ∀ c₀ D : ℝ, (∀ j, ∀ k : ℕ, (F 0).action (q j) + k ≤ c₀ → k < T) → ∀ᶠ n in atTop,
          ∀ (f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
            (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (κ : ℝ),
            ∀ᶠ r in atTop, ∀ v, (F n).IsMotion (A n) f κ v → ∀ z,
              IsFlowOn hf (fun x => ∑ k, d x k • f k x) (fun t _ => (r • v t, 0)) univ z →
                (∀ a b, a ≤ b → ∫ t in a..b, MonopoleFloer.fieldNorm f 0
                  (MonopoleFloer.timeDeriv 1 z t) ^ 2 ≤ D * r) → ∀ j, ∀ k : ℕ,
                  (F 0).action (q j) + k ≤ c₀ →
                  (∀ᶠ t in atBot, z t ∈ (F n).labelSet d ε r (q j) k) → ∃ i, ∃ l : ℕ,
                    (∀ᶠ t in atTop, z t ∈ (F n).labelSet d ε r (q i) l) ∧
                      ((F 0).action (q i) + l < (F 0).action (q j) + k ∨ q i = q j ∧ l = k ∧
                        ∀ s t, (F n).IsClear d K ((z s).1, (√r)⁻¹ • (z s).2) ∧
                          (F n).phaseClass d K ((z s).1, (√r)⁻¹ • (z s).2)
                            ((z t).1, (√r)⁻¹ • (z t).2) = 1) := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_isLevelChain_of_isNearLabel hD hF hA hd hd1 hact
    (range_subset_iff.2 hqT) (by rintro y _ ⟨j, rfl⟩ u hu; exact hqd y j u hu)
  refine ⟨ε₁, hε₁, fun ε hε hfine K hK hK1 hK2 c₀ D hc₀ => ?_⟩
  obtain ⟨R, hR⟩ := h1 ε hε hfine D
  have hfine' (n) := (hF.isFine_iff n).2 hfine
  have hK0 : c.symm 0 ∉ K := fun h => disjoint_left.1 hK1 h ⟨0, by simp, rfl⟩
  by_contra h
  obtain ⟨φ, P, z, hφ, hPd, hPR, hP, h2⟩ := exists_isPlugSequence_of_frequently hF hA hd hd1 D R
    (p := fun n r z => ∃ j, ∃ k : ℕ, (F 0).action (q j) + k ≤ c₀ ∧
      (∀ᶠ t in atBot, z t ∈ (F n).labelSet d ε r (q j) k) ∧ ¬ ∃ i, ∃ l : ℕ,
        (∀ᶠ t in atTop, z t ∈ (F n).labelSet d ε r (q i) l) ∧
          ((F 0).action (q i) + l < (F 0).action (q j) + k ∨ q i = q j ∧ l = k ∧
            ∀ s t, (F n).IsClear d K ((z s).1, (√r)⁻¹ • (z s).2) ∧
              (F n).phaseClass d K ((z s).1, (√r)⁻¹ • (z s).2)
                ((z t).1, (√r)⁻¹ • (z t).2) = 1)) (by
    simpa only [not_eventually, not_forall, exists_prop] using h)
  choose hPs h2 hPz using h2
  choose j k hjk hl hn using h2
  -- one label belongs to infinitely many members of the sequence
  obtain ⟨q₁, ⟨-, hq₁T⟩, h3⟩ := ((finite_labels hD).frequently_exists
    (l := atTop) (p := fun q₁ n => (q (j n), k n) = q₁)).1
      (Frequently.of_forall fun n => ⟨_, ⟨hqT _, hc₀ _ _ (hjk n)⟩, rfl⟩)
  obtain ⟨ψ, hψ, h3⟩ := extraction_of_frequently_atTop (h3.and_eventually
    (hφ.tendsto_atTop.eventually (hF.eventually_isThin hD.lt)))
  -- the late slices of the reversed paths
  have h4 (n : ℕ) : ∀ᶠ s in atTop, IsNearLabel (P.comp hψ) (F 0) ε q₁.1 q₁.2 n s := by
    refine ((h3 n).2.eventually_isNearLabel hD (hfine' _) (hqT _) (hP.field_eq _) (hPs _)
      (fun t => by rw [hPz]) (hPd ▸ hl (ψ n))).mono fun s hs => isNearLabel_comp_iff.2 ?_
    rw [← (h3 n).1]
    exact (hF.isNearLabel_iff _).1 hs
  obtain ⟨χ, hχ, m, s, q', N, u, hqm, hqQ, hc, hmono, h5⟩ := hR (φ ∘ ψ) (P.comp hψ) (hφ.comp hψ) hPd
    (fun n => (hPR (ψ n)).1) (hP.comp hψ) q₁ ((h3 0).1 ▸ mem_range_self _) hq₁T h4
  obtain ⟨i, hi⟩ := hqQ 0
  have h6 : ∀ᶠ n in atTop, (F 0).action (q' 0).1 + (q' 0).2 < (F 0).action q₁.1 + q₁.2 ∨
      q' 0 = q₁ ∧ ∀ t, (F (φ (ψ (χ n)))).IsClear d K (P.path (ψ (χ n)) t) := by
    obtain rfl | hm := m.eq_zero_or_pos
    · obtain ⟨ρ, hρ⟩ := hc.exists_isNearLabel
      filter_upwards [hρ, ((hP.comp hψ).comp hχ).eventually_isClear_of_isNearLabel (hfine' _) hK1
        hK2] with n h6 h7
      exact .inr ⟨hqm, fun t => hPd ▸ h7 _ _ t (hi ▸ hqT i) ((hF.isNearLabel_iff _).2
        (h6 0 t (fun i => i.elim0) fun i => i.elim0))⟩
    · exact .of_forall fun n => .inl (hqm ▸ hmono (Fin.pos_iff_ne_zero.2
        fun h => hm.ne' (congrArg Fin.val h)))
  obtain ⟨n, h5, h6⟩ := (h5.and h6).exists
  have h7 (t : ℝ) : P.path (ψ (χ n)) (-t) =
      (-(z (ψ (χ n)) t).1, (√(P.strength (ψ (χ n))))⁻¹ • (z (ψ (χ n)) t).2) := by
    rw [hPz, neg_neg]
  refine hn (ψ (χ n)) ⟨i, (q' 0).2, ?_, ?_⟩
  · filter_upwards [tendsto_neg_atTop_atBot.eventually h5] with t ht
    refine ⟨P.path (ψ (χ n)) (-t), isSmoothField_slice (hPs _) _, hi ▸ ht, fun w => ?_⟩
    rw [h7]
    simp
  · rw [hi]
    rw [← (h3 (χ n)).1] at h6
    refine h6.imp_right fun h6 => ⟨congrArg Prod.fst h6.1, congrArg Prod.snd h6.1, fun s t => ?_⟩
    have h8 := PlugField.phaseClass_eq_one (h3 (χ n)).2 hK0 hd1 hd.continuous hK.isCompact
      (v := fun t => P.path (ψ (χ n)) (-t)) (s := t) (t := s)
      ((hPs _).2.continuous.comp (continuous_fst.neg.prodMk continuous_snd)) fun t _ => h6.2 (-t)
    have h9 := h6.2 (-s)
    rw [h7] at h9
    simp only [h7] at h8
    exact ⟨⟨h9.continuous, h9.ne_zero⟩, h8⟩

end SeibergWitten.HeegaardPlug
