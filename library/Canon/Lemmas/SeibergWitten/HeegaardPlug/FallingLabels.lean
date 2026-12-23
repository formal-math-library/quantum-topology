/-
The labels of the solutions fall along trajectories.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FirstLabel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ThinTrajectories

/-!
# Trajectories lower the labels

For fields with thin handles and large perturbations, a trajectory that leaves a set of pairs with a
label ends in such a set, too. Its label is smaller, or the same. Near the handles, frame and field
may be any.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_exists_le`
-/

open Complex ContinuousLog Filter FloerAnalysis HeegaardFloer Manifold Metric Set
open SymmetricProductSpace Topology
open FurtherProofs.MonopoleKnot (isSmoothField_slice)
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [ConnectedSpace S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}

/-- **Trajectories lower the labels**, also when frame and field are changed in small sets. -/
theorem exists_forall_exists_le (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hA : IsShrinking F A) {d : M → Fin 3 → ℝ} (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d)
    (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    (hμ : ∀ (y x : SymmetricProductSpace S g)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)),
      IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) y x u →
        IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u →
          ∃ μ, HasMaslovIndex SymmetricProductSpace.mk (fun j => range (a j)) (fun j => range (b j))
            y x u μ ∧ (1 ≤ μ ∨ μ = 0 ∧ ∀ w, u w = x))
    (hact : ∀ (y x : SymmetricProductSpace S g) u
      (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) y x u) (n : ℕ),
      IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u →
        HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
          (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩) n →
            (∀ w, u w = x) ∨ (F 0).action y < (F 0).action x + n)
    {J : Type*} {q : J → SymmetricProductSpace S g} (hq : Function.Injective q)
    (hqT : ∀ j, q j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hqd : ∀ (y : SymmetricProductSpace S g) j u, IsWhitneyDisk (torus fun j => range (a j))
      (torus fun j => range (b j)) y (q j) u → y ∈ range q) :
    ∃ ε₁ > 0, ∀ ε < ε₁, (F 0).IsFine ε → ∀ K : Set S, IsClosed K →
      Disjoint K (c.symm '' closedBall 0 1) →
      (∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint K (chartDisc p ε)) →
        ∀ χ : ℕ → ℕ, StrictMono χ → ∀ Ref E e, HasDegrees (fun n => F (χ n)) d K (range q) Ref E e →
          ∀ c₀ D : ℝ, (∀ j, ∀ k : ℕ, (F 0).action (q j) + k ≤ c₀ → k < T) → ∀ᶠ n in atTop,
            ∀ᶠ r in atTop, ∀ z : ℝ → MonopoleFloer.Field M, (F (χ n)).IsPathOff (A (χ n)) d D r
              (fun t => (-(z (-t)).1, (√r)⁻¹ • (z (-t)).2)) → ∀ l,
                (∀ᶠ t in atBot, z t ∈ (F (χ n)).gradedSet d ε r c₀ (E n r) q l) →
                  ∃ m ≤ l, ∀ᶠ t in atTop, z t ∈ (F (χ n)).gradedSet d ε r c₀ (E n r) q m := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_frequently_hasLabel hD hF hA hd hd1 hμ hact
    (range_subset_iff.2 hqT) (by rintro y _ ⟨j, rfl⟩ u hu; exact hqd y j u hu)
  refine ⟨ε₁, hε₁, fun ε hε hfine K hK hK1 hK2 χ hχ Ref E e hE c₀ D hc₀ => ?_⟩
  obtain ⟨R, hR⟩ := h1 ε hε hfine K hK hK1 hK2 χ hχ Ref E e hE D
  obtain ⟨R', hR'⟩ := exists_forall_eventually fun _ : Unit => hE.eventually_eq
  have hfine' (n) := (hF.isFine_iff n).2 hfine
  have hK0 : c.symm 0 ∉ K := fun h => disjoint_left.1 hK1 h ⟨0, by simp, rfl⟩
  by_contra h
  obtain ⟨φ, P, z, hφ, hPd, hPR, hP, h2⟩ := exists_isPlugSequence_of_isPathOff (hF.comp hχ)
    (hA.comp hF hχ) hd hd1 D (fun n => max (R n) (R' n)) (p := fun n r z => ∃ l,
      (∀ᶠ t in atBot, z t ∈ (F (χ n)).gradedSet d ε r c₀ (E n r) q l) ∧
        ¬ ∃ m ≤ l, ∀ᶠ t in atTop, z t ∈ (F (χ n)).gradedSet d ε r c₀ (E n r) q m) (by
    simpa only [not_eventually, not_forall, exists_prop] using h)
  choose hPs h2 hPz using h2
  choose l hl hn using h2
  -- one label belongs to infinitely many members of the sequence
  have h3 (n : ℕ) : (F 0).action (q (l n).label.1) + (l n).label.2 ≤ c₀ := by
    obtain ⟨t, ht⟩ := (hl n).exists
    exact hF.action_eq (χ (φ n)) ▸ ht.1
  obtain ⟨q₁, ⟨-, hq₁T⟩, h4⟩ := ((finite_labels hD).frequently_exists
    (l := atTop) (p := fun q₁ n => (q (l n).label.1, (l n).label.2) = q₁)).1
      (Frequently.of_forall fun n => ⟨_, ⟨hqT _, hc₀ _ _ (h3 n)⟩, rfl⟩)
  obtain ⟨ψ, hψ, h4⟩ := extraction_of_frequently_atTop (h4.and_eventually
    ((hφ.tendsto_atTop.eventually
      ((hχ.tendsto_atTop.eventually (hF.eventually_isThin hD.lt)).and (hR' ()))).and
        (hP.eventually_isClear_of_isNearLabel (hfine' _) hK1 hK2)))
  -- pairs with the same spinor have the same degree
  have h5 (n : ℕ) (q) {x w : MonopoleFloer.Field M} (hw : (F (χ (φ (ψ n)))).IsClear d K w)
      (hxw : x.2 = w.2) :
      E (φ (ψ n)) (P.strength (ψ n)) q x = E (φ (ψ n)) (P.strength (ψ n)) q w := by
    have hx : (F (χ (φ (ψ n)))).IsClear d K x := ⟨hxw ▸ hw.continuous, hxw ▸ hw.ne_zero⟩
    refine ((h4 n).2.1.2 _ (max_le_iff.1 (hPR (ψ n)).1).2 q x w hx hw).2 ?_
    rw [← PlugField.phaseClass_self (h4 n).2.1.1 hK0 hd1 hd.continuous hw]
    exact congrArg (logClass K) (funext fun p => by
      simp only [PlugField.pagePhase, LargeField.phase, hxw])
  -- the late slices
  have h6 (n : ℕ) : ∀ᶠ s in atTop, IsNearLabel (P.comp hψ) (F 0) ε q₁.1 q₁.2 n s ∧
      E (φ (ψ n)) (P.strength (ψ n)) q₁ (P.path (ψ n) s) = -(l (ψ n)).degree := by
    filter_upwards [(h4 n).2.1.1.eventually_isNearLabel hD (hfine' _) (hqT _) (hP.field_eq _)
      (hPs _) (fun t => by rw [hPz]) (hPd ▸ (hl (ψ n)).mono fun t ht => ht.2.1),
      tendsto_neg_atTop_atBot.eventually (hl (ψ n))] with s h6 h7
    replace h6 : IsNearLabel P (F (χ (φ (ψ n)))) ε q₁.1 q₁.2 (ψ n) s := by
      rw [← (h4 n).1]
      exact h6
    replace h7 := h7.2.2
    rw [(h4 n).1] at h7
    refine ⟨isNearLabel_comp_iff.2 ((hF.isNearLabel_iff _).1 h6), ?_⟩
    rw [← h7]
    refine (h5 n q₁ (hPd ▸ (h4 n).2.2 _ _ _ ((h4 n).1 ▸ hqT _) ((hF.isNearLabel_iff _).2
      ((hF.isNearLabel_iff _).1 h6))) ?_).symm
    rw [hPz]
  obtain ⟨q₀, ⟨j, hj⟩, h7⟩ := hR _ (P.comp hψ) (hφ.comp hψ) hPd
    (fun n => (max_le_iff.1 (hPR (ψ n)).1).1) (hP.comp hψ) q₁
    ((h4 0).1 ▸ mem_range_self _) hq₁T _ h6
  obtain ⟨n, e₀, h7, h8⟩ := h7.exists
  have h9 : (F 0).action q₁.1 + q₁.2 ≤ c₀ := by
    rw [← (h4 n).1]
    exact h3 (ψ n)
  refine hn (ψ n) ⟨⟨(j, q₀.2), -e₀⟩, ?_, ?_⟩
  · obtain ⟨rfl, rfl⟩ | ⟨h8, h10⟩ := h8
    · refine .inl (MonopoleFloer.GradedLabel.ext (Prod.ext (hq ?_) ?_) (neg_neg _))
      · exact hj.trans (congrArg Prod.fst (h4 n).1).symm
      · exact (congrArg Prod.snd (h4 n).1).symm
    · refine .inr ⟨?_, neg_lt.1 h10⟩
      refine lt_of_eq_of_lt ?_ (h8.trans_eq ?_)
      · change (F (χ (φ (ψ n)))).action (q j) + q₀.2 = _
        rw [hF.action_eq, hj]
      · rw [← (h4 n).1, ← congrFun (hF.action_eq (χ (φ (ψ n))))]
  · filter_upwards [tendsto_neg_atTop_atBot.eventually h7] with t ht
    have h10 : P.path (ψ n) (-t) =
        (-(z (ψ n) t).1, (√(P.strength (ψ n)))⁻¹ • (z (ψ n) t).2) := by
      rw [hPz, neg_neg]
    refine ⟨?_, ⟨P.path (ψ n) (-t), isSmoothField_slice (hPs _) _, hj ▸ ht.1, fun w => ?_⟩, ?_⟩
    · change (F (χ (φ (ψ n)))).action (q j) + q₀.2 ≤ c₀
      rw [hF.action_eq, hj]
      exact h8.elim (fun h => h.1 ▸ h9) fun h => h.1.le.trans h9
    · rw [h10]
      simp
    · change E _ _ (q j, q₀.2) _ = _
      have h11 := congrArg Prod.snd h10
      rw [neg_neg, ← ht.2.2, hj]
      exact h5 n q₀ ht.2.1 h11.symm

end SeibergWitten.HeegaardPlug
