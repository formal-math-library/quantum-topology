/-
Lines with the clocks of a page are the lines near this page.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorUnique
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageTimes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ReversedUnique
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillLines

/-!
# Lines with the clocks of a page are unique

For large multiples of a still field there are solutions of the monopole equations near the lines of
a generator and a page outside the plug. We consider other solutions that pass a page, have the same
ends and show the same time on the clocks of this page. We show that they are gauge transforms of
the first ones.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_exists_gaugeField_page`
-/

open Filter FloerAnalysis.GenericCurves HeegaardFloer Metric MonopoleFloer Set
open SeibergWitten.MovingPath SeibergWitten.VortexSurface SymmetricProductSpace
open scoped ContDiff ENNReal Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [ConnectedSpace S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w δ₀ : ℝ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **Lines that pass a page** and have the ends and the clocks of the lines near this page are
gauge transforms of these. -/
theorem exists_forall_exists_gaugeField_page (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hw : 0 < w) (hA : IsAligning F w A P ν ε δ δ₀) {d : M → Fin 3 → ℝ}
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ y, d y ⬝ᵥ d y = 1) (ht : (F 0).HasTime)
    (hpos : ∀ y, (F 0).field y ≠ 0 → 0 < (F 0).density y)
    (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
    {x : SymmetricProductSpace S g} {x' : Fin g ⊕ Fin g → ℝ} (hx' : ∀ j, P j (x' j) ∈ points x)
    {k : ℕ} (hk : (k + 1 : ℕ) < T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (D : RegularDisc p a b (c.symm 0) x x (.const _ x) 0)
    (hu : ∀ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g))
      (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x x u),
      IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u →
        HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
          (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩) 0 → ∀ w, u w = x)
    {κ ℓ : ℝ} (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ) (K : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ)
    {X : (F 0).PageDisc} {O : Set (ℝ × M)} (Z : X.Clocks O)
    (hO : O ⊆ (F 0).planeMap X.time '' (univ ×ˢ ball 0 (1 / 4))) :
    ∃ ε₁ > 0, ∀ ε₀ < ε₁, (F 0).IsFine ε₀ → ∀ D₀ R₀ : ℝ,
      HoldsForFineFields F w A P ν ε δ fun {n h H _ _} η N =>
        ∀ (v : (y : M) → TangentSpace (𝓡 3) y) (G : ExactField o) (δ₁ η₁ : ℝ)
          (R : N.RigidSurface (K h H.stretch H.radius) κ ℓ C η (fun _ => x) v G G x k (k + 1) 2 δ₁
            η₁ (some X.time)), δ₁ ≤ 1 / 10 → η₁ ≤ 1 / 4 → R.IsPage x' Z → R.HasEnds x →
          direction N.isFrame v = d → ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
            (fun y => (⟨y, v y⟩ : TangentBundle (𝓡 3) M)) → N.IsStill η x' G →
          ∀ x₁ x₂ z₀, R.AreLines x ε₀ x₁ x₂ z₀ → ∀ (f : Fin 3 → (y : M) → TangentSpace (𝓡 3) y)
            (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ),
            (∀ k y, f k y = -N.frame k y) → ∀ᶠ r in atTop,
          let v' y := ∑ k, d y k • f k y
          let τ (i : Fin 3) := curvatureMean hf v' (fun t => (Z.weight i).1 (-t))
            (gradientForm N.frame (Z.factor i) Z.primitive)
          ∀ (z : Fin 2 → ℝ → MonopoleFloer.Field M) (left right : Fin 2 → MonopoleFloer.Field M),
            (F n).IsPageLine N.isFrame v G.field ε₀ D₀ R₀ r x k (z₀ r) →
            (F n).IsPageLine N.isFrame v G.field ε₀ D₀ R₀ r x k (reverseField (z 0)) →
            (∀ j, IsMovingLine hf v' (fun _ => r • G.field) (left j) (right j) (z j)) →
            (∃ γ ∈ gaugeGroup M, gaugeField hf v' γ (left 0) = left 1) →
            (∃ γ ∈ gaugeGroup M, gaugeField hf v' γ (right 0) = right 1) →
            (∃ γ ∈ gaugeGroup M, ∀ t, z 1 t = gaugeField hf v' γ (reverseField (z₀ r) t)) →
            τ 2 (z 1) - 2 * π ≤ τ 2 (z 0) → τ 0 (z 0) = τ 0 (z 1) → τ 1 (z 0) = τ 1 (z 1) →
              ∃ γ ∈ gaugeGroup M, ∀ t, gaugeField hf v' γ (z 0 t) = z 1 t := by
  have hT := hD.lt
  have hx := (FloerAnalysis.mem_inter_of_isWhitneyDisk D.isWhitneyDisk).1
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_exists_time_of_seq (κ := κ) (ℓ := ℓ) hD hF hw hA hd hd1 ht
    hpos hshort hx' hk D hu C K Z hO
  refine ⟨ε₁, hε₁, fun ε₀ hε₀ hfine D₀ R₀ => ((h1 ε₀ hε₀ hfine D₀ R₀).and
    (hA.holds_exists_page_eq hF hD hw hx hx')).mono ?_⟩
  rintro n l H μ B η N - ⟨h1, hl, hμ, hB, hε, hprod, hwind, -⟩ v G δ₁ η₁ R hδ₁ hη₁ hR hends hv hvs
    hG x₁ x₂ z₀ hz₀ f hf hfN
  have hv0 (y : M) : v y ≠ 0 := fun h => by simpa [← hv, direction, h] using hd1 y
  have hdir := (ExactField.direction_eq (G := N.toExactField) hd1).trans hv.symm
  have hopp := ExactField.areOpposite (G := N.toExactField) hfN d
  have hW (r t : ℝ) : R.perturbation r t = r • G.field :=
    AlignedField.RigidSurface.perturbation_eq hR.field_eq r t
  by_contra hcon
  obtain ⟨r, hr, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  simp only [not_forall, exists_prop] at hbad
  choose z left right hz₀r hzr hline hleft hright hzz hτ2 hτ0 hτ1 hno using hbad
  choose γ hγ hzγ using hzz
  obtain ⟨φ, σ, hφ, hσ, hV, -, hzero⟩ := h1 v G δ₁ η₁ R hR hv hG x₁ x₂ z₀ hz₀ r
    (fun i => reverseField (z i 0)) hr hz₀r hzr
  -- the clocks show the time of the page
  have hclock (i : Fin 3) (j : ℕ) :
      curvatureMean N.isFrame v (Z.weight i).1 (gradientForm N.frame (Z.factor i) Z.primitive)
        (z₀ (r j)) = curvatureMean hf (fun y => ∑ k, d y k • f k y) (fun t => (Z.weight i).1 (-t))
          (gradientForm N.frame (Z.factor i) Z.primitive) (z j 1) := by
    rw [← curvatureMean_reverseField_eq (he := hf) hopp hdir,
      reverseField_eq_gaugeField (he := hf) hopp hdir (hzγ j),
      curvatureMean_gaugeField hvs hv0 (hγ j) _ _ (hz₀r j).isFlowOn.1]
  have hσX : σ = X.time := by
    simp only [hclock, curvatureMean_reverseField_eq (he := hf) hopp hdir] at hV
    have h2 : ‖4 * π * (σ - X.time)‖ ≤ 0 := le_of_forall_gt fun e he => by
      obtain ⟨j, h3, -, h4⟩ := (Z.eventually_norm_sub_lt hT N.isFrame
        ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ hV he).exists
      have h5 := h4 (h3 (by linarith [hτ2 (φ j)])).le
      rwa [hτ0, hτ1, sub_self, sub_self, show (⟨0, 0⟩ : ℂ) = 0 from rfl, zero_sub, norm_neg] at h5
    simpa [Real.pi_ne_zero, sub_eq_zero] using norm_le_zero_iff.1 h2
  refine (hz₀.eventually_exists_gaugeField_reverse hδ₁ hη₁ hR.isRigidSurface hends hvs hv0 hD
    (hA.isClosed n) hprod hκ hℓ hμ hl ⟨hε.1, by linarith [hε.2]⟩ hB hwind ?_ ?_ ?_
    ((hF.isFine_iff n).2 hfine) hfN hv rfl (hr.comp hφ.tendsto_atTop) (z' := fun j i => z (φ i) j)
    (left := fun j i => left (φ i) j) (right := fun j i => right (φ i) j)
    (fun j i => ?_) (fun i => hleft _) (fun i => hright _) (fun i => ⟨_, hγ _, hzγ _⟩)
    (fun i j => ?_) fun s hs hs0 => hzero hσX s hs hs0).exists.elim fun i => hno (φ i)
  · rwa [(hF.short_eq n).1, show (F n).short.image (F 0).short.radius = _ from
      image_congr fun p _ => (hF.short_eq n).2 p, hF.winding_eq n]
  · exact ⟨0, fun ζ _ p hp hpc => absurd (image_mono (closedBall_subset_closedBall one_le_two) hpc)
      (hD.notMem_image_closedBall hx.1 hp)⟩
  · rintro _ (rfl | rfl) <;> exact hx
  · simpa only [hW, Function.comp_apply] using hline _ j
  · rw [hR.weight_eq, hR.test_eq]
    fin_cases j
    exacts [hτ0 _, hτ1 _]

end SeibergWitten.HeegaardPlug
