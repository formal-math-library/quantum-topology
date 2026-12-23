/-
The energy of sequences of solutions that are near generators at early and at late times.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineSizes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovingGrowth
import Canon.Lemmas.SeibergWitten.MovingPath.LargeSequence

/-!
# The energy of sequences of solutions

We consider solutions for larger and larger multiples of motions within a moving field, perhaps with
their times moved, which are near generators at early and at late times. Over some closed pages
their masses are bounded, and elsewhere a function grows along the field. So their energies in unit
intervals of time are at most a multiple of the strength of the field.

## Main results

* `SeibergWitten.HeegaardPlug.IsAligning.holds_runsForward`: fields that follow a disc run forward.
* `SeibergWitten.HeegaardPlug.IsThinning.exists_eventually_integral_energyDensity_le_of_runsForward`
* `SeibergWitten.HeegaardPlug.IsThinning.exists_eventually_integral_energyDensity_le`: the same for
  stopped fields that follow a disc.
-/

open Filter HeegaardFloer Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {w δ₀ : ℝ}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} (hF : IsThinning F)
  (hD : IsPlugDiagram a b c T) (hw : 0 < w) (hA : IsAligning F w A P ν ε δ δ₀) (ht : (F 0).HasTime)
  (hpos : ∀ x, (F 0).field x ≠ 0 → 0 < (F 0).density x)
  (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)

include hF hD hw hA hshort

omit [MeasurableSpace M] [BorelSpace M] [RiemannSurface S] in
/-- **Fields that follow a disc** run forward, for all fine fields. -/
theorem IsAligning.holds_runsForward : HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} _ N =>
    ∀ ⦃K κ ℓ η : ℝ⦄ ⦃q : ℂ → SymmetricProductSpace S g⦄ ⦃G : ℝ → ExactField o⦄
      ⦃ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ⦄ ⦃V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ⦄
      ⦃G₁ G₂ : ExactField o⦄, N.IsGuided K κ ℓ η q G ξ V → IsMovingField G (A n) G₁ G₂ →
        ∃ C, N.RunsForward N.frame C G := by
  refine (hA.holds_sizes hF hD hshort (show (0 : ℝ) < 1 / 4 by norm_num)).mono
    fun {n d H μ B} _ N _ ⟨hd, hB, hμ, hεn, _, hprod, _⟩ => ?_
  intro K κ ℓ η q G ξ V G₁ G₂ h hG
  have hB0 : H.radius 0 < B := by linarith [H.strictMono_radius (show (0 : ℝ) < d + 1 by linarith)]
  rw [← h.frame_eq 0, hG.frame_eq 0]
  exact h.exists_runsForward hw hμ.1 (hA.pos_right n) hd ⟨hA.pos_left n, hεn⟩ hB0 (hA.isClosed n)
    (fun q hq hq2 => (hprod q hq hq2).1) hG (K := fun _ => ∅) (fun _ => isCompact_empty) (by simp)
      (fun s x _ => ⟨rfl, fun k => by rw [h.frame_eq]⟩) (by simp)

include ht hpos

/-- **The energy of sequences of solutions** near generators at early and at late times is at most a
multiple of the strength, in all unit intervals of time, if a field runs forward and those of the
solutions are means of it. -/
theorem IsThinning.exists_eventually_integral_energyDensity_le_of_runsForward :
    HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} _ N =>
      ∀ ⦃e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x⦄
        (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) ⦃C : Set M⦄
        ⦃G : ℝ → ExactField o⦄ ⦃u : (x : M) → TangentSpace (𝓡 3) x⦄, N.RunsForward e C G →
        ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) →
        (∀ x, direction he u x ⬝ᵥ direction he u x = 1) →
      ∀ ⦃Q : PathSequence o⦄ ⦃D R ε₀ : ℝ⦄ ⦃x y : SymmetricProductSpace S g⦄ ⦃k l : ℕ⦄,
        (∀ i, Q.field i = (F n).toExactField) →
        (∀ᶠ i in atTop, ∀ S, LargeField.IsPathOn (Q.field i).isFrame
          (fun y => (Q.field i).vector (Q.direction y) y) (Q.field i).field 0 (Q.strength i) D S
            ((F n).inner (ε n)) (Q.path i)) → (F n).IsFine ε₀ →
        x ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)) →
        y ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)) →
        (∀ᶠ i in atTop, ∀ t, (t < -R → IsNearLabel Q (F n) ε₀ x k i t) ∧
          (R < t → IsNearLabel Q (F n) ε₀ y l i t)) →
      ∀ ⦃D' : ℝ⦄ ⦃v : ℕ → ℝ → M → Fin 3 → ℝ⦄ ⦃z : ℕ → ℝ → MonopoleFloer.Field M⦄ ⦃s : ℕ → ℝ⦄,
        (∀ i, IsMeanField e D' G (v i)) →
        (∀ i t, (Q.path i t).2 = (Real.sqrt (Q.strength i))⁻¹ • (z i (t + s i)).2) →
        (∀ i, IsFlowOn he u (fun t _ => (Q.strength i • v i t, 0)) univ (z i)) →
        (∀ i a b, a ≤ b →
          ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 (z i) t) ^ 2 ≤ D * Q.strength i) →
        ∃ K, ∀ᶠ i in atTop, ∀ t, ∫ p in Icc t (t + 1) ×ˢ univ, MovingPath.energyDensity he u
          (fun t => Q.strength i • v i t) (z i) p.1 p.2 ∂(volume.prod (frameVolume e)) ≤
            K * Q.strength i := by
  refine ((hA.holds_sizes hF hD hshort (show (0 : ℝ) < 1 / 4 by norm_num)).and
    (hF.exists_integral_energyDensity_le hD hw hA ht hpos hshort)).mono
      fun {n _ _ _ _} _ N _ ⟨⟨_, _, _, hεn, _, hprod, _, hdis⟩, henergy⟩ => ?_
  intro e he K G u hN hu hu1 Q D R ε₀ x y k l hQ hin hfine hx hy hn D' v z s hv hQz hflow hE
  -- the masses
  have hK := (F n).screen_subset_inner hD.lt hεn
  have hH := hdis.mono_left ((hA.handles_subset n).trans interior_subset)
  obtain ⟨E₁, hE₁⟩ := exists_forall_integral_length_le hQ hH hin (F n).isCompact_screen hK
    (exists_forall_mass_le hQ hH (fun q hq hq2 => (hprod q hq hq2).2) hin hD (by linarith) hfine hx
      hy hn (F n).isCompact_screen hK zero_le_one)
  -- the energies
  obtain ⟨C, hC⟩ := henergy he hN hu hu1 D' (max E₁ D)
  have := isFiniteMeasure_frameVolume he
  have := isFiniteMeasure_frameVolume (F n).isFrame
  have hvol : (frameVolume e).restrict (F n).screen =
      (frameVolume (F n).frame).restrict (F n).screen :=
    (show LargeField.IsSameOn he (F n).isFrame 0 0 0 0 (A n)ᶜ from
      ⟨(hA.isClosed n).isOpen_compl, fun y hy k => (hN.frame_eq_of_notMem y (fun h =>
        hy (hN.subset h)) k).trans (N.frame_eq y hy k), fun y hy => by simp [direction],
          fun _ _ => rfl⟩).restrict_eq (hdis.mono_right hK).symm.subset_compl_right
  refine ⟨C, ?_⟩
  filter_upwards [hE₁, Q.tendsto_strength.eventually_ge_atTop C,
    Q.tendsto_strength.eventually_gt_atTop 0] with i h3 h4 h5
  refine hC _ h4 _ (hv i) (z i) (hflow i) (fun a b hab => (hE i a b hab).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) h5.le)) fun t =>
      le_trans (le_of_eq ?_) ((h3 (t - s i)).trans (le_max_left _ _))
  have h6 : Icc t (t + 1) = Icc (t - s i + s i) (t - s i + 1 + s i) := by ring_nf
  rw [h6, ← MovingPath.setIntegral_comp_add_const, ← Measure.prod_restrict, ← Measure.prod_restrict,
    hvol]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [hQz, Pi.smul_apply]
  have h7 (a : ℝ) : Q.strength i * |1 - (Q.strength i)⁻¹ * a| = |Q.strength i - a| := by
    rw [← abs_of_pos h5, ← abs_mul, abs_of_pos h5, mul_sub, mul_one, mul_inv_cancel_left₀ h5.ne']
  rw [norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt h5.le, h7]

/-- **The energy of sequences of solutions** near generators at early and at late times is at most a
multiple of the strength, in all unit intervals of time, if the field follows a disc. -/
theorem IsThinning.exists_eventually_integral_energyDensity_le :
    HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} _ N =>
      ∀ ⦃K κ ℓ η : ℝ⦄ ⦃q : ℂ → SymmetricProductSpace S g⦄ ⦃G : ℝ → ExactField o⦄
        ⦃ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ⦄ ⦃V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ⦄
        ⦃G₁ G₂ : ExactField o⦄ ⦃v : (x : M) → TangentSpace (𝓡 3) x⦄,
        N.IsGuided K κ ℓ η q G ξ V → IsMovingField G (A n) G₁ G₂ →
        ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isFrame v) →
        (∀ x, direction N.isFrame v x ⬝ᵥ direction N.isFrame v x = 1) →
      ∀ ⦃Q : PathSequence o⦄ ⦃D R ε₀ : ℝ⦄ ⦃x y : SymmetricProductSpace S g⦄ ⦃k l : ℕ⦄,
        (∀ i, Q.field i = (F n).toExactField) →
        (∀ᶠ i in atTop, ∀ S, LargeField.IsPathOn (Q.field i).isFrame
          (fun y => (Q.field i).vector (Q.direction y) y) (Q.field i).field 0 (Q.strength i) D S
            ((F n).inner (ε n)) (Q.path i)) → (F n).IsFine ε₀ →
        x ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)) →
        y ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)) →
        (∀ᶠ i in atTop, ∀ t, (t < -R → IsNearLabel Q (F n) ε₀ x k i t) ∧
          (R < t → IsNearLabel Q (F n) ε₀ y l i t)) →
      ∀ ⦃z : ℕ → ℝ → MonopoleFloer.Field M⦄ ⦃s R' : ℕ → ℝ⦄, (∀ i, 0 ≤ R' i) →
        (∀ i t, (Q.path i t).2 = (Real.sqrt (Q.strength i))⁻¹ • (z i (t + s i)).2) →
        (∀ i, IsFlowOn N.isFrame v
          (fun t _ => (Q.strength i • stoppedField G G₁ G₂ (R' i) t, 0)) univ (z i)) →
        (∀ i a b, a ≤ b →
          ∫ t in a..b, fieldNorm N.frame 0 (timeDeriv 1 (z i) t) ^ 2 ≤ D * Q.strength i) →
        ∃ C, ∀ᶠ i in atTop, ∀ t, ∫ p in Icc t (t + 1) ×ˢ univ, MovingPath.energyDensity N.isFrame v
          (fun t => Q.strength i • stoppedField G G₁ G₂ (R' i) t) (z i) p.1 p.2
            ∂(volume.prod (frameVolume N.frame)) ≤ C * Q.strength i := by
  refine ((hA.holds_runsForward hF hD hw hshort).and
    (hF.exists_eventually_integral_energyDensity_le_of_runsForward hD hw hA ht hpos hshort)).mono
      fun _ N _ ⟨h1, h2⟩ _ _ _ _ _ _ _ _ _ _ _ h hG => ?_
  obtain ⟨C, hC⟩ := h1 h hG
  obtain ⟨D', hD'⟩ := hG.exists_isMeanField (h.frame_eq 0)
  intro hv hv1 Q D R ε₀ x y k l hQ hin hfine hx hy hn z s R' hR
  exact h2 N.isFrame hC hv hv1 hQ hin hfine hx hy hn fun i => hD' _ (hR i)

end SeibergWitten.HeegaardPlug
