/-
Monopole Floer theory on the empty three-manifold: data for the groups exist and there is no
critical point.
-/
import Canon.MonopoleFloer.Homology
import Canon.Lemmas.InstantonFloer.EmptyModel

/-!
# The empty three-manifold

On the empty manifold all integrals vanish, so there is no configuration, hence no critical point,
and the zero perturbation is tame and regular.  It isolates the algebra of the complexes.

* `MonopoleFloer.not_isCriticalPoint_of_isEmpty`: there is no critical point.
* `MonopoleFloer.isTame_zero_of_isEmpty`: the zero perturbation is tame.
* `MonopoleFloer.exists_isFloerDatum_empty`: every structure of the empty manifold has data.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open InstantonFloer.Closed (EmptyThreeManifold)

universe w

noncomputable section

namespace MonopoleFloer

variable {Y : Type w} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [IsEmpty Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- Integrals for the volume of a frame of the empty manifold vanish. -/
theorem integral_frameVolume_of_isEmpty (f : Y → ℝ) : ∫ y, f y ∂frameVolume e = 0 :=
  integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => isEmptyElim y)

/-- The empty manifold has no configuration, so no critical point. -/
theorem not_isCriticalPoint_of_isEmpty (q : Field Y → Field Y) (c : BlownUp Y) :
    ¬ IsCriticalPoint he u q c := fun h => by
  have h1 := h.1.2.2
  rw [integral_frameVolume_of_isEmpty] at h1
  exact zero_ne_one h1

/-- There are no critical classes on the empty manifold. -/
theorem isEmpty_criticalClass_of_isEmpty (q : Field Y → Field Y) :
    IsEmpty (CriticalClass he u q) :=
  ⟨fun a => Quot.inductionOn a fun c => not_isCriticalPoint_of_isEmpty he u q c.1 c.2⟩

/-- The norms of fields of the empty manifold vanish. -/
theorem fieldNorm_of_isEmpty (k : ℕ) (x : Field Y) : fieldNorm e k x = 0 := by
  simp [fieldNorm, integral_frameVolume_of_isEmpty]

/-- The norms of paths of fields of the empty manifold vanish. -/
theorem pathNormNat_of_isEmpty (k : ℕ) (z : ℝ → Field Y) : pathNormNat e k z = 0 := by
  simp [pathNormNat, fieldNorm_of_isEmpty]

/-- The dual norms of paths of fields of the empty manifold vanish. -/
theorem dualPathNorm_of_isEmpty (k : ℕ) (z : ℝ → Field Y) : dualPathNorm e k z = 0 := by
  have h : {r : ℝ | ∃ w : ℝ → Field Y, IsSmoothFamily w ∧ tsupport w ⊆ Ioo 0 1 ∧
      pathNormNat e k w ≤ 1 ∧ r = pathPairing e z w} ⊆ {0} := by
    rintro r ⟨w, -, -, -, rfl⟩
    simp [pathPairing, fieldInner, integral_frameVolume_of_isEmpty]
  rcases Set.subset_singleton_iff_eq.1 h with h | h <;> simp [dualPathNorm, h]

omit [IsEmpty Y] in
/-- A map of fields extends continuously for value norms that vanish. -/
theorem extendsContinuously_of_norm_eq_zero (q : Field Y → Field Y) (k : ℕ) {m : ℕ}
    {σ : Fin m → (ℝ → Field Y) → ℝ} {l : (ℝ → Field Y) → ℝ} (hl : ∀ z, l z = 0)
    (hσ : ∀ i z, 0 ≤ σ i z) : ExtendsContinuously e q k σ l :=
  ⟨fun z _ => ⟨0, fun hs _ => by simp [hl]⟩, fun z _ _ ε hε =>
    Filter.Eventually.of_forall fun p hs _ => by
      rw [hl]
      exact mul_nonneg hε.le (Finset.prod_nonneg fun i _ => hσ i _)⟩

/-- The zero perturbation of the empty manifold is tame. -/
theorem isTame_zero_of_isEmpty [T2Space Y] [CompactSpace Y] : IsTame he u 0 where
  exists_gradient := ⟨fun _ => 0, fun _ _ _ _ => rfl, fun x h _ _ => by
    simpa [fieldInner] using hasDerivAt_const (0 : ℝ) (0 : ℝ)⟩
  smooth := fun n z _ => ⟨fun p => isEmptyElim p.2, fun p => isEmptyElim p.2⟩
  smooth_sobolev := fun k _ m => extendsContinuously_of_norm_eq_zero _ _ (pathNormNat_of_isEmpty _)
    fun _ z => (pathNormNat_of_isEmpty k z).ge
  continuous_sobolev := fun j _ =>
    extendsContinuously_of_norm_eq_zero _ _ (pathNormNat_of_isEmpty _) fun i => i.elim0
  derivative_sobolev := fun k _ j _ m => extendsContinuously_of_norm_eq_zero _ _
    (pathNormNat_of_isEmpty _) (Fin.cases (fun z => (pathNormNat_of_isEmpty j z).ge)
      fun _ z => (pathNormNat_of_isEmpty k z).ge)
  derivative_sobolev_dual := fun k _ j _ m => extendsContinuously_of_norm_eq_zero _ _
    (dualPathNorm_of_isEmpty _) (Fin.cases (fun z => (dualPathNorm_of_isEmpty j z).ge)
      fun _ z => (pathNormNat_of_isEmpty k z).ge)
  linear_bound := ⟨0, fun x _ => by simp [fieldNorm_of_isEmpty]⟩
  covariant_bound := fun c₀ a₀ _ _ => ⟨fun _ => 0, fun c z _ _ => by
    simp [covariantNormSq, integral_frameVolume_of_isEmpty]⟩
  continuous_slice := fun x _ _ => by simp [fieldNorm_of_isEmpty]
  derivative_slice := fun x _ => ⟨0, fun h _ => by simp [fieldNorm_of_isEmpty]⟩
  derivative_slice_continuous := fun x _ _ ε _ => Filter.Eventually.of_forall fun p h _ => by
    simp [fieldNorm_of_isEmpty]

/-- The zero perturbation of the empty manifold is regular. -/
theorem isAdmissiblePerturbation_zero_of_isEmpty : IsAdmissiblePerturbation he u 0 :=
  ⟨fun c hc => absurd hc (not_isCriticalPoint_of_isEmpty he u 0 c),
    fun a _ _ _ => ((isEmpty_criticalClass_of_isEmpty he u 0).false a).elim,
    fun _ c hc => absurd hc (not_isCriticalPoint_of_isEmpty he u 0 c)⟩

instance : DiscreteTopology EmptyThreeManifold := ⟨rfl⟩

instance : CompactSpace EmptyThreeManifold := Finite.compactSpace

/-- The frame, a field and the zero perturbation are data for the groups of every orientation and
every structure of the empty manifold. -/
theorem exists_isFloerDatum_empty (o : Manifold.Orientation (𝓡 3) EmptyThreeManifold)
    (s : Manifold.VectorFieldClass (𝓡 3) EmptyThreeManifold) :
    ∃ (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
        (InstantonFloer.Closed.emptyModel.toFun) univ)
      (u : (x : EmptyThreeManifold) → TangentSpace (𝓡 3) x),
      IsFloerDatum o s he u 0 := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quotient.exists_rep s
  exact ⟨InstantonFloer.Closed.emptyModel.isFrame, u, fun x => isEmptyElim x, ⟨hu, rfl⟩,
    fun x => isEmptyElim x, isTame_zero_of_isEmpty _ _,
    isAdmissiblePerturbation_zero_of_isEmpty _ _⟩

end MonopoleFloer

end
