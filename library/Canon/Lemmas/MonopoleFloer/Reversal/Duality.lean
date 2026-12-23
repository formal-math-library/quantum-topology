/-
The duality of monopole Floer groups of a manifold and the reversed manifold.
-/
import Canon.Lemmas.EulerStructure.Homologous
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TransposeHomology
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.MonopoleFloer.Reversal.Tame
import Canon.Lemmas.MonopoleFloer.Reversal.Trajectory
import Canon.MonopoleFloer.Homology

/-!
# Duality of monopole Floer groups

Rigid trajectories on the reversed manifold are those of the manifold, run backwards.  So the “to”
complex of the reversed manifold is the dual of the “from” complex of the manifold, and the “from”
cohomology of the manifold is the “to” homology of the reversed manifold.

## Main results

* `MonopoleFloer.nonempty_hatCohomology_equiv_checkHomology`: the dual complexes.
* `MonopoleFloer.parity_rigidTrajectories_reverse`,
  `MonopoleFloer.parity_rigidReducibleTrajectories_reverse`: rigid trajectories.
* `MonopoleFloer.isFloerDatum_reverse`: data for the groups.
* `MonopoleFloer.isHatCohomologyModTwo_iff`: duality.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open SmoothEulerStructure (IsRelativeVectorField)

universe w

noncomputable section

namespace MonopoleFloer

/-- Matrices that correspond under a bijection of the generators have isomorphic homology. -/
theorem nonempty_matrixHomology_congr {R G G' : Type*} [CommRing R] (σ : G ≃ G') {k : G → G → R}
    {k' : G' → G' → R} (h : ∀ x y, k' (σ x) (σ y) = k x y) :
    Nonempty (matrixHomology k ≃ₗ[R] matrixHomology k') := by
  refine FurtherTheory.nonempty_homology_equiv (Finsupp.domLCongr σ) fun v => ?_
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single x r =>
    have e := AddEquiv.map_finsum (Finsupp.domLCongr (R := R) (M := R) σ).toAddEquiv
      fun y => Finsupp.single y (k x y)
    simp only [matrixEndomorphism, Finsupp.linearCombination_single, map_smul,
      Finsupp.domLCongr_single]
    refine congrArg (r • ·) (e.trans ?_)
    rw [← finsum_comp_equiv σ]
    exact finsum_congr fun y => by simp [h]

/-- **The dual complexes.**  Modulo two, the “to” complex of a flow run backwards is the dual of the
“from” complex of the flow. -/
theorem nonempty_hatCohomology_equiv_checkHomology {A B : Type*} (σ : A ≃ B) {O S U : Set A}
    {O' S' U' : Set B} (hO : ∀ a, σ a ∈ O' ↔ a ∈ O) (hS : ∀ a, σ a ∈ S' ↔ a ∈ U)
    (hU : ∀ a, σ a ∈ U' ↔ a ∈ S) {n nb : A → A → ZMod 2} {n' nb' : B → B → ZMod 2}
    (hn : ∀ a b, n' (σ b) (σ a) = n a b) (hnb : ∀ a b, nb' (σ b) (σ a) = nb a b) :
    Nonempty (matrixHomology (fun x y => hatMatrix O S U n nb y x) ≃ₗ[ZMod 2]
      matrixHomology (checkMatrix O' S' U' n' nb')) := by
  classical
  let τ : ↥(O ∪ U) ≃ ↥(O' ∪ S') := σ.subtypeEquiv fun a => (or_congr (hO a) (hS a)).symm
  have hτ (x) : (τ x : B) = σ x := rfl
  refine nonempty_matrixHomology_congr τ fun x y => ?_
  have e : ∑ᶠ c ∈ U', nb' (σ x) c * n' c (σ y) = ∑ᶠ c ∈ S, n y c * nb c x := by
    rw [← finsum_comp_equiv σ]
    exact finsum_congr fun c => by simp only [hU, hn, hnb, mul_comm]
  simp only [checkMatrix, hatMatrix, hτ, hO, hS, hn, hnb, e, CharTwo.neg_eq]

/-- A set of paths is as large as the one of the reversed paths. -/
theorem parity_image_reverse {Y : Type*} (P : Set (Set (ℝ → BlownUp Y))) :
    parity ((mirrorPath '' ·) '' P) = parity P :=
  congrArg Nat.cast (ncard_image_of_injective P mirrorPath_involutive.injective.image_injective)

variable {Y : Type w} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

section Data

variable [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem unparametrisedOrbit_reverse (γ : ℝ → BlownUp Y) :
    unparametrisedOrbit he.neg (-u) (mirrorPath γ) =
      mirrorPath '' unparametrisedOrbit he u γ := by
  have key (s : ℝ) (g : Y → ℂ) : (fun t => (mirrorPath γ (t + s)).gauge he.neg (-u) g) =
      mirrorPath fun t => (γ (t + -s)).gauge he u g := funext fun t => by
    rw [mirrorPath, mirrorPath, gauge_mirror, neg_add]
  ext γ'
  constructor
  · rintro ⟨s, g, hg, rfl⟩
    exact ⟨_, ⟨-s, g, hg, rfl⟩, (key s g).symm⟩
  · rintro ⟨_, ⟨s, g, hg, rfl⟩, rfl⟩
    exact ⟨-s, g, hg, by rw [key, neg_neg]⟩

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem isConstantModuloGauge_reverse (γ : ℝ → BlownUp Y) :
    IsConstantModuloGauge he.neg (-u) (mirrorPath γ) ↔ IsConstantModuloGauge he u γ := by
  refine (Equiv.neg ℝ).forall_congr fun t => exists_congr fun g => and_congr_right fun _ => ?_
  rw [mirrorPath, mirrorPath, gauge_mirror, neg_zero, BlownUp.mirror_involutive.injective.eq_iff]
  rfl

omit [T2Space Y] [CompactSpace Y] in
/-- **The rigid trajectories on the reversed manifold.** -/
theorem parity_rigidTrajectories_reverse (a b : CriticalClass he u q) :
    parity (rigidTrajectories he.neg (-u) (reverse q) (mirrorClass he u q b)
      (mirrorClass he u q a)) = parity (rigidTrajectories he u q a b) := by
  rw [← parity_image_reverse (rigidTrajectories he u q a b)]
  refine congrArg parity (Set.ext fun P => ?_)
  constructor
  · rintro ⟨γ, h₁, h₂, h₃, rfl⟩
    obtain ⟨γ, rfl⟩ := mirrorPath_involutive.surjective γ
    exact ⟨_, ⟨γ, isTrajectory_reverse.1 h₁, (isConstantModuloGauge_reverse γ).not.1 h₂,
      hasDimension_reverse.1 h₃, rfl⟩, (unparametrisedOrbit_reverse γ).symm⟩
  · rintro ⟨_, ⟨γ, h₁, h₂, h₃, rfl⟩, rfl⟩
    exact ⟨_, isTrajectory_reverse.2 h₁, (isConstantModuloGauge_reverse γ).not.2 h₂,
      hasDimension_reverse.2 h₃, (unparametrisedOrbit_reverse γ).symm⟩

omit [T2Space Y] [CompactSpace Y] in
/-- The rigid reducible trajectories on the reversed manifold. -/
theorem parity_rigidReducibleTrajectories_reverse (a b : CriticalClass he u q) :
    parity (rigidReducibleTrajectories he.neg (-u) (reverse q) (mirrorClass he u q b)
      (mirrorClass he u q a)) = parity (rigidReducibleTrajectories he u q a b) := by
  have hr (γ : ℝ → BlownUp Y) : (∀ t, (mirrorPath γ t).radius = 0) ↔ ∀ t, (γ t).radius = 0 :=
    (Equiv.neg ℝ).forall_congr fun t => Iff.rfl
  rw [← parity_image_reverse (rigidReducibleTrajectories he u q a b)]
  refine congrArg parity (Set.ext fun P => ?_)
  constructor
  · rintro ⟨γ, h₁, h₂, h₀, h₃, rfl⟩
    obtain ⟨γ, rfl⟩ := mirrorPath_involutive.surjective γ
    exact ⟨_, ⟨γ, isTrajectory_reverse.1 h₁, (isConstantModuloGauge_reverse γ).not.1 h₂,
      (hr γ).1 h₀, hasReducibleDimension_reverse.1 h₃, rfl⟩, (unparametrisedOrbit_reverse γ).symm⟩
  · rintro ⟨_, ⟨γ, h₁, h₂, h₀, h₃, rfl⟩, rfl⟩
    exact ⟨_, isTrajectory_reverse.2 h₁, (isConstantModuloGauge_reverse γ).not.2 h₂,
      (hr γ).2 h₀, hasReducibleDimension_reverse.2 h₃, (unparametrisedOrbit_reverse γ).symm⟩

/-- **Data for the groups of the reversed manifold.** -/
theorem isFloerDatum_reverse {w : (x : Y) → TangentSpace (𝓡 3) x}
    {hw : IsRelativeVectorField (𝓡 3) w} (h : IsFloerDatum o (.mk w hw) he u q) :
    IsFloerDatum (-o) (.mk (-w) hw.neg) he.neg (-u) (reverse q) := by
  obtain ⟨ho, ⟨hu, hmk⟩, hsm, ht, ha⟩ := h
  refine ⟨fun x => ?_, ⟨hu.neg, Quotient.sound (SmoothEulerStructure.Homologous.neg
    (Quotient.exact hmk))⟩, hsm.neg_section, ht.reverse, isAdmissiblePerturbation_reverse.2 ha⟩
  have e : he.neg.toBasisAt (mem_univ x) =
      (he.toBasisAt (mem_univ x)).unitsSMul fun _ => -1 := Module.Basis.eq_of_apply_eq fun i => by
    rw [he.neg.toBasisAt_coe, Module.Basis.unitsSMul_apply, he.toBasisAt_coe]
    simp
  change _ = -o.toFun x
  rw [← ho, e, Module.Basis.orientation_reindex, Module.Basis.orientation_reindex,
    Module.Basis.orientation_unitsSMul, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    (by decide : Odd 3).neg_one_pow, inv_neg_one, Module.Ray.neg_units_smul, one_smul,
    Orientation.reindex_neg]

end Data

/-- **Duality of monopole Floer groups.**  The “from” cohomology of a manifold is the homology of
the “to” complex of the reversed manifold. -/
theorem isHatCohomologyModTwo_iff [ConnectedSpace Y] {w : (x : Y) → TangentSpace (𝓡 3) x}
    (hw : IsRelativeVectorField (𝓡 3) w) (V : ModuleCat.{w} (ZMod 2)) :
    letI : MeasurableSpace Y := borel Y
    haveI : BorelSpace Y := ⟨rfl⟩
    IsHatCohomologyModTwo o (.mk w hw) V ↔
      ∃ (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
        (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
        (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y),
        IsFloerDatum (-o) (.mk (-w) hw.neg) he u q ∧
          Nonempty (matrixHomology (checkMatrix (irreducibleClasses he u q) (stableClasses he u q)
            (unstableClasses he u q) (fun a b => parity (rigidTrajectories he u q a b))
            fun a b => parity (rigidReducibleTrajectories he u q a b)) ≃ₗ[ZMod 2] V) := by
  let _ : MeasurableSpace Y := borel Y
  have _ : BorelSpace Y := ⟨rfl⟩
  constructor
  · rintro ⟨-, e, he, u, q, hD, ⟨φ⟩⟩
    obtain ⟨ψ⟩ := nonempty_hatCohomology_equiv_checkHomology (mirrorClass he u q)
      (fun _ => mirrorClass_mem_irreducibleClasses) (fun _ => mirrorClass_mem_stableClasses)
      (fun _ => mirrorClass_mem_unstableClasses)
      (n' := fun a b => parity (rigidTrajectories he.neg (-u) (reverse q) a b))
      (nb' := fun a b => parity (rigidReducibleTrajectories he.neg (-u) (reverse q) a b))
      parity_rigidTrajectories_reverse parity_rigidReducibleTrajectories_reverse
    exact ⟨-e, he.neg, -u, reverse q, isFloerDatum_reverse hD, ⟨ψ.symm.trans φ⟩⟩
  · rintro ⟨e, he, u, q, hD, ⟨φ⟩⟩
    have hD' := isFloerDatum_reverse hD
    simp only [Orientation.neg_neg, neg_neg] at hD'
    let σ := mirrorClass he u q
    obtain ⟨ψ⟩ := nonempty_hatCohomology_equiv_checkHomology σ.symm
      (fun a => by rw [← mirrorClass_mem_irreducibleClasses, σ.apply_symm_apply])
      (fun a => by rw [← mirrorClass_mem_unstableClasses, σ.apply_symm_apply])
      (fun a => by rw [← mirrorClass_mem_stableClasses, σ.apply_symm_apply])
      (n' := fun a b => parity (rigidTrajectories he u q a b))
      (nb' := fun a b => parity (rigidReducibleTrajectories he u q a b))
      (fun a b => by rw [← parity_rigidTrajectories_reverse, σ.apply_symm_apply,
        σ.apply_symm_apply]) (fun a b => by
          rw [← parity_rigidReducibleTrajectories_reverse, σ.apply_symm_apply, σ.apply_symm_apply])
    exact ⟨‹_›, -e, he.neg, -u, reverse q, hD', ⟨ψ.trans φ⟩⟩

end MonopoleFloer
