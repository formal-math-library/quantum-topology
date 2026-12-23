/-
There are finitely many classes of critical points on the blow-up with bounded rate.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.NearZero
import Canon.Lemmas.MonopoleFloer.Reducible.Operator
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.System
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration.SliceFixing.Minimiser

/-!
# Classes of critical points

If all critical points on the blow-up are non-degenerate, the functional is Morse, so there are
finitely many zeros of the gradient up to gauge.  Over an irreducible zero lies one critical point.
Those over a reducible zero are the eigenvectors of the Dirac operator, up to a phase one for each
eigenvalue, and a bounded interval contains finitely many eigenvalues.

## Main results

* `MonopoleFloer.CriticalClass.IsRepresentedBy.eq_of_rate_eq`: over one connection.
* `MonopoleFloer.exists_finite_connections`: the connections below the reducible classes.
* `MonopoleFloer.finite_criticalClass`: finitely many classes with bounded rate.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (hc : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c)

include hu hu0 hq hc

/-- Over one connection there is one class for each rate. -/
theorem CriticalClass.IsRepresentedBy.eq_of_rate_eq {a : Y → Fin 3 → ℝ} {φ φ' : Y → ℍ[ℝ]}
    {s s' : CriticalClass he u q} (h : s.IsRepresentedBy he u q ⟨a, 0, φ⟩)
    (h' : s'.IsRepresentedBy he u q ⟨a, 0, φ'⟩)
    (hr : rate he u q ⟨a, 0, φ⟩ = rate he u q ⟨a, 0, φ'⟩) : s = s' := by
  obtain ⟨h1, rfl⟩ := h
  obtain ⟨h1', rfl⟩ := h'
  obtain ⟨z, hz⟩ := ((isNondegenerate_reducible_iff hu hu0 hq h1).1 (hc _ h1)).2.2 φ' h1'.1.1.2
    (by rw [h1'.reducibleDirac_eq, hr])
  have h3 : ‖z‖ = 1 := by
    have h4 : ∫ y, ‖φ' y‖ ^ 2 ∂frameVolume e = 1 := h1'.1.2.2
    have h5 : ∫ y, ‖φ y‖ ^ 2 ∂frameVolume e = 1 := h1.1.2.2
    simp only [hz, SeibergWitten.Cylinder.norm_spinorSMul_eq
      (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 _)), mul_pow, integral_const_mul, h5,
      mul_one] at h4
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 h4
  refine Quot.sound ⟨fun _ => z, const_mem_gaugeGroup h3, ?_⟩
  exact BlownUp.ext (funext fun y => funext fun k => by
    simp [BlownUp.gauge, gaugeField, FrameHodge.frameDeriv_constant]) rfl hz

/-- Over a reducible zero there are finitely many classes with bounded rate. -/
private theorem finite_reducible {a : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
    (κ : ℝ) : {s : CriticalClass he u q | ∃ φ : Y → ℍ[ℝ], s.IsRepresentedBy he u q ⟨a, 0, φ⟩ ∧
      |rate he u q ⟨a, 0, φ⟩| ≤ κ}.Finite := by
  set T := reducibleOperator (he := he) hu hu0 hq ha with hT
  have := (solvableOperator_reducibleOperator (he := he) hu hu0 hq
    ha).toRegularOperator.finiteDimensional_spectralSubspace (-κ) κ
  refine ((SpectralFlow.finite_setOf_eigenspace_ne_bot (T.toPMap ⊤) (Icc (-κ) κ)).biUnion
    (t := fun μ => {s : CriticalClass he u q | ∃ φ : Y → ℍ[ℝ],
      s.IsRepresentedBy he u q ⟨a, 0, φ⟩ ∧ rate he u q ⟨a, 0, φ⟩ = μ}) fun μ _ =>
        Subsingleton.finite ?_).subset ?_
  · rintro s ⟨φ, h, h2⟩ s' ⟨φ', h', h2'⟩
    exact h.eq_of_rate_eq hu hu0 hq hc h' (h2.trans h2'.symm)
  · rintro s ⟨φ, hs, hκ⟩
    refine mem_biUnion (x := rate he u q ⟨a, 0, φ⟩) ⟨abs_le.1 hκ, ?_⟩ ⟨φ, hs, rfl⟩
    obtain ⟨h1, -⟩ := hs
    refine (Submodule.ne_bot_iff _).2 ⟨.mk he φ h1.1.1.2, SpectralFlow.mem_eigenspace_toPMap_iff.2
      (FarTopology.InstantonClosed.FrameFields.ext' h1.reducibleDirac_eq), fun h2 => ?_⟩
    exact spinor_ne_zero h1.1 (congrArg DFunLike.coe h2)

/-- **Finitely many connections** lie below the reducible classes, up to gauge. -/
theorem exists_finite_connections : ∃ A : Set (Y → Fin 3 → ℝ), A.Finite ∧
    (∀ a ∈ A, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) ∧
    ∀ (s : CriticalClass he u q) (c : BlownUp Y), s.IsRepresentedBy he u q c → c.radius = 0 →
      ∃ a ∈ A, ∃ φ : Y → ℍ[ℝ], s.IsRepresentedBy he u q ⟨a, 0, φ⟩ ∧
        rate he u q ⟨a, 0, φ⟩ = rate he u q c := by
  obtain ⟨S, hS⟩ := (isMorse_of_isNondegenerate hu hu0 hq hc).exists_isStationarySystem hu hu0 hq
  refine ⟨Prod.fst '' S, hS.finite.image _, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hS.isStationary x hx).smooth.1
  rintro s c ⟨h1, rfl⟩ hr
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨_, ⟨hy, g, hg, rfl⟩, -⟩ :=
    hS.existsUnique _ (mem_univ _) (isStationary_blowDown hu hu0 hq h1)
  have hy0 := hS.isStationary _ hy
  obtain ⟨a, r, φ⟩ := c
  obtain rfl : r = 0 := hr
  have ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a := h1.1.1.1
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ := h1.1.1.2
  have h2 : gaugeField he u g (BlownUp.blowDown ⟨a, 0, φ⟩) = ((gaugeField he u g (a, 0)).1, 0) :=
    Prod.ext rfl (funext fun y => by simp [gaugeField, BlownUp.blowDown, spinorSMul])
  have h3 := reducibleDirac_gaugeField hu hu0 hq ha hφ hg
  rw [h1.reducibleDirac_eq] at h3
  obtain ⟨h4, h5⟩ := isCriticalPoint_reducible hy0.smooth.1 (contMDiff_spinorSMul hn hg.1 hφ)
    (h2 ▸ hy0.gradient_eq_zero) (by
      simpa only [SeibergWitten.norm_spinorSMul (SeibergWitten.direction_sq_add_sq_add_sq he u
        (hu0 _)) (hg.2 _)] using h1.1.2.2)
      (h3.trans (funext fun y => SeibergWitten.spinorSMul_smul _ _ _ _))
  exact ⟨_, ⟨_, hy, rfl⟩, _, ⟨h4, (Quot.sound ⟨g, hg, rfl⟩).symm⟩, h5⟩

/-- **There are finitely many classes of critical points** with bounded rate. -/
theorem finite_criticalClass (κ : ℝ) : {s : CriticalClass he u q | ∃ c : BlownUp Y,
    s.IsRepresentedBy he u q c ∧ |rate he u q c| ≤ κ}.Finite := by
  obtain ⟨S, hS⟩ := (isMorse_of_isNondegenerate hu hu0 hq hc).exists_isStationarySystem hu hu0 hq
  obtain ⟨A, hA, hA', hA0⟩ := exists_finite_connections hu hu0 hq hc
  refine ((hS.finite.biUnion (t := fun x => {s : CriticalClass he u q |
    s.IsRepresentedBy he u q (blowUp e x)}) fun x _ => Subsingleton.finite ?_).union
      (hA.biUnion fun a ha => finite_reducible hu hu0 hq hc (hA' a ha) κ)).subset ?_
  · rintro s ⟨_, rfl⟩ s' ⟨_, rfl⟩
    rfl
  rintro s ⟨c, h, hκ⟩
  by_cases hr : c.radius = 0
  · obtain ⟨a, ha, φ, h1, h2⟩ := hA0 s c h hr
    exact Or.inr (mem_biUnion ha ⟨φ, h1, h2 ▸ hκ⟩)
  obtain ⟨h1, rfl⟩ := h
  obtain ⟨_, ⟨hy, g, hg, rfl⟩, -⟩ :=
    hS.existsUnique _ (mem_univ _) (isStationary_blowDown hu hu0 hq h1)
  have hm := (isCriticalPoint_iff h1.1 hr).1 h1
  have hm' : IsMonopole he u q (gaugeField he u g c.blowDown) :=
    ⟨hS.isStationary _ hy, fun h => hm.spinor_ne_zero (funext fun y =>
      norm_eq_zero.1 ((SeibergWitten.norm_spinorSMul (SeibergWitten.direction_sq_add_sq_add_sq he u
        (hu0 y)) (hg.2 y) _).symm.trans (norm_eq_zero.2 (congrFun h y))))⟩
  exact Or.inl (mem_biUnion hy ((isRepresentedBy_blowUp_iff hu0 hm hm' ⟨hm.isCriticalPoint,
    congrArg (Quot.mk _) (Subtype.ext (blowUp_blowDown h1.1 hr))⟩).2 ⟨g, hg, rfl⟩))

end MonopoleFloer
