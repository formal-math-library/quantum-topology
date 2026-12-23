/-
The loops of a wall: their holonomies in families, and functions descending to the wall.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.LayerCurvature
import Canon.Lemmas.InstantonFloer.Closed.HolonomyLoop
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The loops of a wall

A wall is a local diffeomorphism from time and plane, periodic in the time and injective up to
the period.  The holonomy round the loop through a point is smooth in the point and in a
parameter of the connection, and periodic functions are functions on the wall.

* `FarTopology.InstantonClosed.Casson.contDiff_holonomy_shift`: the holonomies.
* `FarTopology.InstantonClosed.Casson.exists_contMDiffOn_descent`: functions on the wall.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed Function

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {Φ : ℝ × EuclideanSpace ℝ (Fin 2) → M}

/-- The value of a form on the velocity of a loop of the wall through a point. -/
theorem alongCurve_shift (hΦ : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ Φ)
    (A : Form M) (t : ℝ × EuclideanSpace ℝ (Fin 2))
    (r : ℝ) : alongCurve e A (fun σ => Φ (t.1 + σ, t.2)) r =
      layerPullback e Φ A (t.1 + r, t.2) (layerVec 0) := by
  have hl : HasDerivAt (fun σ : ℝ => (t.1 + σ, t.2)) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) r :=
    HasDerivAt.prodMk ((hasDerivAt_id r).const_add t.1) (hasDerivAt_const r t.2)
  have h : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun σ => Φ (t.1 + σ, t.2)) r (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) Φ (t.1 + r, t.2) (1, 0) := by
    have h1 := mfderiv_comp r (g := Φ) (f := fun σ : ℝ => (t.1 + σ, t.2))
      ((hΦ _).mdifferentiableAt (by simp)) hl.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hl.hasFDerivAt.fderiv] at h1
    refine (congrFun (congrArg DFunLike.coe h1) (1 : ℝ)).trans ?_
    exact congrArg (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) Φ (t.1 + r, t.2))
      (one_smul ℝ _)
  simp only [alongCurve, layerPullback, layerCoeff, layerVec, Matrix.cons_val_zero, h]

/-- The pull-back of a smooth family of forms is smooth. -/
theorem contDiff_layerPullback_family [FiniteDimensional ℝ W]
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ Φ) {A : W → Form M}
    (hA : ∀ a, ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : W × M => A p.1 a p.2)
    (v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ∞ fun p : W × (ℝ × EuclideanSpace ℝ (Fin 2)) => layerPullback e Φ (A p.1) p.2 v :=
  ContDiff.sum fun a _ => ((contDiff_layerCoeff hΦ v a).comp contDiff_snd).smul
    (contMDiff_iff_contDiff.1 ((hA a).comp
      (contDiff_fst.contMDiff.prodMk (hΦ.comp contDiff_snd.contMDiff))))

/-- **The holonomies round the loops of a wall are smooth**, with a parameter of the connection. -/
theorem contDiff_holonomy_shift [FiniteDimensional ℝ W]
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ Φ) {A : W → Form M}
    (hA : ∀ a, ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : W × M => A p.1 a p.2)
    (hA' : ∀ w, IsConnection (A w)) :
    ContDiff ℝ ∞ fun p : W × (ℝ × EuclideanSpace ℝ (Fin 2)) =>
      holonomy e (A p.1) fun r => Φ (p.2.1 + r, p.2.2) := by
  set a : ℝ × (W × (ℝ × EuclideanSpace ℝ (Fin 2))) → ℍ[ℝ] := fun z =>
    layerPullback e Φ (A z.2.1) (z.2.2.1 + z.1, z.2.2.2) (layerVec 0)
  have ha : ContDiff ℝ ∞ a := (contDiff_layerPullback_family e hΦ hA (layerVec 0)).comp
    (f := fun z : ℝ × (W × (ℝ × EuclideanSpace ℝ (Fin 2))) => (z.2.1, (z.2.2.1 + z.1, z.2.2.2)))
    (by fun_prop)
  have hre : ∀ z, (a z).re = 0 := fun z => re_layerPullback (hA' _) _ _
  rw [show (fun p : W × (ℝ × EuclideanSpace ℝ (Fin 2)) =>
      holonomy e (A p.1) fun r => Φ (p.2.1 + r, p.2.2)) =
    fun p => LinearTransport.transport 0 a (2 * Real.pi, p) from funext fun p =>
      holonomy_eq_of_isTransport e (fun b => ((hA' p.1) b).1.continuous)
        ((hΦ.comp (f := fun r : ℝ => (p.2.1 + r, p.2.2))
          (contDiff_const.add contDiff_id |>.prodMk contDiff_const).contMDiff).of_le (by simp))
        (u := fun r => LinearTransport.transport 0 a (r, p))
        ⟨LinearTransport.transport_zero 0 ha hre p, fun τ _ => by
          rw [show (Φ ∘ fun r : ℝ => (p.2.1 + r, p.2.2)) = fun r => Φ (p.2.1 + r, p.2.2) from rfl,
            alongCurve_shift e hΦ]
          exact (LinearTransport.hasDerivAt_transport 0 ha τ p).hasDerivWithinAt⟩]
  exact (LinearTransport.contDiff_transport 0 ha).comp
    (f := fun p : W × (ℝ × EuclideanSpace ℝ (Fin 2)) => ((2 * Real.pi : ℝ), p)) (by fun_prop)

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Periodic functions are functions on the wall**: a smooth function of a parameter and of
time and plane which has the period of the time is composed from a function smooth on the
wall. -/
theorem exists_contMDiffOn_descent {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hΦ : IsLocalDiffeomorph 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ Φ)
    (hinj : ∀ t t', Φ t = Φ t' → t.2 = t'.2 ∧ ∃ k : ℤ, t'.1 = t.1 + k * (2 * Real.pi))
    {F : W → ℝ × EuclideanSpace ℝ (Fin 2) → V}
    (hF : ContDiff ℝ ∞ fun p : W × (ℝ × EuclideanSpace ℝ (Fin 2)) => F p.1 p.2)
    (hFp : ∀ w y, Periodic (fun τ => F w (τ, y)) (2 * Real.pi)) :
    ∃ G : W → M → V,
      ContMDiffOn (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, V) ∞ (fun p : W × M => G p.1 p.2)
        (univ ×ˢ range Φ) ∧ ∀ w t, G w (Φ t) = F w t := by
  have hwd : ∀ w t t', Φ t = Φ t' → F w t' = F w t := fun w t t' h => by
    obtain ⟨h2, k, hk⟩ := hinj t t' h
    rw [show t' = (t.1 + k * (2 * Real.pi), t.2) from Prod.ext hk h2.symm]
    exact (hFp w t.2).int_mul k t.1
  refine ⟨fun w x => F w (invFun Φ x), ?_, fun w t =>
    hwd w t _ (invFun_eq (f := Φ) ⟨t, rfl⟩).symm⟩
  rintro ⟨w, x⟩ ⟨-, t, rfl⟩
  obtain ⟨d, htd, hd⟩ := hΦ t
  have hx : Φ t ∈ d.target := (hd htd) ▸ d.map_source htd
  have hsm : ContMDiffAt (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, W × (ℝ × EuclideanSpace ℝ (Fin 2))) ∞
      (fun p : W × M => (p.1, d.symm p.2)) (w, Φ t) := by
    exact contMDiffAt_fst.prodMk_space
      ((d.contMDiffOn_invFun.contMDiffAt (d.open_target.mem_nhds hx)).comp (w, Φ t) contMDiffAt_snd)
  refine ((hF.contMDiff.contMDiffAt.comp (w, Φ t) hsm).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [continuousAt_snd.preimage_mem_nhds (d.open_target.mem_nhds hx)] with p hp
  have hΦd : Φ (d.symm p.2) = p.2 := (hd (d.map_target hp)).trans (d.right_inv hp)
  exact hwd p.1 _ _ (hΦd.trans (invFun_eq (f := Φ) ⟨_, hΦd⟩).symm)

end FarTopology.InstantonClosed.Casson
