/-
Cylinder functions over a full part of an orbifold detect one-forms and tell connections apart.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.Separation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Tori.Noncompact
import Canon.Lemmas.WebFoams.Detection.Gauge

/-!
# Cylinder functions over a full part of an orbifold

A bundle over an orbifold of dimension three is trivialised over a full part.  Cylinder functions
over this part detect the one-forms which are orthogonal to the gauge orbit of a connection without
parallel sections.  They also tell such a connection apart from finitely many connections in other
gauge classes.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.exists_deriv_eval_ne_zero`: **the
  detection of one-forms**.
* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.exists_eval_separating`: **the cylinder
  function** of a connection.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold TopologicalSpace Filter
open InstantonFloer.Closed (CylinderData OrientedFrame Form)
open FarTopology.InstantonClosed (IsFlatPath curveTransport curveVariation loopVariation
  exists_covDeriv_eq_of_re_mul_eq_zero exists_gauge_of_re_transport_eq)
open FurtherProofs.InstantonKnot (exists_invariant_separating exists_seq_cylinderData
  re_conj_unit)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Trivialization

open OrbifoldSpace RegularPart

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {F : QuaternionBundle T} (V : F.Trivialization e) {a b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- Forms which are close on the orbifold are close over the part. -/
private theorem norm_sub_le {ε : ℝ} (h : ∀ x, ‖b x - a x‖ ≤ ε) (i : Fin 3) (x : U) :
    ‖(V.connection b - V.connection a) i x‖ ≤ ε := by
  rw [V.connection_sub]
  exact (V.norm_form_le i x).trans (h _)

variable [T2Space X] [PreconnectedSpace X] (hU : IsFull U) (ha : F.IsConnection a)
  (h0 : ∀ f, F.IsSmooth f → (∀ x, (f x).re = 0) → F.covForm a f = 0 → f = 0)
include hU ha h0

/-- **Detection of one-forms** which are orthogonal to the gauge orbit. -/
theorem exists_deriv_eval_ne_zero [CompactSpace X] (hb : F.IsConnection b)
    (hd : F.covDivergence a b = 0) (hb0 : b ≠ 0) : ∃ D : CylinderData U,
      deriv (fun s : ℝ => D.eval e (V.connection a + s • V.form b)) 0 ≠ 0 := by
  by_contra! h1
  have := hU.preconnectedSpace
  have : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional (𝓡 3)
  let R : (Fin 1 → ℍ[ℝ]) →L[ℝ] ℝ := (innerSL ℝ (1 : ℍ[ℝ])).comp (ContinuousLinearMap.proj 0)
  have hR (v) : R v = (v 0).re := by simp [R, Quaternion.inner_def]
  have h2 (x₀ c) (hc : IsFlatPath x₀ x₀ c) : (curveTransport e (V.connection a) c 1 *
      curveVariation e (V.connection a) (V.form b) c 1).re = 0 := by
    obtain ⟨D, hD, -, -⟩ := exists_seq_cylinderData e (c := fun _ : Fin 1 => c) (fun _ => hc)
      R.contDiff fun q v hq => by rw [hR, hR, re_conj_unit hq]
    have h2 := hD _ _ (V.isConnection_connection ha) (V.isConnection_form hb)
    rw [loopVariation, R.fderiv, hR, Quaternion.re_neg] at h2
    exact neg_eq_zero.1 (tendsto_nhds_unique h2
      (tendsto_const_nhds.congr fun n => (h1 (D n)).symm))
  obtain ⟨ξ, hξ, -, h3⟩ := exists_covDeriv_eq_of_re_mul_eq_zero e (V.isConnection_connection ha)
    (V.isIrreducible hU ha h0) (V.isConnection_form hb) h2
  exact hb0 (V.eq_zero_of_covDeriv hU ha hb hd hξ h3)

omit [T2Space X] in
/-- A loop tells a connection apart from a connection in another class. -/
private theorem exists_re_ne (hb : F.IsConnection b) (hab : ¬F.IsGaugeEquivalent a b) (x₀ : U) :
    ∃ c, IsFlatPath x₀ x₀ c ∧ (curveTransport e (V.connection b) c 1).re ≠
      (curveTransport e (V.connection a) c 1).re := by
  have := hU.preconnectedSpace
  by_contra! h1
  obtain ⟨g, hg, hgb⟩ := exists_gauge_of_re_transport_eq e (V.isConnection_connection ha)
    (V.isIrreducible hU ha h0) (V.isConnection_connection hb) x₀ h1
  obtain ⟨u, hu, -, hub⟩ := V.exists_mem_gaugeGroup hU ha hb hg hgb
  exact hab ⟨u, hu, hub⟩

/-- **A cylinder function** which is zero near a connection and one near finitely many connections
in other classes. -/
theorem exists_eval_separating {Γ : Set (X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])} (hΓ : Γ.Finite)
    (hΓa : ∀ γ ∈ Γ, F.IsConnection γ ∧ ¬F.IsGaugeEquivalent a γ) :
    ∃ D : CylinderData U, ∃ ε > 0, ∀ b, F.IsConnection b →
      ((∀ x, ‖b x - a x‖ ≤ ε) → D.eval e (V.connection b) = 0) ∧
        ∀ γ ∈ Γ, (∀ x, ‖b x - γ x‖ ≤ ε) → D.eval e (V.connection b) = 1 := by
  obtain ⟨x₀⟩ := V.nonempty
  have := hΓ.to_subtype
  have : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional (𝓡 3)
  choose c hc hre using fun γ : Γ => V.exists_re_ne hU ha h0 (hΓa γ γ.2).1 (hΓa γ γ.2).2 x₀
  let f := Finite.equivFin Γ
  obtain ⟨φ, hφ, hinv, h1, h2⟩ := exists_invariant_separating
    (fun j => curveTransport e (V.connection a) (c (f.symm j)) 1)
    (fun k j => curveTransport e (V.connection (f.symm k).1) (c (f.symm j)) 1)
    fun k => hre (f.symm k)
  obtain ⟨D, -, -, hD⟩ := exists_seq_cylinderData e (fun j => hc (f.symm j)) hφ hinv
  obtain ⟨ε₀, hε₀, h3⟩ := hD _ (V.isConnection_connection ha) h1
  choose ε hε h4 using fun k => hD _ (V.isConnection_connection (hΓa _ (f.symm k).2).1) (h2 k)
  obtain ⟨n, h3, h4⟩ := (h3.and (eventually_all.2 h4)).exists
  have h5 {r : ℝ} (hr : 0 < r) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ r :=
    (eventually_le_nhds hr).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hδ0, hδk⟩ := (eventually_mem_nhdsWithin.and
    ((h5 hε₀).and (eventually_all.2 fun k => h5 (hε k)))).exists
  refine ⟨D n, δ, hδ, fun b hb => ⟨fun h6 => h3 _ (V.isConnection_connection hb)
    fun i x => (V.norm_sub_le h6 i x).trans hδ0, fun γ hγ h6 => h4 (f ⟨γ, hγ⟩) _
      (V.isConnection_connection hb) fun i x => (V.norm_sub_le ?_ i x).trans (hδk _)⟩⟩
  rwa [f.symm_apply_apply]

end FurtherProofs.Orbifold.QuaternionBundle.Trivialization
