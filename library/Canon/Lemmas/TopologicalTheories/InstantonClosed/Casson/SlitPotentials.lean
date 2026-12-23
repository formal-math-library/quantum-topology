/-
Potentials of periods on the two halves of a slit tube.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.PrescribedPeriods

/-!
# Potentials on two overlapping sets about a loop

A loop in a flat set passes through one simply connected open set, a second one and the first
again.  Potentials of periods on the two sets which agree on one part of the overlap differ on
the other by the parallel function through the period of the loop.

## Main results

* `FarTopology.InstantonClosed.Casson.exists_slitPotentials`: the two potentials.
-/

open scoped Manifold ContDiff Quaternion Topology unitInterval
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {Q : Type*} [TopologicalSpace Q] {U : Set M} {A : Q → Form M}
  {τ : Q → PathTransport U (unitary ℍ[ℝ])} {P : Q → ∀ {a b : U}, Path a b → ℍ[ℝ]}

omit [T2Space M] in
/-- **Potentials on the two sets about a loop**: equal on one part of the overlap, they differ on
the other by the parallel function through the period of the loop. -/
theorem exists_slitPotentials (hA : ∀ q, IsConnection (A q)) (hU : IsOpen U)
    (hAc : ∀ a, ContinuousOn (fun p : Q × M => A p.1 a p.2) (univ ×ˢ U))
    (hflat : ∀ q, ∀ z ∈ U, ∀ a, starCurvature e (A q) a z = 0)
    (hτ : ∀ q, IsFlatTransport e (A q) Subtype.val (τ q))
    (hre : ∀ q {a b : U} (r : Path a b), (P q r).re = 0)
    (hPc : ∀ {a b : U} (r : Path a b), Continuous fun q => P q r)
    (hlaw : ∀ q {a b d : U} (r : Path a b) (r' : Path b d),
      P q (r.trans r') = transportVector ((τ q).toFun r') (P q r) + P q r')
    (hhom : ∀ q {a b : U} {r r' : Path a b}, r.Homotopic r' → P q r = P q r')
    {T : Set M} (hT : IsOpen T) {k : Q → M → unitary ℍ[ℝ]}
    (hk : ∀ q, IsUnitGauge e (A q) T (k q)) {N N' : Set M} (hN : IsOpen N)
    (hNs : IsSimplyConnected N) (hNU : N ⊆ U) (hN' : IsOpen N') (hNs' : IsSimplyConnected N')
    (hNU' : N' ⊆ U) {x : U} (p : Path x x) (hk1 : ∀ q, k q x = 1) {a b : I}
    (h₀ : ∀ t, (p.subpath 0 a t : M) ∈ N) (h₁ : ∀ t, (p.subpath a b t : M) ∈ N')
    (h₂ : ∀ t, (p.subpath b 1 t : M) ∈ N) (hpT : ∀ t, (p t : M) ∈ T)
    {W W' : Set M} (hW : IsPathConnected W) (hW' : IsPathConnected W')
    (hWN : W ⊆ N ∩ N' ∩ T) (hWN' : W' ⊆ N ∩ N' ∩ T) (hbW : (p b : M) ∈ W)
    (haW : (p a : M) ∈ W') :
    ∃ ψ ψ' : Q → M → ℍ[ℝ], IsPathPotential τ P N ψ ∧ IsPathPotential τ P N' ψ' ∧
      (∀ q, ∀ z ∈ W, ψ q z = ψ' q z) ∧
      ∀ q, ∀ z ∈ W', ψ q z - ψ' q z = transportVector (k q z) (P q p) := by
  have hτc : ∀ {y y' : U} (r : Path y y'), Continuous fun q => ((τ q).toFun r : ℍ[ℝ]) := fun r =>
    continuous_toFun hA hU hAc hflat hτ r
  have hx : (x : M) ∈ N := by simpa using h₀ 0
  obtain ⟨ψ, hψ, hψx⟩ := exists_pathPotential hτc hre hPc hlaw hhom hN hNs hNU x hx
    (v := fun _ => 0) (fun _ => by simp) continuous_const
  have hb : (p b : M) ∈ N' := (hWN hbW).1.2
  obtain ⟨ψ', hψ', hψb⟩ := exists_pathPotential hτc hre hPc hlaw hhom hN' hNs' hNU' (p b) hb
    (v := fun q => ψ q (p b)) (fun q => hψ.re_eq_zero q _)
    (hψ.continuous_value _ (hWN hbW).1.1)
  -- along a path in the overlap the difference is carried by the gauge of the tube
  have hdiff : ∀ q {V : Set M}, IsPathConnected V → V ⊆ N ∩ N' ∩ T → ∀ {y : U}, (y : M) ∈ V →
      ∀ z ∈ V, ψ q z - ψ' q z =
        transportVector ((k q y)⁻¹ * k q z) (ψ q y - ψ' q y) := by
    intro q V hV hVN y hy z hz
    obtain ⟨r, hr⟩ := hV.joinedIn y hy z hz
    let r' : Path y (⟨z, hNU (hVN hz).1.1⟩ : U) :=
      ⟨⟨fun t => ⟨r t, hNU (hVN (hr t)).1.1⟩, r.continuous.subtype_mk _⟩,
        Subtype.ext r.source, Subtype.ext r.target⟩
    have h1 := hψ.map_path q r' fun t => (hVN (hr t)).1.1
    have h2 := hψ'.map_path q r' fun t => (hVN (hr t)).1.2
    simp only at h1 h2
    rw [h1, h2, hτ q hT (hk q) r' fun t => (hVN (hr t)).2, add_sub_add_right_eq_sub,
      ← transportVector_sub]
    rfl
  refine ⟨ψ, ψ', hψ, hψ', fun q z hz => sub_eq_zero.1 ?_, fun q z hz => ?_⟩
  · rw [hdiff q hW hWN hbW z hz, hψb, sub_self]
    simp [transportVector]
  set δ := ψ q (p a) - ψ' q (p a) with hδ
  have hsub : ∀ u v t, (p.subpath u v t : M) ∈ T := fun u v t => by
    obtain ⟨r, -, hr⟩ : p.subpath u v t ∈ p '' uIcc u v := p.range_subpath u v ▸ mem_range_self t
    rw [← hr]
    exact hpT r
  have hcongr : ∀ {u u' w w' : U} (r : Path u w) (r' : Path u' w'), u = u' → w = w' →
      (∀ t, r t = r' t) → P q r = P q r' ∧ (τ q).toFun r = (τ q).toFun r' := by
    rintro u u' w w' r r' rfl rfl hrr
    rw [Path.ext (funext hrr)]
    exact ⟨rfl, rfl⟩
  have e1 := hψ.map_path q (p.subpath 0 a) h₀
  have e2 := hψ'.map_path q (p.subpath a b) h₁
  have e3 := hψ.map_path q (p.subpath b 1) h₂
  have hs0 : ψ q (p 0) = 0 := by
    rw [p.source]
    exact hψx q
  have ht0 : ψ q (p 1) = 0 := by
    rw [p.target]
    exact hψx q
  have hz0 : ∀ u : unitary ℍ[ℝ], transportVector u 0 = 0 := fun u => by simp [transportVector]
  rw [hs0, hz0, zero_add] at e1
  rw [ht0] at e3
  rw [show ψ' q (p a) = ψ q (p a) - δ by simp [δ], hψb, transportVector_sub, e1] at e2
  rw [e2, transportVector_add, transportVector_sub, ← transportVector_mul,
    ← transportVector_mul] at e3
  -- the loop in three pieces
  have hP : P q (p.subpath 0 1) = transportVector ((τ q).toFun (p.subpath b 1))
      (transportVector ((τ q).toFun (p.subpath a b)) (P q (p.subpath 0 a)) + P q (p.subpath a b)) +
        P q (p.subpath b 1) := by
    rw [← hhom q ⟨Path.Homotopy.subpathTransSubpath p 0 b 1⟩, hlaw,
      ← hhom q ⟨Path.Homotopy.subpathTransSubpath p 0 a b⟩, hlaw]
  rw [(hcongr (p.subpath 0 1) p p.source p.target fun t => by
      simp [Path.subpath_zero_one]).1, transportVector_add, ← transportVector_mul] at hP
  have hδP : P q p = transportVector ((τ q).toFun (p.subpath a b) *
      (τ q).toFun (p.subpath b 1)) δ := by
    rw [hP]
    linear_combination (norm := abel) -e3
  rw [hdiff q hW' hWN' haW z hz, ← hδ, hδP, hτ q hT (hk q) _ (hsub a b),
    hτ q hT (hk q) _ (hsub b 1), ← transportVector_mul]
  simp only [Function.comp_apply, p.target, hk1, mul_one, mul_assoc, mul_inv_cancel_left]

end FarTopology.InstantonClosed.Casson

end
