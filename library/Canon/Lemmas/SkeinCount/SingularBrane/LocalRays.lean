/-
The chains of the rays of a vector field near a zero.
-/
import Canon.Lemmas.Manifold.TransverseZero
import Canon.Lemmas.SkeinCount.SingularBrane.RayModel

/-!
# The rays of a vector field near a zero

Let `Φ` be a map of the tangent vectors near a transverse zero of a vector field `ξ` to a space `X`.
The chains of the rays in coordinates become chains in `X`.

## Main results

* `SkeinsOnBranes.exists_modelMap`: the coordinates.
* `SkeinsOnBranes.exists_localRays`: the chains.
-/

open AlgebraicTopology Bundle Set Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinsOnBranes

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {X : Type} [TopologicalSpace X] {ξ : ∀ m : M, TangentSpace I m} {z : M}
  {D : Set (TangentBundle I M)} {Φ : TangentBundle I M → X}

/-- **The coordinates near a transverse zero** `z` of the field `ξ`: the components `y` of the field
near `z`, and a map `Ψ` of pairs of vectors which reads `Φ` in these coordinates. -/
theorem exists_modelMap (hξ : ContMDiff I I.tangent ∞ fun m => (⟨m, ξ m⟩ : TangentBundle I M))
    (h : Transverse I I I.tangent (fun m => (⟨m, ξ m⟩ : TangentBundle I M)) fun m => ⟨m, 0⟩)
    (hi : I.IsInteriorPoint z) (hz : ξ z = 0) (hD : IsOpen D) (hzD : ⟨z, 0⟩ ∈ D)
    (hΦ : ContinuousOn Φ D) :
    ∃ U ∈ 𝓝 z, ∃ (y : C(U, V)) (Ψ : C(V × V, X)),
      (∀ m : U, ξ m = 0 → y m = 0) ∧ (∀ m : U, y m = 0 → (m : M) = z) ∧
      (∀ (m : U) (c : ℝ), |c| ≤ 1 → Φ ⟨m, c • ξ m⟩ = Ψ (y m, c • y m)) ∧
      ∀ p, ∃ v ∈ D, Φ v = Ψ p ∧
        ∃ L : TangentSpace I v.1 ≃ₗ[ℝ] V, L (ξ v.1) = p.1 ∧ L v.2 = p.2 := by
  obtain ⟨κ, hκz, hκ⟩ := exists_diagonalChart hξ h hi hz
  have hκ0 : κ ⟨z, 0⟩ = 0 := by
    obtain ⟨L, hL⟩ := hκ _ hκz
    exact (hL 0).2.trans (Prod.ext ((congrArg L hz).trans (map_zero L)) (map_zero L))
  have hN : κ.symm ⁻¹' D ∩ κ.target ∈ 𝓝 (0 : V × V) := by
    rw [← hκ0]
    refine Filter.inter_mem ((κ.continuousAt_symm (κ.map_source hκz)).preimage_mem_nhds ?_)
      (κ.open_target.mem_nhds (κ.map_source hκz))
    rw [κ.left_inv hκz]
    exact hD.mem_nhds hzD
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hN
  -- the retraction to a ball
  let r : V × V → ℝ := fun p => δ / max δ ‖p‖
  have hmax (p : V × V) : 0 < max δ ‖p‖ := lt_max_of_lt_left hδ
  have hr (p : V × V) : 0 < r p := div_pos hδ (hmax p)
  have hrp (p : V × V) : r p • p ∈ Metric.closedBall (0 : V × V) δ := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hr p).le, div_mul_eq_mul_div,
      div_le_iff₀ (hmax p)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hδ.le
  have hrc : Continuous fun p => r p • p :=
    (continuous_const.div (continuous_const.max continuous_norm) fun p => (hmax p).ne').smul
      continuous_id
  let s : M → TangentBundle I M := fun m => ⟨m, 0⟩
  have hs : Continuous s := Trivialization.continuous_zeroSection ℝ
  let U : Set M := s ⁻¹' (κ.source ∩ κ ⁻¹' Metric.ball 0 δ)
  have hU : IsOpen U := (κ.isOpen_inter_preimage Metric.isOpen_ball).preimage hs
  let y : C(U, V) := ⟨fun m => (κ (s m)).1, continuous_fst.comp
    (κ.continuousOn.comp_continuous (hs.comp continuous_subtype_val) fun m => m.2.1)⟩
  have hy (m : U) : ∃ L : TangentSpace I m.1 ≃ₗ[ℝ] V, y m = L (ξ m) ∧ ∀ v : TangentSpace I m.1,
      (⟨m, v⟩ : TangentBundle I M) ∈ κ.source ∧ κ ⟨m, v⟩ = (y m, L v) := by
    obtain ⟨L, hL⟩ := hκ (s m) m.2.1
    have h : y m = L (ξ m) := congrArg Prod.fst (hL 0).2
    exact ⟨L, h, fun v => ⟨(hL v).1, h ▸ (hL v).2⟩⟩
  refine ⟨U, hU.mem_nhds ⟨hκz, by simp [s, hκ0, hδ]⟩, y, ⟨fun p => Φ (κ.symm (r p • p)),
    hΦ.comp_continuous (κ.continuousOn_symm.comp_continuous hrc fun p => (hball (hrp p)).2)
      fun p => (hball (hrp p)).1⟩, fun m hm => ?_, fun m hm => ?_, fun m c hc => congrArg Φ ?_,
    fun p => ?_⟩
  · obtain ⟨L, hL, -⟩ := hy m
    rw [hL, hm, map_zero]
  · obtain ⟨L, -, hL⟩ := hy m
    have h := (hL 0).2
    rw [hm, map_zero] at h
    exact congrArg TotalSpace.proj (κ.injOn (hL 0).1 hκz (h.trans hκ0.symm))
  · obtain ⟨L, hyL, hL⟩ := hy m
    have hym : ‖y m‖ ≤ δ := (norm_fst_le _).trans (mem_ball_zero_iff.1 m.2.2).le
    have hn : ‖(y m, c • y m)‖ ≤ δ := max_le hym ((norm_smul _ _).trans_le
      ((mul_le_of_le_one_left (norm_nonneg _) hc).trans hym))
    have hr1 : r (y m, c • y m) = 1 := by simp only [r, max_eq_left hn, div_self hδ.ne']
    rw [hr1, one_smul, ← κ.left_inv (hL (c • ξ m)).1, (hL _).2, map_smul, hyL]
  · have ht := (hball (hrp p)).2
    obtain ⟨L, hL⟩ := hκ _ (κ.map_target ht)
    have h := (hL (κ.symm (r p • p)).2).2.symm.trans (κ.right_inv ht)
    refine ⟨_, (hball (hrp p)).1, rfl,
      L.trans (LinearEquiv.smulOfNeZero ℝ V (r p)⁻¹ (inv_ne_zero (hr p).ne')), ?_, ?_⟩
    · exact (inv_smul_eq_iff₀ (hr p).ne').2 (congrArg Prod.fst h)
    · exact (inv_smul_eq_iff₀ (hr p).ne').2 (congrArg Prod.snd h)

/-- **The chains of the rays near a transverse zero** `z` of the field `ξ`.  Let `b` be a chain near
`z` whose boundary misses `z`.  Its images under the ends `Φ (u ξ)` and `Φ (-u ξ)` of the rays have
for sum the boundary of a chain in the image of the rays through `ξ` and a chain in the image of the
opposite rays, up to images of vectors that are not zero. -/
theorem exists_localRays {d : ℕ} (hV : finrank ℝ V = d + 1) (hd : Even d)
    (hξ : ContMDiff I I.tangent ∞ fun m => (⟨m, ξ m⟩ : TangentBundle I M))
    (h : Transverse I I I.tangent (fun m => (⟨m, ξ m⟩ : TangentBundle I M)) fun m => ⟨m, 0⟩)
    (hi : I.IsInteriorPoint z) (hz : ξ z = 0) (hD : IsOpen D) (hzD : ⟨z, 0⟩ ∈ D)
    (hΦ : ContinuousOn Φ D) :
    ∃ U ∈ 𝓝 z, (∀ m ∈ U, ξ m = 0 → m = z) ∧
      ∀ (u : C(M, ℝ)) (Γ₁ Γ₂ : C(M, X)), (∀ m, 0 < u m ∧ u m ≤ 1) →
        (∀ m, Γ₁ m = Φ ⟨m, u m • ξ m⟩) → (∀ m, Γ₂ m = Φ ⟨m, -u m • ξ m⟩) →
        ∀ b ∈ singularChainsIn M U (d + 1), succBoundary M d b ∈ singularChainsIn M {z}ᶜ d →
          ∃ e₁ e₂ : singularChain X (d + 2),
            e₁ ∈ singularChainsIn X (Φ '' {v ∈ D | SameRay ℝ (ξ v.1) v.2}) (d + 2) ∧
            e₂ ∈ singularChainsIn X (Φ '' {v ∈ D | SameRay ℝ (ξ v.1) (-v.2)}) (d + 2) ∧
            succBoundary X (d + 1) e₁ ∈
              singularChainsIn X (Φ '' {v ∈ D | ξ v.1 = 0 ∨ v.2 ≠ 0}) (d + 1) ∧
            succBoundary X (d + 1) e₂ ∈
              singularChainsIn X (Φ '' {v ∈ D | ξ v.1 = 0 ∨ v.2 ≠ 0}) (d + 1) ∧
            succBoundary X (d + 1) (e₁ + e₂) -
              (singularChainPush (d + 1) Γ₁ b + singularChainPush (d + 1) Γ₂ b) ∈
              singularChainsIn X (Φ '' {v ∈ D | v.2 ≠ 0}) (d + 1) := by
  obtain ⟨U, hU, y, Ψ, hy, hyz, hΨ, hΨD⟩ := exists_modelMap hξ h hi hz hD hzD hΦ
  refine ⟨U, hU, fun m hm hm0 => hyz ⟨m, hm⟩ (hy ⟨m, hm⟩ hm0),
    fun u Γ₁ Γ₂ hu hΓ₁ hΓ₂ b hb hbz => ?_⟩
  let f : C(U, M) := (ContinuousMap.id M).restrict U
  obtain ⟨b, rfl⟩ : ∃ b', singularChainPush (d + 1) f b' = b := hb
  have hb' : succBoundary U d b ∈ singularChainsIn U {m | y m ≠ 0} d := by
    refine mem_singularChainsIn_of_singularChainPush_mem (f := f) Subtype.val_injective ?_
    have h1 : succBoundary M d (singularChainPush (d + 1) f b) =
        singularChainPush d f (succBoundary U d b) := singularChainBoundary_singularChainPush _ f b
    rw [← h1]
    refine singularChainsIn_mono (fun m hm => ?_) d
      (mem_singularChainsIn_inter hbz (succBoundary_mem ⟨b, rfl⟩))
    exact ⟨⟨m, hm.2⟩, fun h => hm.1 (hyz _ h), rfl⟩
  obtain ⟨e₁, e₂, h1, h2, h3, h4, h5⟩ := exists_rayModel hV hd y (c := u.comp f)
    (fun m => (hu m).1) hb'
  -- the images under the map of the model
  have hmem {P : V × V → Prop} {Q : TangentBundle I M → Prop}
      (hPQ : ∀ v (L : TangentSpace I v.1 ≃ₗ[ℝ] V), P (L (ξ v.1), L v.2) → Q v) :
      MapsTo Ψ {p | P p} (Φ '' {v ∈ D | Q v}) := fun p hp => by
    obtain ⟨v, hv, hΦv, L, hL1, hL2⟩ := hΨD p
    exact ⟨v, ⟨hv, hPQ v L (by rwa [hL1, hL2])⟩, hΦv⟩
  have hbd (e : singularChain (V × V) (d + 2)) :
      succBoundary X (d + 1) (singularChainPush (d + 2) Ψ e) =
        singularChainPush (d + 1) Ψ (succBoundary (V × V) (d + 1) e) :=
    singularChainBoundary_singularChainPush _ Ψ e
  have h0 : MapsTo Ψ {p | p.1 = 0 ∨ p.2 ≠ 0} (Φ '' {v ∈ D | ξ v.1 = 0 ∨ v.2 ≠ 0}) :=
    hmem fun v L hv => hv.imp (fun h => (map_eq_zero_iff L L.injective).1 h)
      fun h h' => h (by rw [h', map_zero])
  have hΓ {c : C(M, ℝ)} {Γ : C(M, X)} (hΓ : ∀ m, Γ m = Φ ⟨m, c m • ξ m⟩) (hc : ∀ m, |c m| ≤ 1) :
      singularChainPush (d + 1) Γ (singularChainPush (d + 1) f b) =
        singularChainPush (d + 1) Ψ (singularChainPush (d + 1) (y.prodMk (c.comp f • y)) b) := by
    rw [← singularChainPush_comp, ← singularChainPush_comp]
    congr 2
    exact ContinuousMap.ext fun m => (hΓ m).trans (hΨ m _ (hc m))
  have hu' (m : M) : |u m| ≤ 1 := (abs_of_pos (hu m).1).trans_le (hu m).2
  refine ⟨singularChainPush (d + 2) Ψ e₁, singularChainPush (d + 2) Ψ e₂,
    singularChainPush_mem_singularChainsIn _ Ψ (hmem fun v L => (SameRay.sameRay_map_iff L).1) h1,
    singularChainPush_mem_singularChainsIn _ Ψ (hmem fun v L hv => ?_) h2, ?_, ?_, ?_⟩
  · exact (SameRay.sameRay_map_iff L).1 (by rwa [map_neg])
  · rw [hbd]
    exact singularChainPush_mem_singularChainsIn _ Ψ h0 h3
  · rw [hbd]
    exact singularChainPush_mem_singularChainsIn _ Ψ h0 h4
  · rw [← map_add (singularChainPush (d + 2) Ψ), hbd, hΓ hΓ₁ hu', hΓ (c := -u) hΓ₂ fun m =>
      (abs_neg _).trans_le (hu' m), ← map_add (singularChainPush (d + 1) Ψ), ← map_sub]
    exact singularChainPush_mem_singularChainsIn _ Ψ
      (hmem fun v L hv h => hv (by rw [h, map_zero])) h5

end SkeinsOnBranes
