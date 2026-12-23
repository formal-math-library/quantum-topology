import Canon.Other.Proofs.Lemmas.Knot.CableSurface.PatternTube
import Canon.Other.Proofs.Lemmas.Manifold.ConvexBody
import Canon.Other.Proofs.Lemmas.Manifold.Torus.LineFamily

/-!
# The level sets in the cable space are surfaces

The slice `u = 1` of the cable space is the disc less `q` open discs, a surface. A level set whose
rate is not zero is locally homeomorphic to the slice along the rotation, so it is a surface with
boundary.

## Main results

* `Canon.CableSurface.isTopologicalManifoldWithBoundary_level`
-/

noncomputable section

open Set Topology

namespace Canon.CableSurface

variable (p : ℤ) (q : ℕ)

variable {p q}

theorem coord_eq_one (y : levelMap p q 1 0 ⁻¹' {1}) : y.1.1.1 = 1 := by
  have h : levelMap p q 1 0 y.1 = 1 := y.2
  simpa [levelMap] using h

theorem mem_slice {x : space p q} (hx : x.1.1 = 1) : x ∈ levelMap p q 1 0 ⁻¹' {1} := by
  simp [levelMap, hx]

/-- The chart of the slice off the rims of its small holes. -/
theorem exists_sliceChart_of_lt (y : levelMap p q 1 0 ⁻¹' {1})
    (hy : 1 / 2 < ‖orbitCoord p q y.1.1 - 1‖) :
    ∃ e : OpenPartialHomeomorph (levelMap p q 1 0 ⁻¹' {1}) ClosedDisc,
      y ∈ e.source := by
  classical
  set ρ : Circle × ℂ → ℝ := fun x => ‖orbitCoord p q x - 1‖
  have hρ : Continuous ρ := ((continuous_orbitCoord p q).sub continuous_const).norm
  let j : ClosedDisc → Circle × ℂ := fun c => (1, (c : ℂ))
  have hj : Continuous j := by fun_prop
  let inv : ClosedDisc → levelMap p q 1 0 ⁻¹' {1} := fun c =>
    if h : 1 / 2 < ρ (j c) then ⟨⟨j c, mem_closedBall_zero_iff.1 c.2, h.le⟩, mem_slice rfl⟩ else y
  have hz : ∀ z : levelMap p q 1 0 ⁻¹' {1},
      j ⟨z.1.1.2, mem_closedBall_zero_iff.2 z.1.2.1⟩ = z.1.1 :=
          fun z => Prod.ext (coord_eq_one z).symm rfl
  refine ⟨{
    toFun := fun z => ⟨z.1.1.2, mem_closedBall_zero_iff.2 z.1.2.1⟩
    invFun := inv
    source := {z | 1 / 2 < ρ z.1.1}
    target := {c | 1 / 2 < ρ (j c)}
    map_source' := fun z (hzρ : _ < _) => by
      show _ < ρ (j _)
      rwa [hz]
    map_target' := fun c (hc : 1 / 2 < ρ (j c)) => by
      show _ < ρ (inv c).1.1
      simp only [inv, dif_pos hc]
      exact hc
    left_inv' := fun z (hzρ : _ < _) => by
      simp only [inv]
      rw [dif_pos (by rwa [hz])]
      exact Subtype.ext (Subtype.ext (hz z))
    right_inv' := fun c (hc : 1 / 2 < ρ (j c)) => by simp only [inv, dif_pos hc]; rfl
    open_source := isOpen_lt continuous_const
      (hρ.comp (continuous_subtype_val.comp continuous_subtype_val))
    open_target := isOpen_lt continuous_const (hρ.comp hj)
    continuousOn_toFun := by fun_prop
    continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2
      (IsInducing.subtypeVal.continuousOn_iff.2 (hj.continuousOn.congr fun c hc => by
        simp only [Function.comp_apply, inv, dif_pos (show 1 / 2 < ρ (j c) from hc)])) },
    hy⟩

/-- The chart of the slice at the rim of a small hole. -/
theorem exists_sliceChart_of_eq (hq : 1 ≤ q) (hpq : IsCoprime p (q : ℤ))
    (y : levelMap p q 1 0 ⁻¹' {1}) (hy : 1 / 2 = ‖orbitCoord p q y.1.1 - 1‖) :
    ∃ e : OpenPartialHomeomorph (levelMap p q 1 0 ⁻¹' {1}) ClosedDisc,
      y ∈ e.source := by
  classical
  set ρ : Circle × ℂ → ℝ := fun x => ‖orbitCoord p q x - 1‖
  have hρ : Continuous ρ := ((continuous_orbitCoord p q).sub continuous_const).norm
  obtain ⟨g, hg, hfg, hgf⟩ := exists_tubeMap_eq p q hq hpq
  let W : Set (Circle × ℂ) := {x | ρ x < 1}
  have hW : IsOpen W := isOpen_lt hρ continuous_const
  have hy1 : y.1.1 ∈ W := by simp only [W, mem_ofPred, ρ]; linarith [hy]
  have hin : ∀ (x : space p q) (hx : x.1 ∈ W), 1 ≤ ‖(g ⟨x.1, hx⟩).2‖ := fun x hx => by
    have h := norm_orbitCoord_tubeMap_sub_one p q hq (g ⟨x.1, hx⟩)
    rw [hfg] at h
    by_contra hlt
    linarith [(norm_squeeze_lt_one_iff _).2 (not_le.1 hlt), x.2.2]
  set s₀ := (g ⟨y.1.1, hy1⟩).1
  have hroot : ∀ (x : Circle × ℂ) (hx : x ∈ W), x.1 = 1 → (g ⟨x, hx⟩).1 ^ (q : ℤ) = 1 :=
    fun x hx h1 => by
      have := congrArg Prod.fst (hfg ⟨x, hx⟩)
      simpa [tubeMap, h1] using this
  have hs₀ : s₀ ^ (q : ℤ) = 1 := hroot _ hy1 (coord_eq_one y)
  let fwd : levelMap p q 1 0 ⁻¹' {1} → ClosedDisc := fun z =>
    if hz : z.1.1 ∈ W then ⟨(g ⟨z.1.1, hz⟩).2⁻¹, mem_closedBall_zero_iff.2 (by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (hin z.1 hz))⟩ else ⟨0, by simp⟩
  have htgt : ∀ c : ClosedDisc, (c : ℂ) ≠ 0 →
      tubeMap p q (s₀, (c : ℂ)⁻¹) ∈ space p q ∧ ρ (tubeMap p q (s₀, (c : ℂ)⁻¹)) < 1 :=
    fun c hc => by
      have h1 : 1 ≤ ‖(c : ℂ)⁻¹‖ := by
        rw [norm_inv]
        exact (one_le_inv₀ (norm_pos_iff.2 hc)).2 (mem_closedBall_zero_iff.1 c.2)
      have h2 := norm_orbitCoord_tubeMap_sub_one p q hq (s₀, (c : ℂ)⁻¹)
      have h3 : 1 ≤ ‖squeeze (c : ℂ)⁻¹‖ := not_lt.1 fun h =>
        absurd ((norm_squeeze_lt_one_iff _).1 h) (not_lt.2 h1)
      have h4 := norm_squeeze_lt ((c : ℂ)⁻¹)
      refine ⟨⟨?_, by rw [h2]; linarith⟩, by simp only [ρ]; rw [h2]; linarith⟩
      have h5 := norm_orbitCoord p q (tubeMap p q (s₀, (c : ℂ)⁻¹))
      have h6 := norm_le_norm_add_norm_sub' (orbitCoord p q (tubeMap p q (s₀, (c : ℂ)⁻¹))) 1
      rw [norm_one] at h6
      by_contra h
      have : (2 : ℝ) ≤ (2 * ‖(tubeMap p q (s₀, (c : ℂ)⁻¹)).2‖) ^ q :=
        le_trans (by linarith [not_le.1 h]) (le_self_pow₀ (by linarith [not_le.1 h]) (by omega))
      linarith
  have hfst : ∀ z : ℂ, (tubeMap p q (s₀, z)).1 = 1 := fun z => by rw [tubeMap]; exact hs₀
  let inv : ClosedDisc → levelMap p q 1 0 ⁻¹' {1} := fun c =>
    if hc : (c : ℂ) ≠ 0 then ⟨⟨tubeMap p q (s₀, (c : ℂ)⁻¹), (htgt c hc).1⟩,
      mem_slice (x := ⟨tubeMap p q (s₀, (c : ℂ)⁻¹), (htgt c hc).1⟩) (hfst _)⟩ else y
  have hfwd : ∀ (z : levelMap p q 1 0 ⁻¹' {1}) (hz : z.1.1 ∈ W),
      (fwd z : ℂ) = (g ⟨z.1.1, hz⟩).2⁻¹ := fun z hz => by
    show Subtype.val (dite _ _ _) = _
    rw [dif_pos hz]
  have hne : ∀ z (hz : z.1.1 ∈ W), (fwd z : ℂ) ≠ 0 := fun z hz => by
    rw [hfwd z hz]
    refine inv_ne_zero fun h => ?_
    have := hin z.1 hz
    rw [h, norm_zero] at this
    norm_num at this
  have hinvW : ∀ (c : ClosedDisc) (hc : (c : ℂ) ≠ 0), ∃ h : (inv c).1.1 ∈ W,
      g ⟨(inv c).1.1, h⟩ = (s₀, (c : ℂ)⁻¹) := fun c hc => by
    have h : (inv c).1.1 = tubeMap p q (s₀, (c : ℂ)⁻¹) := by simp only [inv, dif_pos hc]
    refine ⟨h ▸ (htgt c hc).2, ?_⟩
    exact (congrArg g (Subtype.ext h)).trans (hgf (s₀, (c : ℂ)⁻¹) (htgt c hc).2)
  have hcont : ContinuousOn fwd {z | z.1.1 ∈ W} :=
    continuousOn_iff_continuous_domRestrict.2 (IsInducing.subtypeVal.continuous_iff.2 (by
      refine Continuous.congr ?_ fun z => (hfwd z.1 z.2).symm
      refine Continuous.inv₀ (continuous_snd.comp (hg.comp ((continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _))) fun z => ?_
      exact fun h0 => hne z.1 z.2 (by rw [hfwd z.1 z.2]; simpa using h0)))
  refine ⟨{
    toFun := fwd
    invFun := inv
    source := {z | ∃ hz : z.1.1 ∈ W, (g ⟨z.1.1, hz⟩).1 = s₀}
    target := {c | (c : ℂ) ≠ 0}
    map_source' := fun z hz => hne z hz.1
    map_target' := fun c hc => ⟨(hinvW c hc).1, by rw [(hinvW c hc).2]⟩
    left_inv' := fun z ⟨hz, hs⟩ => by
      simp only [inv, dif_pos (hne z hz)]
      refine Subtype.ext (Subtype.ext ?_)
      show tubeMap p q (s₀, (fwd z : ℂ)⁻¹) = z.1.1
      rw [hfwd z hz, inv_inv, ← hs]
      exact hfg ⟨z.1.1, hz⟩
    right_inv' := fun c hc => by
      obtain ⟨h, he⟩ := hinvW c hc
      refine Subtype.ext ?_
      rw [hfwd _ h, he]
      exact inv_inv _
    open_source := ?_
    open_target := isOpen_ne.preimage continuous_subtype_val
    continuousOn_toFun := hcont.mono fun z hz => hz.1
    continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2
      (IsInducing.subtypeVal.continuousOn_iff.2 (ContinuousOn.congr
        (f := fun c : ClosedDisc => tubeMap p q (s₀, (c : ℂ)⁻¹))
        ((continuous_tubeMap p q).comp_continuousOn (continuousOn_const.prodMk
          (continuous_subtype_val.continuousOn.inv₀ fun _ hc => hc)))
        fun c hc => by
          simp only [Function.comp_apply, inv, dif_pos (show (c : ℂ) ≠ 0 from hc)])) },
    ⟨hy1, rfl⟩⟩
  · -- the first coordinate takes finitely many values
    obtain ⟨r⟩ := TorusLineFamily.exists_roots_equiv (by omega : 0 < q) 1
    have : Finite {s : Circle // s ^ q = 1} := Finite.of_equiv _ r
    let O : Set (levelMap p q 1 0 ⁻¹' {1}) := {z | z.1.1 ∈ W}
    have hO : IsOpen O := hW.preimage (continuous_subtype_val.comp continuous_subtype_val)
    let π : O → {s : Circle // s ^ q = 1} := fun z => ⟨(g ⟨z.1.1.1, z.2⟩).1, by
      simpa using hroot _ z.2 (coord_eq_one z.1)⟩
    have hπ : Continuous π := (continuous_fst.comp (hg.comp ((continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _))).subtype_mk _
    convert hO.isOpenMap_subtype_val _
      ((isOpen_discrete {π ⟨y, hy1⟩}).preimage hπ) using 1
    ext z
    simp [π, O, Subtype.ext_iff, s₀]
    exact ⟨fun ⟨h, e⟩ => ⟨z.2, h, e⟩, fun ⟨_, h, e⟩ => ⟨h, e⟩⟩

/-- Near each point the slice is the closed disc. -/
theorem exists_sliceChart (hq : 1 ≤ q) (hpq : IsCoprime p (q : ℤ)) (y : levelMap p q 1 0 ⁻¹' {1}) :
    ∃ e : OpenPartialHomeomorph (levelMap p q 1 0 ⁻¹' {1}) ClosedDisc,
      y ∈ e.source :=
  (y.1.2.2).lt_or_eq.elim (exists_sliceChart_of_lt y) (exists_sliceChart_of_eq hq hpq y)

/-- Near each point a level set is the slice. -/
theorem exists_toSlice (hq : 1 ≤ q) {k : ℤ} (hk : k ≠ 0) (m : ℤ) {v : Circle}
    (x : levelMap p q k m ⁻¹' {v}) :
    ∃ e : OpenPartialHomeomorph (levelMap p q k m ⁻¹' {v}) (levelMap p q 1 0 ⁻¹' {1}),
      x ∈ e.source := by
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (x.1.1.1)⁻¹
  have hq0 : (q : ℤ) ≠ 0 := by omega
  obtain ⟨e, he, -⟩ := FlowLevel.exists_openPartialHomeomorph
    (φ := (rotation p q).restrict (isInvariant_space p q)) (c := ((q * k : ℤ) : ℝ))
    (c' := ((q * 1 : ℤ) : ℝ)) (h' := levelMap p q 1 0) (v' := 1)
    (by exact_mod_cast mul_ne_zero hq0 hk) (by exact_mod_cast mul_ne_zero hq0 one_ne_zero)
    (levelMap_rotation p q k m) (levelMap_rotation p q 1 0) x (t := θ / q) (by
      rw [levelMap_rotation]
      push_cast
      rw [mul_one, mul_div_cancel₀ _ (by exact_mod_cast hq0), hθ]
      simp [levelMap])
  exact ⟨e, he⟩

/-- A level set whose rate is not zero is a surface. -/
theorem isTopologicalManifoldWithBoundary_level (hq : 1 ≤ q) (hpq : IsCoprime p (q : ℤ)) {k : ℤ}
    (hk : k ≠ 0) (m : ℤ) (v : Circle) :
    IsTopologicalManifoldWithBoundary 2 (levelMap p q k m ⁻¹' {v}) := by
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  obtain ⟨e, he⟩ := exists_toSlice hq hk m x
  obtain ⟨d, hd⟩ := exists_sliceChart hq hpq (e x)
  obtain ⟨c, hc⟩ := isTopologicalManifoldWithBoundary_closedDisc.exists_chart (d (e x))
  exact ⟨e.trans (d.trans c), by simp [he, hd, hc]⟩

end Canon.CableSurface

end
