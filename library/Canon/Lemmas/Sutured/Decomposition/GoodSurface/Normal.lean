/-
Positive normals of a decomposing surface read in a window.
-/
import Canon.Lemmas.Sutured.BoundaryCoordinate
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Compatible

/-!
# Positive normals in coordinates

Over the boundary a positive normal read in a window has depth zero off the annulus, depth at
least zero on it and is horizontal where the surface crosses an edge, the edges being the lines of
depth zero and height `±1`.  Conversely readings with these properties give a positive normal.

## Main results

* `Sutured.GoodSurface.Window.mem_boundary_chart_iff`: the boundary in a window.
* `Sutured.GoodSurface.Window.isModelNormal_read`: a positive normal satisfies the conditions.
* `Sutured.GoodSurface.Window.boundary_conditions_write`,
  `Sutured.GoodSurface.Window.isPositiveNormal_change`: the conditions give a positive normal.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Filter

noncomputable section

namespace Sutured.GoodSurface.Window

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ} (W : Window S)

/-- Without tori the boundary of the manifold has depth zero in a window. -/
theorem mem_boundary_chart_iff (hT : γ.tori = ∅) (x : EuclideanHalfSpace 3) :
    W.chart x ∈ (𝓡∂ 3).boundary M ↔ x.1 0 = 0 := by
  constructor
  · intro h
    rw [γ.boundary_eq, hT] at h
    rcases h with ((h | h) | h) | h
    · exact ((W.mem_rPlus_iff x).1 h).1
    · exact ((W.mem_rMinus_iff x).1 h).1
    · exact h.elim
    · obtain ⟨i, q, hq, he⟩ := mem_iUnion.1 h
      exact ((W.mem_annuli_iff x).1 (mem_iUnion.2 ⟨i, q, ⟨hq.1.le, hq.2.le⟩, he⟩)).1
  · intro hx
    have h := (W.isOutwardPointing_write_iff hx (EuclideanSpace.single 0 (-1 : ℝ))).2 (by simp)
    exact h.1

/-- The velocity along an edge is horizontal and not zero. -/
theorem exists_read_edge_velocity {i : Fin γ.numAnnuli} {z : Circle} {t : ℝ} (ht : t = 1 ∨ t = -1)
    {x : EuclideanHalfSpace 3} (hx : W.chart x = γ.collar i (z, t)) :
    ∃ a : ℝ, a ≠ 0 ∧ W.read (W.chart x)
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z * Circle.exp s, t)) 0 (1 : ℝ) :
        EuclideanSpace ℝ (Fin 3))) = a • EuclideanSpace.single 1 1 := by
  set c : ℝ → M := fun s => γ.collar i (z * Circle.exp s, t) with hc
  have hc0 : c 0 = W.chart x := by simp [hc, hx]
  have hcs : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ c :=
    (γ.collar i).contMDiff.comp ((contMDiff_const.mul contMDiff_circleExp).prodMk contMDiff_const)
  set k : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => (W.coords (c s)).1 with hk
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), c s ∈ range W.chart :=
    hcs.continuous.continuousAt.eventually_mem
      (W.isOpenEmbedding.isOpen_range.mem_nhds (hc0 ▸ mem_range_self x))
  have hconst : ∀ᶠ s in 𝓝 (0 : ℝ), k s 0 = 0 ∧ k s 2 = t := by
    filter_upwards [hnear] with s hs
    have hA : W.chart (W.coords (c s)) ∈ γ.annuli := by
      rw [W.chart_coords hs]
      refine mem_iUnion.2 ⟨i, (_, t), ?_, rfl⟩
      rcases ht with rfl | rfl <;> simp
    obtain ⟨h0, h2⟩ := (W.mem_annuli_iff _).1 hA
    refine ⟨h0, ?_⟩
    rw [abs_le] at h2
    rcases ht with rfl | rfl
    · have hR : W.chart (W.coords (c s)) ∈ γ.rPlus := by
        rw [W.chart_coords hs]
        exact (γ.mem_rPlus_iff i _).2 le_rfl
      exact le_antisymm h2.2 ((W.mem_rPlus_iff _).1 hR).2
    · have hR : W.chart (W.coords (c s)) ∈ γ.rMinus := by
        rw [W.chart_coords hs]
        exact (γ.mem_rMinus_iff i _).2 le_rfl
      exact le_antisymm ((W.mem_rMinus_iff _).1 hR).2 h2.1
  have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0 := (hcs 0).mdifferentiableAt (by simp)
  have hmem : c 0 ∈ range W.chart := hc0 ▸ mem_range_self x
  have hco : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) W.coords (c 0) :=
    ((W.contMDiffOn_coords _ hmem).contMDiffAt
      (W.isOpenEmbedding.isOpen_range.mem_nhds hmem)).mdifferentiableAt (by simp)
  have hd := ((𝓡∂ 3).hasMFDerivAt (x := W.coords (c 0))).comp 0
    (hco.hasMFDerivAt.comp 0 hcd.hasMFDerivAt)
  set w : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0 (1 : ℝ) with hw
  set q : EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡∂ 3) (𝓡∂ 3) W.coords (c 0) w with hq
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).comp
      ((mfderiv (𝓡∂ 3) (𝓡∂ 3) W.coords (c 0)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0))
  have hD : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) k 0 D := hd
  have hF : HasFDerivAt k D 0 := hasMFDerivAt_iff_hasFDerivAt.1 hD
  have hk' : HasDerivAt k q 0 := hF.hasDerivAt
  have hzero : ∀ j : Fin 3, (∀ᶠ s in 𝓝 (0 : ℝ), k s j = k 0 j) → q j = 0 := fun j hj => by
    have h1 := ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
      (x := k 0)).comp_hasDerivAt (0 : ℝ) hk'
    exact h1.unique ((hasDerivAt_const (0 : ℝ) (k 0 j)).congr_of_eventuallyEq hj)
  have h00 := hconst.self_of_nhds
  have hread : W.read (W.chart x) w = q := by
    refine ((W.frame _).symm_apply_eq).2 ?_
    have he : W.chart ∘ W.coords =ᶠ[𝓝 (c 0)] id := by
      filter_upwards [W.isOpenEmbedding.isOpen_range.mem_nhds hmem] with p hp using
        W.chart_coords hp
    have hcomp := mfderiv_comp (c 0) (W.contMDiff.mdifferentiable (by simp) _) hco
    rw [he.mfderiv_eq, mfderiv_id] at hcomp
    have h := DFunLike.congr_fun hcomp w
    rw [W.coords_chart, ← W.coords_chart x, ← hc0]
    exact h
  refine ⟨q 1, fun h1 => ?_, ?_⟩
  · have hq0 : q = 0 := by
      ext j
      fin_cases j
      exacts [hzero 0 (hconst.mono fun s hs => hs.1.trans h00.1.symm), h1,
        hzero 2 (hconst.mono fun s hs => hs.2.trans h00.2.symm)]
    have hw0 : w = 0 := by
      have := congrArg (W.write (W.chart x)) (hread.trans hq0)
      exact (W.write_read (W.chart x) w).symm.trans (this.trans (W.write_eq_zero_iff.2 rfl))
    have hi : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
        fun s : ℝ => ((z * Circle.exp s, t) : Circle × ℝ) :=
      (contMDiff_const.mul contMDiff_circleExp).prodMk contMDiff_const
    obtain ⟨b, hb, -⟩ := γ.positive i z t _
      (Manifold.exists_isOutwardPointing (γ.collar_subset i (mem_range_self (z, t)))).choose_spec
    exact b.ne_zero (Fin.cast finrank_euclideanSpace_fin.symm 1) ((hb _).trans hw0)
  · refine hread.trans ?_
    ext j
    fin_cases j
    · simpa using hzero 0 (hconst.mono fun s hs => hs.1.trans h00.1.symm)
    · simp
    · simpa using hzero 2 (hconst.mono fun s hs => hs.2.trans h00.2.symm)

variable {S₁ : DecomposingSurface γ} {G : ℝ → ℝ}

/-- A positive normal satisfies the model conditions over the boundary. -/
theorem isModelNormal_read (hΓ : W.Graph S₁ G)
    {ν : ∀ p : S₁.Surface, TangentSpace (𝓡∂ 3) (S₁.tube (p, 0))} (hν : S₁.IsPositiveNormal ν)
    {p : S₁.Surface} {x : EuclideanHalfSpace 3} (hx : W.chart x = S₁.tube (p, 0))
    (h0 : x.1 0 = 0) : IsModelNormal G (x.1 1) (x.1 2) (W.read (S₁.tube (p, 0)) (ν p)) := by
  have hb : p ∈ (𝓡∂ 2).boundary S₁.Surface := by
    refine (S₁.isDecomposingTube.2.2.2.1 (p, 0)).1 ?_
    rw [← hx]
    exact ((W.isOutwardPointing_write_iff h0 (EuclideanSpace.single 0 (-1 : ℝ))).2 (by simp)).1
  set b := W.read (S₁.tube (p, 0)) (ν p) with hbdef
  have hν' : (ν p : EuclideanSpace ℝ (Fin 3)) = W.write (W.chart x) b := by
    rw [hx]
    exact (W.write_read _ _).symm
  obtain ⟨-, hpos, hbd⟩ := hν
  obtain ⟨h1, h2, h3⟩ := hbd p hb
  have hout : ∀ a, Manifold.IsOutwardPointing (𝓡∂ 3) (S₁.tube (p, 0))
      (W.write (W.chart x) a : EuclideanSpace ℝ (Fin 3)) ↔ a 0 < 0 := fun a => by
    rw [← hx]
    exact W.isOutwardPointing_write_iff h0 a
  have hb0 : 0 ≤ b 0 := le_of_not_gt fun h => h1 (by
    have := (hout b).2 h
    rwa [← hν'] at this)
  refine ⟨?_, fun hv => le_antisymm (le_of_not_gt fun h => h2 ⟨?_, ?_⟩ ?_) hb0, fun _ => hb0,
    fun hv => ?_⟩
  · refine (hΓ.positive_iff p x (by simp [h0]) hx b).1 ?_
    obtain ⟨a, ha, he⟩ := hpos p
    exact ⟨a, ha, he.trans hν'⟩
  · rw [← hx]
    rcases lt_abs.1 hv with h' | h'
    · exact Or.inl ((W.mem_rPlus_iff x).2 ⟨h0, h'.le⟩)
    · exact Or.inr ((W.mem_rMinus_iff x).2 ⟨h0, by linarith⟩)
  · rw [← hx, W.mem_annuli_iff]
    exact fun h' => absurd h'.2 (not_le.2 hv)
  · have := (hout (-b)).2 (by simpa using h)
    have e : (W.write (W.chart x) (-b) : EuclideanSpace ℝ (Fin 3)) =
        -(ν p : EuclideanSpace ℝ (Fin 3)) := by
      rw [hν']
      exact map_neg (W.frame _) b
    rwa [e] at this
  · obtain ⟨i, ⟨z, t⟩, ht, he⟩ := mem_iUnion.1 ((W.mem_annuli_iff x).2 ⟨h0, hv.le⟩)
    have ht' : t = 1 ∨ t = -1 := by
      rcases eq_or_eq_neg_of_abs_eq hv with h | h
      · have := (γ.mem_rPlus_iff i (z, t)).1 (he ▸ (W.mem_rPlus_iff x).2 ⟨h0, h.ge⟩)
        exact Or.inl (le_antisymm ht.2 this)
      · have := (γ.mem_rMinus_iff i (z, t)).1 (he ▸ (W.mem_rMinus_iff x).2 ⟨h0, h.le⟩)
        exact Or.inr (le_antisymm this ht.1)
    obtain ⟨a, -, ha⟩ := W.exists_read_edge_velocity ht' he.symm
    obtain ⟨c, hc⟩ := h3 i z t ht' (he.trans hx)
    have : b = c • (a • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) := by
      rw [← ha, hbdef, ← hx]
      exact (congrArg (W.frame (W.coords (W.chart x))).symm hc).trans
        ((W.frame (W.coords (W.chart x))).symm.map_smul c _)
    rw [this]
    simp

/-- Readings with the model conditions have the boundary properties of a positive normal. -/
theorem boundary_conditions_write {x : EuclideanHalfSpace 3} (h0 : x.1 0 = 0)
    {b : EuclideanSpace ℝ (Fin 3)} (hm : IsModelNormal G (x.1 1) (x.1 2) b) {q : M}
    (hx : W.chart x = q) :
    ¬ Manifold.IsOutwardPointing (𝓡∂ 3) q (W.write q b) ∧
      (q ∈ γ.surfaceR \ γ.annuli → ¬ Manifold.IsOutwardPointing (𝓡∂ 3) q (-W.write q b)) ∧
        ∀ (i : Fin γ.numAnnuli) (z : Circle) (t : ℝ), t = 1 ∨ t = -1 → γ.collar i (z, t) = q →
          ∃ c : ℝ, (show EuclideanSpace ℝ (Fin 3) from W.write q b) =
            c • (show EuclideanSpace ℝ (Fin 3) from
              mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z * Circle.exp s, t)) 0
                (1 : ℝ)) := by
  obtain ⟨-, hR, hA, hE⟩ := hm
  have hout : ∀ a, Manifold.IsOutwardPointing (𝓡∂ 3) (q)
      (W.write (q) a) ↔ a 0 < 0 := fun a => by
    rw [← hx]
    exact W.isOutwardPointing_write_iff h0 a
  refine ⟨fun ho => ?_, fun hmem ho => ?_, fun i z t ht he => ?_⟩
  · have := (hout _).1 ho
    rcases le_or_gt |x.1 2| 1 with hv | hv
    · linarith [hA hv]
    · linarith [hR hv]
  · have e : -W.write (q) (b) = W.write (q) (-b) :=
      (map_neg (W.frame _) _).symm
    rw [e] at ho
    have h1 := (hout _).1 ho
    have hv : 1 < |x.1 2| := not_le.1 fun hv => hmem.2 (by
      rw [← hx]
      exact (W.mem_annuli_iff x).2 ⟨h0, hv⟩)
    simp [hR hv] at h1
  · obtain ⟨a, ha, hv⟩ := W.exists_read_edge_velocity ht (hx.trans he.symm)
    have hAx : W.chart x ∈ γ.annuli := by
      rw [hx, ← he]
      exact mem_iUnion.2 ⟨i, (z, t), by rcases ht with rfl | rfl <;> simp, rfl⟩
    have habs : |x.1 2| = 1 := by
      obtain ⟨-, h2⟩ := (W.mem_annuli_iff x).1 hAx
      refine le_antisymm h2 ?_
      rcases ht with rfl | rfl
      · exact le_trans ((W.mem_rPlus_iff x).1 (by
          rw [hx, ← he]
          exact (γ.mem_rPlus_iff i _).2 le_rfl)).2 (le_abs_self _)
      · exact le_trans (le_neg.1 ((W.mem_rMinus_iff x).1 (by
          rw [hx, ← he]
          exact (γ.mem_rMinus_iff i _).2 le_rfl)).2) (neg_le_abs _)
    obtain ⟨h00, h22⟩ := hE habs
    refine ⟨b 1 / a, ?_⟩
    have hfp : b = (b 1 / a) • (a • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) := by
      rw [smul_smul, div_mul_cancel₀ _ ha]
      ext j
      fin_cases j <;> simp [h00, h22]
    show W.frame _ (b) = _
    conv_lhs => rw [hfp, ← hv, ContinuousLinearEquiv.map_smul, hx]
    exact congrArg ((b 1 / a) • ·) (W.write_read (q) _)


/-- Readings with the model conditions give a positive normal. -/
theorem isPositiveNormal_change (hT : γ.tori = ∅)
    {ν : ∀ p : S₁.Surface, TangentSpace (𝓡∂ 3) (S₁.tube (p, 0))} (hν : S₁.IsPositiveNormal ν)
    {f : S₁.Surface → EuclideanSpace ℝ (Fin 3)}
    (hf : ContinuousOn f ((fun p => S₁.tube (p, 0)) ⁻¹' range W.chart))
    {K : Set (EuclideanHalfSpace 3)} (hK : IsCompact K)
    (hfK : ∀ p x, W.chart x = S₁.tube (p, 0) → x ∉ K → f p = W.read (S₁.tube (p, 0)) (ν p))
    (hpos : ∀ p x, W.chart x = S₁.tube (p, 0) →
      ∃ b : TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (p, (0 : ℝ)),
        (show EuclideanSpace ℝ (Fin 2) × ℝ from b) ∈ positiveSide ∧
          (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S₁.tube (p, 0) b : EuclideanSpace ℝ (Fin 3)) =
            W.write (W.chart x) (f p))
    (hbd : ∀ p x, W.chart x = S₁.tube (p, 0) → x.1 0 = 0 → IsModelNormal G (x.1 1) (x.1 2) (f p)) :
    S₁.IsPositiveNormal (W.change (fun p : S₁.Surface => S₁.tube (p, 0)) ν f) := by
  have hc : Continuous fun p : S₁.Surface => S₁.tube (p, 0) :=
    S₁.isDecomposingTube.1.continuous.comp (continuous_id.prodMk continuous_const)
  refine ⟨W.continuous_change hc hν.1 hf hK fun p hp hk => hfK p _ (W.chart_coords hp) hk,
    fun p => ?_, fun p hp => ?_⟩
  · by_cases h : S₁.tube (p, 0) ∈ range W.chart
    · obtain ⟨x, hx⟩ := h
      obtain ⟨b, hb, he⟩ := hpos p x hx
      refine ⟨b, hb, ?_⟩
      rw [W.change_of_mem (p := fun p : S₁.Surface => S₁.tube (p, 0)) ⟨x, hx⟩]
      show _ = (W.write (S₁.tube (p, 0)) (f p) : EuclideanSpace ℝ (Fin 3))
      rw [← hx]
      exact he
    · rw [W.change_of_read (p := fun p : S₁.Surface => S₁.tube (p, 0)) fun h' => absurd h' h]
      exact hν.2.1 p
  by_cases h : S₁.tube (p, 0) ∈ range W.chart
  swap
  · rw [W.change_of_read (p := fun p : S₁.Surface => S₁.tube (p, 0)) fun h' => absurd h' h]
    exact hν.2.2 p hp
  obtain ⟨x, hx⟩ := h
  have h0 : x.1 0 = 0 :=
    (W.mem_boundary_chart_iff hT x).1 (hx ▸ (S₁.isDecomposingTube.2.2.2.1 (p, 0)).2 hp)
  rw [W.change_of_mem (p := fun p : S₁.Surface => S₁.tube (p, 0)) ⟨x, hx⟩]
  exact W.boundary_conditions_write h0 (hbd p x hx h0) hx

end Sutured.GoodSurface.Window
