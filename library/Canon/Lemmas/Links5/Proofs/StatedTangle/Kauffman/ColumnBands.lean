/-
The bands of a skein triple moved into a column.
-/
import Canon.Bridge.Proofs.Skein.Marked.BallColumn
import Canon.Lemmas.Links5.Proofs.StatedTangle.Kauffman.Column
import Canon.Lemmas.Links5.Proofs.StatedTangle.Stack

/-!
# The bands of a skein triple in a column

An isotopy of the thickened surface moves the ball of a skein triple of tangles of bands into a
column over a plane chart, with heights between `0` and `1`.

## Main result

* `Links5.exists_isTripleBands_cubeChart`: the bands of a skein triple in a column.
-/

noncomputable section

open Set Function Skein
open Canon.Skein (IsPositivePlaneChart)
open Skein.KRel (coreDom core)
open Skein.MarkedBridge (cubeMap)
open scoped Manifold ContDiff Topology

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- An injective map of the thickened surface which respects the boundary carries the bands of a
skein triple to bands of a skein triple. -/
theorem IsTripleBands.comp {φ χ : EuclideanSpace ℝ (Fin 3) → F × ℝ} {n m : Fin 3 → ℕ}
    {c : ∀ k, Fin (n k) → ℝ × ℝ → F × ℝ} {a : ∀ k, Fin (m k) → ℝ × ℝ → F × ℝ}
    {σ : ∀ k, Fin (m k) × Bool → ℤˣ} (h : IsTripleBands φ c a σ) {G : F × ℝ → F × ℝ}
    (hG : Injective G) (hb : ∀ x, x.1 ∈ (𝓡∂ 2).boundary F → (G x).1 ∈ (𝓡∂ 2).boundary F)
    (hp : ∀ k, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (fun i q => G (c k i q))
      fun j q => G (a k j q))
    (hχ : ∀ p ∈ standardBall, G (φ p) = χ p) :
    IsTripleBands χ (fun k i q => G (c k i q)) (fun k j q => G (a k j q)) σ := by
  have hball : ∀ {x}, G x ∈ χ '' standardBall ↔ x ∈ φ '' standardBall := by
    refine fun {x} => ⟨?_, ?_⟩
    · rintro ⟨p, hp, e⟩
      exact ⟨p, hp, hG ((hχ p hp).trans e)⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (hχ p hp).symm⟩
  have helim : ∀ k x q, Sum.elim (fun i q => G (c k i q)) (fun j q => G (a k j q)) x q =
      G (Sum.elim (c k) (a k) x q) := by
    rintro k (i | j) q <;> rfl
  refine ⟨hp, fun k l x s hs h1 h2 => ?_, fun k x s hs h1 => ?_, fun k q hq => ?_, fun k l => ?_⟩
  · rw [KRel.core_comp] at h1 h2
    exact (h.runsAlong k l x s hs (mt hball.2 h1) (mt (hb _) h2)).comp_left G
  · rw [KRel.core_comp, hball] at h1
    obtain ⟨q, hq, hqt⟩ := h.standing k x s hs h1
    have hz : !₂[q 0, q 1, q 2 + 0 / 4] = q := by
      refine OtherBridge.space_ext ?_ ?_ ?_ <;> simp
    have hrib : q ∈ Bigon.stdRibbon k :=
      hz ▸ mem_pictureCores_iff.1 hq.1 0 ⟨by norm_num, zero_le_one⟩
    refine ⟨q, hq, fun t ht => ?_⟩
    rw [helim, hqt t ht, hχ _ (segment_mem_standardBall ⟨hrib, hq.2⟩ ht)]
  · obtain ⟨x, s, hs, e⟩ := h.exists_core k q hq
    exact ⟨x, s, hs, by rw [KRel.core_comp, e, hχ q hq.2]⟩
  · have e : ∀ k, coreEnds (fun j q => G (a k j q)) (σ k) =
        (fun p : (F × ℝ) × ℤˣ => (G p.1, p.2)) '' coreEnds (a k) (σ k) := fun k => by
      rw [coreEnds, coreEnds, ← range_comp]
      rfl
    rw [e, e, h.ends k l]

variable [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]

/-- **The bands of a skein triple in a column.**  Up to isotopy the members of a skein triple are
swept out by bands with heights between `0` and `1` which are a crossing and its smoothings in a
column and run along each other outside. -/
theorem exists_isTripleBands_cubeChart (o : Manifold.Orientation (𝓡∂ 2) F)
    {T : Fin 3 → StatedSurfaceTangle (𝓡∂ 2) F}
    (h : StatedTangle.IsSkeinTriple o (T 0) (T 1) (T 2)) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 2) → F) (r₀ r : ℝ) (n m : Fin 3 → ℕ)
      (c : ∀ k, Fin (n k) → ℝ × ℝ → F × ℝ) (a : ∀ k, Fin (m k) → ℝ × ℝ → F × ℝ)
      (σ : ∀ k, Fin (m k) × Bool → ℤˣ), IsPositivePlaneChart o.toOther ψ ∧ 0 < r ∧ 0 ≤ r₀ - r ∧
      r₀ + r ≤ 1 ∧ IsTripleBands (cubeChart ψ r₀ r (1 / 3)) c a σ ∧
      (∀ k i p, (c k i p).2 ∈ Ioo (0 : ℝ) 1) ∧ (∀ k j p, (a k j p).2 ∈ Ioo (0 : ℝ) 1) ∧
      ∀ k x, IsGermClass (c k) (KRel.clampArc (a k)) (σ k) x →
        tangleClassEquiv o (Quot.mk _ (T k)) = x := by
  obtain ⟨φ, n, m, c, a, σ, hφ, hB, hT⟩ := exists_isTripleBands h
  obtain ⟨ψ, r₀, r, Ψ, hψ, hr, h0, h1, -, hs, hb, hz, hC, hΨ⟩ :=
    MarkedBridge.exists_isotopy_ball_box o ⊤ (subset_univ _) hφ
  have hM : IsInnerMove Ψ := ⟨hs, fun u => (hb u).1, fun u => (hb u).2, hz, hC⟩
  have hS : ContDiff ℝ ∞ (squeeze 1) := contDiff_squeeze.comp (contDiff_const.prodMk contDiff_id)
  have hS' : ∀ z, 0 < deriv (squeeze 1) z := deriv_squeeze_pos ⟨zero_le_one, le_rfl⟩
  have hSz : ∀ z, squeeze 1 z = Real.sigmoid z := fun z => by simp [squeeze]
  have hG : Injective fun x => Prod.map id (squeeze 1) (Ψ 1 x) :=
    (injective_id.prodMap (strictMono_of_deriv_pos hS').injective).comp (hb 1).1.1
  refine ⟨Subtype.val ∘ ψ, r₀, r, n, m, fun k i q => Prod.map id (squeeze 1) (Ψ 1 (c k i q)),
    fun k j q => Prod.map id (squeeze 1) (Ψ 1 (a k j q)), σ, ?_, hr, by linarith, by linarith,
    hB.comp hG ?_ ?_ ?_, fun _ _ _ => squeeze_one_mem _, fun _ _ _ => squeeze_one_mem _, ?_⟩
  · refine ⟨(⊤ : TopologicalSpace.Opens F).isOpen.isOpenEmbedding_subtypeVal.comp hψ.1,
      (contMDiff_subtype_val (n := ∞)).comp hψ.2.1, fun p => ?_⟩
    obtain ⟨_, hv⟩ := Canon.ManifoldOrientation.isOrientationPreserving_restrict o.toOther ⊤ (ψ p)
    refine Eq.mp (congrArg (Canon.IsPositiveFrame _) (funext fun i => ?_)) ((hv _).1 (hψ.2.2 p))
    exact (DFunLike.congr_fun (mfderiv_comp p ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt
      (by simp)) (hψ.2.1.mdifferentiableAt (by simp))) _).symm
  · obtain ⟨C, -, hCi, hfix⟩ := hC
    intro x hx
    rw [hfix 1 x fun hxC =>
      (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hCi x hxC) hx]
    exact hx
  · exact fun k => TangleStack.isTangleParam_push (hM.isTangleParam (hB.isTangleParam k) 1) hS hS'
  · intro p hp
    have hp2 : |cubeMap (1 / 3) p 2| ≤ 1 := by
      have h := MarkedBridge.cubeMap_image_standardBall (k := 1 / 3) (by norm_num)
      have := h.subset (mem_image_of_mem _ hp) 2
      linarith
    obtain ⟨h2, h2'⟩ := abs_le.1 hp2
    rw [hΨ p hp, MarkedBridge.boxChart_eq _ _ _ hp2]
    refine Prod.ext rfl ((hSz _).trans (MarkedBridge.sigmoid_log_div ⟨?_, ?_⟩)) <;> nlinarith
  · intro k x hx
    have hg := (hB.isTangleParam k).isTangleGerm_clampArc
    have hsq := (isTangleGermFamily_squeeze (hM.isTangleParam (hB.isTangleParam k)
      1).isTangleGerm_clampArc.isTangleGermFamily_const contDiff_id (mapsTo_id _)).areJoined
    simp only [id_eq, squeeze_zero, Prod.map_id] at hsq
    exact (exists_isClassOf _).choose_spec.eq o ⟨n k, m k, c k, a k, fun j b => σ k (j, b),
      hB.isTangleParam k, hT k, hx.of_areJoined ((hM.areJoined hg).trans hsq).symm⟩

end Links5
