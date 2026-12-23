/-
Lemmas for the skein algebra of a closed surface without zero divisors: pulling a multicurve in
normal position across a vertex with a single corner which is not cut off.
-/
import Canon.Lemmas.Skein.ClosedDomain.HomotopicClass
import Canon.Lemmas.Surface.ClosedTriangulation
import Canon.Lemmas.Surface.NormalCurve.Excursion.Surgery
import Canon.Lemmas.Surface.NormalCurve.HorseshoeHomotopy
import Canon.Lemmas.Surface.NormalCurve.NormaliseSubset
import Canon.Lemmas.Surface.NormalCurveClass
import Canon.Lemmas.Surface.VertexSlide.Horseshoe

/-!
# The finger move at a vertex with one corner which is not cut off

Let a closed oriented surface be triangulated, and let a smooth multicurve of the surface be in
normal position for the ideal triangulation of the complement of the vertices.  Suppose that at
some vertex with at least two corners exactly one corner is cut off by no arc of the curve.
Then no run of corners at this vertex can be slid across it, but the strand nearest to the
vertex is a finger which goes all the way round the vertex and can be pulled back across it:
this gives a smooth multicurve in normal position with the same class in the skein algebra,
with fewer points on the edges at this vertex and no more points on the other edges.

The strand is the horseshoe of `Surface.IdealTriangulation.IsNormalSystem.exists_horseshoe_gap`.
The arc which replaces it is homotopic to it in the closed surface
(`Surface.IdealTriangulation.IsCutStructure.exists_arc_homotopy_of_horseshoe`), the surgery is
`Surface.IdealTriangulation.IsCutStructure.exists_excursion_surgery`, and the new curves are
brought back into normal position by
`Surface.IdealTriangulation.exists_isNormalSystem_loopHomotopic_subset`.

## Main statements

* `Surface.IdealTriangulation.IsNormalCurve.exists_forall_sameCycle_lt`: the finger move.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace Skein

namespace Surface

namespace IdealTriangulation

open IdealRealization

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S] [T2Space S] {F E : Type*}
  {U : Opens S} {lam : IdealTriangulation U F E} {V : Set S}

/-- **The finger move.**  Let `T` be a triangulation of the oriented surface `S` without
boundary by closed triangles and `lam` its restriction to the complement `U` of the vertices, a
smooth ideal triangulation without boundary sides.  Let `C` be a subset of `U` in normal
position, with the numbers `k` of points on the edges given by the corner numbers `x`, which is
a smooth multicurve of `S`.  Let `c` be a corner whose vertex has at least two corners, such
that the corner before `c` around the vertex is cut off by no arc of `C`, while all the other
corners at the vertex are.  Then some subset of `U` in normal position is a smooth multicurve
of `S` with the class of `C` in the skein algebra, with no more points than `C` on any edge and
fewer points on the edge of every edge end at this vertex. -/
theorem IsNormalCurve.exists_forall_sameCycle_lt (o : Manifold.Orientation (𝓡∂ 2) S)
    (R : Type*) [CommRing R] (A : Rˣ) {T : PuncturedIdealTriangulation S V F E}
    (hST : IsSmoothClosedTriangulation o T lam) (hb : ∀ f l, ¬ IsBoundarySide lam.side f l)
    {C : Set U} {k : E → ℤ} {x : F → Fin 3 → ℕ} (hC : lam.IsNormalCurve C k)
    (hx : ∀ f l, k (lam.side f l) = x f l + x f (l + 1))
    (hmc : IsSmoothMulticurve (Subtype.val '' C : Set S)) (c : F × Fin 3)
    (hc2 : 2 ≤ Function.minimalPeriod (cornerPerm lam.sideLeTwo hb) c)
    (hzero : x ((cornerPerm lam.sideLeTwo hb)⁻¹ c).1 ((cornerPerm lam.sideLeTwo hb)⁻¹ c).2 = 0)
    (hpos : ∀ i : ℕ, i + 1 < Function.minimalPeriod (cornerPerm lam.sideLeTwo hb) c →
      0 < x ((cornerPerm lam.sideLeTwo hb ^ i) c).1 ((cornerPerm lam.sideLeTwo hb ^ i) c).2) :
    ∃ (C' : Set U) (k' : E → ℤ), lam.IsNormalCurve C' k' ∧ k' ≤ k ∧
      (∀ q, (cornerPerm lam.sideLeTwo hb).SameCycle c q →
        k' (lam.side q.1 q.2) < k (lam.side q.1 q.2)) ∧
      IsSmoothMulticurve (Subtype.val '' C' : Set S) ∧
      curveClass o R A (Subtype.val '' C : Set S) = curveClass o R A (Subtype.val '' C') := by
  classical
  obtain ⟨n, γ₀, hγ₀, rfl, hk⟩ := hC
  set σ := cornerPerm lam.sideLeTwo hb with hσ
  obtain ⟨d, hd⟩ : ∃ d, Function.minimalPeriod σ c = d := ⟨_, rfl⟩
  rw [hd] at hc2 hpos
  -- the corner which is not cut off, and its vertex
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = σ⁻¹ c := ⟨_, rfl⟩
  rw [← hc₀] at hzero
  have hcc : σ c₀ = c := by
    rw [hc₀, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  have hper : Function.IsPeriodicPt σ d c := hd ▸ Function.isPeriodicPt_minimalPeriod σ c
  have hper₀ : Function.IsPeriodicPt σ d c₀ := by
    have h1 : (σ ^ d) c = c := by
      rw [Equiv.Perm.coe_pow]
      exact hper
    have h2 : (σ ^ d) c₀ = c₀ := by
      rw [hc₀, ← Equiv.Perm.mul_apply, (Commute.pow_left (Commute.refl σ) d).inv_right.eq,
        Equiv.Perm.mul_apply, h1]
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
    exact h2
  have hd₀ : Function.minimalPeriod σ c₀ = d := by
    rw [← Function.minimalPeriod_apply (Function.mk_mem_periodicPts (by omega) hper₀), hcc, hd]
  have hpow : ∀ i : ℕ, (σ ^ (i + 1)) c₀ = (σ ^ i) c := fun i => by
    rw [pow_succ, Equiv.Perm.mul_apply, hcc]
  -- the cut structures of the curves
  have hsm := hST.isSmooth
  choose K T' G' A' B' Y hcs using fun i =>
    (hγ₀.isEdgeTransverse i).exists_isCutStructure hsm (hγ₀.contMDiff i) (hγ₀.periodic i)
      (hγ₀.exists_mem_edgeSet i)
  have hx' : ∀ g l, (lam.sideParams (⋃ i, range (γ₀ i)) g l).ncard = x g l + x g (l + 1) :=
    fun g l => by
      rw [ncard_sideParams]
      exact_mod_cast (hk (lam.side g l)).symm.trans (hx g l)
  -- the horseshoe and its gap
  obtain ⟨γ, i₀, R', t, f, a, b, y, hn, hU, hcut, -, hfa, hb0, hbm, hfd, had, hbd, hfd1, had1,
    hnot⟩ := hγ₀.exists_horseshoe_gap hb hcs hx' hd₀ hc2 hzero fun i hi hid => by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [hpow]
      exact hpos j hid
  have hγ := hn.toIsCurveSystem
  have hcoe := hγ.coe_opens
  -- the surgery which removes the horseshoe: the new arc is homotopic to it in `S`
  obtain ⟨γ₁, hsys, htr, hH₁, hsub₁⟩ :=
    hcut.exists_excursion_surgery hsm hγ hn.isEdgeTransverse (j₁ := -1) (j₂ := d + 1)
      (by omega) (by push_cast; omega) hfd1 had1 hnot continuous_subtype_val
      fun s₂ hs₂ s₃ hs₃ N ν hNc hN₂ hN₃ hνN => by
        rw [show (-1 : ℤ) + 1 = 0 by norm_num] at hs₂
        rw [show (d : ℤ) + 1 + 1 = d + 2 by ring] at hs₃
        exact hcut.exists_arc_homotopy_of_horseshoe hST.side_eq hST.faceMap_eq (by omega) hb0
          hbm hfd had hbd hs₂ hs₃ hNc hN₂ hN₃ (ν := fun s => (ν s : S)) fun s hs => by
            obtain ⟨h, e⟩ := hνN s hs
            exact ⟨h, congrArg Subtype.val e⟩
  -- the new curves are not homotopic to constant curves: back into normal position
  have hmc' : IsSmoothMulticurve (⋃ i, range fun s => (γ i s : S)) := by
    rw [← image_val_iUnion_range, hU]
    exact hmc
  obtain ⟨γ₂, hn₂, hH₂, hsub₂⟩ := exists_isNormalSystem_loopHomotopic_subset hsm hsys htr
    fun i z hz => hcoe.not_nullHomotopic o hmc' i z ((hH₁ i).trans hz)
  have hH : ∀ i, LoopHomotopic (fun s => (γ i s : S)) fun s => (γ₂ i s : S) := fun i =>
    (hH₁ i).trans (hH₂ i)
  -- the points of the new curves on the edges are old points, and not points of the horseshoe
  have hsubC : (⋃ i, range (γ₂ i)) ∩ ⋃ e, lam.edgeSet e ⊆ ⋃ i, range (γ i) := fun p hp =>
    (hsub₁ (hsub₂ hp)).1.1
  have hrem : ∀ i : ℕ, 1 ≤ i → i ≤ d → γ i₀ (t i) ∉ ⋃ i, range (γ₂ i) := fun i hi hid hmem => by
    obtain ⟨e, he⟩ := (hcut.mem_edgeSet_iff (t i)).2 (mem_range_self _)
    exact (hsub₁ (hsub₂ ⟨hmem, mem_iUnion.2 ⟨e, he⟩⟩)).2 ⟨t i,
      ⟨hcut.strictMono.monotone (by omega), hcut.strictMono.monotone (by omega)⟩, rfl⟩
  have hfin : ∀ e, ((⋃ i, range (γ i)) ∩ lam.edgeSet e).Finite := fun e =>
    (finite_iUnion_range_inter_iUnion_edgeSet hγ hn.isEdgeTransverse).subset
      (inter_subset_inter_right _ (subset_iUnion _ e))
  refine ⟨⋃ i, range (γ₂ i), fun e => (((⋃ i, range (γ₂ i)) ∩ lam.edgeSet e).ncard : ℤ),
    ⟨n, γ₂, hn₂, rfl, fun e => rfl⟩, fun e => ?_, fun q hq => ?_, ?_, ?_⟩
  · rw [hk e, ← hU]
    exact Nat.cast_le.2 (ncard_le_ncard
      (fun p hp => ⟨hsubC ⟨hp.1, mem_iUnion.2 ⟨e, hp.2⟩⟩, hp.2⟩) (hfin e))
  · rw [hk, ← hU]
    exact Nat.cast_lt.2 (hcut.ncard_inter_edgeSet_lt_of_sameCycle hb hd₀ (by omega) hfa
      (subset_iUnion (fun i => range (γ i)) i₀) hsubC hrem
      (by rwa [← hcc, Equiv.Perm.sameCycle_apply_left] at hq) (hfin _))
  · rw [image_val_iUnion_range]
    exact hn₂.toIsCurveSystem.coe_opens.isSmoothMulticurve_of_forall_not_loopHomotopic
      fun i z hz => hcoe.not_nullHomotopic o hmc' i z ((hH i).trans hz)
  · rw [← hU, image_val_iUnion_range, image_val_iUnion_range]
    exact curveClass_iUnion_range_eq_of_loopHomotopic o R A hcoe
      hn₂.toIsCurveSystem.coe_opens hH

end IdealTriangulation

end Surface
