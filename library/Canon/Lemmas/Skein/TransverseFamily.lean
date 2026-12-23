import Canon.Lemmas.Skein.PlaneMarkedCurves
import Canon.Skein.SimpleMulticurveClass

/-!
# Tangent directions of curves, and transverse families of curves

A curve of a surface with marked points leaves each of its points along a vector which is not
zero. A smooth map of the surface to a vector space takes this vector to the velocity of the
image of the curve, reversed at the final end of an arc. A finite family of curves is a transverse
multicurve when any two different strands at one point have different tangent directions and three
different strands meet at marked points only.
-/

noncomputable section

open Set Module Manifold
open scoped Manifold ContDiff

namespace Skein.TransverseFamily

open HomotopicMulticurves

theorem uniqueDiffOn_domain (loop : Bool) : UniqueDiffOn ℝ (MarkedCurve.domain loop) := by
  cases loop
  · exact uniqueDiffOn_Icc zero_lt_one
  · exact uniqueDiffOn_univ

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

/-- The vector along which a curve leaves a point is not zero. -/
theorem outward_ne_zero (c : MarkedCurve I S M) {t : ℝ} (ht : t ∈ MarkedCurve.domain c.loop) :
    c.outward t ≠ 0 := by
  have h : (mfderivWithin 𝓘(ℝ) I c.toFun (MarkedCurve.domain c.loop) t (1 : ℝ) : E) ≠ 0 :=
    fun h => c.2.2.2.2.1 t ht (ContinuousLinearMap.ext_ring h)
  intro h0
  by_cases h1 : t = 1
  · exact h (neg_eq_zero.1 ((if_pos h1).symm.trans h0))
  · exact h ((if_neg h1).symm.trans h0)

/-- The vector along which a curve leaves a point, seen by a smooth map `φ` of the surface to a
vector space: the velocity of the image of the curve, reversed at the parameter `1`. -/
theorem mfderiv_outward {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : S → V}
    (hφ : ContMDiff I 𝓘(ℝ, V) ∞ φ) {c : MarkedCurve I S M} {γ : ℝ → V} {v : V} {t : ℝ}
    (h : ∀ t ∈ MarkedCurve.domain c.loop, φ (c.toFun t) = γ t)
    (ht : t ∈ MarkedCurve.domain c.loop)
    (hγ : HasDerivWithinAt γ v (MarkedCurve.domain c.loop) t) :
    mfderiv I 𝓘(ℝ, V) φ (c.toFun t) (c.outward t) = if t = 1 then -v else v := by
  have hs := uniqueDiffOn_domain c.loop t ht
  have hf : MDifferentiableWithinAt 𝓘(ℝ) I c.toFun (MarkedCurve.domain c.loop) t :=
    (c.2.2.2.1 t ht).mdifferentiableWithinAt (by simp)
  have k := mfderiv_comp_mfderivWithin t ((hφ _).mdifferentiableAt (by simp)) hf
    hs.uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at k
  have k1 : mfderiv I 𝓘(ℝ, V) φ (c.toFun t)
      (mfderivWithin 𝓘(ℝ) I c.toFun (MarkedCurve.domain c.loop) t (1 : ℝ)) = v := by
    rw [← (hγ.congr h (h t ht)).derivWithin hs, ← fderivWithin_derivWithin]
    exact (congrArg (fun L : ℝ →L[ℝ] V => L 1) k).symm
  by_cases h1 : t = 1
  · exact (congrArg _ (if_pos h1)).trans ((map_neg _ _).trans
      ((congrArg Neg.neg k1).trans (if_pos h1).symm))
  · exact (congrArg _ (if_neg h1)).trans (k1.trans (if_neg h1).symm)

open Classical in
/-- A family of curves is a transverse multicurve when two different strands at one point have
different tangent directions and no three different strands meet at a point which is not
marked. -/
theorem isTransverseMulticurve_of_family {ι : Type*} [Fintype ι] {c : ι → MarkedCurve I S M}
    (h1 : ∀ i j, ∀ t ∈ MarkedCurve.params (c i).loop, ∀ u ∈ MarkedCurve.params (c j).loop,
      (i, t) ≠ (j, u) → (c i).toFun t = (c j).toFun u →
        ((c i).toFun t ∈ M → ¬SameRay ℝ ((c i).outward t) ((c j).outward u)) ∧
        ((c i).toFun t ∉ M →
          Submodule.span ℝ {(c i).outward t} ≠ Submodule.span ℝ {(c j).outward u}))
    (h2 : ∀ i j k, ∀ t ∈ MarkedCurve.params (c i).loop, ∀ u ∈ MarkedCurve.params (c j).loop,
      ∀ v ∈ MarkedCurve.params (c k).loop, (i, t) ≠ (j, u) → (i, t) ≠ (k, v) → (j, u) ≠ (k, v) →
        (c i).toFun t = (c j).toFun u → (c i).toFun t = (c k).toFun v → (c i).toFun t ∈ M) :
    IsTransverseMulticurve (Finset.univ.val.map c) := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hpar : ∀ b : Bool, (1 / 2 : ℝ) ∈ MarkedCurve.params b := fun b => by
    cases b
    · exact Ioo_subset_Icc_self hhalf
    · exact Ioo_subset_Ico_self hhalf
  have hinj : Function.Injective c := fun i j e => by
    by_contra hij
    have hm : (c i).toFun (1 / 2) ∉ M := (c i).2.2.2.2.2.2 _ (Or.inr hhalf)
    exact (h1 i j _ (hpar _) _ (hpar _) (fun h => hij (congrArg Prod.fst h)) (by rw [e])).2 hm
      (by rw [e])
  obtain ⟨X, hX⟩ : ∃ X, X = Finset.univ.val.map c := ⟨_, rfl⟩
  have hnd : X.Nodup := hX ▸ Finset.univ.nodup.map hinj
  have hidx : ∀ x : X, ∃ i, c i = x.1 := fun x => by
    have hx : x.1 ∈ Finset.univ.val.map c := by
      rw [← hX]
      exact Multiset.coe_mem
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 hx
    exact ⟨i, hi⟩
  choose idx hidx using hidx
  rw [← hX]
  have hne : ∀ {x y : X × ℝ}, x ≠ y →
      (idx x.1, x.2) ≠ (idx y.1, y.2) := fun {x y} hxy e => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact hxy ((PlaneMarkedCurve.pair_eq_iff_of_nodup hnd x y).2
      ⟨by rw [← hidx x.1, ← hidx y.1, e1], e2⟩)
  intro p
  refine ⟨fun s hs s' hs' hss => ?_, fun hp => ?_⟩
  · obtain ⟨hs1, hs2⟩ := hs
    obtain ⟨hs1', hs2'⟩ := hs'
    rw [← hidx s.1] at hs1 hs2 ⊢
    rw [← hidx s'.1] at hs1' hs2' ⊢
    have k := h1 _ _ _ hs1 _ hs1' (hne hss) (hs2.trans hs2'.symm)
    rw [hs2] at k
    exact k
  · by_contra h
    obtain ⟨t, ht, ht3⟩ := Set.exists_subset_encard_eq
      (show (3 : ℕ∞) ≤ _ from Order.add_one_le_of_lt (not_le.1 h))
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.encard_eq_three.1 ht3
    have hx := ht (mem_insert x _)
    have hy := ht (mem_insert_of_mem x (mem_insert y _))
    have hz := ht (mem_insert_of_mem x (mem_insert_of_mem y (mem_singleton z)))
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    obtain ⟨hz1, hz2⟩ := hz
    rw [← hidx x.1] at hx1 hx2
    rw [← hidx y.1] at hy1 hy2
    rw [← hidx z.1] at hz1 hz2
    refine hp ?_
    rw [← hx2]
    exact h2 _ _ _ _ hx1 _ hy1 _ hz1 (hne hxy) (hne hxz) (hne hyz) (hx2.trans hy2.symm)
      (hx2.trans hz2.symm)

end Skein.TransverseFamily

end
