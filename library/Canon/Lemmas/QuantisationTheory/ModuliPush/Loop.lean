/-
Loops under homotopies, and the loop round the puncture in a marking.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.Surface.PunctureLoop
import Canon.Lemmas.Surface.PunctureTorusMarking

/-!
# Loops for the point push across a curve

* `QuantisationTheory.ModuliPush.isConj_mk_of_homotopy`: the images of a loop under homotopic maps
  are conjugate, whatever paths carry them to a common base point.
* `QuantisationTheory.ModuliPush.exists_zpow_loopClass`: in a marking over the surface group the
  class of the boundary of a disc about the puncture and `J` are powers of each other.
* `QuantisationTheory.ModuliPush.isPathConnected_range_diff`: an embedded circle less a point is
  path connected.
-/

open Set Topology FlatConnection Surface Surface.PunctureMarking
open scoped unitInterval

noncomputable section

namespace QuantisationTheory.ModuliPush

variable {Y M : Type*} [TopologicalSpace Y] [TopologicalSpace M]

/-- The images of a loop under homotopic maps are conjugate. -/
theorem isConj_mk_of_homotopy {f g : C(Y, M)} (H : f.Homotopy g) {y : Y} (a : Path y y) {x : M}
    (u : Path (f y) x) (v : Path (g y) x) :
    IsConj (FundamentalGroup.Concat.mk (u.symm.trans ((a.map f.continuous).trans u)))
      (FundamentalGroup.Concat.mk (v.symm.trans ((a.map g.continuous).trans v))) := by
  refine isConj_iff.2 ⟨(FundamentalGroup.Concat.mk (u.symm.trans ((H.evalAt y).trans v)))⁻¹, ?_⟩
  rw [inv_inv, FundamentalGroup.Concat.inv_mk, FundamentalGroup.Concat.mk_mul_mk,
    FundamentalGroup.Concat.mk_mul_mk]
  refine Homeomorph.concatMk_eq_concatMk ?_
  have e : (Path.Homotopic.Quotient.mk (a.map f.continuous)).trans
      (Path.Homotopic.Quotient.mk (H.evalAt y)) =
      (Path.Homotopic.Quotient.mk (H.evalAt y)).trans
        (Path.Homotopic.Quotient.mk (a.map g.continuous)) := by
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
    exact Quotient.sound (Path.Homotopic.map_trans_evalAt H a)
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans_eq,
    Path.Homotopic.Quotient.symm_symm_eq, Path.Homotopic.Quotient.trans_symm_trans]
  rw [← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.mk (a.map f.continuous)), e, Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (H.evalAt y)).symm,
    Path.Homotopic.Quotient.symm_trans]
  simp only [Path.Homotopic.Quotient.refl_trans]

variable {S : Type*} [TopologicalSpace S] [T2Space S] {p : S} {q : ({p}ᶜ : Set S)}
  [PathConnectedSpace ({p}ᶜ : Set S)] {g : ℕ}
  {μ : PuncturedExtension p q ≃* SurfaceGroupExtension g}
  {m : FundamentalGroup.Concat S q ≃* PresentedGroup {FreeGroup.mk (surfaceWord g)}}

/-- In a marking over the surface group the class of the boundary circle of a disc about the
puncture is a power of `J`, and `J` is a power of it. -/
theorem exists_zpow_loopClass (hl : LiesOver μ m) {D : EuclideanSpace ℝ (Fin 2) → S}
    (hD : IsOpenEmbedding D) (h0 : D 0 = p) (c : C(Circle, ({p}ᶜ : Set S)))
    (hc : ∀ z, (c z : S) = D (circlePlane z)) (δ : Path (c 1) q) :
    ∃ i j : ℤ, μ (QuotientGroup.mk (loopClass c δ)) = SurfaceGroupExtension.centre g ^ j ∧
      μ (QuotientGroup.mk (loopClass c δ)) ^ i = SurfaceGroupExtension.centre g := by
  have hK := punctureKernel_eq_normalClosure hD h0 c hc δ
  have hz : loopClass c δ ∈ punctureKernel p q := hK ▸ Subgroup.subset_normalClosure rfl
  set z : PuncturedExtension p q := QuotientGroup.mk (loopClass c δ)
  obtain ⟨j, hj⟩ : ∃ j : ℤ, SurfaceGroupExtension.centre g ^ j = μ z := by
    refine Subgroup.mem_zpowers_iff.1 (ker_toSurfaceGroup_le_zpowers g (MonoidHom.mem_ker.2 ?_))
    exact (hl _).trans ((congrArg m (mem_punctureKernel.1 hz)).trans (map_one m))
  have : (Subgroup.zpowers (μ z)).Normal := ⟨fun n hn x => by
    rwa [Subgroup.mem_center_iff.1 ((Subgroup.zpowers_le.2 (hj ▸
      (Subgroup.center _).zpow_mem (centre_mem_center g) j)) hn) x, mul_inv_cancel_right]⟩
  obtain ⟨w, hw⟩ := μ.surjective (SurfaceGroupExtension.centre g)
  induction w using QuotientGroup.induction_on with
  | _ y =>
    have hy : y ∈ punctureKernel p q := by
      rw [mem_punctureKernel]
      refine m.map_eq_one_iff.1 ((hl y).symm.trans ?_)
      rw [hw]
      simp [SurfaceGroupExtension.toSurfaceGroup, SurfaceGroupExtension.centre]
    rw [hK] at hy
    have hy' := Subgroup.normalClosure_le_normal
      (N := (Subgroup.zpowers (μ z)).comap (μ.toMonoidHom.comp (QuotientGroup.mk' _)))
      (singleton_subset_iff.2 (show μ z ∈ Subgroup.zpowers (μ z) from Subgroup.mem_zpowers _)) hy
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1
      (show μ (QuotientGroup.mk y) ∈ Subgroup.zpowers (μ z) from hy')
    exact ⟨i, j, hj.symm, hi.trans hw⟩

omit [T2Space S] [PathConnectedSpace ({p}ᶜ : Set S)] in
/-- An embedded circle less a point is path connected. -/
theorem isPathConnected_range_diff {e : Circle → S} (he : IsEmbedding e) {x : S}
    (hx : x ∈ range e) : IsPathConnected (range e \ {x}) := by
  obtain ⟨z₀, rfl⟩ := hx
  have h : range e \ {e z₀} = (fun t : ℝ => e (z₀ * Circle.exp (2 * Real.pi * t))) '' Ioo 0 1 := by
    ext w
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨z, rfl⟩, hne⟩
      obtain ⟨t, ht⟩ := FundamentalGroup.exists_unitInterval_exp_eq (z₀⁻¹ * z)
      refine ⟨t, ⟨lt_of_le_of_ne t.2.1 ?_, lt_of_le_of_ne t.2.2 ?_⟩, by simp [ht]⟩
      all_goals
        intro h
        refine hne (congrArg e ?_)
        first | rw [← h] at ht | rw [h] at ht
        simp at ht
        exact (inv_mul_eq_one.1 ht.symm).symm
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨_, rfl⟩, fun h => ?_⟩
      obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 (mul_eq_left.1 (he.injective h))
      have e1 : t = k := by
        have h2 : (2 * Real.pi) * t = (2 * Real.pi) * k := by rw [hk]; ring
        exact mul_left_cancel₀ (by positivity) h2
      rw [e1] at ht
      have h3 : (0 : ℤ) < k := by exact_mod_cast ht.1
      have h4 : k < 1 := by exact_mod_cast ht.2
      omega
  rw [h]
  refine IsPathConnected.image ?_ (by fun_prop)
  exact (convex_Ioo 0 1).isPathConnected (nonempty_Ioo.2 one_pos)

end QuantisationTheory.ModuliPush
