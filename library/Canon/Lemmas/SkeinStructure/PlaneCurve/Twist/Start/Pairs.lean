import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Orbit.Pieces
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Start.Chains

/-!
# The pairs of the good ideals

A frame of an ideal carries the good lattices to the good bases of its pair, and the pairs of a
polynomial with `g (0, y) = y ^ n` are nilpotent.  So the good ideals are the union of some of the
orbit pieces.

## Main results

* `SkeinStructure.PlaneCurve.IdealFrame.exists_isGoodBasis_iff`.
* `SkeinStructure.PlaneCurve.IdealFrame.isNilpotent`.
-/

open Set Module Polynomial Matrix

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {g : Polynomial (PowerSeries ℂ)} {l : ℕ}
  {W : Submodule ℂ (Fin (l + 1) × Fin g.natDegree → ℂ)}
  {G : Matrix (Fin (l + 1) × Fin g.natDegree) (Fin g.natDegree) ℂ}
  {φ : Matrix (Fin g.natDegree) (Fin (l + 1) × Fin g.natDegree) ℂ}
  {a : End ℂ (Fin g.natDegree → ℂ)} {η : Dual ℂ (Fin g.natDegree → ℂ)}

/-- A frame takes the good lattices to the good bases. -/
theorem IdealFrame.exists_isGoodBasis_iff (hW : W ∈ idealSubspaces g l)
    (h : IdealFrame g l W G φ a η) {μ : YoungDiagram} (hμ : μ.cells.card = g.natDegree) :
    (∃ b, IsGoodBasis μ a η b) ↔ IsGoodLattice μ (mulX (l + 1) g.natDegree)
      (mulY g (l + 1) g.natDegree) (topCoeff (l + 1) g.natDegree) W := by
  have hφG : ∀ z, φ *ᵥ (G *ᵥ z) = z := fun z => by
    rw [Matrix.mulVec_mulVec, h.leftInverse, Matrix.one_mulVec]
  constructor
  · rintro ⟨b, hb, hη⟩
    set B := fun p => G *ᵥ b p
    have hnext : ∀ p, goodNext μ B p ∈ W := fun p => by
      unfold goodNext
      split_ifs
      exacts [h.mem _, zero_mem _]
    refine ⟨B, fun p => h.mem _, le_antisymm (fun v hv => ?_) ?_, fun p => ?_, fun p => ?_⟩
    · set s := ∑ p, b.repr (φ *ᵥ v) p • B p
      have hsW : s ∈ W := sum_mem fun p _ => W.smul_mem _ (h.mem _)
      have hs : s ∈ Submodule.span ℂ (range B) :=
        sum_mem fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
      rw [show v = s + (v - s) from (add_sub_cancel s v).symm]
      refine Submodule.add_mem_sup hs ((h.map_eq_zero_iff _ (sub_mem hv hsW)).1 ?_)
      rw [Matrix.mulVec_sub, sub_eq_zero, Matrix.mulVec_sum]
      simp only [B, Matrix.mulVec_smul, hφG]
      exact (b.sum_repr _).symm
    · refine sup_le (Submodule.span_le.2 (range_subset_iff.2 fun p => h.mem _)) ?_
      exact Submodule.map_le_iff_le_comap.2 hW.1
    · refine (h.map_eq_zero_iff _ (sub_mem (hW.2.1 (h.mem _)) (hnext p))).1 ?_
      rw [← Matrix.toLin'_apply, map_sub, map_goodNext, sub_eq_zero, Matrix.toLin'_apply,
        h.map_mulY _ (h.mem _), hφG, hb p]
      simp only [B, Matrix.toLin'_apply, hφG]
    · rw [← h.map_topCoeff _ (h.mem _), hφG, hη p]
  · rintro ⟨c, hc, hspan, hnext, hη⟩
    have hx : ∀ v ∈ W.map (mulX (l + 1) g.natDegree), φ *ᵥ v = 0 := fun v hv =>
      (h.map_eq_zero_iff v (Submodule.map_le_iff_le_comap.2 hW.1 hv)).2 hv
    have hspan' : ⊤ ≤ Submodule.span ℂ (range fun p => φ *ᵥ c p) := fun z _ => by
      obtain ⟨s, hs, t, ht, e⟩ := Submodule.mem_sup.1 (hspan.le (h.mem z))
      rw [← hφG z, ← e, Matrix.mulVec_add, hx t ht, add_zero,
        show range (fun p => φ *ᵥ c p) = φ.toLin' '' range c from range_comp φ.toLin' c,
        Submodule.span_image]
      exact Submodule.mem_map_of_mem hs
    let b := basisOfTopLeSpanOfCardEqFinrank _ hspan'
      (by rw [finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_coe, hμ])
    have hb : ∀ p, b p = φ *ᵥ c p := fun p =>
      congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ hspan' _) p
    refine ⟨b, fun p => ?_, fun p => by rw [hb, h.map_topCoeff _ (hc p), hη p]⟩
    have h0 := hx _ (hnext p)
    rw [Matrix.mulVec_sub, sub_eq_zero, h.map_mulY _ (hc p),
      ← Matrix.toLin'_apply φ (goodNext μ c p),
      map_goodNext] at h0
    rw [hb, h0]
    exact congrArg (fun b => goodNext μ b p) (funext fun q => (hb q).symm)

/-- The pair of an ideal is nilpotent when `g (0, y) = y ^ n`. -/
theorem IdealFrame.isNilpotent (hg : g.Monic)
    (h0 : g.map PowerSeries.constantCoeff = Polynomial.X ^ g.natDegree)
    (hW : W ∈ idealSubspaces g l) (h : IdealFrame g l W G φ a η) : IsNilpotent a := by
  set Y := (mulY g (l + 1) g.natDegree).restrict hW.2.1
  have hpow : ∀ k (w : W), (a ^ k) (φ *ᵥ w) = φ *ᵥ ((Y ^ k) w : W) := fun k w => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, ih, ← h.map_mulY _ ((Y ^ k) w).2]
      rfl
  refine ⟨g.natDegree, LinearMap.ext fun z => ?_⟩
  have h1 := LinearMap.aeval_self_charpoly (Submodule.mapQ _ _
    ((mulY g (l + 1) g.natDegree).restrict hW.2.1) (shifted_le_comap_mulY hg hW.2.1))
  rw [charpoly_mapQ_mulY hg hW, h0] at h1
  have hq := LinearMap.congr_fun h1
    (Submodule.Quotient.mk (p := shifted (l + 1) g.natDegree W) ⟨G *ᵥ z, h.mem z⟩)
  rw [Polynomial.aeval_X_pow, ← Submodule.mapQ_pow, LinearMap.zero_apply,
    Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hq
  have hz : φ *ᵥ (G *ᵥ z) = z := by
    rw [Matrix.mulVec_mulVec, h.leftInverse, Matrix.one_mulVec]
  rw [← hz, hpow _ ⟨_, h.mem z⟩, LinearMap.zero_apply]
  exact (h.map_eq_zero_iff _ (Submodule.coe_mem _)).2 hq

end SkeinStructure.PlaneCurve

end
