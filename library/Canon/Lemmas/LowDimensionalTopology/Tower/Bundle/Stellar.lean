/-
Subdividing the faces at a set of vertices by a new vertex.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.ConvexFan

/-!
# Stellar subdivision on weights

A new vertex `e` is placed at the point with weights `c` of a set `F` of vertices.  The faces
containing `F` are split into the faces in which `e` replaces a member of `F`.  Moving the weight
at `e` to `F` carries the weights on the new faces bijectively onto those on the old ones: the
weight to move back is the least quotient by `c` on `F`.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.stellarFaces`, `spreadMap`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.bijOn_spreadMap`, `combo_spreadMap`.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

variable {V : Type*} [Fintype V] [DecidableEq V] {e : V} {F : Finset V} {c : V → ℝ}
  {K : Set (Finset V)}

/-- The faces after the subdivision. -/
def stellarFaces (e : V) (F : Finset V) (K : Set (Finset V)) : Set (Finset V) :=
  {σ ∈ K | ¬F ⊆ σ} ∪ {τ | ∃ σ ∈ K, F ⊆ σ ∧ ∃ u ∈ F, τ = insert e (σ.erase u)}

/-- The weight at `e` moved to the vertices of `F`. -/
def spreadMap (e : V) (F : Finset V) (c : V → ℝ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
  LinearMap.id + (LinearMap.proj (R := ℝ) e).smulRight
    ((fun v => if v ∈ F then c v else 0) - Pi.single e 1)

omit [Fintype V] in
theorem spreadMap_apply (x : V → ℝ) (v : V) :
    spreadMap e F c x v =
      x v + x e * ((if v ∈ F then c v else 0) - if v = e then 1 else 0) := by
  simp [spreadMap, Pi.single_apply]

/-- A combination of places is kept if the place of `e` is that of its weights. -/
theorem combo_spreadMap {p : V → ℂ} (hp : p e = ∑ u ∈ F, c u • p u) (x : V → ℝ) :
    combo p (spreadMap e F c x) = combo p x := by
  simp only [combo, spreadMap_apply, add_smul, mul_smul, sub_smul, smul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, ite_smul, zero_smul,
    one_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_mem, Finset.univ_inter,
    hp, sub_self, add_zero]

/-- **The subdivided faces are carried onto the old ones.** -/
theorem bijOn_spreadMap (hF : F.Nonempty) (he : ∀ σ ∈ K, e ∉ σ) (heF : e ∉ F)
    (hc : ∀ u ∈ F, 0 < c u) (hc1 : ∑ u ∈ F, c u = 1) :
    BijOn (spreadMap e F c) (trianglesSpace (stellarFaces e F K)) (trianglesSpace K) := by
  -- the weight at `e` is the least quotient of the image on `F`
  have hread : ∀ x ∈ trianglesSpace (stellarFaces e F K),
      x e = F.inf' hF fun u => spreadMap e F c x u / c u := by
    intro x hx
    obtain ⟨σ, hσ, h0, h1, hz⟩ := mem_iUnion₂.1 hx
    obtain ⟨u₀, hu₀, hxu⟩ : ∃ u ∈ F, x u = 0 := by
      rcases hσ with ⟨-, hnot⟩ | ⟨σ, -, -, u, hu, rfl⟩
      · obtain ⟨u, hu, hu'⟩ := Finset.not_subset.1 hnot
        exact ⟨u, hu, hz u hu'⟩
      · exact ⟨u, hu, hz u (by
          simp [show u ≠ e from fun h => heF (h ▸ hu)])⟩
    have hval : ∀ u ∈ F, spreadMap e F c x u / c u = x u / c u + x e := fun u hu => by
      rw [spreadMap_apply, if_pos hu, if_neg (fun h => heF (h ▸ hu) : u ≠ e)]
      field_simp [(hc u hu).ne']
      ring
    refine le_antisymm (Finset.le_inf' hF _ fun u hu => ?_) ((Finset.inf'_le _ hu₀).trans ?_)
    · rw [hval u hu]
      linarith [div_nonneg (h0 u) (hc u hu).le]
    · rw [hval u₀ hu₀, hxu, zero_div, zero_add]
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
  · obtain ⟨τ, hτ, h0, h1, hz⟩ := mem_iUnion₂.1 hx
    obtain ⟨σ, hσ, hsub, hcases⟩ : ∃ σ ∈ K, (∀ v, v ≠ e → v ∈ τ → v ∈ σ) ∧
        (x e = 0 ∨ F ⊆ σ) := by
      rcases hτ with ⟨hτ, -⟩ | ⟨σ, hσ, hF', u, -, rfl⟩
      · exact ⟨τ, hτ, fun v _ h => h, .inl (hz e (he τ hτ))⟩
      · exact ⟨σ, hσ, fun v hv h => Finset.mem_of_mem_erase
          ((Finset.mem_insert.1 h).resolve_left hv), .inr hF'⟩
    refine mem_iUnion₂.2 ⟨σ, hσ, fun v => ?_, ?_, fun v hv => ?_⟩
    · rw [spreadMap_apply]
      by_cases hve : v = e
      · subst hve; simp [heF]
      · rw [if_neg hve, sub_zero]
        refine add_nonneg (h0 v) (mul_nonneg (h0 e) ?_)
        split_ifs with h
        exacts [(hc v h).le, le_rfl]
    · simp only [spreadMap_apply, Finset.sum_add_distrib, h1, ← Finset.mul_sum,
        Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, hc1,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self, mul_zero, add_zero]
    · rw [spreadMap_apply]
      by_cases hve : v = e
      · subst hve; simp [heF]
      rw [hz v (fun h => hv (hsub v hve h)), if_neg hve, sub_zero, zero_add]
      rcases hcases with h | h
      · simp [h]
      · rw [if_neg fun h' => hv (h h'), mul_zero]
  · have hxe : x e = y e := by rw [hread x hx, hread y hy, hxy]
    funext v
    have h := congrFun hxy v
    rw [spreadMap_apply, spreadMap_apply, hxe] at h
    linarith
  · obtain ⟨σ, hσ, h0, h1, hz⟩ := mem_iUnion₂.1 hy
    set m := F.inf' hF fun u => y u / c u with hm
    obtain ⟨u₀, hu₀, hmu⟩ := Finset.exists_mem_eq_inf' hF fun u => y u / c u
    rw [← hm] at hmu
    set x : V → ℝ := fun v => y v + m * ((if v = e then 1 else 0) - if v ∈ F then c v else 0)
    have hm0 : 0 ≤ m := hmu ▸ div_nonneg (h0 _) (hc _ hu₀).le
    have hxe : x e = m := by simp [x, hz e (he σ hσ), heF]
    have hxu : x u₀ = 0 := by
      simp only [x, if_pos hu₀, if_neg (fun h => heF (h ▸ hu₀) : u₀ ≠ e), hmu]
      field_simp [(hc u₀ hu₀).ne']
      ring
    have hxnn : ∀ v, 0 ≤ x v := fun v => by
      by_cases hve : v = e
      · rw [hve, hxe]; exact hm0
      by_cases hvF : v ∈ F
      · have : m ≤ y v / c v := Finset.inf'_le _ hvF
        rw [le_div_iff₀ (hc v hvF)] at this
        simp only [x, if_pos hvF, if_neg hve]
        linarith
      · simp [x, hve, hvF, h0 v]
    have hx1 : ∑ v, x v = 1 := by
      simp only [x, Finset.sum_add_distrib, h1, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_mem, Finset.univ_inter, hc1,
        sub_self, mul_zero, add_zero]
    refine ⟨x, ?_, funext fun v => ?_⟩
    · by_cases hFσ : F ⊆ σ
      · refine mem_iUnion₂.2 ⟨insert e (σ.erase u₀), .inr ⟨σ, hσ, hFσ, u₀, hu₀, rfl⟩, hxnn, hx1,
          fun v hv => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and] at hv
        by_cases hvu : v = u₀
        · exact hvu ▸ hxu
        have hvσ := hv.2 hvu
        simp [x, hz v hvσ, hv.1, show v ∉ F from fun h => hvσ (hFσ h)]
      · obtain ⟨u, hu, hu'⟩ := Finset.not_subset.1 hFσ
        have : m = 0 :=
          le_antisymm ((Finset.inf'_le _ hu).trans_eq (by rw [hz u hu', zero_div])) hm0
        refine mem_iUnion₂.2 ⟨σ, .inl ⟨hσ, hFσ⟩, hxnn, hx1, fun v hv => ?_⟩
        simp [x, hz v hv, this]
    · rw [spreadMap_apply, hxe]
      simp only [x]
      ring

end LowDimensionalTopology.Tower.Bundle
