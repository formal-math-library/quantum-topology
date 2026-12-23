import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.BoxBicollar
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.CollarEmbedding

/-!
# Gluings near a point

A gluing is injective near each point.  So a small neighbourhood of a point of a glued manifold is
glued from a small neighbourhood of a point over it and from the other points over this
neighbourhood, and both parts are embedded.

## Main results

* `PLTopology.exists_localise`: functions with small sublevels around a point over a given one.
-/

open Set Topology PLBlob
open DefectTQFT (IsPiecewiseAffine)
open scoped Manifold

namespace PLTopology

variable {k : ℕ} {Z W : Manifold (k + 1)}

/-- The distance of different points with the same image under a gluing is bounded from below. -/
theorem exists_le_dist (g : Gluing Z W) :
    ∃ δ > 0, ∀ x y, g.proj x = g.proj y → x ≠ y → δ ≤ dist x y := by
  obtain ⟨δ, hδ, h⟩ := isCompact_univ.exists_forall_le'
    (f := fun p : g.seam ↦ dist (Z.incl (g.fst p)) (Z.incl (g.snd p)))
    ((Z.isPL_incl.continuous.comp g.isPL_fst.continuous).dist
      (Z.isPL_incl.continuous.comp g.isPL_snd.continuous)).continuousOn (a := 0) fun p _ ↦
        dist_pos.2 fun h ↦ disjoint_left.1 g.disjoint_range ⟨p, rfl⟩ ⟨p, Z.incl_injective h.symm⟩
  refine ⟨δ, hδ, fun x y hxy hne ↦ ?_⟩
  obtain ⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := ((g.proj_eq_iff x y).1 hxy).resolve_left hne
  · exact h p trivial
  · exact (h p trivial).trans_eq (dist_comm _ _)

/-- **Gluings near a point.** Let `F` be a function on a glued manifold that vanishes at the image
of `a` only and is positive elsewhere.  There is such a function `G` for the point `a` itself, and
the points over a small sublevel of `F` are the disjoint union of a sublevel of `G` and a closed
set.  Both parts are embedded by the gluing. -/
theorem exists_localise (g : Gluing Z W) (a : Z) {F : W → ℝ} (hF : PL.IsPLMap 𝓘(ℝ, ℝ) F)
    (h0 : F (g.proj a) = 0) (hpos : ∀ w, w ≠ g.proj a → 0 < F w) :
    ∃ G : Z → ℝ, PL.IsPLMap 𝓘(ℝ, ℝ) G ∧ G a = 0 ∧ (∀ v, v ≠ a → 0 < G v) ∧
      (∀ v, F (g.proj v) ≤ G v) ∧ ∃ s₀ > 0, ∀ s < s₀,
        IsClosed {v | F (g.proj v) ≤ s ∧ s < G v} ∧ InjOn g.proj {v | G v ≤ s} ∧
          InjOn g.proj {v | F (g.proj v) ≤ s ∧ s < G v} := by
  have hF0 (w) (hw : F w ≤ 0) : w = g.proj a := by_contra fun h ↦ (hpos w h).not_ge hw
  have hcF : Continuous fun v ↦ F (g.proj v) := hF.1.comp g.isPL_proj.continuous
  obtain ⟨δ, hδ, hd⟩ := exists_le_dist g
  obtain ⟨ρ, rfl⟩ : ∃ ρ, 4 * ρ = δ := ⟨δ / 4, by ring⟩
  have hρ : 0 < ρ := by linarith
  -- no points over the sublevel between the two parts
  obtain ⟨s₁, hs₁, h₁⟩ : ∃ s₁ > 0, ∀ v, ρ ≤ dist v a → dist v a ≤ 2 * ρ → s₁ ≤ F (g.proj v) := by
    have hc : Continuous fun v : Z ↦ dist v a := by fun_prop
    have hK : IsClosed {v : Z | ρ ≤ dist v a ∧ dist v a ≤ 2 * ρ} :=
      (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
    obtain ⟨s₁, hs₁, h⟩ := hK.isCompact.exists_forall_le' hcF.continuousOn (a := 0) fun v hv ↦ by
      by_contra! h
      have := hd v a (hF0 _ h) fun h ↦ hρ.not_ge (by simpa [h] using hv.1)
      linarith [hv.2]
    exact ⟨s₁, hs₁, fun v h1 h2 ↦ h v ⟨h1, h2⟩⟩
  -- no two points of the second part with the same image
  obtain ⟨s₂, hs₂, h₂⟩ : ∃ s₂ > 0, ∀ p, 2 * ρ ≤ dist (Z.incl (g.fst p)) a →
      2 * ρ ≤ dist (Z.incl (g.snd p)) a → s₂ ≤ F (g.proj (Z.incl (g.fst p))) := by
    have hc1 := Z.isPL_incl.continuous.comp g.isPL_fst.continuous
    have hc2 := Z.isPL_incl.continuous.comp g.isPL_snd.continuous
    have hK : IsClosed {p : g.seam | 2 * ρ ≤ dist (Z.incl (g.fst p)) a ∧
        2 * ρ ≤ dist (Z.incl (g.snd p)) a} :=
      (isClosed_le continuous_const (hc1.dist continuous_const)).inter
        (isClosed_le continuous_const (hc2.dist continuous_const))
    obtain ⟨s₂, hs₂, h⟩ := hK.isCompact.exists_forall_le' (hcF.comp hc1).continuousOn (a := 0)
      fun p hp ↦ by
        by_contra! h
        have hne {v : Z} (hv : 2 * ρ ≤ dist v a) : v ≠ a := by
          rintro rfl
          rw [dist_self] at hv
          linarith
        obtain ⟨q, ⟨hq, rfl⟩ | ⟨hq, rfl⟩⟩ :=
          ((g.proj_eq_iff _ _).1 (hF0 _ h)).resolve_left (hne hp.1)
        · obtain rfl := g.fst_injective (Z.incl_injective hq)
          exact hne hp.2 rfl
        · exact disjoint_left.1 g.disjoint_range ⟨p, rfl⟩ ⟨q, (Z.incl_injective hq).symm⟩
    exact ⟨s₂, hs₂, fun p h1 h2 ↦ h p ⟨h1, h2⟩⟩
  have hdist : PL.IsPLMap 𝓘(ℝ, ℝ) fun v : Z ↦ ρ⁻¹ * dist v a - 1 :=
    isPL_of_isPiecewiseAffine (Q := univ) (f := fun v ↦ ρ⁻¹ * ‖v - a.1‖ - 1)
      (((isPiecewiseAffine_norm.comp (IsPiecewiseAffine.id.sub (.const _))).const_mul ρ⁻¹).sub
        (.const 1)) (mapsTo_univ _ _)
  refine ⟨fun v ↦ max (F (g.proj v)) (ρ⁻¹ * dist v a - 1),
    isPLMap_map₂ .max (isPLMap_comp hF g.isPL_proj) hdist, by simp [h0], fun v hv ↦ ?_,
    fun v ↦ le_max_left _ _, min 1 (min s₁ s₂), by positivity, fun s hs ↦ ?_⟩
  · by_cases h : g.proj v = g.proj a
    · refine lt_max_of_lt_right (sub_pos.2 ?_)
      rw [inv_mul_eq_div, one_lt_div hρ]
      linarith [hd v a h hv]
    · exact lt_max_of_lt_left (hpos _ h)
  -- the two parts
  have key {v : Z} (hv : F (g.proj v) ≤ s) :
      max (F (g.proj v)) (ρ⁻¹ * dist v a - 1) ≤ s ∧ dist v a < ρ ∨
        s < max (F (g.proj v)) (ρ⁻¹ * dist v a - 1) ∧ 2 * ρ < dist v a := by
    have hs1 : s < 1 := hs.trans_le (min_le_left _ _)
    have hs2 : s < s₁ := hs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rcases lt_or_ge (dist v a) ρ with h | h
    · refine .inl ⟨max_le hv (le_trans ?_ ((?_ : 0 ≤ F (g.proj v)).trans hv)), h⟩
      · rw [sub_nonpos, inv_mul_eq_div, div_le_one hρ]
        exact h.le
      · by_contra! h
        exact h.ne (hF0 _ h.le ▸ h0)
    · have h' : 2 * ρ < dist v a := by
        by_contra! h'
        linarith [h₁ v h h']
      refine .inr ⟨lt_max_of_lt_right (hs1.trans ?_), h'⟩
      rw [lt_sub_iff_add_lt, inv_mul_eq_div, lt_div_iff₀ hρ]
      linarith
  refine ⟨?_, fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · have : {v | F (g.proj v) ≤ s ∧ s < max (F (g.proj v)) (ρ⁻¹ * dist v a - 1)} =
        {v | F (g.proj v) ≤ s} ∩ {v | 2 * ρ ≤ dist v a} := by
      ext v
      refine and_congr_right fun hv ↦ ?_
      rcases key hv with h | h
      · exact iff_of_false h.1.not_gt fun h' ↦ by linarith [h.2, h'.out]
      · exact iff_of_true h.1 h.2.le
    rw [this]
    exact (isClosed_le hcF continuous_const).inter (isClosed_le continuous_const (by fun_prop))
  · have h1 := ((key ((le_max_left _ _).trans hx.out)).resolve_right fun h ↦ h.1.not_ge hx).2
    have h2 := ((key ((le_max_left _ _).trans hy.out)).resolve_right fun h ↦ h.1.not_ge hy).2
    by_contra hne
    linarith [hd x y hxy hne, dist_triangle_right x y a]
  · have h1 := ((key hx.1).resolve_left fun h ↦ h.1.not_gt hx.2).2.le
    have h2 := ((key hy.1).resolve_left fun h ↦ h.1.not_gt hy.2).2.le
    have h3 : s < s₂ := hs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    by_contra hne
    obtain ⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := ((g.proj_eq_iff x y).1 hxy).resolve_left hne
    · exact (h₂ p h1 h2).not_gt (hx.1.trans_lt h3)
    · exact (h₂ p h2 h1).not_gt (hy.1.trans_lt h3)

end PLTopology
