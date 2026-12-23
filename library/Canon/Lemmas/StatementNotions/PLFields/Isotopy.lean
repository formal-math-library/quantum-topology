import Canon.Lemmas.StatementNotions.PLManifold.Push
import Canon.StatementNotions.PLFields

/-!
# Small isotopies

Isotopies relative to the boundary are composed.  They move finitely many points in the interior off
every nowhere dense set.
-/

open Filter Set Topology

noncomputable section

namespace PLBlob

variable {k : ℕ} {M : Manifold k}

theorem isIsotopicToId_refl (M : Manifold k) : IsIsotopicToId (.refl M.carrier : M.Homeo M) :=
  ⟨fun _ => .refl _, isPL_prod_fst, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

theorem IsIsotopicToId.trans {e e' : M.Homeo M} (h : IsIsotopicToId e) (h' : IsIsotopicToId e') :
    IsIsotopicToId (e.trans e') := by
  obtain ⟨H, hH, h0, h1, hb⟩ := h
  obtain ⟨H', hH', h0', h1', hb'⟩ := h'
  refine ⟨fun t => (H t).trans (H' t), hH'.comp (hH.prodMk isPL_prod_snd), fun x => ?_, fun x => ?_,
    fun t x hx => ?_⟩ <;> simp only [PLHomeo.trans_apply]
  · rw [h0, h0']
  · rw [h1, h1']
  · rw [hb t x hx, hb' t x hx]

theorem IsIsotopicToId.apply_of_mem_rim {e : M.Homeo M} (h : IsIsotopicToId e) {x : M}
    (hx : x ∈ M.rim) : e x = x := by
  obtain ⟨H, -, -, h1, hb⟩ := h
  rw [← h1, hb 1 x hx]

/-- **Moving finitely many points** in the interior off a nowhere dense set by a small isotopy. -/
theorem exists_isIsotopicToId_avoid {k : ℕ} {W : Manifold (k + 1)} {A : Set W} (hA : Dense Aᶜ)
    {P : Set W} (hP : P.Finite) (hPW : Disjoint P (range W.incl)) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : W.Homeo W, IsIsotopicToId e ∧ (∀ x, dist (e x) x < ε) ∧ ∀ p ∈ P, e p ∉ A := by
  induction P, hP using Set.Finite.induction_on generalizing ε with
  | empty => exact ⟨_, isIsotopicToId_refl W, fun x => by simpa using hε, fun _ h => h.elim⟩
  | @insert p P hp hP ih =>
    obtain ⟨hpW, hPW'⟩ := disjoint_insert_left.1 hPW
    obtain ⟨e, he, hed, heA⟩ := ih hPW' (half_pos hε)
    have hq : e p ∉ range W.incl := fun h =>
      hpW (EquivLike.injective e (he.apply_of_mem_rim h) ▸ h)
    have hU : Metric.ball (e p) (ε / 4) \ e '' P ∈ 𝓝 (e p) :=
      inter_mem (Metric.ball_mem_nhds _ (by positivity))
        ((hP.image e).isClosed.isOpen_compl.mem_nhds fun ⟨p', hp', h⟩ =>
          hp (EquivLike.injective e h ▸ hp'))
    obtain ⟨_, hqA, H, hH, h0, rfl, hout⟩ := hA.inter_nhds_nonempty (exists_isotopy hq hU)
    have he' : IsIsotopicToId (H 1) := ⟨H, hH, h0, fun _ => rfl, fun t x hx => hout t x (Or.inr hx)⟩
    replace hout (x) (hx : x ∉ Metric.ball (e p) (ε / 4) \ e '' P) : H 1 x = x :=
      hout 1 x (Or.inl hx)
    generalize H 1 = e' at *
    have hd (y : W) : dist (e' y) y < ε / 2 := by
      by_cases hy : y ∈ Metric.ball (e p) (ε / 4) \ e '' P
      · have hy' : e' y ∈ Metric.ball (e p) (ε / 4) \ e '' P := by
          by_contra h
          exact h ((EquivLike.injective e' (hout _ h)).symm ▸ hy)
        have h1 := Metric.mem_ball.1 hy.1
        have h2 := Metric.mem_ball.1 hy'.1
        linarith [dist_triangle_right (e' y) y (e p)]
      · rw [hout y hy, dist_self]
        positivity
    refine ⟨e.trans e', he.trans he', fun x => ?_, ?_⟩
    · rw [PLHomeo.trans_apply]
      linarith [dist_triangle (e' (e x)) (e x) x, hd (e x), hed x]
    · rintro x (rfl | hx)
      · exact hqA
      · rw [PLHomeo.trans_apply, hout _ fun h => h.2 (mem_image_of_mem e hx)]
        exact heA x hx

end PLBlob

end
