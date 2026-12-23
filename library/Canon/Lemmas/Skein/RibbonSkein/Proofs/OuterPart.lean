/-
The pieces in a part of space of the data outside boxes.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Box.Outer
import Canon.Lemmas.RibbonGraph.Restrict

/-!
# The pieces of outer data in a part of space

Let a set of space contain or miss every ribbon and every square of the data outside some boxes.
The pieces in the set are the data outside other boxes, when these agree with the first ones near
the faces on which the pieces in the set end.

## Main results

* `RibbonSkein.exists_isOuter_restrict`: the pieces in the set are data outside the new boxes.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open LatticeConjectures.Skein
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonSkein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {ι ι' : Type} {σ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {σ' : ι' → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {A B : ι → Boundary C} {A' B' : ι' → Boundary C} {S : Shape C}

/-- A curve which leaves a box vertically leaves every box vertically that agrees with it near the
point of the face. -/
theorem isOuterEnd_congr {τ τ' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {γ ν : ℝ → ℝ × ℝ × ℝ} {e top : Bool}
    {p v : ℝ × ℝ} (h : IsOuterEnd τ γ ν e top p v) (hτ : τ =ᶠ[𝓝 (facePoint top p)] τ') :
    IsOuterEnd τ' γ ν e top p v := by
  have ht : Tendsto (fun t : ℝ => (p.1, p.2, level top - outward top * t)) (𝓝 0)
      (𝓝 (facePoint top p)) :=
    (by fun_prop : Continuous fun t : ℝ => (p.1, p.2, level top - outward top * t)).tendsto' _ _
      (by simp [facePoint])
  filter_upwards [h, ht.eventually hτ.eventually_nhds] with t h1 h2
  exact ⟨h1.1.trans h2.self_of_nhds, h1.2.trans (by rw [Filter.EventuallyEq.fderiv_eq h2])⟩

open scoped Classical in
/-- **The pieces of outer data in a part of space are outer data.** The set `K` contains or misses
every piece. Where a piece in `K` ends on a face of a box `σ j`, this box agrees with a box
`σ' j'` whose boundary there has the same point, every point of a new boundary is such a point, and
in `K` the data meet the new boxes in the old ones only. -/
theorem exists_isOuter_restrict (hS : IsOuter σ A B S) {K : Set (ℝ × ℝ × ℝ)}
    (hstrand : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, S.strand r s ∈ K ↔ S.strand r 0 ∈ K)
    (hplaque : ∀ c, ∀ q ∈ unitSquare, S.plaque c q ∈ K ↔ S.plaque c (0, 0) ∈ K)
    (hend : ∀ j top, ∀ a ∈ (if top then B j else A j).pts, σ j (facePoint top a.1) ∈ K →
      ∃ j', a ∈ (if top then B' j' else A' j').pts ∧ σ j =ᶠ[𝓝 (facePoint top a.1)] σ' j')
    (hcov : ∀ j' top, ∀ a ∈ (if top then B' j' else A' j').pts, σ' j' (facePoint top a.1) ∈ K ∧
      ∃ j, a ∈ (if top then B j else A j).pts ∧ σ j (facePoint top a.1) = σ' j' (facePoint top a.1))
    (hbox : ∀ j', ∀ x ∈ shapePoints S, x ∈ K → x ∈ σ' j' '' Icc 0 1 → ∃ j, x ∈ σ j '' Icc 0 1) :
    ∃ S' : Shape C, IsOuter σ' A' B' S' ∧ shapeFigure S' =
      ({z ∈ (shapeFigure S).1 | z.1 ∈ K}, {w ∈ (shapeFigure S).2 | ∀ q, w.1 q ∈ K}) := by
  set Γ := S.graph
  set X : Finset (Fin Γ.ribbons) := Finset.univ.filter fun r => S.strand r 0 ∉ K with hX
  set Z : Finset (Fin Γ.coupons) := Finset.univ.filter fun c => S.plaque c (0, 0) ∉ K with hZ
  have hXmem : ∀ {r}, r ∉ X ↔ S.strand r 0 ∈ K := by simp [hX]
  have hZmem : ∀ {c}, c ∉ Z ↔ S.plaque c (0, 0) ∈ K := by simp [hZ]
  -- a leg lies on the side of its coupon
  have hleg : ∀ c top, ∀ b ∈ Γ.legs c top, (S.strand b.1 0 ∈ K ↔ S.plaque c (0, 0) ∈ K) := by
    intro c top b hb
    obtain ⟨xs, -, hxs, hall⟩ := hS.legs_attached c top
    obtain ⟨x, hx, hat⟩ : ∃ x ∈ xs,
        IsLegAt (S.strand b.1) (S.framing b.1) (S.plaque c) b.2 top x := by
      clear hxs
      generalize S.graph.legs c top = l at hb hall
      induction hall with
      | nil => simp at hb
      | cons hab _ ih =>
        rcases List.mem_cons.1 hb with h1 | h1
        · subst h1
          exact ⟨_, List.mem_cons_self, hab⟩
        · obtain ⟨x, hx, hx'⟩ := ih h1
          exact ⟨x, List.mem_cons_of_mem _ hx, hx'⟩
    rw [← hstrand b.1 (level b.2) (level_mem_Icc _), hat.1]
    exact hplaque c _ ⟨Ioo_subset_Icc_self (hxs x hx), level_mem_Icc top⟩
  have h : ∀ c top, ∀ b ∈ Γ.legs c top, b.1 ∈ X → c ∈ Z := fun c top b hb hbX => by
    by_contra hc
    exact hXmem.2 ((hleg c top b hb).2 (hZmem.1 hc)) hbX
  set S' : Shape C := Shape.mk (RibbonGraphB.restrict h) (S.colouring.restrict h)
    (fun i => S.strand (Γ.keptRibbon X i)) (fun i => S.framing (Γ.keptRibbon X i))
    fun c => S.plaque (Γ.keptCoupon Z c) with hS'
  have hK : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, S'.strand i s ∈ K := fun i s hs =>
    (hstrand _ s hs).2 (hXmem.1 (Γ.keptRibbon X i).2)
  have hKc : ∀ c, ∀ q ∈ unitSquare, S'.plaque c q ∈ K := fun c q hq =>
    (hplaque _ q hq).2 (hZmem.1 (Γ.keptCoupon Z c).2)
  have hpt : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, S'.strand i s ∈ shapePoints S := fun i s hs =>
    strand_mem_shapePoints (S := S) _ hs
  -- the free bases are free bases of the whole
  have hfree : ∀ b, S'.graph.IsFree b ↔ Γ.IsFree (Γ.keptBase X b) := fun b => by
    refine and_congr_right fun _ => ⟨fun hb c top hm => ?_, fun hb c top hm =>
      hb _ top ((mem_restrictLegs h).1 hm)⟩
    have hc : c ∉ Z := hZmem.2 ((hleg c top _ hm).1 (hXmem.1 (Γ.keptRibbon X b.1).2))
    refine hb ((Γ.keptCoupon Z).symm ⟨c, hc⟩) top ((mem_restrictLegs h).2 ?_)
    rw [Equiv.apply_symm_apply]
    exact hm
  refine ⟨S', ⟨fun i => hS.strand_contDiff _, fun i => hS.framing_contDiff _,
    fun c => hS.plaque_contDiff _, fun i => hS.framing_independent _,
    fun c => hS.plaque_immersion _, fun i => hS.annular_periodic _,
    fun i i' s hs s' hs' he => ?_, fun c c' q hq q' hq' he => ?_,
    fun i c s hs q hq he => ?_, fun c top => ?_, fun b hb => ?_, fun j' top a ha => ?_,
    fun j' i s hs hm => ?_, fun j' c q hq hm => ?_⟩, ?_⟩
  · exact (hS.strand_injective _ _ s hs s' hs' he).imp
      (fun e => (Γ.keptRibbon X).injective (Subtype.ext e)) id
  · exact (hS.plaque_injective _ _ q hq q' hq' he).imp
      (fun e => (Γ.keptCoupon Z).injective (Subtype.ext e)) id
  · obtain ⟨e, top, hl, h'⟩ := hS.strand_plaque _ _ s hs q hq he
    exact ⟨e, top, (mem_restrictLegs h).2 hl, h'⟩
  · obtain ⟨xs, h1, h2, h3⟩ := hS.legs_attached (Γ.keptCoupon Z c) top
    refine ⟨xs, h1, h2, ?_⟩
    rw [← map_restrictLegs h c top, List.forall₂_map_left_iff] at h3
    exact h3
  · obtain ⟨j, top, a, ha, hcol, hdir, ho⟩ := hS.free_end _ ((hfree b).1 hb)
    obtain ⟨j', ha', he⟩ := hend j top a ha (by
      rw [← ho.apply_level]
      exact hK b.1 _ (level_mem_Icc b.2))
    exact ⟨j', top, a, ha', hcol, hdir, isOuterEnd_congr ho he⟩
  · obtain ⟨haK, j, haj, he⟩ := hcov j' top a ha
    obtain ⟨b, hb, hbe⟩ := hS.boundary_covered j top a haj
    have hbX : b.1 ∉ X := hXmem.2 ((hstrand b.1 _ (level_mem_Icc b.2)).1 (by rwa [hbe, he]))
    refine ⟨((Γ.keptRibbon X).symm ⟨b.1, hbX⟩, b.2), (hfree _).2 ?_, ?_⟩
    · simpa [keptBase] using hb
    · change S.strand (Γ.keptRibbon X ((Γ.keptRibbon X).symm ⟨b.1, hbX⟩)) (level b.2) = _
      rw [Equiv.apply_symm_apply]
      exact hbe.trans he
  · obtain ⟨j, hj⟩ := hbox j' _ (hpt i s hs) (hK i s hs) hm
    obtain ⟨e, he, hse⟩ := hS.strand_box j _ s hs hj
    exact ⟨e, (hfree _).2 he, hse⟩
  · obtain ⟨j, hj⟩ := hbox j' _ (plaque_mem_shapePoints (S := S) _ hq) (hKc c q hq) hm
    exact hS.plaque_box j _ q hq hj
  -- the figure
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨i, s, hs, a, ha, b, hb, c, rfl⟩
    exact ⟨⟨_, s, hs, a, ha, b, hb, c, rfl⟩, hK i s hs⟩
  · rintro ⟨⟨r, s, hs, a, ha, b, hb, c, rfl⟩, hzK⟩
    have hm : r ∉ X := hXmem.2 ((hstrand r s hs).1 hzK)
    refine ⟨(Γ.keptRibbon X).symm ⟨r, hm⟩, s, hs, a, ha, b, hb, c, ?_⟩
    have e : ((Γ.keptRibbon X ((Γ.keptRibbon X).symm ⟨r, hm⟩)).1) = r := by
      rw [Equiv.apply_symm_apply]
    show _ = (S.strand _ s, (a * outward (Γ.dir _)) • deriv (S.strand _) s,
      b • S.framing _ s + c • deriv (S.strand _) s, S.colouring.ribbon _)
    rw [e]
  · rintro ⟨i, rfl⟩
    exact ⟨⟨(Γ.keptCoupon Z i).1, Prod.ext rfl (arrowMk_eqToHom_comp _ _ _).symm⟩,
      fun q => hKc i q q.2⟩
  · rintro ⟨⟨c, rfl⟩, hwK⟩
    have hm : c ∉ Z := hZmem.2 (hwK
      ⟨(0, 0), left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩)
    refine ⟨(Γ.keptCoupon Z).symm ⟨c, hm⟩,
      Prod.ext (funext fun q => ?_) ((arrowMk_eqToHom_comp _ _ _).trans ?_)⟩
    · show S.plaque (Γ.keptCoupon Z _).1 q = S.plaque c q
      rw [Equiv.apply_symm_apply]
    · show Arrow.mk (S.colouring.coupon (Γ.keptCoupon Z _).1) = Arrow.mk (S.colouring.coupon c)
      rw [Equiv.apply_symm_apply]

end RibbonSkein

end
