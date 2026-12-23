/-
The pieces of ribbon graphs in a ball as diagrams.
-/
import Canon.Lemmas.Skein.RibbonSkein.CubeRelation
import Canon.Lemmas.Skein.RibbonSkein.Proofs.BallCube
import Canon.Lemmas.Skein.RibbonSkein.Proofs.TopDiagram

/-!
# The pieces of ribbon graphs in a ball

Finitely many ribbon graphs of an oriented 3-manifold that agree outside a closed ball, with no
coupon on its boundary sphere, have their pieces in the ball in an oriented coordinate cube. There
isotopies make them ribbon diagrams from nothing to one boundary.

## Main results

* `RibbonSkein.exists_ballDiagrams`: the cube, the isotopies and the diagrams.
-/

open CategoryTheory MonoidalCategory Set Function Metric RibbonGraphB
open LatticeConjectures.Skein
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace RibbonSkein

/-- A map of space that is the identity outside a part of the closed cube preserves the part and
the cube. -/
theorem mapsTo_of_eq_of_notMem {R : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hR : Function.Injective R)
    {W K : Set (ℝ × ℝ × ℝ)} (hWK : W ⊆ K) (hid : ∀ x ∉ W, R x = x) :
    MapsTo R W W ∧ MapsTo R K K := by
  have hW : MapsTo R W W := fun x hx => by
    by_contra h
    exact h ((hR (hid _ h)).symm ▸ hx)
  refine ⟨hW, fun x hx => ?_⟩
  by_cases h : x ∈ W
  · exact hWK (hW h)
  · rwa [hid x h]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

omit [T2Space M] in
/-- Ribbon graphs that agree outside a set agree outside every set that contains their points in
it. -/
theorem part_compl_eq_of_inter_subset {T T' : InManifold C o} {B K : Set M}
    (h : ManifoldFigure.part T.figure Bᶜ = ManifoldFigure.part T'.figure Bᶜ)
    (hT : T.support ∩ B ⊆ K) (hT' : T'.support ∩ B ⊆ K) :
    ManifoldFigure.part T.figure Kᶜ = ManifoldFigure.part T'.figure Kᶜ := by
  have key : ∀ {T T' : InManifold C o},
      ManifoldFigure.part T.figure Bᶜ = ManifoldFigure.part T'.figure Bᶜ → T.support ∩ B ⊆ K →
        (∀ z ∈ T.figure.1, z.1 ∈ Kᶜ → z ∈ T'.figure.1) ∧
          ∀ w ∈ T.figure.2, (range w.1 ∩ Kᶜ).Nonempty → w ∈ T'.figure.2 := fun {T T'} h hT => by
    have hs := T.support_eq_figure
    refine ⟨fun z hz hK => ((congrArg Prod.fst h).subset ⟨hz, fun hB => hK (hT ⟨?_, hB⟩)⟩).1,
      fun w hw ⟨x, hx, hK⟩ => ((congrArg Prod.snd h).subset ⟨hw, x, hx, fun hB => hK
        (hT ⟨?_, hB⟩)⟩).1⟩
    · exact hs ▸ .inl (mem_image_of_mem _ hz)
    · exact hs ▸ .inr (mem_biUnion hw hx)
  obtain ⟨h1, h2⟩ := key h hT
  obtain ⟨h3, h4⟩ := key h.symm hT'
  exact Prod.ext (Set.ext fun z => ⟨fun hz => ⟨h1 z hz.1 hz.2, hz.2⟩, fun hz =>
    ⟨h3 z hz.1 hz.2, hz.2⟩⟩) (Set.ext fun w => ⟨fun hw => ⟨h2 w hw.1 hw.2, hw.2⟩, fun hw =>
      ⟨h4 w hw.1 hw.2, hw.2⟩⟩)

/-- **The pieces in a ball as diagrams.** Let ribbon graphs `T i` agree outside the ball `ψ '' B`
and have no coupon on its boundary sphere. An oriented cube `β` contains their pieces in the ball
and, apart from these, only pieces of ribbons. Ambient isotopies that are constant outside the cube
make the pieces in the cube diagrams from nothing to one boundary. -/
theorem exists_ballDiagrams {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ)
    (hinj : InjOn ψ (closedBall 0 1)) {n : ℕ} (T : Fin n → InManifold C o)
    (hout : ∀ i j, ManifoldFigure.part (T i).figure (ψ '' ball 0 1)ᶜ =
      ManifoldFigure.part (T j).figure (ψ '' ball 0 1)ᶜ)
    (hsq : ∀ i, ∀ w ∈ (T i).figure.2, Disjoint (range w.1) (ψ '' sphere 0 1)) :
    ∃ (β : ℝ × ℝ × ℝ → M) (A : Boundary C) (P : Fin n → Diagram Boundary.empty A)
      (Φ : Fin n → ℝ → M → M) (T' : Fin n → InManifold C o), IsOrientedCube o β ∧
      (∀ i, (T i).support ∩ ψ '' ball 0 1 ⊆ β '' Icc 0 1) ∧
      (∀ i, ∀ w ∈ (T i).figure.2, (range w.1 ∩ β '' Icc 0 1).Nonempty →
        range w.1 ⊆ ψ '' ball 0 1) ∧
      (∀ i, EmbeddedRibbonGraph.IsAmbientIsotopy (Φ i) (T i) (T' i) ∧
        (∀ t, ∀ x ∉ β '' Icc 0 1, Φ i t x = x) ∧
        ManifoldFigure.part (T' i).figure (β '' Icc 0 1) = Figure.image I β (P i).figure) ∧
      ∀ i j, ManifoldFigure.part (T' i).figure (β '' Icc 0 1)ᶜ =
        ManifoldFigure.part (T' j).figure (β '' Icc 0 1)ᶜ := by
  obtain ⟨β, a, hβ, ha0, ha1, hball, hK, hside, hsqa⟩ := exists_cube_of_ball hψ hinj T hsq
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₀⟩⟩
  · exact ⟨β, Boundary.empty, isEmptyElim, isEmptyElim, isEmptyElim, hβ, isEmptyElim, isEmptyElim,
      isEmptyElim, isEmptyElim⟩
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by
    rw [IsOrientedCube.finrank_eq hβ]
    norm_num)
  have := FiniteDimensional.complete ℝ E
  obtain ⟨b, hab, hb1⟩ := exists_between ha1
  obtain ⟨R, A, t, η, hR, -, hRid, hη, h1, h2, hA⟩ := exists_straightLevel hβ ha0 hab hb1
    (T := T i₀) (fun x hx hxT => ⟨(hside i₀ x hx hxT).1, (hside i₀ x hx hxT).2.1⟩)
    fun w hw q x hx hxab => hsqa i₀ w hw q x hx hxab.1
  set W : Set (ℝ × ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo a b with hW
  have hWI : W ⊆ Icc 0 1 := fun x ⟨hx1, hx2, hx3⟩ => mem_Icc_space_iff.2 ⟨Ioo_subset_Icc_self hx1,
    Ioo_subset_Icc_self hx2, (ha0.trans hx3.1).le, (hx3.2.trans hb1).le⟩
  obtain ⟨hRW, hRI⟩ := mapsTo_of_eq_of_notMem (injOn_univ.1 hR.injOn) hWI hRid
  have hh : 0 < t + η := by linarith
  set s := (t - η) / (t + η) with hs
  have hs0 : 0 < s := div_pos (by linarith) hh
  have hs1 : s < 1 := (div_lt_one hh).2 (by linarith)
  have hst : (t + η) * s = t - η := mul_div_cancel₀ _ hh.ne'
  have hmaps := mapsTo_lowerTop hh (h2.trans hb1).le
  have hβR := hβ.comp_isPositiveMap hR hRI
  have hβ₁ := hβR.comp_isPositiveMap (isPositiveMap_lowerTop hh) hmaps
  have himg : lowerTop (t + η) '' {x ∈ Icc (0 : ℝ × ℝ × ℝ) 1 | s ≤ x.2.2} =
      {x ∈ Icc (0 : ℝ × ℝ × ℝ) 1 | x.2.2 ∈ Icc (t - η) (t + η)} := by
    have key : ∀ u, (t + η) * u ∈ Icc (t - η) (t + η) ↔ s ≤ u ∧ u ≤ 1 := fun u => by
      rw [mem_Icc, ← hst, mul_le_mul_iff_right₀ hh, mul_le_iff_le_one_right hh]
    have h3 := image_lowerTop hh (Icc (t - η) (t + η))
    simp only [key] at h3
    refine Eq.trans (congrArg _ ?_) (h3.trans ?_) <;> ext x <;>
      rw [mem_sep_iff, mem_Icc_space_iff]
    · exact ⟨fun ⟨⟨h4, h5, h6⟩, h7⟩ => ⟨h4, h5, h7, h6.2⟩,
        fun ⟨h4, h5, h6, h7⟩ => ⟨⟨h4, h5, hs0.le.trans h6, h7⟩, h6⟩⟩
    · exact ⟨fun ⟨h4, h5, h6⟩ => ⟨⟨h4, h5, by linarith [h6.1], by linarith [h6.2]⟩, h6⟩,
        fun ⟨⟨h4, h5, _⟩, h6⟩ => ⟨h4, h5, h6⟩⟩
  have hoff : (β ∘ R) '' {x ∈ Icc (0 : ℝ × ℝ × ℝ) 1 | x.2.2 ∈ Icc (t - η) (t + η)} ⊆
      (ψ '' ball 0 1)ᶜ := by
    rintro _ ⟨x, ⟨hx, hxt⟩, rfl⟩ hxb
    have h3 := (hball _ (hRI hx)).1 hxb
    by_cases hxW : x ∈ W
    · exact absurd h3 (hRW hxW).2.2.1.not_gt
    · rw [hRid x hxW] at h3
      linarith [hxt.1]
  have hcol : ∀ i, ManifoldFigure.part (T i).figure
      (((β ∘ R) ∘ lowerTop (t + η)) '' {x ∈ Icc 0 1 | s ≤ x.2.2}) =
        Figure.image I ((β ∘ R) ∘ lowerTop (t + η))
          ({z ∈ A.column | z.1 ∈ Icc 0 1 ∧ s ≤ z.1.2.2}, ∅) := by
    intro i
    rw [image_comp, himg, ManifoldFigure.part_part (T i).figure hoff, hout i i₀,
      ← ManifoldFigure.part_part (T i₀).figure hoff, hA]
    refine Eq.trans (congrArg (Figure.image I (β ∘ R)) ?_) (image_map_of_mdifferentiableAt _
      (fun z _ => (hβR.1 _).mdifferentiableAt (by simp)) fun z _ =>
        (contDiffOn_univ.1 (isPositiveMap_lowerTop hh).contDiffOn).differentiable (by simp) z.1)
    have h3 := map_heightMap_column A (h := fun u => (t + η) * u) (by fun_prop)
      (deriv_lowerTop_pos hh) {x ∈ Icc (0 : ℝ × ℝ × ℝ) 1 | s ≤ x.2.2}
    exact (h3.trans (congrArg (fun K => (({z ∈ A.column | z.1 ∈ K}, ∅) : Figure C)) himg)).symm
  have hside' : ∀ i, ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ((β ∘ R) ∘ lowerTop (t + η)) x ∈ (T i).support →
      x.1 ∈ Ioo (0 : ℝ) 1 ∧ x.2.1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < x.2.2 := by
    intro i x hx hxT
    have hy := hmaps hx
    have hpos : 0 < (lowerTop (t + η) x).2.2 → 0 < x.2.2 := (mul_pos_iff_of_pos_left hh).1
    by_cases hyW : lowerTop (t + η) x ∈ W
    · exact ⟨hyW.1, hyW.2.1, hpos (ha0.trans hyW.2.2.1)⟩
    · obtain ⟨h3, h4, h5⟩ := hside i _ (hRI hy) hxT
      rw [hRid _ hyW] at h3 h4 h5
      rw [abs_lt] at h3 h4
      change -(1 / 8) < x.1 - 1 / 2 ∧ x.1 - 1 / 2 < 1 / 8 at h3
      change -(1 / 8) < x.2.1 - 1 / 2 ∧ x.2.1 - 1 / 2 < 1 / 8 at h4
      exact ⟨⟨by linarith [h3.1], by linarith [h3.2]⟩, ⟨by linarith [h4.1], by linarith [h4.2]⟩,
        hpos h5⟩
  choose Φ T' P hΦ hfix hin hout' using fun i => exists_topDiagram hβ₁ hs0 hs1 (hcol i) (hside' i)
  have hKβ : ∀ i, (T i).support ∩ ψ '' ball 0 1 ⊆
      (((β ∘ R) ∘ lowerTop (t + η)) ∘ lowerTop ((1 + s) / 2)) '' Icc 0 1 := by
    intro i x hx
    obtain ⟨y, hy, rfl⟩ := hK i hx
    have hya := (hball y hy).1 hx.2
    obtain ⟨hy1, hy2, hy3⟩ := mem_Icc_space_iff.1 hy
    have ht : 0 < t := by linarith
    refine ⟨(y.1, y.2.1, y.2.2 / t), mem_Icc_space_iff.2 ⟨hy1, hy2, div_nonneg hy3.1 ht.le,
      (div_le_one ht).2 (by linarith)⟩, ?_⟩
    have e : lowerTop (t + η) (lowerTop ((1 + s) / 2) (y.1, y.2.1, y.2.2 / t)) = y := by
      refine Prod.ext rfl (Prod.ext rfl ?_)
      change (t + η) * ((1 + s) / 2 * (y.2.2 / t)) = y.2.2
      have e1 : (t + η) * ((1 + s) / 2) = t := by linarith
      rw [← mul_assoc, e1, mul_div_cancel₀ _ ht.ne']
    change β (R (lowerTop (t + η) (lowerTop ((1 + s) / 2) (y.1, y.2.1, y.2.2 / t)))) = β y
    rw [e, hRid y fun hyW => absurd hyW.2.2.1 hya.not_gt]
  refine ⟨_, A, P, Φ, T', hβ₁.comp_isPositiveMap (isPositiveMap_lowerTop (by linarith))
    (mapsTo_lowerTop (by linarith) (by linarith)), hKβ, fun i w hw hwβ => ?_,
    fun i => ⟨hΦ i, hfix i, hin i⟩, fun i j => ?_⟩
  · obtain ⟨_, ⟨q, rfl⟩, x, hx, hxq⟩ := hwβ
    have hy := hRI (hmaps (mapsTo_lowerTop (h := (1 + s) / 2) (by linarith) (by linarith) hx))
    have hqb : w.1 q ∈ ψ '' ball 0 1 :=
      hxq ▸ (hball _ hy).2 (not_le.1 fun h3 => hsqa i w hw q _ hy h3 hxq.symm)
    rintro _ ⟨q', rfl⟩
    refine (mem_iff_mem_of_isPreconnected (isPreconnected_range_of_mem_figure hw)
      (hψ.isLocalHomeomorph.isOpenMap _ isOpen_ball) ((isCompact_closedBall 0 1).image
        hψ.contMDiff.continuous).isClosed
      (fun z hz => ⟨fun h => image_mono ball_subset_closedBall h, fun h => ?_⟩)
      (mem_range_self q) (mem_range_self q')).1 hqb
    obtain ⟨p, hp, rfl⟩ := h
    rcases (mem_closedBall_zero_iff.1 hp).lt_or_eq with h | h
    · exact mem_image_of_mem ψ (mem_ball_zero_iff.2 h)
    · exact absurd (mem_image_of_mem ψ (mem_sphere_zero_iff_norm.2 h))
        (disjoint_left.1 (hsq i w hw) hz)
  · rw [hout', hout', part_compl_eq_of_inter_subset (hout i j) (hKβ i) (hKβ j)]

end RibbonSkein
