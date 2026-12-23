/-
Isotopies of the strip between two planes that move one ribbon diagram of the cube to another.
-/
import Canon.Lemmas.FurtherNotions.CouponTurn.SquareMaps
import Canon.Lemmas.RibbonGraph.DeformationFamily
import Canon.Lemmas.RibbonGraph.EvalLaws.MotionDeformable
import Canon.Lemmas.RibbonGraph.Pushdown.Carry
import Canon.Lemmas.RibbonGraph.Surface.DiagramMargin
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.GermMotion
import Canon.Lemmas.FieldTheoryResults.RTDefect.LineSqueeze

/-!
# Isotopies of the strip and ribbon diagrams of the cube

Let an isotopy of space, supported in a compact part of the open strip between the planes of heights
`0` and `1`, move a ribbon diagram of the cube to another one.  On the way the diagram may leave the
cube, and its coupons may turn over.  The two diagrams can nevertheless be deformed into each other
through ribbon diagrams of the cube: the plane is squeezed into the square, without moving the two
diagrams, and a motion of the open cube remains.

## Main results

* `RibbonGraphB.Diagram.isDeformableTo_of_stripIsotopy`: the diagrams at the two ends of an isotopy
  of the strip can be deformed into each other.
* `RibbonGraphB.Diagram.isDeformableTo_of_figure_map`: so can two diagrams to which isotopies of the
  strip carry one figure.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The plane is squeezed into the open square, and the points of a smaller square stay where they
are. -/
theorem exists_squeezePlane {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 2) :
    ∃ Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ Φ ∧ Function.Injective Φ ∧
      (∀ p, 0 < det3 (fderiv ℝ Φ p (1, 0, 0)) (fderiv ℝ Φ p (0, 1, 0))
        (fderiv ℝ Φ p (0, 0, 1))) ∧
      (∀ p, ((Φ p).1, (Φ p).2.1) ∈ openSquare ∧ (Φ p).2.2 = p.2.2) ∧
      ∀ p : ℝ × ℝ × ℝ, p.1 ∈ Icc η (1 - η) → p.2.1 ∈ Icc η (1 - η) → Φ p = p := by
  obtain ⟨f, hf, hfd, hfr, hfid⟩ := FieldTheoryResults.RTDefect.exists_squeeze (l := η) (r := 1 - η)
    (by linarith) h0
  set σ : ℝ → ℝ := fun y => η + (1 - 2 * η) * f y with hσ
  have hσs : ContDiff ℝ ∞ σ := contDiff_const.add (contDiff_const.mul hf)
  have hσd : ∀ y, HasDerivAt σ ((1 - 2 * η) * deriv f y) y := fun y =>
    (((hf.differentiable (by simp) y).hasDerivAt).const_mul _).const_add _
  have hpos : ∀ y, 0 < (1 - 2 * η) * deriv f y := fun y => mul_pos (by linarith) (hfd y)
  have hσm : StrictMono σ := strictMono_of_deriv_pos fun y => (hσd y).deriv ▸ hpos y
  have hσr : ∀ y, σ y ∈ Ioo (0 : ℝ) 1 := fun y => by
    obtain ⟨h2, h3⟩ := hfr y
    constructor <;> simp only [hσ] <;> nlinarith
  have hσid : ∀ y ∈ Icc η (1 - η), σ y = y := fun y hy => by
    have h2 : 1 - η - η ≠ 0 := by linarith
    simp only [hσ, hfid y hy]
    field_simp
    ring
  refine ⟨fun p => (σ p.1, σ p.2.1, p.2.2), (hσs.comp contDiff_fst).prodMk
    ((hσs.comp contDiff_snd.fst).prodMk contDiff_snd.snd), fun p q h => ?_, fun p => ?_,
    fun p => ⟨⟨hσr _, hσr _⟩, rfl⟩, fun p h2 h3 => ?_⟩
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext (hσm.injective h.1) (Prod.ext (hσm.injective h.2.1) h.2.2)
  · have hd : HasFDerivAt (fun p : ℝ × ℝ × ℝ => (σ p.1, σ p.2.1, p.2.2))
        ((((1 - 2 * η) * deriv f p.1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((((1 - 2 * η) * deriv f p.2.1) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p :=
      ((hσd p.1).comp_hasFDerivAt p hasFDerivAt_fst).prodMk
        ((HasDerivAt.comp_hasFDerivAt (f := fun p : ℝ × ℝ × ℝ => p.2.1) p (hσd p.2.1)
          hasFDerivAt_snd.fst).prodMk hasFDerivAt_snd.snd)
    rw [hd.fderiv]
    simpa [det3] using mul_pos (hpos p.1) (hpos p.2.1)
  · exact Prod.ext (hσid _ h2) (Prod.ext (hσid _ h3) rfl)

namespace Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- **Isotopies of the strip.** If an isotopy of space, supported between the planes of heights `0`
and `1`, moves a ribbon diagram of the cube to another one, the two can be deformed into each
other. -/
theorem isDeformableTo_of_stripIsotopy {D D' : Diagram A B} {G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {K : Set (ℝ × ℝ × ℝ)} (hG : CompactFamily.IsIsotopy K G)
    (hK : ∀ p ∈ K, p.2.2 ∈ Ioo (0 : ℝ) 1) (h : D'.figure = D.figure.map (G 1)) :
    D.IsDeformableTo D' := by
  -- a smaller square with both diagrams over it
  obtain ⟨η, h0, h1, hη⟩ : ∃ η, 0 < η ∧ η < 1 / 2 ∧ ∀ p ∈ D.support ∪ D'.support,
      p.1 ∈ Ioo η (1 - η) ∧ p.2.1 ∈ Ioo η (1 - η) := by
    have hm : ∀ p ∈ D.support ∪ D'.support, (p.1, p.2.1) ∈ openSquare := by
      rintro p (hp | hp)
      exacts [(D.mem_openSquare_and_mem_Icc_of_mem_support hp).1,
        (D'.mem_openSquare_and_mem_Icc_of_mem_support hp).1]
    obtain ⟨ε, hε, hle⟩ := (D.isCompact_support.union D'.isCompact_support).exists_forall_le'
      (f := fun p : ℝ × ℝ × ℝ => min (min p.1 (1 - p.1)) (min p.2.1 (1 - p.2.1)))
      (by fun_prop) (a := 0) fun p hp => by
        obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hm p hp
        exact lt_min (lt_min a1 (sub_pos.2 a2)) (lt_min a3 (sub_pos.2 a4))
    refine ⟨min ε (1 / 2) / 2, by positivity, ?_, fun p hp => ?_⟩
    · linarith [min_le_right ε (1 / 2)]
    · have h2 := hle p hp
      simp only [le_min_iff] at h2
      have h3 := min_le_left ε (1 / 2)
      have h4 : 0 < min ε (1 / 2) := by positivity
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h2.1.1, h2.1.2, h2.2.1, h2.2.2]
  obtain ⟨Φ, hΦ, hinj, hdet, hΦr, hΦid⟩ := exists_squeezePlane h0 h1
  have hnear : ∀ p ∈ D.support ∪ D'.support, ∀ᶠ q in 𝓝 p, Φ q = q := fun p hp => by
    obtain ⟨h2, h3⟩ := hη p hp
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Ioo_mem_nhds h2.1 h2.2),
      continuous_snd.fst.continuousAt.preimage_mem_nhds (Ioo_mem_nhds h3.1 h3.2)] with q hq hq'
    exact hΦid q (Ioo_subset_Icc_self hq) (Ioo_subset_Icc_self hq')
  have hdet' : ∀ s p, 0 < det3 (fderiv ℝ (G s) p (1, 0, 0)) (fderiv ℝ (G s) p (0, 1, 0))
      (fderiv ℝ (G s) p (0, 0, 1)) := fun s p => clm_det_eq_det3 _ ▸ hG.det_pos s p
  -- the isotopy, squeezed
  set H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun s => Pushdown.carry Φ univ (G s) with hH
  have hHG : ∀ p ∈ D.support, G 1 p ∈ D'.support → H 1 =ᶠ[𝓝 p] G 1 := fun p hp hp' => by
    have h2 := (hG.contDiff_apply 1).continuous.continuousAt.eventually (hnear _ (Or.inr hp'))
    filter_upwards [hnear p (Or.inl hp), h2] with q hq hq'
    conv_lhs => rw [← hq]
    exact (Pushdown.carry_apply hinj.injOn (mem_univ q)).trans hq'
  have hfix : ∀ s, ∀ v ∈ univ, v ∉ K → G s v = v := fun s v _ => hG.eq_self s v
  have hHs := Pushdown.contDiff_carry isOpen_univ hΦ hinj.injOn (fun v _ => hdet v) hG.contDiff
    hG.isCompact hfix (subset_univ K)
  have hpts : ∀ z ∈ D.figure.1, G 1 z.1 ∈ D'.support := fun z hz =>
    D'.fst_mem_support_of_mem_figure (z := (G 1 z.1, fderiv ℝ (G 1) z.1 z.2.1,
      fderiv ℝ (G 1) z.1 z.2.2.1, z.2.2.2)) (h ▸ ⟨z, hz, rfl⟩)
  have hcoup : ∀ c, ∃ c', ∀ q ∈ unitSquare, G 1 (D.plaque c q) = D'.plaque c' q := fun c => by
    obtain ⟨c', hc'⟩ : (G 1 ∘ unitSquare.domRestrict (D.plaque c),
      Arrow.mk (D.colouring.coupon c)) ∈ D'.figure.2 := h ▸ ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨c', fun q hq => (congrFun (congrArg Prod.fst hc') ⟨q, hq⟩).symm⟩
  have hHc : ∀ c, ∀ q ∈ unitSquare, H 1 =ᶠ[𝓝 (D.plaque c q)] G 1 := fun c q hq => by
    obtain ⟨c', hc'⟩ := hcoup c
    exact hHG _ (D.plaque_mem_support c hq) (hc' q hq ▸ D'.plaque_mem_support c' hq)
  have hup : ∀ c, ∀ q ∈ unitSquare,
      0 < (fderiv ℝ (H 1) (D.plaque c q) (fderiv ℝ (D.plaque c) q (0, 1))).2.2 := fun c q hq => by
    obtain ⟨c', hc'⟩ := hcoup c
    have hd := (hG.contDiff_apply 1).differentiable (by simp)
    have hk := (D.plaque_contDiff c).differentiable (n := ∞) (by simp)
    rw [(hHc c q hq).fderiv_eq, ← ContinuousLinearMap.comp_apply, ← fderiv_comp q (hd _) (hk q),
      FurtherNotions.CouponTurn.fderiv_eq_of_eqOn ((hd _).comp q (hk q))
        ((D'.plaque_contDiff c').differentiable (by simp) q) hc' hq]
    exact D'.plaque_upward c' q hq
  obtain ⟨E, hE, hEf⟩ := D.exists_isDeformableTo_of_motion (G := H) (K := Φ '' K) hHs
    (hG.isCompact.image hΦ.continuous)
    (image_subset_iff.2 fun p hp => ⟨(hΦr p).1, (hΦr p).2 ▸ hK p hp⟩)
    (fun x => Pushdown.carry_eq_self (L := ∅) (fun v _ _ => hG.zero v) (by simp))
    (fun s x hx => Pushdown.carry_eq_self (hfix s) hx)
    (fun s => Pushdown.carry_injective hinj.injOn (hG.bijective s).1.injOn (mapsTo_univ _ _))
    (fun s x => Pushdown.det3_fderiv_carry_pos isOpen_univ hΦ hinj.injOn (fun v _ => hdet v)
      hG.contDiff hG.isCompact hfix (subset_univ K) (mapsTo_univ _ _) (fun v _ => hdet' s v) x)
    hup
  refine hE.trans (isDeformableTo_of_figure_eq
    (hEf.trans ((Figure.map_congr (fun z hz => ?_) ?_).trans h.symm)))
  · exact hHG _ (D.fst_mem_support_of_mem_figure hz) (hpts z hz)
  · rintro _ ⟨c, rfl⟩ q
    exact (hHc c q q.2).self_of_nhds

/-- **One figure, carried to two diagrams.** Two ribbon diagrams of the cube to which isotopies of
the strip between the planes of heights `0` and `1` carry the same figure can be deformed into each
other. -/
theorem isDeformableTo_of_figure_map {D D' : Diagram A B} {T : Figure C}
    {G G' : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {K K' : Set (ℝ × ℝ × ℝ)}
    (hG : CompactFamily.IsIsotopy K G) (hK : ∀ p ∈ K, p.2.2 ∈ Ioo (0 : ℝ) 1)
    (hG' : CompactFamily.IsIsotopy K' G') (hK' : ∀ p ∈ K', p.2.2 ∈ Ioo (0 : ℝ) 1)
    (h : D.figure = T.map (G 1)) (h' : D'.figure = T.map (G' 1)) : D.IsDeformableTo D' := by
  refine isDeformableTo_of_stripIsotopy (hG'.comp hG.inverse)
    (fun p hp => hp.elim (hK' p) (hK p)) ?_
  have hid : (fun p => G' 1 (Function.invFun (G 1) p)) ∘ G 1 = G' 1 :=
    funext fun p => congrArg (G' 1) (Function.leftInverse_invFun (hG.bijective 1).1 p)
  rw [h, Figure.map_map ((hG.contDiff_apply 1).differentiable (by simp))
    (((hG'.comp hG.inverse).contDiff_apply 1).differentiable (by simp)), hid, h']

end Diagram

end RibbonGraphB

end
