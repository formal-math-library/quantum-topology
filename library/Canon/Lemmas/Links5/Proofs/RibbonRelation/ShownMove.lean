import Canon.Bridge.Proofs.Skein.Ribbon.CouponsShown
import Canon.Bridge.Proofs.Skein.Ribbon.SlabFigure
import Canon.Bridge.Proofs.Skein.Ribbon.StraightLevels.MovedPicture
import Canon.Lemmas.Links5.Proofs.RibbonRelation.DiagramDiffeo
import Canon.Lemmas.FurtherNotions.CouponTurn.SurfaceTurn
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.GermMotion
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ShowsInCube

/-!
# Graphs that show moved diagrams

A graph that shows a ribbon diagram in a slab of an embedded space is moved in the slab to a graph
that shows the image of the diagram under a diffeomorphism of the cube.

## Main results

* `Links5.RibbonRelation.showsFigure_of_forgetParameters_eq`: the parameters of coupons do not
  matter.
* `Links5.RibbonRelation.exists_isMovedIn_of_family`: diffeomorphisms of the cube move graphs.
-/

universe w v u

open CategoryTheory MonoidalCategory Set Function RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace Links5.RibbonRelation

open Canon (ClosedEmbeddedRibbonGraph CouponColour ManifoldOrientation TangleEnd)
open Canon.Skein (IsPositiveEmbedding RibbonPicture SpacePicture columnBox)
open FurtherNotions.CouponTurn (forgetParameters forgetParameters_eq_iff_isSameCoupon)
open RibbonSkein.OtherBridge

/-- A map of the cube read in a slab of the space of drawings. -/
def slabConj (a b : ℝ) (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  slabChart a b (f (slabInv a b z))

/-- A point of the slab is moved as its point of the cube. -/
theorem slabConj_slabChart {a b : ℝ} (hab : a ≠ b) (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (p : ℝ × ℝ × ℝ) :
    slabConj a b f (slabChart a b p) = slabChart a b (f p) := by
  rw [slabConj, slabInv_slabChart hab]

/-- The coordinates of the slab are smooth. -/
theorem contDiff_slabInv (a b : ℝ) : ContDiff ℝ ∞ (slabInv a b) := by
  unfold slabInv
  fun_prop

/-- The derivative of a map of the cube read in a slab. -/
theorem fderiv_slabConj {a b : ℝ} (hab : a ≠ b) {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hf : Differentiable ℝ f) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (slabConj a b f) (slabChart a b p) (slabLinear a b v) =
      slabLinear a b (fderiv ℝ f p v) := by
  have hc : Differentiable ℝ (slabConj a b f) :=
    (contDiff_slabChart.differentiable (by simp)).comp
      (hf.comp ((contDiff_slabInv a b).differentiable (by simp)))
  have h : fderiv ℝ (slabConj a b f ∘ slabChart a b) p v = fderiv ℝ (slabChart a b ∘ f) p v := by
    rw [show slabConj a b f ∘ slabChart a b = slabChart a b ∘ f from
      funext (slabConj_slabChart hab f)]
  rw [fderiv_comp p (hc _) (contDiff_slabChart.differentiable (by simp) p),
    fderiv_comp p (contDiff_slabChart.differentiable (by simp) _) (hf p)] at h
  simpa [fderiv_slabChart] using h

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {φ : EuclideanSpace ℝ (Fin 3) → M} {a b : ℝ}
  {T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M} {F G : Figure V}

/-- Figures that differ by the parameters of their coupons are shown by the same graphs. -/
theorem showsFigure_of_forgetParameters_eq (h : ShowsFigure φ a b T F)
    (e : forgetParameters F = forgetParameters G) : ShowsFigure φ a b T G := by
  obtain ⟨e1, e2, e3⟩ := forgetParameters_eq_iff_isSameCoupon.1 e
  refine ⟨fun c hc => ?_, fun w hw => ?_, e1 ▸ h.ribbonSet_eq, e1 ▸ h.agree⟩
  · obtain ⟨w, hw, hl, hs⟩ := h.coupon_subset c hc
    obtain ⟨w', hw', hl', hs'⟩ := e2 w hw
    exact ⟨w', hw', hl'.symm.trans hl, (hs'.comp_left (slabChart a b)).symm.trans hs⟩
  · obtain ⟨w', hw', hl', hs'⟩ := e3 w hw
    obtain ⟨c, hc, hl, hs⟩ := h.coupon_covered w' hw'
    exact ⟨c, hc, hl'.symm.trans hl, (hs'.comp_left (slabChart a b)).symm.trans hs⟩

/-- A diffeomorphism that fixes the complement of the open cube keeps the closed cube. -/
theorem apply_mem_cube {Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΘ : Manifold.IsSupportedFamily univ Θ)
    (hfix : ∀ t, ∀ x ∉ openCube, Θ t x = x) (t : ℝ) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) : Θ t p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  by_cases h : Θ t p ∈ openCube
  · exact openCube_subset_Icc h
  · rwa [(hΘ.bijective t).1 (hfix t _ h)]

/-- A coupon that reaches the slab of a shown diagram lies in the slab. -/
theorem coupon_mem_of_showsFigure {X Y : Boundary V} {D : Diagram X Y} (hab : a < b)
    (hT : ShowsFigure φ a b T D.figure) (hc : CouponsShown φ T (columnBox a b)) (hφ : Injective φ)
    {c : Fin T.1.numCoupons} (hm : ∃ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c p ∈ φ '' columnBox a b)
    {p' : ℝ × ℝ} (hp' : p' ∈ Icc (0 : ℝ × ℝ) 1) : ∃ q ∈ columnBox a b, T.1.coupon c p' = φ q := by
  obtain ⟨p, hp, hm⟩ := hm
  choose f hf using fun r : Icc (0 : ℝ × ℝ) 1 => hc c p hp hm r r.2
  have hfp : f ⟨p, hp⟩ ∈ columnBox a b := hφ.mem_set_image.1 ((hf ⟨p, hp⟩).symm ▸ hm)
  obtain ⟨w, hw, -, ρ, hρ, -⟩ := hT.coupon_subset (f, T.1.label c)
    ⟨⟨c, Prod.ext (funext fun r => (hf r).symm) rfl⟩, ⟨p, hp⟩, hfp⟩
  refine ⟨f ⟨p', hp'⟩, ?_, (hf ⟨p', hp'⟩).symm⟩
  have e : f ⟨p', hp'⟩ = slabChart a b (w.1 (ρ ⟨p', ⟨hp'.1.1, hp'.2.1⟩, hp'.1.2, hp'.2.2⟩)) :=
    hρ ⟨p', ⟨hp'.1.1, hp'.2.1⟩, hp'.1.2, hp'.2.2⟩
  rw [e, ← image_slabChart_Icc hab]
  obtain ⟨k, rfl⟩ := hw
  exact mem_image_of_mem _ (openCube_subset_Icc (D.plaque_mem_openCube k _ (Subtype.property _)))

variable [FiniteDimensional ℝ E] {o : ManifoldOrientation I M}

/-- **Diffeomorphisms of the cube move the graphs that show a diagram in a slab.** -/
theorem exists_isMovedIn_of_family [T2Space M] (hφ : IsPositiveEmbedding o φ) (hab : a < b)
    {X Y : Boundary V} {D : Diagram X Y} {Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΘ : Manifold.IsSupportedFamily univ Θ) (hfix : ∀ t, ∀ x ∉ openCube, Θ t x = x)
    (hT : ShowsFigure φ a b T D.figure) (hc : CouponsShown φ T (columnBox a b)) :
    ∃ T', IsMovedIn φ (columnBox a b) T T' ∧ ShowsFigure φ a b T' (D.figure.map (Θ 1)) := by
  have hne := hab.ne
  let g : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun s => slabConj a b (Θ s)
  have hg : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => g p.1 p.2 :=
    contDiff_slabChart.comp
      (hΘ.1.comp (contDiff_fst.prodMk ((contDiff_slabInv a b).comp contDiff_snd)))
  have hg0 : ∀ q, g 0 q = q := fun q => by
    show slabChart a b (Θ 0 (slabInv a b q)) = q
    rw [hΘ.2.1, slabChart_slabInv hne]
  have hgC : ∀ s, ∀ q ∉ columnBox a b, g s q = q := fun s q hq => by
    show slabChart a b (Θ s (slabInv a b q)) = q
    rw [hfix s _ fun hm => hq (by
      rw [← image_slabChart_Icc hab]
      exact ⟨_, openCube_subset_Icc hm, slabChart_slabInv hne q⟩), slabChart_slabInv hne]
  have hgm : ∀ s, ∀ q ∈ columnBox a b, g s q ∈ columnBox a b := fun s q hq => by
    rw [← image_slabChart_Icc hab] at hq ⊢
    obtain ⟨p, hp, rfl⟩ := hq
    exact ⟨_, apply_mem_cube hΘ hfix s hp, (slabConj_slabChart hne _ p).symm⟩
  have hgi : ∀ s, Injective (g s) := fun s q q' h => by
    have h1 := (hΘ.bijective s).1 (slabChart_injective hab h)
    rw [← slabChart_slabInv hne q, h1, slabChart_slabInv hne]
  have hli : Injective (slabLinear a b) := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp)).2 (slabLinear_surjective hne)
  have hgd : ∀ s q, Function.Injective (fderiv ℝ (g s) q) := fun s q => by
    rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨v, rfl⟩ := slabLinear_surjective hne v
    rw [← slabChart_slabInv hne q,
      fderiv_slabConj hne ((hΘ.contDiff s).differentiable (by simp))] at hv
    rw [(hΘ.bijective_fderiv s _).1 ((hli (hv.trans (map_zero _).symm)).trans (map_zero _).symm),
      map_zero]
  let m : SpaceMove φ T :=
    { strandFamily := g
      couponFamily := g
      supp := columnBox a b
      isCompact_supp := Canon.Skein.isCompact_columnBox a b
      smooth_strandFamily := hg
      smooth_couponFamily := hg
      strandFamily_zero := hg0
      couponFamily_zero := hg0
      strandFamily_of_notMem := hgC
      couponFamily_of_notMem := hgC
      immersed_strand := fun s _ q _ => hgd s q
      immersed_coupon := fun s _ q _ => hgd s q
      injOn_strand := fun s _ => (hgi s).injOn
      injOn_coupon := fun s _ => (hgi s).injOn
      eq_of_eq := fun s _ q _ q' _ h => hgi s h
      agree := fun s _ q c p _ => ⟨rfl, fun w _ => ⟨1, one_pos, (one_smul ℝ _).symm⟩⟩ }
  obtain ⟨T', hmv, hpic, hres⟩ := m.exists_isMovedIn hφ (C := columnBox a b) subset_rfl
    (fun q _ hq => hgm 1 q hq) fun c hm p hp =>
      (coupon_mem_of_showsFigure hab hT hc hφ.1.injective hm hp).imp fun q hq =>
        ⟨hq.1, hq.2, hgm 1 q hq.1⟩
  have hcomp : ∀ w : unitSquare → ℝ × ℝ × ℝ,
      (fun q => slabChart a b ((Θ 1 ∘ w) q)) = g 1 ∘ fun q => slabChart a b (w q) := fun w =>
    funext fun q => (slabConj_slabChart hne _ _).symm
  refine ⟨T', hmv, fun c hc => ?_, fun w hw => ?_, ?_, fun d hd z hz he => ?_⟩
  · rw [hres] at hc
    obtain ⟨c, hc, rfl⟩ := hc
    obtain ⟨w, hw, hl, hs⟩ := hT.coupon_subset c hc
    exact ⟨(Θ 1 ∘ w.1, w.2), ⟨w, hw, rfl⟩, hl, (hcomp w.1).symm ▸ hs.comp_left (g 1)⟩
  · obtain ⟨w, hw, rfl⟩ := hw
    obtain ⟨c, hc, hl, hs⟩ := hT.coupon_covered w hw
    rw [hres]
    exact ⟨_, ⟨c, hc, rfl⟩, hl, (hcomp w.1).symm ▸ hs.comp_left (g 1)⟩
  · have h := congrArg (g 1 '' ·) hT.ribbonSet_eq
    simp only [image_image] at h
    rw [hres]
    refine Eq.trans ?_ (h.trans ?_)
    · rw [RibbonPicture.ribbonSet, image_image, RibbonPicture.ribbonSet, image_image]
      rfl
    · rw [Figure.map, image_image]
      exact image_congr fun z _ => slabConj_slabChart hne _ _
  · rw [hpic] at hd
    obtain ⟨d, hd, rfl⟩ := hd
    obtain ⟨z, hz, rfl⟩ := hz
    have hz1 : d.framed.proj = slabChart a b z.1 :=
      hgi 1 (he.trans (slabConj_slabChart hne _ _).symm)
    obtain ⟨h1, ⟨r, hr, h2⟩, h3⟩ := hT.agree d hd z hz hz1
    have hdir := direction_proj_of_mem_ribbons hφ.1.injective hd
    obtain ⟨⟨p, f⟩, ⟨p', v⟩, k⟩ := d
    obtain rfl : p' = p := hdir
    obtain rfl : p' = slabChart a b z.1 := hz1
    obtain ⟨f, rfl⟩ : ∃ f', slabLinear a b f' = f := slabLinear_surjective hne f
    obtain ⟨v, rfl⟩ : ∃ v', slabLinear a b v' = v := slabLinear_surjective hne v
    have hpush : ∀ u, (mfderiv (𝓡 3) (𝓡 3) (g 1) (slabChart a b z.1) (slabLinear a b u) :
        EuclideanSpace ℝ (Fin 3)) = slabLinear a b (fderiv ℝ (Θ 1) z.1 u) := fun u => by
      rw [mfderiv_eq_fderiv]
      exact fderiv_slabConj hne ((hΘ.contDiff 1).differentiable (by simp)) z.1 u
    simp only [fderiv_slabChart] at h2 h3 ⊢
    refine ⟨h1, ⟨r, hr, ?_⟩, ?_⟩
    · have e : slabLinear a b (fderiv ℝ (Θ 1) z.1 z.2.1) =
          (r • slabLinear a b (fderiv ℝ (Θ 1) z.1 v) : EuclideanSpace ℝ (Fin 3)) := by
        rw [hli (h2.trans (map_smul _ r v).symm), map_smul, map_smul]
      exact e.trans (congrArg (r • ·) (hpush v)).symm
    · have h4 := (det_slabLinear (a := a) (b := b) v f z.2.2.1).symm.trans_gt h3
      refine lt_of_lt_of_eq ?_ ((congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 3) =>
        Matrix.det (Matrix.of ![x.ofLp, y.ofLp,
          (slabLinear a b (fderiv ℝ (Θ 1) z.1 z.2.2.1)).ofLp])) (hpush v) (hpush f)).trans
            (det_slabLinear _ _ _)).symm
      rw [det3_map, ← clm_det_eq_det3]
      have h5 := hΘ.det_fderiv_pos 1 z.1
      have h6 : 0 < 4 * (b - a) := by linarith
      exact mul_pos h6 (mul_pos h5 (pos_of_mul_pos_right h4 h6.le))

end Links5.RibbonRelation

end
