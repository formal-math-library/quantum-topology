/-
One upright coupon with straight legs.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Loop.CouponStack
import Canon.Lemmas.RibbonGraph.PlanarDrawing

/-!
# The value of an upright coupon

A coupon in the plane of the centres with level bases and straight legs over the points of two
centred boundaries has its morphism as value: the coupon of a stack of a drawn coupon and two
slides is moved to it by a smooth family of drawings whose legs are graphs over the height.

## Main definitions

* `ShortProofs.SurgeryHQFT.uprightCurves`: legs as graphs over the height about a rectangle.

## Main results

* `ShortProofs.SurgeryHQFT.exists_straightCoupon`: between any two centred boundaries.
* `ShortProofs.SurgeryHQFT.exists_uprightCoupon`: between two rows at the same places.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB RibbonDiagramB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {C : Type u} [Category.{v} C] {X Y : FreeMonoidalCategory (C × Bool)}

/-- The height on a leg at a parameter, about a coupon between the levels `b` and `t`. -/
def legHeight (b t : ℝ) : Leg X Y → ℝ → ℝ
  | Sum.inl _, s => b * s
  | Sum.inr _, s => t + (1 - t) * s

/-- Legs that are graphs `q` over the height and a rectangle of width `w` and height `h` with
lower left corner `(l, b)`. -/
def uprightCurves (q : Leg X Y → ℝ → ℝ) (l w b h : ℝ) :
    PlanarCurves (RibbonDiagramB.couponGraph X Y) where
  curve i s := (q ((legEquivFin X Y).symm i) s, legHeight b (b + h) ((legEquivFin X Y).symm i) s)
  across _ z := l + w * z.1
  low _ := b
  high _ := h

omit [Category.{v} C] in
theorem contDiff_legHeight (b t : ℝ) (p : Leg X Y) : ContDiff ℝ ∞ (legHeight b t p) := by
  cases p
  · exact contDiff_const.mul contDiff_id
  · exact contDiff_const.add (contDiff_const.mul contDiff_id)

omit [Category.{v} C] in
theorem deriv_legHeight (b t : ℝ) (p : Leg X Y) (s : ℝ) :
    deriv (legHeight b t p) s = Sum.elim (fun _ => b) (fun _ => 1 - t) p := by
  rcases p with j | j
  · exact (hasDerivAt_const_mul b).deriv
  · exact ((hasDerivAt_const_mul (1 - t)).const_add t).deriv

variable [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C}

/-- Graphs over the height in the order of the rows form a drawing. -/
theorem isGood_uprightCurves (g : obj X ⟶ obj Y) {yA : Fin (ends X).length → ℝ}
    {yB : Fin (ends Y).length → ℝ}
    (hA : A.pts = range fun j => (((1 : ℝ) / 2, yA j), ((1 : ℝ), (0 : ℝ)), rowEnd X j))
    (hB : B.pts = range fun j => (((1 : ℝ) / 2, yB j), ((1 : ℝ), (0 : ℝ)), rowEnd Y j))
    {q : Leg X Y → ℝ → ℝ} {l w b h : ℝ} (hq : ∀ p, ContDiff ℝ ∞ (q p))
    (hmem : ∀ p s, q p s ∈ Ioo (0 : ℝ) 1)
    (hmA : ∀ s, StrictMono fun j => q (Sum.inl j) s)
    (hmB : ∀ s, StrictMono fun j => q (Sum.inr j) s)
    (hbA : ∀ j, q (Sum.inl j) 1 ∈ Ioo l (l + w)) (hbB : ∀ j, q (Sum.inr j) 0 ∈ Ioo l (l + w))
    (hfA : ∀ j, ∀ᶠ s in 𝓝 0, q (Sum.inl j) s = yA j)
    (hfB : ∀ j, ∀ᶠ s in 𝓝 1, q (Sum.inr j) s = yB j)
    (hl : 0 < l) (hw : 0 < w) (hr : l + w < 1) (hb : 0 < b) (hh : 0 < h) (ht : b + h < 1) :
    (uprightCurves q l w b h).IsGood (couponDrawing g).colouring A B := by
  have hd : ∀ (i : Fin (RibbonDiagramB.couponGraph X Y).ribbons) (s : ℝ),
      (deriv ((uprightCurves q l w b h).curve i) s).2 =
      Sum.elim (fun _ => b) (fun _ => 1 - (b + h)) ((legEquivFin X Y).symm i) := fun i s => by
    rw [← deriv_legHeight b (b + h) ((legEquivFin X Y).symm i) s]
    exact congrArg Prod.snd ((((hq _).differentiable (by simp)) s).hasDerivAt.prodMk
      (((contDiff_legHeight b (b + h) ((legEquivFin X Y).symm i)).differentiable
        (by simp)) s).hasDerivAt).deriv
  have hsq : ∀ c : Fin (RibbonDiagramB.couponGraph X Y).coupons, ∀ z ∈ unitSquare,
      (uprightCurves q l w b h).square c z ∈ openSquare := fun c z hz => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [uprightCurves, PlanarCurves.square] <;> nlinarith
  have hfree : ∀ p : Leg X Y,
      (RibbonDiagramB.couponGraph X Y).IsFree (legEquivFin X Y p, !p.isLeft) :=
    fun p => ⟨rfl, fun c top hm =>
      free_notMem_legList p top ((mem_couponGraph_legs X Y).1 hm)⟩
  refine ⟨fun _ => rfl, fun i => (hq _).prodMk (contDiff_legHeight _ _ _), fun i s _ h0 => ?_,
    fun i i' s hs s' hs' e => ?_, fun _ => contDiff_const.add (contDiff_const.mul contDiff_fst),
    fun c z _ => ?_, fun _ => hh, hsq, fun c c' _ _ _ _ _ => Subsingleton.elim (α := Fin 1) c c',
    fun i c s hs z hz e => ?_, fun c top => ?_, fun i s hs hf => ?_, fun e he => ?_,
    fun top a ha => ?_⟩
  · have := (hd i s).symm.trans (congrArg Prod.snd h0 : _ = (0 : ℝ))
    revert this
    rcases (legEquivFin X Y).symm i with j | j <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Prod.snd_zero] <;> intro this <;> linarith
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    refine ⟨(legEquivFin X Y).symm.injective ?_, ?_⟩ <;>
    · revert e1 e2
      rcases (legEquivFin X Y).symm i with j | j <;>
        rcases (legEquivFin X Y).symm i' with j' | j' <;>
        intro e1 e2 <;> simp only [legHeight] at e2
      · obtain rfl : s = s' := mul_left_cancel₀ hb.ne' e2
        first | rfl | rw [(hmA s).injective e1]
      · exfalso; nlinarith [hs.1, hs.2, hs'.1, hs'.2]
      · exfalso; nlinarith [hs.1, hs.2, hs'.1, hs'.2]
      · obtain rfl : s = s' := mul_left_cancel₀ (by linarith : (1 - (b + h)) ≠ 0) (by linarith)
        first | rfl | rw [(hmB s).injective e1]
  · show 0 < fderiv ℝ (fun z : ℝ × ℝ => l + w * z.1) z (1, 0)
    rw [((hasFDerivAt_fst.const_mul w).const_add l).fderiv]
    simpa using hw
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    have e2 : legHeight b (b + h) ((legEquivFin X Y).symm i) s = b + h * z.2 :=
      congrArg Prod.snd e
    obtain ⟨p, rfl⟩ := (legEquivFin X Y).surjective i
    rw [Equiv.symm_apply_apply] at e2
    rcases p with j | j <;> simp only [legHeight] at e2
    · have hz0 : h * z.2 = 0 := le_antisymm (by nlinarith [hs.2]) (mul_nonneg hh.le h3)
      refine ⟨true, false, (mem_couponGraph_legs X Y).2
        (mem_legList_iff.2 (Or.inl ⟨rfl, j, rfl⟩)), ?_, ?_⟩
      · exact mul_left_cancel₀ hb.ne' (by simp [level]; linarith)
      · simpa [level, hh.ne'] using hz0
    · have hs0 : (1 - (b + h)) * s = 0 := le_antisymm (by nlinarith)
        (mul_nonneg (by linarith) hs.1)
      refine ⟨false, true, (mem_couponGraph_legs X Y).2
        (mem_legList_iff.2 (Or.inr ⟨rfl, j, rfl⟩)), ?_, ?_⟩
      · simpa [level, (by linarith : (1 - (b + h)) ≠ 0)] using hs0
      · exact mul_left_cancel₀ hh.ne' (by simp [level]; linarith)
  · have key : ∀ {n} (F : Fin n → Leg X Y) (x : Fin n → ℝ) (e : Bool),
        (∀ k, x k ∈ Ioo l (l + w)) → StrictMono x →
        (∀ k, q (F k) (level e) = x k ∧ legHeight b (b + h) (F k) (level e) = b + h * level top ∧
          0 < outward top * (-outward e * Sum.elim (fun _ => b) (fun _ => 1 - (b + h)) (F k))) →
        ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧ List.Forall₂
          (fun z x => (uprightCurves q l w b h).curve z.1 (level z.2) =
              (uprightCurves q l w b h).square c (x, level top) ∧
            0 < outward top * (-outward z.2 *
              (deriv ((uprightCurves q l w b h).curve z.1) (level z.2)).2))
          ((List.ofFn fun k => (F k, e)).map fun z => (legEquivFin X Y z.1, z.2)) xs := by
      intro n F x e hx hmono hF
      refine ⟨List.ofFn fun k => (x k - l) / w, ?_, ?_, ?_⟩
      · exact List.sortedLT_ofFn_iff.2 fun i j hij =>
          (div_lt_div_iff_of_pos_right hw).2 (by linarith [hmono hij])
      · intro y hy
        obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hy
        exact ⟨div_pos (by linarith [(hx k).1]) hw, (div_lt_one hw).2 (by linarith [(hx k).2])⟩
      · rw [List.map_ofFn, List.forall₂_iff_get]
        refine ⟨by simp, fun k h1 h2 => ?_⟩
        simp only [List.get_eq_getElem, List.getElem_ofFn, Function.comp_apply]
        obtain ⟨e1, e2, e3⟩ := hF ⟨k, by simpa using h2⟩
        refine ⟨?_, lt_of_lt_of_eq e3 (congrArg (fun r => outward top * (-outward e * r))
          ((hd _ _).trans (congrArg (Sum.elim _ _) (Equiv.symm_apply_apply _ _))).symm)⟩
        show (q ((legEquivFin X Y).symm _) _, _) = (l + w * _, b + h * _)
        rw [Equiv.symm_apply_apply, e1, e2, mul_div_cancel₀ _ hw.ne']
        simp
    cases top
    · exact key Sum.inl (fun j => q (Sum.inl j) 1) true hbA (hmA 1) fun j =>
        ⟨by simp [level], by simp [legHeight, level], by simpa [outward] using hb⟩
    · exact key Sum.inr (fun j => q (Sum.inr j) 0) false hbB (hmB 0) fun j =>
        ⟨by simp [level], by simp [legHeight, level], by simpa [outward] using ht⟩
  · refine ⟨hmem _ s, ?_⟩
    obtain ⟨p, rfl⟩ := (legEquivFin X Y).surjective i
    show legHeight b (b + h) ((legEquivFin X Y).symm (legEquivFin X Y p)) s ∈ Ioo (0 : ℝ) 1
    rw [Equiv.symm_apply_apply]
    have h0 := hf _ (hfree p)
    rcases p with j | j <;> simp [level] at h0
    · have hs0 : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm h0)
      exact ⟨mul_pos hb hs0, by simp only [legHeight]; nlinarith [hs.2]⟩
    · have hs1 : s < 1 := lt_of_le_of_ne hs.2 h0
      exact ⟨by simp only [legHeight]; nlinarith [hs.1], by simp only [legHeight]; nlinarith⟩
  · obtain ⟨i, d⟩ := e
    obtain ⟨p, rfl⟩ := (legEquivFin X Y).surjective i
    show ∃ top, ∃ a ∈ (if top then B else A).pts,
      legCol ((legEquivFin X Y).symm (legEquivFin X Y p)) = a.2.2.1 ∧
      a.2.2.2 = ((d == legDir ((legEquivFin X Y).symm (legEquivFin X Y p))) == top) ∧
      (q ((legEquivFin X Y).symm (legEquivFin X Y p)) (level d),
        legHeight b (b + h) ((legEquivFin X Y).symm (legEquivFin X Y p)) (level d)) =
          (a.1.2, level top) ∧
      ∀ᶠ s in 𝓝[Icc 0 1] (level d),
        q ((legEquivFin X Y).symm (legEquivFin X Y p)) s = a.1.2
    simp only [Equiv.symm_apply_apply]
    rcases p with j | j <;> cases d
    · refine ⟨false, (((1 : ℝ) / 2, yA j), ((1 : ℝ), (0 : ℝ)), rowEnd X j),
        (show _ ∈ A.pts from hA ▸ mem_range_self j), rfl, by simp [legDir], ?_,
        (hfA j).filter_mono (by simp [level, nhdsWithin_le_nhds])⟩
      simp [level, legHeight, (hfA j).self_of_nhds]
    · exact absurd ((mem_couponGraph_legs X Y).2 (mem_legList_iff.2 (Or.inl ⟨rfl, j, rfl⟩)))
        (he.2 (0 : Fin 1) false)
    · exact absurd ((mem_couponGraph_legs X Y).2 (mem_legList_iff.2 (Or.inr ⟨rfl, j, rfl⟩)))
        (he.2 (0 : Fin 1) true)
    · refine ⟨true, (((1 : ℝ) / 2, yB j), ((1 : ℝ), (0 : ℝ)), rowEnd Y j),
        (show _ ∈ B.pts from hB ▸ mem_range_self j), rfl, by simp [legDir], ?_,
        (hfB j).filter_mono (by simp [level, nhdsWithin_le_nhds])⟩
      simp [level, legHeight, (hfB j).self_of_nhds]
  · cases top
    · obtain ⟨j, rfl⟩ : a ∈ range _ := hA ▸ ha
      refine ⟨_, hfree (Sum.inl j), ?_⟩
      show (q ((legEquivFin X Y).symm _) _, legHeight b (b + h) _ _) = _
      rw [Equiv.symm_apply_apply]
      simp [level, legHeight, (hfA j).self_of_nhds]
    · obtain ⟨j, rfl⟩ : a ∈ range _ := hB ▸ ha
      refine ⟨_, hfree (Sum.inr j), ?_⟩
      show (q ((legEquivFin X Y).symm _) _, legHeight b (b + h) _ _) = _
      rw [Equiv.symm_apply_apply]
      simp [level, legHeight, (hfB j).self_of_nhds]

/-- The figure of a drawing of upright legs. -/
theorem figure_of_uprightCurves (g : obj X ⟶ obj Y) {q : Leg X Y → ℝ → ℝ} {l w b h : ℝ}
    {D : Diagram A B}
    (hD : D.shape = (uprightCurves q l w b h).shape (couponDrawing g).colouring) :
    D.figure = (⨆ p, curveFigure (fun s => ((1 / 2 : ℝ), q p s, legHeight b (b + h) p s))
        (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward (legDir p)) (legCol p)) ⊔
      (∅, {(unitSquare.domRestrict fun z => ((1 / 2 : ℝ), l + w * z.1, b + h * z.2),
        Arrow.mk ((rowIso X).hom ≫ g ≫ (rowIso Y).inv))}) := by
  rw [← D.ofShape_eq _ hD]
  refine Prod.ext ?_ ?_
  · ext z
    simp only [Prod.fst_sup, Prod.fst_iSup, Set.sup_eq_union, Set.iSup_eq_iUnion, union_empty,
      mem_iUnion]
    exact (legEquivFin X Y).symm.exists_congr_left.trans (by
      simp only [Equiv.symm_symm]
      exact exists_congr fun p => by
        have key : ∀ p' : Leg X Y, p' = p →
            (z ∈ (curveFigure (fun s => ((1 / 2 : ℝ), q p' s, legHeight b (b + h) p' s))
              (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward (legDir p')) (legCol p')).1 ↔
            z ∈ (curveFigure (fun s => ((1 / 2 : ℝ), q p s, legHeight b (b + h) p s))
              (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward (legDir p)) (legCol p)).1) :=
          fun p' e => by subst e; exact Iff.rfl
        exact key _ (Equiv.symm_apply_apply _ p))
  · simp only [Prod.snd_sup, Prod.snd_iSup, curveFigure, curveFigureOn_snd, Set.sup_eq_union,
      Set.iSup_eq_iUnion, iUnion_empty, empty_union]
    have : Nonempty (Fin 1) := ⟨0⟩
    refine (congrArg range ?_).trans (range_const (ι := Fin 1))
    funext c
    exact Prod.ext rfl (Assembly.arrow_mk_eqToHom _ _ _)

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

omit [Category.{v} C] [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]
  [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of a centred boundary, numbered by the entries of its row. -/
theorem pts_eq_range_rowEnd (hA : A.IsCentred) :
    A.pts = range fun j : Fin (ends (listRow A.colWord)).length =>
      (((1 : ℝ) / 2, (A.pointList.get (Fin.cast
        (LatticeConjectures.Skein.length_ends_listRow_colWord A) j)).1.2), ((1 : ℝ), (0 : ℝ)),
        rowEnd (listRow A.colWord) j) := by
  set e : Fin (ends (listRow A.colWord)).length ≃ Fin A.pointList.length :=
    finCongr (LatticeConjectures.Skein.length_ends_listRow_colWord A) with he
  have hpt : ∀ j, A.pointList.get (e j) = (((1 : ℝ) / 2, (A.pointList.get (e j)).1.2),
      ((1 : ℝ), (0 : ℝ)), rowEnd (listRow A.colWord) j) := fun j => by
    obtain ⟨h1, h2⟩ := hA _ (A.get_pointList_mem (e j))
    refine Prod.ext (Prod.ext h1 rfl) (Prod.ext h2 ?_)
    have h3 := LatticeConjectures.Skein.rowEnd_listRow_colWord A (e j)
    simpa [he] using h3.symm
  ext a
  constructor
  · intro ha
    obtain ⟨i, rfl⟩ := List.get_of_mem (A.mem_pointList.2 ha)
    obtain ⟨j, rfl⟩ := e.surjective i
    exact ⟨j, (hpt j).symm⟩
  · rintro ⟨j, rfl⟩
    show _ ∈ A.pts
    exact (congrArg (· ∈ A.pts) (hpt j)).mp (A.get_pointList_mem _)

/-- The figures of straight legs at the points of two boundaries and an upright rectangle. -/
def straightFigure (A B : Boundary C) (lo hi s₀ s₁ : ℝ) (a : Arrow C) : Figure C :=
  (⨆ top : Bool, ⨆ j, curveFigureOn (Icc (if top then s₁ else 0) (if top then 1 else s₀))
      (fun z => ((1 / 2 : ℝ), ((if top then B else A).pointList.get j).1.2, z))
      (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
      (outward ((if top then B else A).pointList.get j).2.2.2)
      ((if top then B else A).pointList.get j).2.2.1) ⊔
    (∅, {(unitSquare.domRestrict fun z =>
      ((1 / 2 : ℝ), lo + z.1 * (hi - lo), s₀ + z.2 * (s₁ - s₀)), a)})

/-- **A straight coupon between centred boundaries has its morphism as value.** -/
theorem exists_straightCoupon (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (hB : B.IsCentred)
    {lo hi s₀ s₁ : ℝ} (hlo : 0 < lo) (hlohi : lo < hi) (hhi : hi < 1)
    (hAy : ∀ a ∈ A.pts, a.1.2 ∈ Ioo lo hi) (hBy : ∀ a ∈ B.pts, a.1.2 ∈ Ioo lo hi)
    (hs₀ : 0 < s₀) (hs : s₀ < s₁) (hs₁ : s₁ < 1) (f : A.evalObj ⟶ B.evalObj) :
    ∃ D : Diagram A B, D.presentedVal hθ hA hB = f ∧
      D.figure = straightFigure A B lo hi s₀ s₁ (Arrow.mk f) := by
  obtain ⟨H, p, hHv, hp, hpm, hHf⟩ :=
    LatticeConjectures.Skein.exists_coupon_stack hθ hA hB f
  set X := listRow A.colWord with hX
  set Y := listRow B.colWord with hY
  set eA : Fin (ends X).length ≃ Fin A.pointList.length :=
    finCongr (LatticeConjectures.Skein.length_ends_listRow_colWord A) with heA
  set eB : Fin (ends Y).length ≃ Fin B.pointList.length :=
    finCongr (LatticeConjectures.Skein.length_ends_listRow_colWord B) with heB
  set g : obj X ⟶ obj Y := (rowEval X).inv ≫
    eqToHom (congrArg tensorList
      (LatticeConjectures.Skein.map_ptObj_pointList_boundary_colWord A)).symm ≫ f ≫
    eqToHom (congrArg tensorList
      (LatticeConjectures.Skein.map_ptObj_pointList_boundary_colWord B)) ≫ (rowEval Y).hom with hg
  have harr : Arrow.mk ((rowIso X).hom ≫ g ≫ (rowIso Y).inv) = Arrow.mk f :=
    LatticeConjectures.Skein.arrow_mk_rowIso_conj _ _ f
  set y : Leg X Y → ℝ := Sum.elim (fun j => (A.pointList.get (eA j)).1.2)
    fun j => (B.pointList.get (eB j)).1.2 with hy
  set q₀ : Leg X Y → ℝ → ℝ := Sum.elim (fun j s => p false (eA j) (1 / 3 * s))
    fun j s => p true (eB j) (5 / 12 + (1 - 5 / 12) * s) with hq₀
  set q : ℝ → Leg X Y → ℝ → ℝ := fun u i s => (1 - u) * q₀ i s + u * y i with hqu
  set P : ℝ → PlanarCurves (RibbonDiagramB.couponGraph X Y) := fun u => uprightCurves (q u)
    ((1 - u) * (1 / 4) + u * lo) ((1 - u) * (1 / 2) + u * (hi - lo))
    ((1 - u) * (1 / 3) + u * s₀) ((1 - u) * (1 / 12) + u * (s₁ - s₀)) with hP
  have hq₀s : ∀ i, ContDiff ℝ ∞ (q₀ i) := by
    rintro (j | j)
    · exact (hp false (eA j)).1.comp (contDiff_const.mul contDiff_id)
    · exact (hp true (eB j)).1.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hyA : ∀ j, (A.pointList.get (eA j)).1.2 ∈ Ioo lo hi := fun j =>
    hAy _ (A.get_pointList_mem _)
  have hyB : ∀ j, (B.pointList.get (eB j)).1.2 ∈ Ioo lo hi := fun j =>
    hBy _ (B.get_pointList_mem _)
  have hgood : ∀ u ∈ Icc (0 : ℝ) 1, (P u).IsGood (couponDrawing g).colouring A B := by
    rintro u ⟨hu0, hu1⟩
    have combo : ∀ {a a' b b' : ℝ}, a < a' → b < b' →
        (1 - u) * a + u * b < (1 - u) * a' + u * b' := by
      intro a a' b b' h h'
      rcases hu0.eq_or_lt with rfl | hu
      · simpa using h
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 hu1))
          (mul_lt_mul_of_pos_left h' hu)
    have mix : ∀ {x x' a b a' b' : ℝ}, x ∈ Ioo a b → x' ∈ Ioo a' b' →
        (1 - u) * x + u * x' ∈ Ioo ((1 - u) * a + u * a') ((1 - u) * b + u * b') := by
      rintro x x' a b a' b' ⟨h1, h2⟩ ⟨h3, h4⟩
      exact ⟨combo h1 h3, combo h2 h4⟩
    refine isGood_uprightCurves g (pts_eq_range_rowEnd hA) (pts_eq_range_rowEnd hB)
      (fun i => (contDiff_const.mul (hq₀s i)).add contDiff_const) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
    · intro i s
      have h0 : q₀ i s ∈ Ioo (0 : ℝ) 1 := by
        rcases i with j | j <;> exact (hp _ _).2.1 _
      have hy0 : y i ∈ Ioo (0 : ℝ) 1 := by
        rcases i with j | j
        · exact ⟨hlo.trans (hyA j).1, (hyA j).2.trans hhi⟩
        · exact ⟨hlo.trans (hyB j).1, (hyB j).2.trans hhi⟩
      have := mix h0 hy0
      show (1 - u) * q₀ i s + u * y i ∈ Ioo (0 : ℝ) 1
      simpa using this
    · intro s i j hij
      have h1 : p false (eA i) (1 / 3 * s) < p false (eA j) (1 / 3 * s) :=
        hpm false _ (show eA i < eA j from hij)
      have h2 := hA.get_pointList_lt (show eA i < eA j from hij)
      simp only [hqu, hq₀, hy, Sum.elim_inl]
      exact combo h1 h2
    · intro s i j hij
      have h1 : p true (eB i) (5 / 12 + (1 - 5 / 12) * s) <
          p true (eB j) (5 / 12 + (1 - 5 / 12) * s) := hpm true _ (show eB i < eB j from hij)
      have h2 := hB.get_pointList_lt (show eB i < eB j from hij)
      simp only [hqu, hq₀, hy, Sum.elim_inr]
      exact combo h1 h2
    · intro j
      have h := mix (hp false (eA j)).2.2.2 (hyA j)
      simp only [hqu, hq₀, hy, Sum.elim_inl, LatticeConjectures.Skein.baseHeight,
        Bool.false_eq_true, if_false] at h ⊢
      constructor <;> nlinarith [h.1, h.2]
    · intro j
      have h := mix (hp true (eB j)).2.2.2 (hyB j)
      simp only [hqu, hq₀, hy, Sum.elim_inr, LatticeConjectures.Skein.baseHeight,
        if_true] at h ⊢
      constructor <;> nlinarith [h.1, h.2]
    · intro j
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
      have h := (hp false (eA j)).2.2.1 (1 / 3 * s) (by
        rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs
        simp only [level, Bool.false_eq_true, if_false, sub_zero, abs_mul]
        norm_num
        linarith)
      simp only [hqu, hq₀, hy, Sum.elim_inl]
      rw [show p false (eA j) (1 / 3 * s) = (A.pointList.get (eA j)).1.2 from h]
      ring_nf
      rfl
    · intro j
      filter_upwards [Metric.ball_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 8)] with s hs
      have h := (hp true (eB j)).2.2.1 (5 / 12 + (1 - 5 / 12) * s) (by
        rw [Metric.mem_ball, Real.dist_eq] at hs
        rw [show (5 / 12 + (1 - 5 / 12) * s - level true : ℝ) = 7 / 12 * (s - 1) by
          simp [level]; ring, abs_mul]
        norm_num
        linarith)
      simp only [hqu, hq₀, hy, Sum.elim_inr]
      rw [show p true (eB j) (5 / 12 + (1 - 5 / 12) * s) = (B.pointList.get (eB j)).1.2 from h]
      ring_nf
      rfl
  obtain ⟨E₀, hE₀⟩ := (hgood 0 (left_mem_Icc.2 zero_le_one)).exists_diagram hA hB
  obtain ⟨E₁, hE₁⟩ := (hgood 1 (right_mem_Icc.2 zero_le_one)).exists_diagram hA hB
  have hval : E₀.presentedVal hθ hA hB = E₁.presentedVal hθ hA hB := by
    refine PlanarCurves.presentedVal_eq_of_family hθ P (fun r => ?_) (fun c => ?_) (fun c => ?_)
      (fun c => ?_) hgood hA hB hE₀ hE₁
    · show ContDiff ℝ ∞ fun z : ℝ × ℝ => ((1 - z.1) * q₀ _ z.2 + z.1 * y _,
        legHeight _ _ ((legEquivFin X Y).symm r) z.2)
      refine (((contDiff_const.sub contDiff_fst).mul ((hq₀s _).comp contDiff_snd)).add
        (contDiff_fst.mul contDiff_const)).prodMk ?_
      rcases (legEquivFin X Y).symm r with j | j <;> simp only [legHeight] <;> fun_prop
    · show ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => ((1 - z.1) * (1 / 4) + z.1 * lo) +
        ((1 - z.1) * (1 / 2) + z.1 * (hi - lo)) * z.2.1
      fun_prop
    · show ContDiff ℝ ∞ fun u : ℝ => (1 - u) * (1 / 3) + u * s₀
      fun_prop
    · show ContDiff ℝ ∞ fun u : ℝ => (1 - u) * (1 / 12) + u * (s₁ - s₀)
      fun_prop
  have hrA : ∀ j, rowEnd X j = ((A.pointList.get (eA j)).2.2.1,
      (A.pointList.get (eA j)).2.2.2) := fun j => by
    rw [← LatticeConjectures.Skein.rowEnd_listRow_colWord A (eA j)]
    exact congrArg _ (Fin.ext rfl)
  have hrB : ∀ j, rowEnd Y j = ((B.pointList.get (eB j)).2.2.1,
      (B.pointList.get (eB j)).2.2.2) := fun j => by
    rw [← LatticeConjectures.Skein.rowEnd_listRow_colWord B (eB j)]
    exact congrArg _ (Fin.ext rfl)
  have piece : ∀ {m k a b : ℝ} (_ : 0 < k) (_ : m = a) (_ : k + m = b) {F : ℝ → ℝ}
      (_ : ContDiff ℝ ∞ F) (σ : ℝ) (Z : C) {G H : ℝ → ℝ} (_ : ∀ s, G s = F (k * s + m))
      (_ : ∀ s, H s = k * s + m),
      curveFigure (fun s => ((1 / 2 : ℝ), G s, H s))
          (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) σ Z =
        curveFigureOn (Icc a b) (fun z => ((1 / 2 : ℝ), F z, z))
          (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) σ Z := by
    intro m k a b hk ha hb F hF σ Z G H hG hH
    rw [show G = fun s => F (k * s + m) from funext hG,
      show H = fun s => k * s + m from funext hH]
    refine LatticeConjectures.Skein.curveFigure_eq_curveFigureOn_of_affine
      (Γ := fun z => ((1 / 2 : ℝ), F z, z)) hk ha hb ?_ ?_ (fun s _ => rfl) _ _ _
    · have hd := hF.differentiable (n := ∞) (by simp)
      fun_prop
    · have hd := hF.differentiable (n := ∞) (by simp)
      fun_prop
  have hfig₀ : E₀.figure = H.figure := by
    rw [figure_of_uprightCurves g hE₀, hHf, harr, iSup_sum, iSup_bool_eq, sup_comm (⨆ j : _, _)]
    refine congrArg₂ (· ⊔ ·) (congrArg₂ (· ⊔ ·) ?_ ?_) ?_
    · refine Eq.trans ?_ eB.iSup_comp
      refine iSup_congr fun j => ?_
      simp only [legDir, legCol, hrB j, if_true, LatticeConjectures.Skein.baseHeight]
      exact piece (m := 5 / 12) (k := 1 - 5 / 12) (by norm_num) rfl (by norm_num) (hp true _).1 _ _
        (fun s => by simp [hqu, hq₀]; ring_nf) fun s => by simp [legHeight]; ring
    · refine Eq.trans ?_ eA.iSup_comp
      refine iSup_congr fun j => ?_
      simp only [legDir, legCol, hrA j, Bool.false_eq_true, if_false,
        LatticeConjectures.Skein.baseHeight]
      exact piece (m := 0) (k := 1 / 3) (by norm_num) rfl (by norm_num) (hp false _).1 _ _
        (fun s => by simp [hqu, hq₀]) fun s => by simp [legHeight]
    · refine congrArg (fun w => ((∅ : Set _), ({(unitSquare.domRestrict w, Arrow.mk f)} : Set _)))
        (funext fun z => ?_)
      simp only [flatPlaque, sub_zero, one_mul, zero_mul, add_zero]
  refine ⟨E₁, ?_, ?_⟩
  · rw [← hval, Diagram.presentedVal_eq_of_figure_eq hθ hA hB hfig₀, hHv]
  rw [figure_of_uprightCurves g hE₁, straightFigure, harr, iSup_sum, iSup_bool_eq,
    sup_comm (⨆ j : _, _)]
  refine congrArg₂ (· ⊔ ·) (congrArg₂ (· ⊔ ·) ?_ ?_) ?_
  · refine Eq.trans ?_ eB.iSup_comp
    refine iSup_congr fun j => ?_
    simp only [legDir, legCol, hrB j, if_true]
    exact piece (m := s₁) (k := 1 - s₁) (by linarith) rfl (by ring) contDiff_const _ _
      (fun s => by simp [hqu, hy]) fun s => by simp [legHeight]; ring
  · refine Eq.trans ?_ eA.iSup_comp
    refine iSup_congr fun j => ?_
    simp only [legDir, legCol, hrA j, Bool.false_eq_true, if_false]
    exact piece (m := 0) (k := s₀) hs₀ rfl (by ring) contDiff_const _ _
      (fun s => by simp [hqu, hy]) fun s => by simp [legHeight]
  · refine congrArg (fun w => ((∅ : Set _), ({(unitSquare.domRestrict w, Arrow.mk f)} : Set _)))
      (funext fun z => ?_)
    simp only [sub_self, one_mul, zero_mul, zero_add]
    ring_nf

/-- **One upright coupon with straight legs.**  Between two rows at the same places a rectangle
about these places, with vertical ribbons below and above it, has its colour as value. -/
theorem exists_uprightCoupon (hθ : TensorCat.IsRibbon θ) {r : ℕ} (hr : 0 < r) {p : Fin r → ℝ}
    (hp : StrictMono p) {lo hi : ℝ} (hlo : 0 < lo) (hhi : hi < 1) (hmem : ∀ i, p i ∈ Ioo lo hi)
    {s₀ s₁ : ℝ} (hs₀ : 0 < s₀) (hs : s₀ < s₁) (hs₁ : s₁ < 1) (a a' : Fin r → C × Bool)
    (hX : A.pts = range fun i => (((1 : ℝ) / 2, p i), ((1 : ℝ), (0 : ℝ)), (a i).1, (a i).2))
    (hY : B.pts = range fun i => (((1 : ℝ) / 2, p i), ((1 : ℝ), (0 : ℝ)), (a' i).1, (a' i).2))
    (hA : A.IsCentred) (hB : B.IsCentred)
    (g : tensorList (List.ofFn fun i => signedObj (a i)) ⟶
      tensorList (List.ofFn fun i => signedObj (a' i))) :
    ∃ (D : Diagram A B) (hXl : A.pointList.map Boundary.ptObj = List.ofFn fun i => signedObj (a i))
      (hYl : B.pointList.map Boundary.ptObj = List.ofFn fun i => signedObj (a' i)),
      D.figure = ((⨆ i, curveFigureOn (Icc 0 s₀) (fun t => ((1 / 2 : ℝ), p i, t))
          (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward (a i).2) (a i).1) ⊔
        ⨆ i, curveFigureOn (Icc s₁ 1) (fun t => ((1 / 2 : ℝ), p i, t))
          (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward (a' i).2) (a' i).1) ⊔
        (∅, {(unitSquare.domRestrict fun q =>
          ((1 / 2 : ℝ), lo + q.1 * (hi - lo), s₀ + q.2 * (s₁ - s₀)), Arrow.mk g)}) ∧
      D.presentedVal hθ hA hB =
        eqToHom (congrArg tensorList hXl) ≫ g ≫ eqToHom (congrArg tensorList hYl).symm := by
  have list : ∀ {Z : Boundary C} {c : Fin r → C × Bool},
      Z.pts = range (fun i => (((1 : ℝ) / 2, p i), ((1 : ℝ), (0 : ℝ)), (c i).1, (c i).2)) →
      Z.pointList = List.ofFn fun i => (((1 : ℝ) / 2, p i), ((1 : ℝ), (0 : ℝ)), c i) := by
    intro Z c hZ
    refine (Boundary.eq_pointList Z ?_ fun x => ?_).symm
    · exact List.pairwise_ofFn.2 fun i j hij => Or.inl (hp hij)
    · rw [List.mem_ofFn, hZ]
      rfl
  have objs : ∀ {Z : Boundary C} {c : Fin r → C × Bool},
      Z.pts = range (fun i => (((1 : ℝ) / 2, p i), ((1 : ℝ), (0 : ℝ)), (c i).1, (c i).2)) →
      Z.pointList.map Boundary.ptObj = List.ofFn fun i => signedObj (c i) := by
    intro Z c hZ
    rw [list hZ, List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => by
      show Boundary.ptObj (_, _, c i) = _
      rcases c i with ⟨V, _ | _⟩ <;> rfl)
  have hXl := objs hX
  have hYl := objs hY
  obtain ⟨D, hD, hF⟩ := exists_straightCoupon hθ hA hB hlo
    ((hmem ⟨0, hr⟩).1.trans (hmem ⟨0, hr⟩).2) hhi
    (fun x hx => by obtain ⟨i, rfl⟩ : x ∈ range _ := hX ▸ hx; exact hmem i)
    (fun x hx => by obtain ⟨i, rfl⟩ : x ∈ range _ := hY ▸ hx; exact hmem i) hs₀ hs hs₁
    (eqToHom (congrArg tensorList hXl) ≫ g ≫ eqToHom (congrArg tensorList hYl).symm)
  refine ⟨D, hXl, hYl, hF.trans ?_, hD⟩
  rw [straightFigure, iSup_bool_eq, sup_comm (⨆ j : _, _), Assembly.arrow_mk_eqToHom]
  congr 1
  have key : ∀ {Z : Boundary C} {c : Fin r → C × Bool} (_ : Z.pts = range (fun i =>
      (((1 : ℝ) / 2, p i), ((1 : ℝ), (0 : ℝ)), (c i).1, (c i).2))) (I : Set ℝ),
      (⨆ j, curveFigureOn I (fun z => ((1 / 2 : ℝ), (Z.pointList.get j).1.2, z))
        (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward (Z.pointList.get j).2.2.2)
        (Z.pointList.get j).2.2.1) =
      ⨆ i, curveFigureOn I (fun t => ((1 / 2 : ℝ), p i, t))
        (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward (c i).2) (c i).1 := by
    intro Z c hZ I
    rw [list hZ]
    exact ((finCongr (List.length_ofFn)).symm.iSup_comp (g := fun j => _)).symm.trans
      (iSup_congr fun i => by simp)
  exact congrArg₂ (· ⊔ ·) (key hX _) (key hY _)

end ShortProofs.SurgeryHQFT

end
