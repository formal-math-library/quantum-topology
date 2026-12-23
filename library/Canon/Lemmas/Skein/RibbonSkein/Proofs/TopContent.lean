/-
Loose data below the top of a cube as a diagram.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.ContentDiagrams
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.UprightFamily
import Canon.Lemmas.Skein.RibbonSkein.Proofs.CubeCut
import Canon.Lemmas.Skein.RibbonSkein.Proofs.StraightLevel

/-!
# Loose data in a cube with ends on its top

Let loose data of space enter an embedded cube through its top only, along vertical lines. An
isotopy supported in the open cube below the top sets their squares in the cube upright. Then the
part of the data in the cube is a diagram from nothing to the boundary on the top.

## Main definitions

* `RibbonSkein.IsTopStraight`: loose data that enter a cube along vertical lines.

## Main results

* `RibbonSkein.IsTopStraight.exists_diagram`: the part in the cube is a diagram.
-/

open CategoryTheory MonoidalCategory Set Filter Function RibbonGraphB RibbonGraphB.Exists
open LatticeConjectures.Skein
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace RibbonSkein

/-- A supported family fixes the coloured points outside its support. -/
theorem push_eq_of_notMem {C : Type*} {O : Set (ℝ × ℝ × ℝ)} {R : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hR : Manifold.IsSupportedFamily O R) {w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hw : w.1 ∉ O) :
    (R 1 w.1, fderiv ℝ (R 1) w.1 w.2.1, fderiv ℝ (R 1) w.1 w.2.2.1, w.2.2.2) = w := by
  obtain ⟨-, -, -, K, hK, hKO, hid⟩ := hR
  have h1 : R 1 =ᶠ[𝓝 w.1] id := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun hx => hw (hKO hx)] with y hy
      using hid 1 y hy
  rw [h1.fderiv_eq, h1.self_of_nhds, fderiv_id]
  rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {A : Boundary C} {η : ℝ} {S : Shape C}

/-- Loose data moved by a supported family are loose. -/
theorem isLoose_movedFamily (hS : S.IsLoose) {O : Set (ℝ × ℝ × ℝ)}
    {R : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hR : Manifold.IsSupportedFamily O R) :
    (S.move (R 1)).IsLoose :=
  hS.move (hR.contDiff 1) (hR.bijective 1).1 fun x =>
    (isPositiveMap_of_isSupportedFamily hR 1).det_pos x trivial

/-- The slab of the heights near `1` over the closed square. -/
def topSlab (η : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (1 - η) (1 + η))

/-- The open cube below the slab at its top. -/
def belowTop (η : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Ioo (0 : ℝ) 1 ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 (1 - η))

/-- The loose data `S` enter the cube `φ '' [0, 1]³` along the vertical lines over the points of the
boundary `A` on its top, and do not meet its sides and its bottom. -/
structure IsTopStraight (φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (A : Boundary C) (η : ℝ) (S : Shape C) :
    Prop where
  box : IsPositiveMap φ univ
  isLoose : S.IsLoose
  pos : 0 < η
  lt_one : η < 1
  square : ∀ c, ∀ q ∈ unitSquare, S.plaque c q ∉ φ '' topSlab η
  mem_iff : ∀ z, z.1 ∈ φ '' topSlab η →
    (z ∈ (shapeFigure S).1 ↔ z ∈ (Figure.map φ ((A.column, ∅) : Figure C)).1)
  side : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, φ x ∈ shapePoints S →
    x.1 ∈ Ioo (0 : ℝ) 1 ∧ x.2.1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < x.2.2

namespace IsTopStraight

variable (h : IsTopStraight φ A η S)
include h

/-- The map of the cube is injective. -/
theorem injective : Function.Injective φ :=
  injOn_univ.1 h.box.injOn

/-- The map of the cube is smooth. -/
theorem contDiff : ContDiff ℝ ∞ φ :=
  contDiffOn_univ.1 h.box.contDiffOn

/-- The slab at the top misses the cube below it. -/
theorem notMem_belowTop {x : ℝ × ℝ × ℝ} (hx : x ∈ topSlab η) : φ x ∉ φ '' belowTop η := by
  rintro ⟨y, hy, hyx⟩
  obtain rfl := h.injective hyx
  exact absurd hx.2.2.1 (not_le.2 hy.2.2.2)

/-- Data moved below the top still enter the cube along the vertical lines. -/
theorem move {R : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hR : Manifold.IsSupportedFamily (φ '' belowTop η) R) (hl : (S.move (R 1)).IsLoose) :
    IsTopStraight φ A η (S.move (R 1)) := by
  have hback : ∀ x, R 1 x ∈ φ '' topSlab η → x ∉ φ '' belowTop η ∧ R 1 x = x := fun x hx => by
    have h1 : x ∉ φ '' belowTop η := fun hxb => by
      obtain ⟨y, hy, hyx⟩ := hx
      exact h.notMem_belowTop hy (hyx ▸ hR.mapsTo 1 hxb)
    exact ⟨h1, hR.eq_of_notMem 1 h1⟩
  refine ⟨h.box, hl, h.pos, h.lt_one, fun c q hq hm => ?_, fun z hz => ?_, fun x hx hm => ?_⟩
  · have hm' : R 1 (S.plaque c q) ∈ φ '' topSlab η := hm
    exact h.square c q hq ((hback _ hm').2 ▸ hm')
  · rw [← h.mem_iff z hz, shapeFigure_move _
      (fun r => (h.isLoose.strand_contDiff r).differentiable (by simp))
      fun r s _ => (hR.contDiff 1).differentiable (by simp) _]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact mem_of_eq_of_mem (push_eq_of_notMem hR (hback _ hz).1) hw
    · intro hw
      obtain ⟨x, hx, hxz⟩ := hz
      exact ⟨z, hw, push_eq_of_notMem hR (hxz ▸ h.notMem_belowTop hx)⟩
  · rw [shapePoints_move] at hm
    obtain ⟨y, hy, hyx⟩ := hm
    by_cases hyb : y ∈ φ '' belowTop η
    · obtain ⟨x', hx', he⟩ := hR.mapsTo 1 hyb
      obtain rfl := h.injective (he.trans hyx)
      exact ⟨hx'.1, hx'.2.1, hx'.2.2.1⟩
    · rw [hR.eq_of_notMem 1 hyb] at hyx
      exact h.side x hx (hyx ▸ hy)

/-- The open cube below the slab at the top lies in the cube. -/
theorem image_belowTop_subset : φ '' belowTop η ⊆ φ '' Icc 0 1 :=
  image_mono fun p ⟨h1, h2, h3⟩ => mem_Icc_space_iff.2 ⟨Ioo_subset_Icc_self h1,
    Ioo_subset_Icc_self h2, h3.1.le, by linarith [h3.2, h.pos]⟩

/-- A square with a point in the cube lies below the slab at the top of the cube. -/
theorem plaque_mem {c : Fin S.graph.coupons} {q₀ q : ℝ × ℝ} (hq₀ : q₀ ∈ unitSquare)
    (hq : q ∈ unitSquare) (hm : S.plaque c q₀ ∈ φ '' Icc 0 1) :
    S.plaque c q ∈ φ '' belowTop η := by
  have key : ∀ x ∈ S.plaque c '' unitSquare, x ∈ φ '' belowTop η ↔ x ∈ φ '' Icc 0 1 := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨fun hx => h.image_belowTop_subset hx, ?_⟩
    rintro ⟨p, hp, hpe⟩
    obtain ⟨h1, h2, h3⟩ := h.side p hp (hpe ▸ plaque_mem_shapePoints c hq)
    exact ⟨p, ⟨h1, h2, h3, not_le.1 fun h4 => h.square c q hq ⟨p, ⟨Ioo_subset_Icc_self h1,
      Ioo_subset_Icc_self h2, h4, by linarith [(mem_Icc_space_iff.1 hp).2.2.2, h.pos]⟩, hpe⟩⟩, hpe⟩
  exact (mem_iff_mem_of_isPreconnected (isPreconnected_unitSquare.image _
    (h.isLoose.plaque_contDiff c).continuous.continuousOn) (h.box.isOpen_image isOpen_univ
      (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)) (subset_univ _))
    (isCompact_Icc.image h.contDiff.continuous).isClosed key (mem_image_of_mem _ hq₀)
    (mem_image_of_mem _ hq)).1 ((key _ (mem_image_of_mem _ hq₀)).2 hm)

/-- **A move below the top keeps the part outside the cube.** -/
theorem part_move {R : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hR : Manifold.IsSupportedFamily (φ '' belowTop η) R) :
    (({z ∈ (shapeFigure (S.move (R 1))).1 | z.1 ∉ φ '' Icc 0 1},
      {w ∈ (shapeFigure (S.move (R 1))).2 | ∃ q, w.1 q ∉ φ '' Icc 0 1}) : Figure C) =
      ({z ∈ (shapeFigure S).1 | z.1 ∉ φ '' Icc 0 1},
        {w ∈ (shapeFigure S).2 | ∃ q, w.1 q ∉ φ '' Icc 0 1}) := by
  have hout : ∀ {x}, R 1 x ∉ φ '' Icc 0 1 → x ∉ φ '' belowTop η := fun hx hxb =>
    hx (h.image_belowTop_subset (hR.mapsTo 1 hxb))
  have hsame : ∀ c (q : unitSquare), S.plaque c q ∉ φ '' belowTop η →
      R 1 ∘ unitSquare.domRestrict (S.plaque c) = unitSquare.domRestrict (S.plaque c) :=
    fun c q hn => funext fun q' => hR.eq_of_notMem 1 fun hm =>
      hn (h.plaque_mem q'.2 q.2 (h.image_belowTop_subset hm))
  rw [shapeFigure_move _ (fun r => (h.isLoose.strand_contDiff r).differentiable (by simp))
    fun r s _ => (hR.contDiff 1).differentiable (by simp) _]
  refine Prod.ext (Set.ext fun z => ⟨?_, fun ⟨hz, hzc⟩ => ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨⟨w, hw, rfl⟩, hz⟩
    exact ⟨mem_of_eq_of_mem (push_eq_of_notMem hR (hout hz)) hw, hz⟩
  · exact ⟨⟨z, hz, push_eq_of_notMem hR fun hx => hzc (h.image_belowTop_subset hx)⟩, hzc⟩
  · rintro ⟨⟨_, ⟨c, rfl⟩, rfl⟩, q, hq⟩
    exact ⟨⟨c, Prod.ext (hsame c q (hout hq)).symm rfl⟩, q, hq⟩
  · rintro ⟨⟨c, rfl⟩, q, hq⟩
    exact ⟨⟨_, ⟨c, rfl⟩, Prod.ext (hsame c q fun hm => hq (h.image_belowTop_subset hm)) rfl⟩, q, hq⟩

/-- The heights of a thin box over the top of the cube. -/
theorem mem_topSlab {x : ℝ × ℝ × ℝ} (hx : x ∈ collaredCube 1) :
    heightMap (fun t => 1 + η / 2 * t) x ∈ topSlab η :=
  ⟨hx.1, hx.2.1, show 1 - η ≤ 1 + η / 2 * x.2.2 by nlinarith [h.pos, hx.2.2.1],
    show 1 + η / 2 * x.2.2 ≤ 1 + η by nlinarith [h.pos, hx.2.2.2]⟩

/-- **The data run straight through a thin box** over the top of the cube. -/
theorem isStraightThrough :
    IsStraightThrough (fun x => φ (heightMap (fun t => 1 + η / 2 * t) x)) A 1 (shapeFigure S) where
  square := by
    rintro _ ⟨c, rfl⟩ q ⟨x, hx, hxq⟩
    exact h.square c q q.2 ⟨_, h.mem_topSlab hx, hxq⟩
  line := by
    have hd : ∀ t, 0 < deriv (fun t : ℝ => 1 + η / 2 * t) t := fun t => by
      have : deriv (fun t : ℝ => 1 + η / 2 * t) t = η / 2 := by simp
      rw [this]
      exact half_pos h.pos
    refine Eq.trans ?_ (congrArg Prod.fst (map_column_heightMap A
      (h.contDiff.differentiable (by simp)) (by fun_prop) hd (collaredCube 1))).symm
    ext z
    constructor
    · rintro ⟨hz, x, hx, hxz⟩
      obtain ⟨z', hz', rfl⟩ := (h.mem_iff z ⟨_, h.mem_topSlab hx, hxz⟩).1 hz
      exact ⟨z', ⟨hz', x, hx, h.injective hxz⟩, rfl⟩
    · rintro ⟨z', ⟨hz', x, hx, hxz⟩, rfl⟩
      have h1 : φ (heightMap (fun t => 1 + η / 2 * t) x) = φ z'.1 := congrArg φ hxz
      exact ⟨(h.mem_iff _ ⟨_, h.mem_topSlab hx, h1⟩).2 ⟨z', hz', rfl⟩, x, hx, h1⟩

/-- **The part of the data in the cube is a diagram** from nothing to the boundary on its top, when
the squares in the cube are upright in its coordinates. -/
theorem exists_diagram (hup : ∀ c, (∀ q ∈ unitSquare, S.plaque c q ∈ φ '' belowTop η) →
      ∃ w : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ w ∧ IsUpright w ∧ ∀ q ∈ unitSquare,
        w q ∈ belowTop η ∧ S.plaque c q = φ (w q)) :
    ∃ P : Diagram (Boundary.empty : Boundary C) A, P.figure.map φ =
      ({z ∈ (shapeFigure S).1 | z.1 ∈ φ '' Icc 0 1},
        {w ∈ (shapeFigure S).2 | ∀ q, w.1 q ∈ φ '' Icc 0 1}) := by
  have hη := h.pos
  have hη1 := h.lt_one
  have hinj := h.injective
  set f : ℝ → ℝ := fun t => 1 + η / 2 * t with hf
  have hfc : ContDiff ℝ ∞ f := by fun_prop
  have hfd : ∀ t, 0 < deriv f t := fun t => by
    have : deriv f t = η / 2 := by simp [hf]
    rw [this]
    exact half_pos hη
  set σ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => φ (heightMap f x) with hσ
  have hσi : Function.Injective σ := hinj.comp (injective_heightMap hfd)
  obtain ⟨S₂, hS₂, hfig⟩ := exists_cut (σ := fun _ : Unit => σ) (A := fun _ => A) (η := 1)
    ⟨fun _ => h.contDiff.comp (contDiff_heightMap hfc),
      fun _ => det3_comp_heightMap_pos (h.contDiff.differentiable (by simp))
        (fun x => h.box.det_pos x (mem_univ _)) (hfc.differentiable (by simp)) hfd,
      fun _ => hσi.injOn, fun j j' hne => absurd (Subsingleton.elim j j') hne⟩ one_pos
    (fun _ => hσi.injOn) (fun j j' hne => absurd (Subsingleton.elim j j') hne) h.isLoose
    fun _ => h.isStraightThrough
  -- the cube, opened
  set U : Set (ℝ × ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 (1 + η / 4)) with hU
  have hUo : IsOpen (φ '' U) := h.box.isOpen_image isOpen_univ
    (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)) (subset_univ _)
  have hmem : ∀ x ∈ shapePoints S,
      x ∉ σ '' (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) →
      (x ∈ φ '' U ↔ x ∈ φ '' Icc 0 1) := by
    intro x hxS hxσ
    constructor
    · rintro ⟨p, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨p, mem_Icc_space_iff.2 ⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h2, h3.1.le,
        not_lt.1 fun h4 => hxσ ⟨(p.1, p.2.1, (p.2.2 - 1) * (2 / η)), ⟨Ioo_subset_Icc_self h1,
          Ioo_subset_Icc_self h2, ?_, ?_⟩, ?_⟩⟩, rfl⟩
      · exact mul_pos (by linarith) (by positivity)
      · have h5 := h3.2
        rw [mul_div_assoc', div_lt_one hη]
        linarith
      · refine congrArg φ (Prod.ext rfl (Prod.ext rfl ?_))
        change 1 + η / 2 * ((p.2.2 - 1) * (2 / η)) = p.2.2
        field_simp
        ring
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨h1, h2, h3⟩ := h.side p hp hxS
      exact ⟨p, ⟨h1, h2, h3, by linarith [(mem_Icc_space_iff.1 hp).2.2.2]⟩, rfl⟩
  have hcube : IsClosed (φ '' Icc 0 1) := (isCompact_Icc.image h.contDiff.continuous).isClosed
  have hstr : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, S₂.strand i s ∈ shapePoints S ∧
      S₂.strand i s ∉ σ '' (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) := fun i s hs => by
    have hz : (S₂.strand i s, (1 * outward (S₂.graph.dir i)) • deriv (S₂.strand i) s,
        (1 : ℝ) • S₂.framing i s + (0 : ℝ) • deriv (S₂.strand i) s, S₂.colouring.ribbon i) ∈
        (shapeFigure S₂).1 := ⟨i, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
    rw [hfig] at hz
    exact ⟨fst_mem_shapePoints hz.1, hz.2 ()⟩
  have hplq : ∀ c, ∃ c', ∀ q ∈ unitSquare, S₂.plaque c q = S.plaque c' q := fun c => by
    obtain ⟨c', hc'⟩ := (congrArg Prod.snd hfig).subset ⟨c, rfl⟩
    exact ⟨c', fun q hq => (congrFun (congrArg Prod.fst hc') ⟨q, hq⟩).symm⟩
  have hsq : ∀ c, ∀ q ∈ unitSquare, S.plaque c q ∉
      σ '' (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) := by
    rintro c q hq ⟨x, ⟨h1, h2, h3⟩, hxq⟩
    exact h.square c q hq ⟨_, h.mem_topSlab ⟨h1, h2, by linarith [h3.1], by linarith [h3.2]⟩, hxq⟩
  -- a piece lies in the opened cube or misses it
  have hstrand : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, S₂.strand i s ∈ φ '' U ↔ S₂.strand i 0 ∈ φ '' U :=
    fun i s hs => mem_iff_mem_of_isPreconnected
      (isPreconnected_Icc.image _ (hS₂.strand_contDiff i).continuous.continuousOn) hUo hcube
      (by
        rintro _ ⟨s, hs, rfl⟩
        exact hmem _ (hstr i s hs).1 (hstr i s hs).2)
      (mem_image_of_mem _ hs) (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))
  have hplaque : ∀ c, ∀ q ∈ unitSquare, S₂.plaque c q ∈ φ '' U ↔ S₂.plaque c (0, 0) ∈ φ '' U := by
    intro c q hq
    obtain ⟨c', hc'⟩ := hplq c
    have h0 : ((0, 0) : ℝ × ℝ) ∈ unitSquare :=
      ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
    exact mem_iff_mem_of_isPreconnected
      (isPreconnected_unitSquare.image _ (hS₂.plaque_contDiff c).continuous.continuousOn) hUo hcube
      (by
        rintro _ ⟨q, hq, rfl⟩
        rw [hc' q hq]
        exact hmem _ (plaque_mem_shapePoints (S := S) c' hq) (hsq c' q hq))
      (mem_image_of_mem _ hq) (mem_image_of_mem _ h0)
  -- the pieces in the cube
  have hU1 : ∀ {p}, φ p ∈ φ '' U → p ∈ U := fun {p} ⟨p', hp', he⟩ => hinj he ▸ hp'
  obtain ⟨S₃, hS₃, hfig₃⟩ := exists_isOuter_restrict (σ' := fun _ : Unit => σ) (A' := fun _ => A)
    (B' := fun _ => Boundary.empty) hS₂ hstrand hplaque (fun _ top a ha hm => by
      cases top
      · exact ⟨(), ha, .rfl⟩
      · have h1 := (hU1 hm).2.2.2
        change 1 + η / 2 * 1 < 1 + η / 4 at h1
        linarith) (fun _ top a ha => by
      cases top
      · have ha' := Boundary.mem_openSquare _ a ha
        refine ⟨⟨_, ⟨ha'.1, ha'.2, ?_⟩, rfl⟩, (), ha, rfl⟩
        change 1 + η / 2 * 0 ∈ Ioo (0 : ℝ) (1 + η / 4)
        constructor <;> linarith
      · simp [Boundary.empty_pts] at ha) fun _ x _ _ hx => ⟨(), hx⟩
  have hstr₃ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∃ p, p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2.1 ∈ Ioo (0 : ℝ) 1 ∧
      p.2.2 ∈ Ioc (0 : ℝ) 1 ∧ S₃.strand r s = φ p := by
    intro r s hs
    have hz : (S₃.strand r s, (1 * outward (S₃.graph.dir r)) • deriv (S₃.strand r) s,
        (1 : ℝ) • S₃.framing r s + (0 : ℝ) • deriv (S₃.strand r) s, S₃.colouring.ribbon r) ∈
        (shapeFigure S₃).1 := ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
    rw [hfig₃, hfig] at hz
    have h1 := fst_mem_shapePoints hz.1.1
    obtain ⟨p, hp, hpe⟩ := (hmem _ h1 (hz.1.2 ())).1 hz.2
    obtain ⟨h2, h3, h4⟩ := h.side p hp (hpe ▸ h1)
    exact ⟨p, h2, h3, ⟨h4, (mem_Icc_space_iff.1 hp).2.2.2⟩, hpe.symm⟩
  have hface : ∀ p : ℝ × ℝ, σ (facePoint false p) = φ (facePoint true p) := fun p =>
    congrArg φ (Prod.ext rfl (Prod.ext rfl (by simp [hf, heightMap, facePoint, level])))
  have hc : IsContentData (fun _ : Unit => σ) (fun _ => A) (fun _ => Boundary.empty)
      (fun _ : Unit => φ) (fun _ => A) (fun _ => 1) S₃ := by
    refine ⟨hS₃, fun _ => h.box, fun v v' hne => absurd (Subsingleton.elim v v') hne,
      fun _ => one_pos, fun k => ?_, fun r s hs hfree => ?_, fun b hb => ?_, fun _ a ha => ?_⟩
    · obtain ⟨hk, hkU⟩ := (congrArg Prod.snd hfig₃).subset ⟨k, rfl⟩
      obtain ⟨c, hc⟩ := (congrArg Prod.snd hfig).subset hk
      have hck : ∀ q ∈ unitSquare, S.plaque c q = S₃.plaque k q := fun q hq =>
        congrFun (congrArg Prod.fst hc) ⟨q, hq⟩
      obtain ⟨w, hw, hwu, hw'⟩ := hup c fun q hq => by
        obtain ⟨p, hp, hpe⟩ := hkU ⟨q, hq⟩
        have hpe' : φ p = S.plaque c q := hpe.trans (hck q hq).symm
        refine ⟨p, ⟨hp.1, hp.2.1, hp.2.2.1, not_le.1 fun h1 => h.square c q hq ⟨p,
          ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1, h1, ?_⟩, hpe'⟩⟩, hpe'⟩
        linarith [hp.2.2.2]
      refine ⟨(), w, hw, fun q hq => ?_⟩
      obtain ⟨⟨h1, h2, h3⟩, he⟩ := hw' q hq
      exact ⟨⟨⟨h1, h2⟩, h3.1, by linarith [h3.2]⟩, (hck q hq).symm.trans he, hwu q hq⟩
    · obtain ⟨p, h1, h2, h3, he⟩ := hstr₃ r s hs
      refine ⟨(), p, ⟨⟨h1, h2⟩, h3.1, lt_of_le_of_ne h3.2 fun h4 => ?_⟩, he.symm⟩
      obtain ⟨e, hfe, hse⟩ := hS₃.strand_box () r s hs ⟨(p.1, p.2.1, 0), mem_Icc_space_iff.2
        ⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h2, by simp⟩, he ▸ congrArg φ
          (Prod.ext rfl (Prod.ext rfl (by simp [hf, heightMap, h4])))⟩
      exact hfree e hfe hse
    · obtain ⟨_, top, a, ha, hcol, hsgn, ho⟩ := hS₃.free_end b hb
      cases top
      · refine ⟨(), a, ha, hcol, hsgn, ho.apply_level.trans (hface _), ?_⟩
        have hs := ((continuous_toEnd b.2).tendsto' _ _ (toEnd_level b.2)).eventually ho
        simp only [fromEnd_toEnd] at hs
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds hs] with s ⟨h1, h2⟩
        refine ⟨_, h1, h2.trans ?_⟩
        rw [one_smul, hσ, fderiv_fun_comp _ (h.contDiff.differentiable (by simp) _)
          (hasFDerivAt_heightMap (hfc.differentiable (by simp) _)).differentiableAt,
          ContinuousLinearMap.comp_apply, fderiv_heightMap (hfc.differentiable (by simp) _),
          heightLin_apply, mul_zero]
        rfl
      · simp [Boundary.empty_pts] at ha
    · obtain ⟨b, hb, he⟩ := hS₃.boundary_covered () false a ha
      exact ⟨b, hb, he.trans (hface _)⟩
  obtain ⟨Λ, hΛ⟩ := hc.exists_diagrams
  refine ⟨Λ (), ?_⟩
  rw [ciSup_unique] at hΛ
  refine hΛ.symm.trans (hfig₃.trans ?_)
  rw [hfig]
  refine Prod.ext (Set.ext fun z => ⟨fun ⟨⟨h1, h2⟩, h3⟩ =>
    ⟨h1, (hmem _ (fst_mem_shapePoints h1) (h2 ())).1 h3⟩, fun ⟨h1, h2⟩ => ?_⟩) (Set.ext fun w =>
      and_congr_right fun ⟨c, hcw⟩ => forall_congr' fun q => ?_)
  · have h3 : z.1 ∉ σ '' (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) := by
      rintro ⟨x, ⟨-, -, hx⟩, hxz⟩
      obtain ⟨p, hp, hpz⟩ := h2
      have h4 : 1 + η / 2 * x.2.2 = p.2.2 := congrArg (·.2.2) (hinj (hxz.trans hpz.symm))
      nlinarith [(mem_Icc_space_iff.1 hp).2.2.2, hx.1]
    exact ⟨⟨h1, fun _ => h3⟩, (hmem _ (fst_mem_shapePoints h1) h3).2 h2⟩
  · rw [← hcw]
    exact hmem _ (plaque_mem_shapePoints (S := S) c q.2) (hsq c q q.2)

/-- **An isotopy below the top makes the part in the cube a diagram.** -/
theorem exists_movedDiagram : ∃ R : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
    Manifold.IsSupportedFamily (φ '' belowTop η) R ∧ IsTopStraight φ A η (S.move (R 1)) ∧
      ∃ P : Diagram (Boundary.empty : Boundary C) A, P.figure.map φ =
        ({z ∈ (shapeFigure (S.move (R 1))).1 | z.1 ∈ φ '' Icc 0 1},
          {w ∈ (shapeFigure (S.move (R 1))).2 | ∀ q, w.1 q ∈ φ '' Icc 0 1}) := by
  obtain ⟨R, hR, hup⟩ := exists_uprightFamily_image h.isLoose h.box
    (O := belowTop η) (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo))
  have h' := h.move hR (isLoose_movedFamily h.isLoose hR)
  exact ⟨R, hR, h', h'.exists_diagram fun c hc => hup c fun q hq => (hR.mem_iff 1 _).1 (hc q hq)⟩

end IsTopStraight

end RibbonSkein
