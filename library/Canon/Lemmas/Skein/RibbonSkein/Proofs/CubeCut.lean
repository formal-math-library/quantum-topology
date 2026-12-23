/-
Loose data cut along a cube in which they are a diagram.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Inverse
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.Cutting
import Canon.Lemmas.RibbonGraph.Pushdown.PushMap
import Canon.Lemmas.RibbonGraph.StackLaws
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.BandFigure
import Canon.Lemmas.RibbonGraph.TubeCalculus
import Canon.Lemmas.Skein.CompressInterval
import Canon.Lemmas.Skein.RibbonSkein.Proofs.OuterPart

/-!
# Cutting loose data along a cube

Loose data that are a diagram in an embedded cube of space are cut along this cube. Near the faces
the diagram consists of vertical ribbons. So its part between two heights near the faces is the
diagram itself, after a change of heights, and the data are cut along two thin boxes at these
heights, which they cross straight. The pieces outside are data outside the cube between the two
heights.

## Main results

* `RibbonSkein.IsCubeContent.exists_outer`: the data outside the cube between the two heights.
-/

open CategoryTheory MonoidalCategory Set Filter Function RibbonGraphB
open LatticeConjectures.Skein
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace RibbonSkein

/-! ### Changes of heights -/

/-- The change of heights `r` keeps the heights between `2 * δ` and `1 - 2 * δ` and sends all
heights between `0` and `1`; the changes `m false` and `m true` are the identity near the bottom
and the top, and after them `r` only takes values near the bottom and the top. -/
structure IsCutHeights (δ : ℝ) (r : ℝ → ℝ) (m : Bool → ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ r
  deriv_pos : ∀ t, 0 < deriv r t
  mem : ∀ t, r t ∈ Ioo (0 : ℝ) 1
  eq_self : ∀ t ∈ Icc (2 * δ) (1 - 2 * δ), r t = t
  contDiff' : ∀ b, ContDiff ℝ ∞ (m b)
  deriv_pos' : ∀ b t, 0 < deriv (m b) t
  eventuallyEq : ∀ b, m b =ᶠ[𝓝 (level b)] id
  near : ∀ b t, |r (m b t) - level b| < 2 * δ

/-- There are such changes of heights. -/
theorem exists_isCutHeights {δ : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) :
    ∃ r m, IsCutHeights δ r m := by
  obtain ⟨r, hr, hrd, hrm, hri⟩ := _root_.Skein.Bigon.exists_compressLineIcc
    (l := 0) (lo := 2 * δ) (hi := 1 - 2 * δ) (r := 1) (by linarith) (by linarith) (by linarith)
  obtain ⟨a, ha, had, ham, hai⟩ := _root_.Skein.Bigon.exists_compressLineIcc
    (l := -1) (lo := -(1 / 2)) (hi := δ) (r := 2 * δ) (by linarith) (by linarith) (by linarith)
  obtain ⟨b, hb, hbd, hbm, hbi⟩ := _root_.Skein.Bigon.exists_compressLineIcc
    (l := 1 - 2 * δ) (lo := 1 - δ) (hi := 3 / 2) (r := 2) (by linarith) (by linarith) (by linarith)
  have hmono := strictMono_of_deriv_pos hrd
  refine ⟨r, fun e => if e then b else a, hr, hrd, hrm, hri, fun e => ?_, fun e t => ?_,
    fun e => ?_, fun e t => ?_⟩ <;> cases e <;>
      simp only [Bool.false_eq_true, if_false, if_true, level]
  · exact ha
  · exact hb
  · exact had t
  · exact hbd t
  · filter_upwards [Icc_mem_nhds (show -(1 / 2) < (0 : ℝ) by norm_num) hδ] with t ht using hai t ht
  · filter_upwards [Icc_mem_nhds (show 1 - δ < (1 : ℝ) by linarith)
      (show (1 : ℝ) < 3 / 2 by norm_num)] with t ht using hbi t ht
  · have h1 := hmono (ham t).2
    rw [hri _ ⟨le_rfl, by linarith⟩] at h1
    rw [sub_zero, abs_of_pos (hrm _).1]
    exact h1
  · have h1 := hmono (hbm t).1
    rw [hri _ ⟨by linarith, le_rfl⟩] at h1
    rw [abs_sub_comm, abs_of_pos (by linarith [(hrm (b t)).2])]
    linarith

/-- A map of space with positive Jacobian after a change of heights has positive Jacobian. -/
theorem det3_comp_heightMap_pos {τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hτ : Differentiable ℝ τ)
    (hdet : ∀ x, 0 < det3 (fderiv ℝ τ x (1, 0, 0)) (fderiv ℝ τ x (0, 1, 0))
      (fderiv ℝ τ x (0, 0, 1))) {h : ℝ → ℝ} (hh : Differentiable ℝ h) (hd : ∀ t, 0 < deriv h t)
    (x : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (fun y => τ (heightMap h y)) x (1, 0, 0))
      (fderiv ℝ (fun y => τ (heightMap h y)) x (0, 1, 0))
      (fderiv ℝ (fun y => τ (heightMap h y)) x (0, 0, 1)) :=
  Pushdown.det3_fderiv_comp_pos hτ (fun y => (hasFDerivAt_heightMap (hh _)).differentiableAt) x
    (by simpa [fderiv_heightMap (hh _), heightLin_apply, det3] using hd x.2.2) (hdet _)

/-- A change of heights with positive derivative is injective. -/
theorem injective_heightMap {h : ℝ → ℝ} (hd : ∀ t, 0 < deriv h t) :
    Function.Injective (heightMap h) := fun x y e => by
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  obtain ⟨e2, e3⟩ := Prod.ext_iff.1 e2
  exact Prod.ext e1 (Prod.ext e2 ((strictMono_of_deriv_pos hd).injective e3))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The map `τ` of space embeds it with positive Jacobian, and in the cube `τ '' [0, 1]³` the loose
data `S` consist of the points of the diagram `P`, carried there, and of squares which have the
points of squares of `P`. -/
structure IsCubeContent (τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (P : Diagram A B) (S : Shape C) : Prop where
  contDiff : ContDiff ℝ ∞ τ
  injective : Function.Injective τ
  det_pos : ∀ x, 0 < det3 (fderiv ℝ τ x (1, 0, 0)) (fderiv ℝ τ x (0, 1, 0))
    (fderiv ℝ τ x (0, 0, 1))
  isLoose : S.IsLoose
  mem_iff : ∀ z, z.1 ∈ τ '' Icc 0 1 → (z ∈ (shapeFigure S).1 ↔ z ∈ (P.figure.map τ).1)
  square : ∀ c, (∃ q ∈ unitSquare, S.plaque c q ∈ τ '' Icc 0 1) →
    ∃ d, ∀ q ∈ unitSquare, ∃ q' ∈ unitSquare, S.plaque c q = τ (P.plaque d q')

/-- The diagrams `P i` have the common margin `δ`: their points keep the distance `2 * δ` from the
sides of the cube, nearer to the faces than `2 * δ` they consist of the vertical ribbons over the
boundaries, and their squares keep this distance from all of the boundary of the cube. -/
structure HasMargin {n : ℕ} (δ : ℝ) (P : Fin n → Diagram A B) : Prop where
  pos : 0 < δ
  le : δ ≤ 1 / 8
  mem : ∀ i, ∀ z ∈ (P i).figure.1, z.1.1 ∈ Icc (2 * δ) (1 - 2 * δ) ∧
    z.1.2.1 ∈ Icc (2 * δ) (1 - 2 * δ) ∧ z.1.2.2 ∈ Icc (0 : ℝ) 1
  mem_iff : ∀ i (top : Bool) z, |z.1.2.2 - level top| ≤ 2 * δ → z.1.2.2 ∈ Icc (0 : ℝ) 1 →
    (z ∈ (P i).figure.1 ↔ z ∈ (if top then B else A).column)
  square : ∀ i c, ∀ q ∈ unitSquare, ((P i).plaque c q).1 ∈ Ioo (2 * δ) (1 - 2 * δ) ∧
    ((P i).plaque c q).2.1 ∈ Ioo (2 * δ) (1 - 2 * δ) ∧
      ((P i).plaque c q).2.2 ∈ Ioo (2 * δ) (1 - 2 * δ)

/-- Finitely many diagrams have a common margin. -/
theorem exists_hasMargin {n : ℕ} (P : Fin n → Diagram A B) : ∃ δ, HasMargin δ P := by
  obtain ⟨δ, hδ, hδ8, h⟩ := Diagram.exists_common_margin P
  refine ⟨δ, hδ, hδ8, fun i => (h i).1, fun i top z hz hI => ⟨fun hm => ?_, fun hm => ?_⟩,
    fun i => (h i).2.2.2⟩
  · exact ((Boundary.mem_cylinder_iff _ _).1 ((h i).2.1 top z hm hz)).2
  · exact (h i).2.2.1 top z ((Boundary.mem_cylinder_iff _ _).2 ⟨hI, hm⟩) hz

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A change of heights carries vertical lines to vertical lines. -/
theorem image_column_heightMap (D : Boundary C) {h : ℝ → ℝ} (hd : ∀ t, 0 < deriv h t)
    (W : Set (ℝ × ℝ × ℝ)) :
    (fun z => relevel (h z.1.2.2) (deriv h z.1.2.2) z) '' {z ∈ D.column | z.1 ∈ W} =
      {z ∈ D.column | z.1 ∈ heightMap h '' W} := by
  ext z
  constructor
  · rintro ⟨w, ⟨hw, hwW⟩, rfl⟩
    exact ⟨(D.relevel_mem_column (hd _) w).2 hw, w.1, hwW, rfl⟩
  · rintro ⟨hz, x, hx, hxz⟩
    have h0 := hd x.2.2
    have h1 : z.1.2.2 = h x.2.2 := by rw [← hxz]; rfl
    refine ⟨relevel x.2.2 (deriv h x.2.2)⁻¹ z,
      ⟨(D.relevel_mem_column (inv_pos.2 h0) z).2 hz, ?_⟩, ?_⟩
    · have h2 : (relevel x.2.2 (deriv h x.2.2)⁻¹ z).1 = x := by
        change (z.1.1, z.1.2.1, x.2.2) = x
        rw [← hxz]
        rfl
      rwa [h2]
    · beta_reduce
      rw [relevel_height, relevel_relevel, mul_inv_cancel₀ h0.ne']
      exact relevel_eq_self z h1.symm rfl

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The figure of vertical lines after a change of heights. -/
theorem map_heightMap_column (D : Boundary C) {h : ℝ → ℝ} (hh : Differentiable ℝ h)
    (hd : ∀ t, 0 < deriv h t) (W : Set (ℝ × ℝ × ℝ)) :
    Figure.map (heightMap h) (({z ∈ D.column | z.1 ∈ W}, ∅) : Figure C) =
      ({z ∈ D.column | z.1 ∈ heightMap h '' W}, ∅) :=
  Prod.ext ((Figure.map_heightMap_fst _ hh).trans (image_column_heightMap D hd W)) (image_empty _)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Vertical lines carried by a map of space after a change of heights. -/
theorem map_column_heightMap (D : Boundary C) {τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hτ : Differentiable ℝ τ) {h : ℝ → ℝ} (hh : Differentiable ℝ h) (hd : ∀ t, 0 < deriv h t)
    (W : Set (ℝ × ℝ × ℝ)) :
    Figure.map (fun x => τ (heightMap h x)) (({z ∈ D.column | z.1 ∈ W}, ∅) : Figure C) =
      Figure.map τ (({z ∈ D.column | z.1 ∈ heightMap h '' W}, ∅) : Figure C) := by
  rw [← map_heightMap_column D hh hd]
  exact (Figure.map_map (fun y => (hasFDerivAt_heightMap (hh _)).differentiableAt) hτ _).symm

section Cut

variable {n : ℕ} {δ : ℝ} {r : ℝ → ℝ} {m : Bool → ℝ → ℝ} {τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {P : Fin n → Diagram A B} {i₀ : Fin n} {S : Shape C}

/-- The heights of the two thin boxes. -/
theorem IsCutHeights.deriv_comp_pos (h : IsCutHeights δ r m) (b : Bool) (t : ℝ) :
    0 < deriv (fun t => r (m b t)) t := by
  have h1 := ((h.contDiff.differentiable (by simp) (m b t)).hasDerivAt).comp t
    ((h.contDiff' b).differentiable (by simp) t).hasDerivAt
  rw [show deriv (fun t => r (m b t)) t = _ from h1.deriv]
  exact mul_pos (h.deriv_pos _) (h.deriv_pos' b t)

/-- The changes of heights of the thin boxes are smooth. -/
theorem IsCutHeights.contDiff_comp (h : IsCutHeights δ r m) (b : Bool) :
    ContDiff ℝ ∞ fun t => r (m b t) :=
  h.contDiff.comp (h.contDiff' b)

/-- The collared thin boxes lie in the cube. -/
theorem IsCutHeights.heightMap_mem (h : IsCutHeights δ r m) (b : Bool) {x : ℝ × ℝ × ℝ}
    (hx : x ∈ collaredCube 1) : heightMap (fun t => r (m b t)) x ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
  mem_Icc_space_iff.2 ⟨hx.1, hx.2.1, Ioo_subset_Icc_self (h.mem _)⟩

/-- **The data run straight through the thin boxes.** -/
theorem IsCubeContent.isStraightThrough (hS : IsCubeContent τ (P i₀) S) (hP : HasMargin δ P)
    (h : IsCutHeights δ r m) (b : Bool) :
    IsStraightThrough (fun x => τ (heightMap (fun t => r (m b t)) x)) (if b then B else A) 1
      (shapeFigure S) where
  square := by
    rintro _ ⟨c, rfl⟩ q ⟨x, hx, hxq⟩
    obtain ⟨d, hd⟩ := hS.square c ⟨q, q.2, _, h.heightMap_mem b hx, hxq⟩
    obtain ⟨q', hq', he⟩ := hd q q.2
    have h1 : heightMap (fun t => r (m b t)) x = (P i₀).plaque d q' := hS.injective (hxq.trans he)
    have h2 := (hP.square i₀ d q' hq').2.2
    rw [← h1] at h2
    have h3 := h.near b x.2.2
    change r (m b x.2.2) ∈ Ioo _ _ at h2
    cases b <;> simp only [level, Bool.false_eq_true, if_false, if_true, abs_lt] at h3 <;>
      linarith [h2.1, h2.2, h3.1, h3.2]
  line := by
    set f : ℝ → ℝ := fun t => r (m b t) with hf
    set D : Boundary C := if b then B else A
    refine Eq.trans ?_ (congrArg Prod.fst (map_column_heightMap D
      (hS.contDiff.differentiable (by simp)) ((h.contDiff_comp b).differentiable (by simp))
      (h.deriv_comp_pos b) (collaredCube 1))).symm
    have hin : ∀ z' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C,
        z'.1 ∈ heightMap f '' collaredCube 1 → (z' ∈ (P i₀).figure.1 ↔ z' ∈ D.column) := by
      rintro z' ⟨x, hx, hxz⟩
      have h1 : z'.1.2.2 = r (m b x.2.2) := by rw [← hxz]; rfl
      exact hP.mem_iff i₀ b z' (h1 ▸ (h.near b _).le) (h1 ▸ Ioo_subset_Icc_self (h.mem _))
    ext z
    constructor
    · rintro ⟨hz, x, hx, hxz⟩
      obtain ⟨z', hz', rfl⟩ := (hS.mem_iff z ⟨_, h.heightMap_mem b hx, hxz⟩).1 hz
      have h1 : heightMap f x = z'.1 := hS.injective hxz
      exact ⟨z', ⟨(hin z' ⟨x, hx, h1⟩).1 hz', x, hx, h1⟩, rfl⟩
    · rintro ⟨z', ⟨hz', x, hx, hxz⟩, rfl⟩
      have h1 : τ z'.1 = τ (heightMap f x) := congrArg τ hxz.symm
      refine ⟨(hS.mem_iff _ ⟨_, h.heightMap_mem b hx, h1.symm⟩).2
        ⟨z', (hin z' ⟨x, hx, hxz⟩).2 hz', rfl⟩, x, hx, h1.symm⟩

/-- A connected set in which an open set agrees with a closed one lies in both or misses both. -/
theorem mem_iff_mem_of_isPreconnected {X : Type*} [TopologicalSpace X] {L V F : Set X}
    (hL : IsPreconnected L) (hV : IsOpen V) (hF : IsClosed F) (h : ∀ x ∈ L, x ∈ V ↔ x ∈ F) {x y : X}
    (hx : x ∈ L) (hy : y ∈ L) : x ∈ V ↔ y ∈ V := by
  have key : ∀ {x y}, x ∈ L → y ∈ L → x ∈ V → y ∈ V := fun {x y} hx hy hxV => by
    by_contra hyV
    obtain ⟨z, hz, hzV, hzF⟩ := hL V Fᶜ hV hF.isOpen_compl
      (fun z hz => (em (z ∈ V)).imp id fun hn => fun hzF => hn ((h z hz).2 hzF))
      ⟨x, hx, hxV⟩ ⟨y, hy, fun hyF => hyV ((h y hy).2 hyF)⟩
    exact hzF ((h z hz).1 hzV)
  exact ⟨key hx hy, key hy hx⟩

/-- The open cube between the heights `r 0` and `r 1`. -/
def cutCube (τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (r : ℝ → ℝ) : Set (ℝ × ℝ × ℝ) :=
  τ '' (Ioo (0 : ℝ) 1 ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Ioo (r 0) (r 1)))

/-- The image of an open set under an embedding of space is open. -/
theorem IsCubeContent.isOpen_image (hS : IsCubeContent τ (P i₀) S) {O : Set (ℝ × ℝ × ℝ)}
    (hO : IsOpen O) : IsOpen (τ '' O) :=
  (IsSpaceChart.inverse (o := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
    ⟨hO, hS.contDiff.contMDiff.contMDiffOn, hS.injective.injOn,
      fun p _ => preservesAt_space_of_det3_pos (hS.det_pos p)⟩).1

/-- A point of the cube lies in its part between two heights according to its coordinates. -/
theorem IsCubeContent.mem_cutCube (hS : IsCubeContent τ (P i₀) S) {p : ℝ × ℝ × ℝ} :
    τ p ∈ cutCube τ r ↔ p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2.2 ∈ Ioo (r 0) (r 1) :=
  ⟨fun ⟨_, hq, he⟩ => hS.injective he ▸ hq, fun hp => ⟨p, hp, rfl⟩⟩

/-- The cube contains its part between the two heights. -/
theorem IsCutHeights.cutCube_subset (h : IsCutHeights δ r m) : cutCube τ r ⊆ τ '' Icc 0 1 :=
  image_mono fun p hp => mem_Icc_space_iff.2 ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1,
    by linarith [hp.2.2.1, (h.mem 0).1], by linarith [hp.2.2.2, (h.mem 1).2]⟩

/-- The two heights are nearer to the faces than twice the margin. -/
theorem IsCutHeights.lt (h : IsCutHeights δ r m) (hP : HasMargin δ P) :
    r 0 < 2 * δ ∧ 1 - 2 * δ < r 1 := by
  have hδ := hP.pos
  have hδ8 := hP.le
  have hr := strictMono_of_deriv_pos h.deriv_pos
  exact ⟨(hr (by linarith : 0 < 2 * δ)).trans_eq (h.eq_self _ ⟨le_rfl, by linarith⟩),
    (h.eq_self _ ⟨by linarith, le_rfl⟩).symm.trans_lt (hr (by linarith : 1 - 2 * δ < 1))⟩

/-- The coloured points of the data in the cube keep the distance of the diagram from its sides. -/
theorem IsCubeContent.mem_Icc (hS : IsCubeContent τ (P i₀) S) (hP : HasMargin δ P)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ (shapeFigure S).1)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) (hzp : z.1 = τ p) :
    p.1 ∈ Icc (2 * δ) (1 - 2 * δ) ∧ p.2.1 ∈ Icc (2 * δ) (1 - 2 * δ) := by
  obtain ⟨w, hw, rfl⟩ := (hS.mem_iff z ⟨p, hp, hzp.symm⟩).1 hz
  obtain rfl : w.1 = p := hS.injective hzp
  exact ⟨(hP.mem i₀ w hw).1, (hP.mem i₀ w hw).2.1⟩

/-- The squares of the data that meet the cube lie in its part between the two heights. -/
theorem IsCubeContent.square_mem_cutCube (hS : IsCubeContent τ (P i₀) S) (hP : HasMargin δ P)
    (h : IsCutHeights δ r m) {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C} (hw : w ∈ (shapeFigure S).2)
    (hq : ∃ q, w.1 q ∈ τ '' Icc 0 1) (q' : unitSquare) : w.1 q' ∈ cutCube τ r := by
  have hδ := hP.pos
  obtain ⟨c, rfl⟩ := hw
  obtain ⟨q, hq⟩ := hq
  obtain ⟨d, hd⟩ := hS.square c ⟨q, q.2, hq⟩
  obtain ⟨q'', hq'', he⟩ := hd q' q'.2
  obtain ⟨h1, h2, h3⟩ := hP.square i₀ d q'' hq''
  obtain ⟨h4, h5⟩ := h.lt hP
  exact mem_of_eq_of_mem he (hS.mem_cutCube.2 ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩,
    ⟨by linarith [h2.1], by linarith [h2.2]⟩, by linarith [h3.1], by linarith [h3.2]⟩)

/-- **The data outside the cube between two heights.** -/
theorem IsCubeContent.exists_outer (hS : IsCubeContent τ (P i₀) S) (hP : HasMargin δ P)
    (h : IsCutHeights δ r m) :
    ∃ S' : Shape C,
      IsOuter (fun _ : Unit => fun x => τ (heightMap r x)) (fun _ => A) (fun _ => B) S' ∧
      shapeFigure S' = ({z ∈ (shapeFigure S).1 | z.1 ∉ cutCube τ r},
        {w ∈ (shapeFigure S).2 | ∀ q, w.1 q ∉ cutCube τ r}) := by
  have hδ := hP.pos
  have hδ8 := hP.le
  have hr := strictMono_of_deriv_pos h.deriv_pos
  have hτd : Differentiable ℝ τ := hS.contDiff.differentiable (by simp)
  set σ : Bool → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun b x => τ (heightMap (fun t => r (m b t)) x) with hσ
  have hlev : ∀ b, m b (level b) = level b := fun b => (h.eventuallyEq b).self_of_nhds
  have hf : ∀ b, StrictMono fun t => r (m b t) := fun b =>
    strictMono_of_deriv_pos (h.deriv_comp_pos b)
  have hm0 : m false 0 = 0 := hlev false
  have hm1 : m true 1 = 1 := hlev true
  -- the thin boxes
  have hsep : ∀ b x, |(heightMap (fun t => r (m b t)) x).2.2 - level b| < 2 * δ :=
    fun b x => h.near b x.2.2
  have hdisj : Pairwise fun j j' => Disjoint (σ j '' collaredCube 1) (σ j' '' collaredCube 1) := by
    intro j j' hne
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have h1 := hsep j x
    have h2 := hsep j' y
    rw [hS.injective hxy] at h2
    cases j <;> cases j' <;> first | exact hne rfl | skip
    · simp only [level, Bool.false_eq_true, if_false, if_true, abs_lt] at h1 h2
      linarith [h1.2, h2.1]
    · simp only [level, Bool.false_eq_true, if_false, if_true, abs_lt] at h1 h2
      linarith [h2.2, h1.1]
  have hinj : ∀ j, Function.Injective (σ j) := fun j =>
    hS.injective.comp (injective_heightMap (h.deriv_comp_pos j))
  have hboxes : IsBoxes σ := ⟨fun j => hS.contDiff.comp (contDiff_heightMap (h.contDiff_comp j)),
    fun j => det3_comp_heightMap_pos hτd hS.det_pos ((h.contDiff_comp j).differentiable (by simp))
      (h.deriv_comp_pos j), fun j => (hinj j).injOn, fun j j' hne => (hdisj hne).mono
        (image_mono (Icc_subset_collaredCube zero_le_one))
        (image_mono (Icc_subset_collaredCube zero_le_one))⟩
  obtain ⟨S₂, hS₂, hfig⟩ := exists_cut hboxes one_pos (fun j => (hinj j).injOn) hdisj hS.isLoose
    fun j => hS.isStraightThrough hP h j
  have hr0 : (0 : ℝ) < r 0 := (h.mem 0).1
  have hr1 : r 1 < 1 := (h.mem 1).2
  obtain ⟨hlow, hupp⟩ := h.lt hP
  have hcube := h.cutCube_subset (τ := τ)
  have hstr : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∃ z ∈ (shapeFigure S).1, z.1 = S₂.strand i s ∧
      ∀ j, z.1 ∉ σ j '' (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) := fun i s hs => by
    have hz : (S₂.strand i s, (1 * outward (S₂.graph.dir i)) • deriv (S₂.strand i) s,
        (1 : ℝ) • S₂.framing i s + (0 : ℝ) • deriv (S₂.strand i) s, S₂.colouring.ribbon i) ∈
        (shapeFigure S₂).1 := ⟨i, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
    rw [hfig] at hz
    exact ⟨_, hz.1, rfl, hz.2⟩
  have hplq : ∀ c, (unitSquare.domRestrict (S₂.plaque c), Arrow.mk (S₂.colouring.coupon c)) ∈
      (shapeFigure S).2 := fun c => (congrArg Prod.snd hfig).subset ⟨c, rfl⟩
  have hopen : IsOpen (cutCube τ r) :=
    hS.isOpen_image (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo))
  -- a piece lies in the cube or misses it
  have hstrand : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, S₂.strand i s ∈ (cutCube τ r)ᶜ ↔
      S₂.strand i 0 ∈ (cutCube τ r)ᶜ := fun i s hs => by
    have hK : IsCompact (Icc (2 * δ) (1 - 2 * δ) ×ˢ (Icc (2 * δ) (1 - 2 * δ) ×ˢ
        Icc (r (m false 1)) (r (m true 0)))) :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    refine not_congr (mem_iff_mem_of_isPreconnected
      (isPreconnected_Icc.image _ (hS₂.strand_contDiff i).continuous.continuousOn) hopen
      (hK.image hS.contDiff.continuous).isClosed ?_ (mem_image_of_mem _ hs)
      (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)))
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨z, hz, hzs, hzj⟩ := hstr i s hs
    rw [← hzs]
    have hlow := hf false (zero_lt_one' ℝ)
    have hupp := hf true (zero_lt_one' ℝ)
    simp only [hm0, hm1] at hlow hupp
    constructor
    · rintro ⟨p, ⟨h1, h2, h3⟩, hpz⟩
      have hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := mem_Icc_space_iff.2 ⟨Ioo_subset_Icc_self h1,
        Ioo_subset_Icc_self h2, by linarith [h3.1], by linarith [h3.2]⟩
      obtain ⟨h1', h2'⟩ := hS.mem_Icc hP hz hp hpz.symm
      have hbad : ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, r (m j t) ≠ p.2.2 := fun j t ht he =>
        hzj j ⟨(p.1, p.2.1, t), ⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h2, ht⟩, by
          rw [← hpz]
          exact congrArg τ (Prod.ext rfl (Prod.ext rfl he))⟩
      refine ⟨p, ⟨h1', h2', ?_, ?_⟩, hpz⟩ <;> by_contra hlt <;> rw [not_le] at hlt
      · obtain ⟨t, ht, he⟩ := intermediate_value_Ioo (zero_le_one' ℝ)
          (h.contDiff_comp false).continuous.continuousOn
          (show p.2.2 ∈ Ioo (r (m false 0)) (r (m false 1)) from ⟨by rw [hm0]; exact h3.1, hlt⟩)
        exact hbad false t ht he
      · obtain ⟨t, ht, he⟩ := intermediate_value_Ioo (zero_le_one' ℝ)
          (h.contDiff_comp true).continuous.continuousOn
          (show p.2.2 ∈ Ioo (r (m true 0)) (r (m true 1)) from ⟨hlt, by rw [hm1]; exact h3.2⟩)
        exact hbad true t ht he
    · rintro ⟨p, ⟨h1, h2, h3⟩, hpz⟩
      exact ⟨p, ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩,
        by linarith [h3.1], by linarith [h3.2]⟩, hpz⟩
  have hplaque : ∀ c, ∀ q ∈ unitSquare, S₂.plaque c q ∈ (cutCube τ r)ᶜ ↔
      S₂.plaque c (0, 0) ∈ (cutCube τ r)ᶜ := fun c q hq => by
    have h0 : ((0, 0) : ℝ × ℝ) ∈ unitSquare :=
      ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
    exact not_congr ⟨fun hm => hS.square_mem_cutCube hP h (hplq c) ⟨⟨q, hq⟩, hcube hm⟩ ⟨_, h0⟩,
      fun hm => hS.square_mem_cutCube hP h (hplq c) ⟨⟨_, h0⟩, hcube hm⟩ ⟨q, hq⟩⟩
  -- the faces of the thin boxes
  have hface : ∀ p ∈ openSquare, ∀ j top, σ j (facePoint top p) ∈ (cutCube τ r)ᶜ → j = top :=
      fun p hp j top hm => by
    by_contra hne
    refine hm (hS.mem_cutCube.2 ⟨hp.1, hp.2, ?_⟩)
    have h1 := hf false (zero_lt_one' ℝ)
    have h2 := hf true (zero_lt_one' ℝ)
    have h3 := h.near false 1
    have h4 := h.near true 0
    simp only [hm0, hm1, level, Bool.false_eq_true, if_false, if_true, abs_lt] at h1 h2 h3 h4
    cases j <;> cases top <;> first | exact absurd rfl hne | skip
    · exact ⟨h1, show r (m false 1) < r 1 by linarith [h3.2]⟩
    · exact ⟨show r 0 < r (m true 0) by linarith [h4.1], h2⟩
  have hnear : ∀ (top : Bool) (p : ℝ × ℝ),
      σ top =ᶠ[𝓝 (facePoint top p)] fun x => τ (heightMap r x) := fun top p => by
    have ht : Tendsto (fun x : ℝ × ℝ × ℝ => x.2.2) (𝓝 (facePoint top p)) (𝓝 (level top)) :=
      (continuous_snd.comp continuous_snd).tendsto' _ _ rfl
    filter_upwards [ht.eventually (h.eventuallyEq top)] with x hx
    exact congrArg (fun t => τ (x.1, x.2.1, r t)) hx
  have hpts : ∀ j top : Bool, (if top then if j then B else A else if j then B else A) =
      if j then B else A := fun j top => by cases top <;> rfl
  obtain ⟨S', hS', hfig'⟩ := exists_isOuter_restrict
    (σ' := fun _ : Unit => fun x => τ (heightMap r x)) (A' := fun _ => A) (B' := fun _ => B)
    hS₂ hstrand hplaque (fun j top a ha hm => by
      rw [hpts] at ha
      obtain rfl := hface a.1 (Boundary.mem_openSquare _ a ha) j top hm
      exact ⟨(), ha, hnear j a.1⟩) (fun _ top a ha => by
      have ha' := Boundary.mem_openSquare _ a ha
      refine ⟨fun hm => ?_, top, by rwa [hpts], (hnear top a.1).self_of_nhds⟩
      obtain ⟨-, -, h1, h2⟩ := hS.mem_cutCube.1 hm
      cases top
      · exact lt_irrefl _ h1
      · exact lt_irrefl _ h2) fun _ x hx hxK hxm => by
      obtain ⟨p, hp, rfl⟩ := hxm
      obtain ⟨hp1, hp2, hp3⟩ := mem_Icc_space_iff.1 hp
      have hI : heightMap r p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
        mem_Icc_space_iff.2 ⟨hp1, hp2, Ioo_subset_Icc_self (h.mem _)⟩
      rcases hx with hx | hx <;> obtain ⟨i, s, hs, he⟩ := mem_iUnion.1 hx
      · obtain ⟨z, hz, hzs, -⟩ := hstr i s hs
        obtain ⟨h1, h2⟩ := hS.mem_Icc hP hz hI (hzs.trans he)
        have h3 : p.2.2 ∉ Ioo (0 : ℝ) 1 := fun h3 => hxK (hS.mem_cutCube.2
          ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩,
            hr h3.1, hr h3.2⟩)
        obtain ⟨j, hj⟩ : ∃ j, p.2.2 = level j := by
          rcases hp3.1.eq_or_lt with h0 | h0
          · exact ⟨false, h0.symm⟩
          · rcases hp3.2.eq_or_lt with h1 | h1
            · exact ⟨true, h1⟩
            · exact absurd ⟨h0, h1⟩ h3
        refine ⟨j, p, hp, congrArg τ (Prod.ext rfl (Prod.ext rfl ?_))⟩
        change r (m j p.2.2) = r p.2.2
        rw [hj, hlev]
      · have hm : S₂.plaque i s ∈ τ '' Icc 0 1 := he ▸ mem_image_of_mem τ hI
        have hm' : S₂.plaque i s ∈ cutCube τ r :=
          hS.square_mem_cutCube hP h (hplq i) ⟨⟨s, hs⟩, hm⟩ ⟨s, hs⟩
        exact absurd (he ▸ hm') hxK
  refine ⟨S', hS', hfig'.trans ?_⟩
  rw [hfig]
  refine Prod.ext (Set.ext fun z => ⟨fun hz => ⟨hz.1.1, hz.2⟩,
    fun hz => ⟨⟨hz.1, fun j hj => hz.2 ?_⟩, hz.2⟩⟩) rfl
  obtain ⟨x, ⟨hx1, hx2, hx3⟩, hxz⟩ := hj
  obtain ⟨h1, h2⟩ : x.1 ∈ Icc (2 * δ) (1 - 2 * δ) ∧ x.2.1 ∈ Icc (2 * δ) (1 - 2 * δ) :=
    hS.mem_Icc hP hz.1 (p := heightMap (fun t => r (m j t)) x)
      (mem_Icc_space_iff.2 ⟨hx1, hx2, Ioo_subset_Icc_self (h.mem _)⟩) hxz.symm
  rw [← hxz]
  refine hS.mem_cutCube.2 ⟨show x.1 ∈ Ioo (0 : ℝ) 1 from ⟨by linarith [h1.1], by linarith [h1.2]⟩,
    show x.2.1 ∈ Ioo (0 : ℝ) 1 from ⟨by linarith [h2.1], by linarith [h2.2]⟩,
    show r (m j x.2.2) ∈ Ioo (r 0) (r 1) from ?_⟩
  have h3 := h.near j x.2.2
  have h4 := hf j hx3.1
  have h5 := hf j hx3.2
  cases j <;> simp only [hm0, hm1, level, Bool.false_eq_true, if_false, if_true, abs_lt] at h3 h4 h5
  · exact ⟨h4, by linarith [h3.2]⟩
  · exact ⟨by linarith [h3.1], h5⟩

end Cut

end RibbonSkein

end
