/-
Stacking of ribbon diagrams is unital and associative up to isomorphism.
-/
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Lemmas.RibbonGraph.HeightProfiles
import Canon.Lemmas.RibbonGraph.Stacks

/-!
# The unit laws and the associativity of stacking

Stacking a diagram with the vertical ribbons over its bottom or over its top gives a diagram
isomorphic to it, and the two ways of stacking three diagrams give isomorphic diagrams.

In each case the two diagrams differ by a change of heights. Near its bottom and its top a
diagram consists of vertical ribbons (`RibbonGraphB.Diagram.exists_collar`), which every
increasing change of heights preserves. So the change of heights may be chosen smooth, equal to
the identity near the heights `0` and `1`, and affine where the diagrams are not vertical; then
it is realised by an isotopy (`RibbonGraphB.Diagram.isotopic_of_map_height`).

## Main results

* `RibbonGraphB.Diagram.isomorphic_of_isStack_cylinder`,
  `RibbonGraphB.Diagram.isomorphic_of_cylinder_isStack`: the unit laws.
* `RibbonGraphB.Diagram.isomorphic_of_isStack_assoc`: associativity.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Topology ContDiff

universe v u

namespace RibbonGraphB

/-! ### Moving a point with directions to another height -/

section Relevel

variable {C : Type u}

/-- A point with a tangent vector, a framing vector and a colour, moved to the height `s`, the
vertical components of its two vectors being multiplied by `d`. -/
def relevel (s d : ℝ) (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C :=
  ((z.1.1, z.1.2.1, s), (z.2.1.1, z.2.1.2.1, d * z.2.1.2.2),
    (z.2.2.1.1, z.2.2.1.2.1, d * z.2.2.1.2.2), z.2.2.2)

@[simp]
theorem relevel_height (s d : ℝ) (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    (relevel s d z).1.2.2 = s :=
  rfl

theorem relevel_relevel (s d s' d' : ℝ) (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    relevel s' d' (relevel s d z) = relevel s' (d' * d) z := by
  simp [relevel, mul_assoc]

theorem relevel_self (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    relevel z.1.2.2 1 z = z := by
  simp [relevel]

theorem relevel_eq_self {s d : ℝ} (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)
    (hs : s = z.1.2.2) (hd : d = 1) : relevel s d z = z := by
  subst hs hd
  exact relevel_self z

end Relevel

variable {C : Type u} [Category.{v} C]

/-! ### The vertical ribbons over a boundary, at all heights -/

/-- The vertical lines over the points of a boundary, coloured and framed as the points and
directed as them: the vertical ribbons of `RibbonGraphB.Boundary.cylinder`, continued to all
heights. -/
def Boundary.column (A : Boundary C) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ a ∈ A.pts, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), z.1.1 = a.1.1 ∧ z.1.2.1 = a.1.2 ∧
    z.2.1.1 = 0 ∧ z.2.1.2.1 = 0 ∧ z.2.1.2.2 = x * outward a.2.2.2 ∧
    z.2.2.1.1 = y * a.2.1.1 ∧ z.2.2.1.2.1 = y * a.2.1.2 ∧ z.2.2.2 = a.2.2.1}

theorem Boundary.mem_cylinder_iff (A : Boundary C)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ A.cylinder.1 ↔ z.1.2.2 ∈ Icc (0 : ℝ) 1 ∧ z ∈ A.column := by
  constructor
  · rintro ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
    exact ⟨ht, a, ha, x, hx, y, hy, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨ht, a, ha, x, hx, y, hy, h1, h2, h3, h4, h5, h6, h7, h8⟩
    obtain ⟨⟨p1, p2, p3⟩, ⟨v1, v2, v3⟩, ⟨n1, n2, n3⟩, c⟩ := z
    dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 ht
    subst h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨a, ha, p3, ht, x, hx, y, hy, n3, rfl⟩

omit [Category.{v} C] in
theorem Boundary.relevel_mem_column (A : Boundary C) {s d : ℝ} (hd : 0 < d)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    relevel s d z ∈ A.column ↔ z ∈ A.column := by
  have key : ∀ (s d : ℝ), 0 < d → ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C,
      z ∈ A.column → relevel s d z ∈ A.column := by
    rintro s d hd z ⟨a, ha, x, hx, y, hy, h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨a, ha, d * x, mul_pos hd hx, y, hy, h1, h2, h3, h4, ?_, h6, h7, h8⟩
    show d * z.2.1.2.2 = _
    rw [h5, mul_assoc]
  refine ⟨fun h => ?_, key s d hd z⟩
  have := key z.1.2.2 (1 / d) (by positivity) _ h
  rwa [relevel_relevel, one_div_mul_cancel hd.ne', relevel_self] at this

theorem Boundary.relevel_mem_cylinder_iff (A : Boundary C) {s d : ℝ} (hd : 0 < d)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    relevel s d z ∈ A.cylinder.1 ↔ s ∈ Icc (0 : ℝ) 1 ∧ z ∈ A.column := by
  rw [A.mem_cylinder_iff, A.relevel_mem_column hd, relevel_height]

/-! ### Images of figures under changes of heights -/

theorem Figure.map_heightMap_fst (T : Figure C) {h : ℝ → ℝ} (hh : Differentiable ℝ h) :
    (T.map (heightMap h)).1 = (fun z => relevel (h z.1.2.2) (deriv h z.1.2.2) z) '' T.1 := by
  unfold Figure.map
  refine image_congr fun z _ => ?_
  rw [fderiv_heightMap (hh _), fderiv_heightMap (hh _), heightLin_apply, heightLin_apply]
  rfl

theorem Figure.mem_map_squeeze_iff (T : Figure C) (top : Bool)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ (T.map (squeeze top)).1 ↔ relevel (2 * z.1.2.2 - level top) 2 z ∈ T.1 := by
  rw [Figure.map_squeeze]
  have key : ∀ z' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C,
      (squeeze top z'.1, squeezeL z'.2.1, squeezeL z'.2.2.1, z'.2.2.2) =
        relevel ((level top + z'.1.2.2) / 2) (1 / 2) z' := by
    intro z'
    simp only [squeezeL_apply, relevel, squeeze]
    ring_nf
  constructor
  · rintro ⟨z', hz', rfl⟩
    beta_reduce
    rw [key, relevel_relevel, relevel_height]
    rwa [relevel_eq_self z' (by ring) (by norm_num)]
  · intro hz
    refine ⟨_, hz, ?_⟩
    show (squeeze top (relevel _ 2 z).1, squeezeL (relevel _ 2 z).2.1,
      squeezeL (relevel _ 2 z).2.2.1, (relevel _ 2 z).2.2.2) = z
    rw [key, relevel_relevel, relevel_height]
    exact relevel_eq_self z (by ring) (by norm_num)

/-! ### Collars -/

variable [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B D E : Boundary C}

/-- The number `δ` is the width of a collar of the diagram `X`: at heights at most `δ` its
ribbons are the vertical ribbons over its bottom, at heights at least `1 - δ` the vertical
ribbons over its top, and its coupons lie at heights strictly between `δ` and `1 - δ`. -/
structure IsCollar (X : Diagram A B) (δ : ℝ) : Prop where
  pos : 0 < δ
  lt : δ < 1 / 2
  bot (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) {u d : ℝ} (hu : u ≤ δ) (hd : 0 < d) :
    relevel u d z ∈ X.figure.1 ↔ 0 ≤ u ∧ z ∈ A.column
  top (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) {u d : ℝ} (hu : 1 - δ ≤ u)
    (hd : 0 < d) : relevel u d z ∈ X.figure.1 ↔ u ≤ 1 ∧ z ∈ B.column
  coupon : ∀ w ∈ X.figure.2, ∀ q, (w.1 q).2.2 ∈ Ioo δ (1 - δ)

theorem IsCollar.mono {X : Diagram A B} {δ δ' : ℝ} (h : X.IsCollar δ) (hδ' : 0 < δ')
    (hle : δ' ≤ δ) : X.IsCollar δ' where
  pos := hδ'
  lt := hle.trans_lt h.lt
  bot z _ _ hu hd := h.bot z (hu.trans hle) hd
  top z _ _ hu hd := h.top z (by linarith) hd
  coupon w hw q := ⟨hle.trans_lt (h.coupon w hw q).1, (h.coupon w hw q).2.trans_le (by linarith)⟩

theorem exists_isCollar (X : Diagram A B) : ∃ δ, X.IsCollar δ := by
  obtain ⟨δ, hδ, hδ', h1, h2, h3, h4, h5⟩ := X.exists_collar
  have hfig : ∀ z ∈ X.figure.1, z.1.2.2 ∈ Icc (0 : ℝ) 1 := fun z hz =>
    (X.mem_openSquare_and_mem_Icc_of_mem_support (X.fst_mem_support_of_mem_figure hz)).2
  refine ⟨δ, hδ, hδ', fun z u d hu hd => ⟨fun h => ?_, fun h => ?_⟩,
    fun z u d hu hd => ⟨fun h => ?_, fun h => ?_⟩, h5⟩
  · have := h1 _ h hu
    rw [A.relevel_mem_cylinder_iff hd] at this
    exact ⟨this.1.1, this.2⟩
  · exact h2 _ ((A.relevel_mem_cylinder_iff hd z).2 ⟨⟨h.1, by linarith⟩, h.2⟩) hu
  · have := h3 _ h hu
    rw [B.relevel_mem_cylinder_iff hd] at this
    exact ⟨this.1.2, this.2⟩
  · exact h4 _ ((B.relevel_mem_cylinder_iff hd z).2 ⟨⟨by linarith, h.1⟩, h.2⟩) hu

/-- The heights of the ribbons of a diagram lie between `0` and `1`. -/
theorem relevel_mem_figure_height (X : Diagram A B) {u d : ℝ}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (h : relevel u d z ∈ X.figure.1) :
    u ∈ Icc (0 : ℝ) 1 :=
  (X.mem_openSquare_and_mem_Icc_of_mem_support (X.fst_mem_support_of_mem_figure h)).2

/-- The ribbons of a stack, height by height. -/
theorem IsStack.relevel_mem_iff {F : Diagram A B} {G : Diagram B D} {S : Diagram A D}
    (h : F.IsStack G S) (u d : ℝ) (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    relevel u d z ∈ S.figure.1 ↔
      relevel (2 * u) (2 * d) z ∈ F.figure.1 ∨ relevel (2 * u - 1) (2 * d) z ∈ G.figure.1 := by
  rw [h.1, mem_union, Figure.mem_map_squeeze_iff, Figure.mem_map_squeeze_iff, relevel_relevel,
    relevel_relevel, relevel_height]
  simp [level]

/-- The coupons of a stack. -/
theorem IsStack.coupons {F : Diagram A B} {G : Diagram B D} {S : Diagram A D}
    (h : F.IsStack G S) :
    S.figure.2 = (fun w => (squeeze false ∘ w.1, w.2)) '' F.figure.2 ∪
      (fun w => (squeeze true ∘ w.1, w.2)) '' G.figure.2 :=
  h.2

/-- A diagram is isotopic to a second one whose ribbons and coupons are those of the first
moved by a change of heights that is the identity near the heights `0` and `1`. -/
theorem isotopic_of_relevel {X X' : Diagram A B} {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hd : ∀ z, 0 < deriv h z) (hn0 : ∀ᶠ z in 𝓝 0, h z = z) (hn1 : ∀ᶠ z in 𝓝 1, h z = z)
    (hs : Function.Surjective h)
    (h1 : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C,
      z ∈ X.figure.1 ↔ relevel (h z.1.2.2) (deriv h z.1.2.2) z ∈ X'.figure.1)
    (h2 : X'.figure.2 = (fun w => (heightMap h ∘ w.1, w.2)) '' X.figure.2) :
    X.IsotopicB X' := by
  refine isotopic_of_map_height hh hd hn0 hn1 (Prod.ext ?_ h2)
  rw [Figure.map_heightMap_fst _ (hh.differentiable (by simp))]
  ext z'
  constructor
  · intro hz'
    obtain ⟨s, hs⟩ := hs z'.1.2.2
    have key : relevel (h s) (deriv h s) (relevel s (1 / deriv h s) z') = z' := by
      rw [relevel_relevel]
      exact relevel_eq_self z' hs (mul_one_div_cancel (hd s).ne')
    refine ⟨relevel s (1 / deriv h s) z', (h1 _).2 ?_, key⟩
    rw [relevel_height, key]
    exact hz'
  · rintro ⟨z, hz, rfl⟩
    exact (h1 z).1 hz

/-! ### The unit laws -/

/-- Stacking the vertical ribbons over its top on a diagram gives an isomorphic diagram. -/
theorem isomorphic_of_isStack_cylinder (F : Diagram A B) (E : Diagram B B) (S : Diagram A B)
    (hE : E.IsVertical) (h : F.IsStack E S) : S.Isomorphic F := by
  have hE : E.figure = B.cylinder := hE
  obtain ⟨δ, hδ⟩ := F.exists_isCollar
  have hδp := hδ.pos
  have hδl := hδ.lt
  obtain ⟨g, hg, hg', hn0, hn1, haff, hmono, hsurj, h0, h1⟩ :=
    exists_height_profile (a := 1 / 2) (b := 0) (p := δ) (q := 1 - δ) (by norm_num) hδp
      (by linarith) (by linarith) (by linarith) (by linarith)
  have hgδ : g δ = δ / 2 := by rw [(haff δ ⟨le_rfl, by linarith⟩).1]; ring
  have hgδ' : g (1 - δ) = (1 - δ) / 2 := by rw [(haff (1 - δ) ⟨by linarith, le_rfl⟩).1]; ring
  refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
    (isotopic_of_relevel hg hg' hn0 hn1 hsurj (fun z => ?_) ?_))
  · rw [h.relevel_mem_iff, hE, B.relevel_mem_cylinder_iff (mul_pos two_pos (hg' _))]
    obtain ⟨s, hs⟩ : ∃ s, s = z.1.2.2 := ⟨_, rfl⟩
    have hz : relevel s 1 z = z := relevel_eq_self z hs rfl
    rw [← hs]
    have hd : 0 < 2 * deriv g s := mul_pos two_pos (hg' s)
    have h0s : 0 ≤ g s ↔ 0 ≤ s := by have := hmono.le_iff_le (a := 0) (b := s); rwa [h0] at this
    have h1s : g s ≤ 1 ↔ s ≤ 1 := by have := hmono.le_iff_le (a := s) (b := 1); rwa [h1] at this
    rcases le_total s δ with hs₁ | hs₁
    · have hgs : g s ≤ δ / 2 := by have := hmono.monotone hs₁; linarith
      have hL : z ∈ F.figure.1 ↔ 0 ≤ s ∧ z ∈ A.column := by
        have := hδ.bot z hs₁ one_pos
        rwa [hz] at this
      rw [hδ.bot z (u := 2 * g s) (by linarith) hd, hL]
      constructor
      · rintro ⟨a, b⟩
        exact Or.inl ⟨by have := h0s.2 a; linarith, b⟩
      · rintro (⟨a, b⟩ | ⟨⟨a, -⟩, -⟩)
        · exact ⟨h0s.1 (by linarith), b⟩
        · linarith
    rcases le_total s (1 - δ) with hs₂ | hs₂
    · obtain ⟨e1, e2⟩ := haff s ⟨hs₁, hs₂⟩
      rw [relevel_eq_self z (by rw [e1, ← hs]; ring) (by rw [e2]; norm_num)]
      refine ⟨Or.inl, ?_⟩
      rintro (a | ⟨⟨a, -⟩, -⟩)
      · exact a
      · rw [e1] at a
        linarith
    · have hgs : (1 - δ) / 2 ≤ g s := by have := hmono.monotone hs₂; linarith
      have hL : z ∈ F.figure.1 ↔ s ≤ 1 ∧ z ∈ B.column := by
        have := hδ.top z hs₂ one_pos
        rwa [hz] at this
      rw [hδ.top z (u := 2 * g s) (by linarith) hd, hL]
      constructor
      · rintro ⟨a, b⟩
        rcases le_total (2 * g s) 1 with c | c
        · exact Or.inl ⟨c, b⟩
        · exact Or.inr ⟨⟨by linarith, by have := h1s.2 a; linarith⟩, b⟩
      · rintro (⟨a, b⟩ | ⟨⟨-, a⟩, b⟩)
        · exact ⟨h1s.1 (by linarith), b⟩
        · exact ⟨h1s.1 (by linarith), b⟩
  · rw [h.coupons, hE]
    show _ ∪ (fun w => _) '' (∅ : Set _) = _
    rw [image_empty, union_empty]
    refine image_congr fun w hw => Prod.ext (funext fun q => ?_) rfl
    have := hδ.coupon w hw q
    show squeeze false (w.1 q) = heightMap g (w.1 q)
    simp only [squeeze, heightMap, level]
    rw [(haff _ ⟨this.1.le, this.2.le⟩).1]
    simp
    ring

/-- Stacking a diagram on the vertical ribbons over its bottom gives an isomorphic diagram. -/
theorem isomorphic_of_cylinder_isStack (E : Diagram A A) (F : Diagram A B) (S : Diagram A B)
    (hE : E.IsVertical) (h : E.IsStack F S) : S.Isomorphic F := by
  have hE : E.figure = A.cylinder := hE
  obtain ⟨δ, hδ⟩ := F.exists_isCollar
  have hδp := hδ.pos
  have hδl := hδ.lt
  obtain ⟨g, hg, hg', hn0, hn1, haff, hmono, hsurj, h0, h1⟩ :=
    exists_height_profile (a := 1 / 2) (b := 1 / 2) (p := δ) (q := 1 - δ) (by norm_num) hδp
      (by linarith) (by linarith) (by linarith) (by linarith)
  have hgδ : g δ = (1 + δ) / 2 := by rw [(haff δ ⟨le_rfl, by linarith⟩).1]; ring
  have hgδ' : g (1 - δ) = 1 - δ / 2 := by rw [(haff (1 - δ) ⟨by linarith, le_rfl⟩).1]; ring
  refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
    (isotopic_of_relevel hg hg' hn0 hn1 hsurj (fun z => ?_) ?_))
  · rw [h.relevel_mem_iff, hE, A.relevel_mem_cylinder_iff (mul_pos two_pos (hg' _))]
    obtain ⟨s, hs⟩ : ∃ s, s = z.1.2.2 := ⟨_, rfl⟩
    have hz : relevel s 1 z = z := relevel_eq_self z hs rfl
    rw [← hs]
    have hd : 0 < 2 * deriv g s := mul_pos two_pos (hg' s)
    have h0s : 0 ≤ g s ↔ 0 ≤ s := by have := hmono.le_iff_le (a := 0) (b := s); rwa [h0] at this
    have h1s : g s ≤ 1 ↔ s ≤ 1 := by have := hmono.le_iff_le (a := s) (b := 1); rwa [h1] at this
    rcases le_total s δ with hs₁ | hs₁
    · have hgs : g s ≤ (1 + δ) / 2 := by have := hmono.monotone hs₁; linarith
      have hL : z ∈ F.figure.1 ↔ 0 ≤ s ∧ z ∈ A.column := by
        have := hδ.bot z hs₁ one_pos
        rwa [hz] at this
      rw [hδ.bot z (u := 2 * g s - 1) (by linarith) hd, hL]
      constructor
      · rintro ⟨a, b⟩
        have := h0s.2 a
        rcases le_total (2 * g s) 1 with c | c
        · exact Or.inl ⟨⟨by linarith, c⟩, b⟩
        · exact Or.inr ⟨by linarith, b⟩
      · rintro (⟨⟨a, -⟩, b⟩ | ⟨a, b⟩)
        · exact ⟨h0s.1 (by linarith), b⟩
        · exact ⟨h0s.1 (by linarith), b⟩
    rcases le_total s (1 - δ) with hs₂ | hs₂
    · obtain ⟨e1, e2⟩ := haff s ⟨hs₁, hs₂⟩
      rw [relevel_eq_self z (by rw [e1, ← hs]; ring) (by rw [e2]; norm_num)]
      refine ⟨Or.inr, ?_⟩
      rintro (⟨⟨-, a⟩, -⟩ | a)
      · rw [e1] at a
        linarith
      · exact a
    · have hgs : 1 - δ / 2 ≤ g s := by have := hmono.monotone hs₂; linarith
      have hL : z ∈ F.figure.1 ↔ s ≤ 1 ∧ z ∈ B.column := by
        have := hδ.top z hs₂ one_pos
        rwa [hz] at this
      rw [hδ.top z (u := 2 * g s - 1) (by linarith) hd, hL]
      constructor
      · rintro ⟨a, b⟩
        exact Or.inr ⟨by have := h1s.2 a; linarith, b⟩
      · rintro (⟨⟨-, a⟩, -⟩ | ⟨a, b⟩)
        · linarith
        · exact ⟨h1s.1 (by linarith), b⟩
  · rw [h.coupons, hE]
    show (fun w => _) '' (∅ : Set _) ∪ _ = _
    rw [image_empty, empty_union]
    refine image_congr fun w hw => Prod.ext (funext fun q => ?_) rfl
    have := hδ.coupon w hw q
    show squeeze true (w.1 q) = heightMap g (w.1 q)
    simp only [squeeze, heightMap, level]
    rw [(haff _ ⟨this.1.le, this.2.le⟩).1]
    simp
    ring

/-! ### Associativity -/

/-- The two ways of stacking three diagrams give isomorphic diagrams. -/
theorem isomorphic_of_isStack_assoc (F : Diagram A B) (G : Diagram B D) (H : Diagram D E)
    (S₁ : Diagram A D) (T₁ : Diagram A E) (S₂ : Diagram B E) (T₂ : Diagram A E)
    (h₁ : F.IsStack G S₁) (h₂ : S₁.IsStack H T₁) (h₃ : G.IsStack H S₂) (h₄ : F.IsStack S₂ T₂) :
    T₁.Isomorphic T₂ := by
  obtain ⟨δF, hδF⟩ := F.exists_isCollar
  obtain ⟨δG, hδG⟩ := G.exists_isCollar
  obtain ⟨δH, hδH⟩ := H.exists_isCollar
  obtain ⟨δ, hδp, hF, hG, hH⟩ : ∃ δ, 0 < δ ∧ F.IsCollar δ ∧ G.IsCollar δ ∧ H.IsCollar δ := by
    have hp : 0 < min δF (min δG δH) := lt_min hδF.pos (lt_min hδG.pos hδH.pos)
    exact ⟨_, hp, hδF.mono hp (min_le_left _ _),
      hδG.mono hp ((min_le_right _ _).trans (min_le_left _ _)),
      hδH.mono hp ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hδl := hF.lt
  obtain ⟨g, hg, hg', hn0, hn1, haff₁, haff₂, haff₃, hmono, hsurj, h0, h1⟩ :=
    exists_height_profile₃ (a₁ := 2) (b₁ := 0) (p₁ := δ / 4) (q₁ := (1 - δ) / 4)
      (a₂ := 1) (b₂ := 1 / 4) (p₂ := (1 + δ) / 4) (q₂ := (2 - δ) / 4)
      (a₃ := 1 / 2) (b₃ := 1 / 2) (p₃ := (1 + δ) / 2) (q₃ := 1 - δ / 2)
      (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
  have hg₁ : g (δ / 4) = δ / 2 := by
    rw [(haff₁ _ ⟨le_rfl, by linarith⟩).1]; ring
  have hg₂ : g ((1 - δ) / 4) = (1 - δ) / 2 := by
    rw [(haff₁ _ ⟨by linarith, le_rfl⟩).1]; ring
  have hg₃ : g ((1 + δ) / 4) = (2 + δ) / 4 := by
    rw [(haff₂ _ ⟨le_rfl, by linarith⟩).1]; ring
  have hg₄ : g ((2 - δ) / 4) = (3 - δ) / 4 := by
    rw [(haff₂ _ ⟨by linarith, le_rfl⟩).1]; ring
  have hg₅ : g ((1 + δ) / 2) = (3 + δ) / 4 := by
    rw [(haff₃ _ ⟨le_rfl, by linarith⟩).1]; ring
  have hg₆ : g (1 - δ / 2) = 1 - δ / 4 := by
    rw [(haff₃ _ ⟨by linarith, le_rfl⟩).1]; ring
  refine Relation.EqvGen.rel _ _ (isotopic_of_relevel hg hg' hn0 hn1 hsurj (fun z => ?_) ?_)
  · rw [h₄.relevel_mem_iff, h₃.relevel_mem_iff]
    obtain ⟨s, hs⟩ : ∃ s, s = z.1.2.2 := ⟨_, rfl⟩
    have hz : relevel s 1 z = z := relevel_eq_self z hs rfl
    rw [← hs]
    have hL : z ∈ T₁.figure.1 ↔ (relevel (2 * (2 * s)) (2 * (2 * 1)) z ∈ F.figure.1 ∨
        relevel (2 * (2 * s) - 1) (2 * (2 * 1)) z ∈ G.figure.1) ∨
        relevel (2 * s - 1) (2 * 1) z ∈ H.figure.1 := by
      rw [← h₁.relevel_mem_iff, ← h₂.relevel_mem_iff, hz]
    rw [hL]
    have hd : 0 < 2 * deriv g s := mul_pos two_pos (hg' s)
    have hd' : 0 < 2 * (2 * deriv g s) := mul_pos two_pos hd
    have hd1 : (0 : ℝ) < 2 * (2 * 1) := by norm_num
    have hd2 : (0 : ℝ) < 2 * 1 := by norm_num
    have h0s : 0 ≤ g s ↔ 0 ≤ s := by have := hmono.le_iff_le (a := 0) (b := s); rwa [h0] at this
    have h1s : g s ≤ 1 ↔ s ≤ 1 := by have := hmono.le_iff_le (a := s) (b := 1); rwa [h1] at this
    rcases le_total s (δ / 4) with c₁ | c₁
    · -- the collar of the bottom
      have hgs : g s ≤ δ / 2 := by have := hmono.monotone c₁; linarith
      rw [hF.bot z (u := 2 * (2 * s)) (by linarith) hd1,
        hG.bot z (u := 2 * (2 * s) - 1) (by linarith) hd1,
        hH.bot z (u := 2 * s - 1) (by linarith) hd2,
        hF.bot z (u := 2 * g s) (by linarith) hd,
        hG.bot z (u := 2 * (2 * g s - 1)) (by linarith) hd',
        hH.bot z (u := 2 * (2 * g s - 1) - 1) (by linarith) hd']
      have a1 : 0 ≤ 2 * (2 * s) ↔ 0 ≤ 2 * g s :=
        ⟨fun a => by have := h0s.2 (by linarith); linarith, fun a => by
          have := h0s.1 (by linarith); linarith⟩
      have a2 : ¬ 0 ≤ 2 * (2 * s) - 1 := by linarith
      have a3 : ¬ 0 ≤ 2 * s - 1 := by linarith
      have a4 : ¬ 0 ≤ 2 * (2 * g s - 1) := by linarith
      have a5 : ¬ 0 ≤ 2 * (2 * g s - 1) - 1 := by linarith
      generalize (z ∈ A.column) = cA
      generalize (z ∈ B.column) = cB
      generalize (z ∈ D.column) = cD
      clear * - a1 a2 a3 a4 a5
      tauto
    rcases le_total s ((1 - δ) / 4) with c₂ | c₂
    · -- the first diagram
      obtain ⟨e1, e2⟩ := haff₁ s ⟨c₁, c₂⟩
      have e : relevel (2 * g s) (2 * deriv g s) z = relevel (2 * (2 * s)) (2 * (2 * 1)) z := by
        rw [e1, e2]; congr 1 <;> ring
      rw [e, hG.bot z (u := 2 * (2 * s) - 1) (by linarith) hd1,
        hH.bot z (u := 2 * s - 1) (by linarith) hd2,
        hG.bot z (u := 2 * (2 * g s - 1)) (by linarith) hd',
        hH.bot z (u := 2 * (2 * g s - 1) - 1) (by linarith) hd']
      have a2 : ¬ 0 ≤ 2 * (2 * s) - 1 := by linarith
      have a3 : ¬ 0 ≤ 2 * s - 1 := by linarith
      have a4 : ¬ 0 ≤ 2 * (2 * g s - 1) := by linarith
      have a5 : ¬ 0 ≤ 2 * (2 * g s - 1) - 1 := by linarith
      generalize (relevel (2 * (2 * s)) (2 * (2 * 1)) z ∈ F.figure.1) = cF
      generalize (z ∈ B.column) = cB
      generalize (z ∈ D.column) = cD
      clear * - a2 a3 a4 a5
      tauto
    rcases le_total s ((1 + δ) / 4) with c₃ | c₃
    · -- the junction of the first and the second diagram
      have hgs : (1 - δ) / 2 ≤ g s := by have := hmono.monotone c₂; linarith
      have hgs' : g s ≤ (2 + δ) / 4 := by have := hmono.monotone c₃; linarith
      rw [hF.top z (u := 2 * (2 * s)) (by linarith) hd1,
        hG.bot z (u := 2 * (2 * s) - 1) (by linarith) hd1,
        hH.bot z (u := 2 * s - 1) (by linarith) hd2,
        hF.top z (u := 2 * g s) (by linarith) hd,
        hG.bot z (u := 2 * (2 * g s - 1)) (by linarith) hd',
        hH.bot z (u := 2 * (2 * g s - 1) - 1) (by linarith) hd']
      have a1 : 2 * (2 * s) ≤ 1 ∨ 0 ≤ 2 * (2 * s) - 1 := by
        rcases le_total (2 * (2 * s)) 1 with a | a
        · exact Or.inl a
        · exact Or.inr (by linarith)
      have a2 : 2 * g s ≤ 1 ∨ 0 ≤ 2 * (2 * g s - 1) := by
        rcases le_total (2 * g s) 1 with a | a
        · exact Or.inl a
        · exact Or.inr (by linarith)
      have a3 : ¬ 0 ≤ 2 * s - 1 := by linarith
      have a5 : ¬ 0 ≤ 2 * (2 * g s - 1) - 1 := by linarith
      generalize (z ∈ B.column) = cB
      generalize (z ∈ D.column) = cD
      clear * - a1 a2 a3 a5
      tauto
    rcases le_total s ((2 - δ) / 4) with c₄ | c₄
    · -- the second diagram
      obtain ⟨e1, e2⟩ := haff₂ s ⟨c₃, c₄⟩
      have e : relevel (2 * (2 * g s - 1)) (2 * (2 * deriv g s)) z =
          relevel (2 * (2 * s) - 1) (2 * (2 * 1)) z := by
        rw [e1, e2]; congr 1; ring
      rw [e, hF.top z (u := 2 * (2 * s)) (by linarith) hd1,
        hH.bot z (u := 2 * s - 1) (by linarith) hd2,
        hF.top z (u := 2 * g s) (by linarith) hd,
        hH.bot z (u := 2 * (2 * g s - 1) - 1) (by linarith) hd']
      have a1 : ¬ 2 * (2 * s) ≤ 1 := by linarith
      have a2 : ¬ 2 * g s ≤ 1 := by linarith
      have a3 : ¬ 0 ≤ 2 * s - 1 := by linarith
      have a5 : ¬ 0 ≤ 2 * (2 * g s - 1) - 1 := by linarith
      generalize (relevel (2 * (2 * s) - 1) (2 * (2 * 1)) z ∈ G.figure.1) = cG
      generalize (z ∈ B.column) = cB
      generalize (z ∈ D.column) = cD
      clear * - a1 a2 a3 a5
      tauto
    rcases le_total s ((1 + δ) / 2) with c₅ | c₅
    · -- the junction of the second and the third diagram
      have hgs : (3 - δ) / 4 ≤ g s := by have := hmono.monotone c₄; linarith
      have hgs' : g s ≤ (3 + δ) / 4 := by have := hmono.monotone c₅; linarith
      rw [hF.top z (u := 2 * (2 * s)) (by linarith) hd1,
        hG.top z (u := 2 * (2 * s) - 1) (by linarith) hd1,
        hH.bot z (u := 2 * s - 1) (by linarith) hd2,
        hF.top z (u := 2 * g s) (by linarith) hd,
        hG.top z (u := 2 * (2 * g s - 1)) (by linarith) hd',
        hH.bot z (u := 2 * (2 * g s - 1) - 1) (by linarith) hd']
      have a1 : ¬ 2 * (2 * s) ≤ 1 := by linarith
      have a2 : ¬ 2 * g s ≤ 1 := by linarith
      have a3 : 2 * (2 * s) - 1 ≤ 1 ∨ 0 ≤ 2 * s - 1 := by
        rcases le_total (2 * s) 1 with a | a
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      have a4 : 2 * (2 * g s - 1) ≤ 1 ∨ 0 ≤ 2 * (2 * g s - 1) - 1 := by
        rcases le_total (2 * (2 * g s - 1)) 1 with a | a
        · exact Or.inl a
        · exact Or.inr (by linarith)
      generalize (z ∈ B.column) = cB
      generalize (z ∈ D.column) = cD
      clear * - a1 a2 a3 a4
      tauto
    rcases le_total s (1 - δ / 2) with c₆ | c₆
    · -- the third diagram
      obtain ⟨e1, e2⟩ := haff₃ s ⟨c₅, c₆⟩
      have e : relevel (2 * (2 * g s - 1) - 1) (2 * (2 * deriv g s)) z =
          relevel (2 * s - 1) (2 * 1) z := by
        rw [e1, e2]; congr 1 <;> ring
      rw [e, hF.top z (u := 2 * (2 * s)) (by linarith) hd1,
        hG.top z (u := 2 * (2 * s) - 1) (by linarith) hd1,
        hF.top z (u := 2 * g s) (by linarith) hd,
        hG.top z (u := 2 * (2 * g s - 1)) (by linarith) hd']
      have a1 : ¬ 2 * (2 * s) ≤ 1 := by linarith
      have a2 : ¬ 2 * g s ≤ 1 := by linarith
      have a3 : ¬ 2 * (2 * s) - 1 ≤ 1 := by linarith
      have a4 : ¬ 2 * (2 * g s - 1) ≤ 1 := by linarith
      generalize (relevel (2 * s - 1) (2 * 1) z ∈ H.figure.1) = cH
      generalize (z ∈ B.column) = cB
      generalize (z ∈ D.column) = cD
      clear * - a1 a2 a3 a4
      tauto
    · -- the collar of the top
      have hgs : 1 - δ / 4 ≤ g s := by have := hmono.monotone c₆; linarith
      rw [hF.top z (u := 2 * (2 * s)) (by linarith) hd1,
        hG.top z (u := 2 * (2 * s) - 1) (by linarith) hd1,
        hH.top z (u := 2 * s - 1) (by linarith) hd2,
        hF.top z (u := 2 * g s) (by linarith) hd,
        hG.top z (u := 2 * (2 * g s - 1)) (by linarith) hd',
        hH.top z (u := 2 * (2 * g s - 1) - 1) (by linarith) hd']
      have a1 : ¬ 2 * (2 * s) ≤ 1 := by linarith
      have a2 : ¬ 2 * g s ≤ 1 := by linarith
      have a3 : ¬ 2 * (2 * s) - 1 ≤ 1 := by linarith
      have a4 : ¬ 2 * (2 * g s - 1) ≤ 1 := by linarith
      have a5 : 2 * s - 1 ≤ 1 ↔ 2 * (2 * g s - 1) - 1 ≤ 1 :=
        ⟨fun a => by have := h1s.2 (by linarith); linarith, fun a => by
          have := h1s.1 (by linarith); linarith⟩
      generalize (z ∈ B.column) = cB
      generalize (z ∈ D.column) = cD
      generalize (z ∈ E.column) = cE
      clear * - a1 a2 a3 a4 a5
      tauto
  · rw [h₄.coupons, h₃.coupons, h₂.coupons, h₁.coupons]
    simp only [image_union, image_image, union_assoc]
    refine congr_arg₂ _ (image_congr fun w hw => Prod.ext (funext fun q => ?_) rfl)
      (congr_arg₂ _ (image_congr fun w hw => Prod.ext (funext fun q => ?_) rfl)
        (image_congr fun w hw => Prod.ext (funext fun q => ?_) rfl))
    · have := hF.coupon w hw q
      show squeeze false (w.1 q) = heightMap g (squeeze false (squeeze false (w.1 q)))
      simp only [squeeze, heightMap, level]
      rw [(haff₁ _ ⟨by simp; linarith [this.1], by simp; linarith [this.2]⟩).1]
      simp
      ring
    · have := hG.coupon w hw q
      show squeeze true (squeeze false (w.1 q)) = heightMap g (squeeze false (squeeze true (w.1 q)))
      simp only [squeeze, heightMap, level]
      rw [(haff₂ _ ⟨by simp; linarith [this.1], by simp; linarith [this.2]⟩).1]
      simp
      ring
    · have := hH.coupon w hw q
      show squeeze true (squeeze true (w.1 q)) = heightMap g (squeeze true (w.1 q))
      simp only [squeeze, heightMap, level]
      rw [(haff₃ _ ⟨by simp; linarith [this.1], by simp; linarith [this.2]⟩).1]
      simp
      ring

end Diagram

end RibbonGraphB
