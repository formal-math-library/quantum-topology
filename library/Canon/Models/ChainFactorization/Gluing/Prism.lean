/-
Cylinders glued along their ends: the standard collared gluings.
-/
import Canon.BlobComplex.CollaredGluing
import Canon.Lemmas.BlobComplex.CircleGluing
import Canon.Lemmas.ChainFactorization.Gluing.IntervalGluing
import Canon.Lemmas.ChainFactorization.Gluing.Square
import Canon.Lemmas.ChainFactorization.Gluing.SumStages

/-!
# Prisms

An end of a cylinder on a closed manifold, and a side of a square, are parts of the boundary of
codimension zero.  Two cylinders on `Y` with a cylinder between them form a collared gluing, and
two cylinders attached at their ends a manifold glued along `Y`.
-/

open Set Topology

noncomputable section

namespace BlobComplex.PrismModel

variable {k : ℕ} {s t : ℝ}

/-- An end of a cylinder on a closed manifold; the rest of the boundary is the other end. -/
def endPart (Y : Manifold k) (hY : Y.rim = ∅) (h : s < t) (e o : Icc s t)
    (he : (e : ℝ) = s ∨ (e : ℝ) = t) (ho : (o : ℝ) = s ∨ (o : ℝ) = t) (hne : (e : ℝ) ≠ o) :
    BoundaryPart (Y.cylinder h) Y where
  incl := Y.endIncl h e he
  incl_injective _ _ hab := congrArg (fun x : (Y.cylinder h).boundary => x.1.1) hab
  rest := Y
  restIncl := Y.endIncl h o ho
  restIncl_injective _ _ hab := congrArg (fun x : (Y.cylinder h).boundary => x.1.1) hab
  mem_range_or := by
    rintro ⟨⟨y, x⟩, hx⟩
    by_cases hxe : (x : ℝ) = e
    · exact Or.inl ⟨y, Subtype.ext (Prod.ext rfl (Subtype.ext hxe.symm))⟩
    rcases (Y.mem_boundarySet_cylinder h _).1 hx with hy | hx'
    · exact absurd (show y ∈ Y.rim from hy) (by simp [hY])
    refine Or.inr ⟨y, Subtype.ext (Prod.ext rfl (Subtype.ext ?_))⟩
    show (o : ℝ) = x
    rcases he with he | he <;> rcases ho with ho | ho <;> rcases hx' with hx' | hx' <;>
      first
      | exact ho.trans hx'.symm
      | exact absurd (he.trans ho.symm) hne
      | exact absurd (hx'.trans he.symm) hxe
  incl_mem_range_restIncl_iff y := by
    simp only [hY, mem_empty_iff_false, iff_false]
    rintro ⟨a, ha⟩
    exact hne (congrArg (fun x : (Y.cylinder h).boundary => (x.1.2 : ℝ)) ha).symm
  restIncl_mem_range_incl_iff y := by
    simp only [hY, mem_empty_iff_false, iff_false]
    rintro ⟨a, ha⟩
    exact hne (congrArg (fun x : (Y.cylinder h).boundary => (x.1.2 : ℝ)) ha)

/-- A side of the square `[0, 1] × [s, t]` at the level `e`; the rest of the boundary is the
other three sides. -/
def squarePart (h : s < t) (e o : Icc s t) (he : (e : ℝ) = s ∨ (e : ℝ) = t)
    (ho : (o : ℝ) = s ∨ (o : ℝ) = t) (hne : (e : ℝ) ≠ o) :
    BoundaryPart (ManifoldSanity.interval.cylinder h) ManifoldSanity.interval where
  incl := ManifoldSanity.interval.endIncl h e he
  incl_injective _ _ hab :=
    congrArg (fun x : (ManifoldSanity.interval.cylinder h).boundary => x.1.1) hab
  rest := ManifoldSanity.interval
  restIncl := sidesIncl h e o ho
  restIncl_injective := sidesIncl_injective h e o ho hne
  mem_range_or := mem_range_or_square h e o he ho hne
  incl_mem_range_restIncl_iff v :=
    ⟨fun ⟨u, hu⟩ => (mem_rim_interval v).2 ((sidesIncl_eq_endIncl_iff h e o he ho hne u v).1 hu).2,
      fun hv => ⟨v, (sidesIncl_eq_endIncl_iff h e o he ho hne v v).2
        ⟨rfl, (mem_rim_interval v).1 hv⟩⟩⟩
  restIncl_mem_range_incl_iff u :=
    ⟨fun ⟨v, hv⟩ => by
      obtain ⟨rfl, h'⟩ := (sidesIncl_eq_endIncl_iff h e o he ho hne u v).1 hv.symm
      exact (mem_rim_interval u).2 h',
      fun hu => ⟨u, ((sidesIncl_eq_endIncl_iff h e o he ho hne u u).2
        ⟨rfl, (mem_rim_interval u).1 hu⟩).symm⟩⟩

section Prism

variable {Y : Manifold k}

/-- The lower cylinder of the standard prism. -/
abbrev below (Y : Manifold k) : Manifold (k + 1) := Y.cylinder (show (-1 : ℝ) < 0 by norm_num)

/-- The upper cylinder of the standard prism. -/
abbrev above (Y : Manifold k) : Manifold (k + 1) := Y.cylinder (one_lt_two (α := ℝ))

/-- A cylinder inside `Y × [-1, 2]`. -/
abbrev incls (Y : Manifold k) {a b : ℝ} (h : a < b) (ha : -1 ≤ a) (hb : b ≤ 2) :
    C(Y.cylinder h, Y.cylinder (show (-1 : ℝ) < 2 by norm_num)) :=
  Y.cylinderInclusion h _ ha hb

theorem incls_injective (Y : Manifold k) {a b : ℝ} (h : a < b) (ha : -1 ≤ a) (hb : b ≤ 2) :
    Function.Injective (incls Y h ha hb) := fun _ _ he =>
  Prod.ext (congrArg Prod.fst he :)
    (Subtype.ext (congrArg (fun q : Y × Icc (-1 : ℝ) 2 => (q.2 : ℝ)) he :))

variable {p : BoundaryPart (below Y) Y} {p' : BoundaryPart (above Y) Y}

/-- The collared gluing `Y × [-1, 2]` of `Y × [-1, 0]` and `Y × [1, 2]`. -/
def collared (hp : ∀ y, (p.incl y).1.1 = y ∧ ((p.incl y).1.2 : ℝ) = 0)
    (hp' : ∀ y, (p'.incl y).1.1 = y ∧ ((p'.incl y).1.2 : ℝ) = 1) : CollaredGluing p p' where
  total := Y.cylinder (show (-1 : ℝ) < 2 by norm_num)
  left := incls Y (show (-1 : ℝ) < 0 by norm_num) le_rfl (by norm_num)
  collar := incls Y (zero_lt_one' ℝ) (by norm_num) (by norm_num)
  right := incls Y (one_lt_two (α := ℝ)) (by norm_num) le_rfl
  left_injective := incls_injective Y _ _ _
  collar_injective := incls_injective Y _ _ _
  right_injective := incls_injective Y _ _ _
  mem_range_or := by
    rintro ⟨y, x, hx⟩
    rcases le_or_gt x 0 with h | h
    · exact Or.inl ⟨(y, ⟨x, hx.1, h⟩), rfl⟩
    rcases le_or_gt x 1 with h' | h'
    · exact Or.inr (Or.inl ⟨(y, ⟨x, h.le, h'⟩), rfl⟩)
    · exact Or.inr (Or.inr ⟨(y, ⟨x, h'.le, hx.2⟩), rfl⟩)
  left_eq_collar_iff m q := by
    constructor
    · intro he
      have h₁ : m.1 = q.1 := congrArg Prod.fst he
      have h₂ : (m.2 : ℝ) = q.2 := congrArg (fun q : Y × Icc (-1 : ℝ) 2 => (q.2 : ℝ)) he
      have hq : (q.2 : ℝ) = 0 := le_antisymm (h₂ ▸ m.2.2.2) q.2.2.1
      exact ⟨Prod.ext ((hp _).1.trans h₁.symm) (Subtype.ext ((hp _).2.trans (h₂.trans hq).symm)),
        hq⟩
    · rintro ⟨rfl, hq⟩
      exact Prod.ext (hp _).1 (Subtype.ext ((hp _).2.trans hq.symm))
  right_eq_collar_iff m q := by
    constructor
    · intro he
      have h₁ : m.1 = q.1 := congrArg Prod.fst he
      have h₂ : (m.2 : ℝ) = q.2 := congrArg (fun q : Y × Icc (-1 : ℝ) 2 => (q.2 : ℝ)) he
      have hq : (q.2 : ℝ) = 1 := le_antisymm q.2.2.2 (h₂ ▸ m.2.2.1)
      exact ⟨Prod.ext ((hp' _).1.trans h₁.symm) (Subtype.ext ((hp' _).2.trans (h₂.trans hq).symm)),
        hq⟩
    · rintro ⟨rfl, hq⟩
      exact Prod.ext (hp' _).1 (Subtype.ext ((hp' _).2.trans hq.symm))
  left_ne_right m m' he := by
    have h₂ : (m.2 : ℝ) = m'.2 := congrArg (fun q : Y × Icc (-1 : ℝ) 2 => (q.2 : ℝ)) he
    linarith [m.2.2.2, m'.2.2.1]
  boundarySet_eq := by
    ext ⟨y, x, hx⟩
    refine (Y.mem_boundarySet_cylinder _ _).trans ?_
    constructor
    · intro hb
      rcases le_or_gt x 0 with h | h
      · have hm : ((y, ⟨x, hx.1, h⟩) : below Y) ∈ (below Y).boundarySet :=
          (Y.mem_boundarySet_cylinder _ _).2 (hb.imp id fun h' => h'.imp id
            fun h' => by linarith [show x = 2 from h'])
        rcases p.mem_range_or ⟨_, hm⟩ with ⟨z, hz⟩ | ⟨a, ha⟩
        · have h₀ : x = 0 := (congrArg (fun w : (below Y).boundary => (w.1.2 : ℝ)) hz).symm.trans
            (hp z).2
          have h₁ : z = y := (hp z).1.symm.trans
            (congrArg (fun w : (below Y).boundary => w.1.1) hz)
          rcases hb with hy | hb
          · obtain ⟨a, ha⟩ := (p.incl_mem_range_restIncl_iff z).2 (h₁ ▸ hy)
            exact Or.inl (Or.inl ⟨a, congrArg (incls Y (show (-1 : ℝ) < 0 by norm_num) le_rfl (by norm_num))
              (congrArg Subtype.val (ha.trans hz))⟩)
          · rcases hb with hb | hb <;> linarith [show x = _ from hb]
        · exact Or.inl (Or.inl ⟨a, congrArg (incls Y (show (-1 : ℝ) < 0 by norm_num) le_rfl (by norm_num))
            (congrArg Subtype.val ha)⟩)
      rcases le_or_gt x 1 with h' | h'
      · refine Or.inr ⟨(y, ⟨x, h.le, h'⟩), ?_, rfl⟩
        exact hb.resolve_right fun hb => by rcases hb with hb | hb <;> linarith [show x = _ from hb]
      · have hm : ((y, ⟨x, h'.le, hx.2⟩) : above Y) ∈ (above Y).boundarySet :=
          (Y.mem_boundarySet_cylinder _ _).2 (hb.imp id fun hb => Or.inr (by
            rcases hb with hb | hb
            · linarith [show x = -1 from hb]
            · exact hb))
        rcases p'.mem_range_or ⟨_, hm⟩ with ⟨z, hz⟩ | ⟨a, ha⟩
        · have := (congrArg (fun w : (above Y).boundary => (w.1.2 : ℝ)) hz).symm.trans (hp' z).2
          linarith [show x = 1 from this]
        · exact Or.inl (Or.inr ⟨a, congrArg (incls Y (one_lt_two (α := ℝ)) (by norm_num) le_rfl)
            (congrArg Subtype.val ha)⟩)
    · rintro ((⟨a, ha⟩ | ⟨a, ha⟩) | ⟨q, hq, hq'⟩)
      · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 ha
        replace h₁ : (p.restIncl a).1.1 = y := h₁
        have h₂ : ((p.restIncl a).1.2 : ℝ) = x := congrArg Subtype.val h₂
        rcases (Y.mem_boundarySet_cylinder _ _).1 (p.restIncl a).2 with hy | hy | hy
        · exact Or.inl (show y ∈ Y.rim from h₁ ▸ hy)
        · exact Or.inr (Or.inl (h₂.symm.trans hy))
        · have hz : p.incl (p.restIncl a).1.1 = p.restIncl a :=
            Subtype.ext (Prod.ext (hp _).1 (Subtype.ext ((hp _).2.trans hy.symm)))
          exact Or.inl (show y ∈ Y.rim from
            h₁ ▸ (p.incl_mem_range_restIncl_iff _).1 ⟨a, hz.symm⟩)
      · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 ha
        replace h₁ : (p'.restIncl a).1.1 = y := h₁
        have h₂ : ((p'.restIncl a).1.2 : ℝ) = x := congrArg Subtype.val h₂
        rcases (Y.mem_boundarySet_cylinder _ _).1 (p'.restIncl a).2 with hy | hy | hy
        · exact Or.inl (show y ∈ Y.rim from h₁ ▸ hy)
        · have hz : p'.incl (p'.restIncl a).1.1 = p'.restIncl a :=
            Subtype.ext (Prod.ext (hp' _).1 (Subtype.ext ((hp' _).2.trans hy.symm)))
          exact Or.inl (show y ∈ Y.rim from
            h₁ ▸ (p'.incl_mem_range_restIncl_iff _).1 ⟨a, hz.symm⟩)
        · exact Or.inr (Or.inr (h₂.symm.trans hy))
      · exact Or.inl (show y ∈ Y.rim from (show q.1 = y from congrArg Prod.fst hq') ▸ hq)

/-- The upper cylinder moved down by one. -/
def shiftDown (Y : Manifold k) : above Y ≃ₜ Y.cylinder (zero_lt_one' ℝ) :=
  Manifold.homeoOfBijective (fun q => (q.1, ⟨(q.2 : ℝ) - 1, by linarith [q.2.2.1],
      by linarith [q.2.2.2]⟩))
    (continuous_fst.prodMk (Continuous.subtype_mk
      ((continuous_subtype_val.comp continuous_snd).sub continuous_const) _))
    ⟨fun a b he => Prod.ext (congrArg Prod.fst he :) (Subtype.ext (sub_left_inj.1
        (congrArg (fun q : Y × Icc (0 : ℝ) 1 => (q.2 : ℝ)) he :))),
      fun q => ⟨(q.1, ⟨(q.2 : ℝ) + 1, by linarith [q.2.2.1], by linarith [q.2.2.2]⟩),
        Prod.ext rfl (Subtype.ext (add_sub_cancel_right _ _))⟩⟩

/-- The manifold `Y × [-1, 1]` glued from `Y × [-1, 0]` and `Y × [1, 2]` along `Y`. -/
def glued (hp : ∀ y, (p.incl y).1.1 = y ∧ ((p.incl y).1.2 : ℝ) = 0)
    (hp' : ∀ y, (p'.incl y).1.1 = y ∧ ((p'.incl y).1.2 : ℝ) = 1) : p.GluedAlong p' where
  total := Y.cylinder ((show (-1 : ℝ) < 0 by norm_num).trans (zero_lt_one' ℝ))
  gluing := (Y.cylinderGlue (show (-1 : ℝ) < 0 by norm_num) (zero_lt_one' ℝ)).precomp
    (Manifold.sumMap (Homeomorph.refl (below Y)) (shiftDown Y))
  seamEquiv := Homeomorph.refl Y
  fst_eq y := (Manifold.sumMap (Homeomorph.refl (below Y)) (shiftDown Y)).symm_apply_eq.2
    (congrArg Sum.inl (Prod.ext (hp y).1.symm (Subtype.ext (hp y).2.symm)))
  snd_eq y := (Manifold.sumMap (Homeomorph.refl (below Y)) (shiftDown Y)).symm_apply_eq.2
    (congrArg Sum.inr (Prod.ext (hp' y).1.symm (Subtype.ext
      (by show (0 : ℝ) = (p'.incl y).1.2 - 1; rw [(hp' y).2, sub_self]))))

end Prism

/-- The level `0` of the lower and `1` of the upper cylinder, as parts for a closed `Y`. -/
def lowerEnd (Y : Manifold k) (hY : Y.rim = ∅) : BoundaryPart (below Y) Y :=
  endPart Y hY _ ⟨0, by norm_num⟩ ⟨-1, by norm_num⟩ (Or.inr rfl) (Or.inl rfl) (by norm_num)

/-- The level `1` of the upper cylinder. -/
def upperEnd (Y : Manifold k) (hY : Y.rim = ∅) : BoundaryPart (above Y) Y :=
  endPart Y hY _ ⟨1, by norm_num⟩ ⟨2, by norm_num⟩ (Or.inl rfl) (Or.inr rfl) (by norm_num)

/-- The upper side of the square `[0, 1] × [-1, 0]`. -/
def squareTop : BoundaryPart (below ManifoldSanity.interval) ManifoldSanity.interval :=
  squarePart _ ⟨0, by norm_num⟩ ⟨-1, by norm_num⟩ (Or.inr rfl) (Or.inl rfl) (by norm_num)

/-- The lower side of the square `[0, 1] × [1, 2]`. -/
def squareBottom : BoundaryPart (above ManifoldSanity.interval) ManifoldSanity.interval :=
  squarePart _ ⟨1, by norm_num⟩ ⟨2, by norm_num⟩ (Or.inl rfl) (Or.inr rfl) (by norm_num)

end BlobComplex.PrismModel

end
