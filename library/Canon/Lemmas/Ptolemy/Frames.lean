/-
The holonomy of frames on the tetrahedra of an ordered gluing.
-/
import Canon.Lemmas.Ptolemy.IdealPoints
import Canon.Lemmas.Topology.CechHolonomyPath
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Holonomy of frames

Let a group act on a set and give each vertex of each tetrahedron of an ordered gluing an element
of the set, so that the three elements on two paired faces differ by a group element and two
elements of one tetrahedron have trivial common stabiliser. A point of the complement of the
vertices then determines the change of frame between any two of its representatives, and the
frames have a holonomy along paths. Paths that stay near the vertices fix the element there.

Route: no cycle condition round an edge is needed: the relabelling between two representatives of
one point is increasing on the nonzero coordinates, hence unique, and so is the change of frame.

## Main results

* `TetrahedralGluing.FrameSystem.primitives`: the local primitives.
* `TetrahedralGluing.FrameSystem.hol_eq_of_lift`: holonomy of a path that lifts to tetrahedra.
* `TetrahedralGluing.FrameSystem.hol_smul_corner`: paths near vertices fix the corner element.
-/

noncomputable section

open Set Topology
open scoped unitInterval

universe v

namespace TetrahedralGluing

variable {τ : Type v} (g : TetrahedralGluing τ)

/-- Elements attached to the vertices of the tetrahedra, matched across faces by the group, with
trivial common stabilisers on the edges. -/
structure FrameSystem (G Q : Type*) [Group G] [MulAction G Q] where
  /-- The element at a vertex of a tetrahedron. -/
  frame : τ → Fin 4 → Q
  /-- The gluing is ordered. -/
  isOrdered : g.IsOrdered
  /-- Paired faces differ by a group element. -/
  exists_match : ∀ f : τ × Fin 4, ∃ h : G, ∀ i, i ≠ f.2 →
    h • frame (g.partner f).1 (g.vertexMap f i) = frame f.1 i
  /-- Two vertices of a tetrahedron have trivial common stabiliser. -/
  free : ∀ (t : τ) (i j : Fin 4), i < j →
    ∀ h : G, h • frame t i = frame t i → h • frame t j = frame t j → h = 1

namespace FrameSystem

variable {g} {G Q : Type*} [Group G] [MulAction G Q] (F : g.FrameSystem G Q)

/-- The element `h` carries the frame at `z'` to that at `z` on the common support. -/
def Match (z z' : IdealPoint τ) (h : G) : Prop :=
  ∃ φ, Carries φ z.coord z'.coord ∧
    ∀ i, z.coord i ≠ 0 → h • F.frame z'.1.1 (φ i) = F.frame z.1.1 i

variable {F}

lemma Match.refl (z : IdealPoint τ) : F.Match z z 1 :=
  ⟨1, Carries.refl _, fun _ _ => one_smul _ _⟩

lemma Match.symm {z z' : IdealPoint τ} {h : G} (hm : F.Match z z' h) : F.Match z' z h⁻¹ := by
  obtain ⟨φ, hφ, hh⟩ := hm
  refine ⟨φ⁻¹, hφ.symm, fun i hi => ?_⟩
  rw [inv_smul_eq_iff, ← hh _ (by rwa [hφ.symm.1]), Equiv.Perm.coe_inv, Equiv.apply_symm_apply]

lemma Match.trans {z z' z'' : IdealPoint τ} {h k : G} (hm : F.Match z z' h)
    (hm' : F.Match z' z'' k) : F.Match z z'' (h * k) := by
  obtain ⟨φ, hφ, hh⟩ := hm
  obtain ⟨ψ, hψ, hk⟩ := hm'
  refine ⟨ψ * φ, hφ.trans hψ, fun i hi => ?_⟩
  rw [mul_smul, Equiv.Perm.mul_apply, hk _ (by rwa [hφ.1]), hh i hi]

lemma Match.unique {z z' : IdealPoint τ} {h k : G} (hm : F.Match z z' h) (hm' : F.Match z z' k) :
    h = k := by
  obtain ⟨φ, hφ, hh⟩ := hm
  obtain ⟨ψ, hψ, hk⟩ := hm'
  obtain ⟨i, j, hij, hi, hj⟩ := z.exists_two
  have key : ∀ l, z.coord l ≠ 0 →
      (k⁻¹ * h) • F.frame z'.1.1 (φ l) = F.frame z'.1.1 (φ l) := fun l hl => by
    rw [mul_smul, inv_smul_eq_iff, hh l hl, ← hk l hl, hψ.unique hφ hl]
  exact (inv_mul_eq_one.1 (F.free _ (φ i) (φ j) (hφ.2 i j hi hj hij) _ (key i hi) (key j hj))).symm

lemma Match.carries {z z' : IdealPoint τ} {h : G} (hm : F.Match z z' h) :
    ∃ φ, Carries φ z.coord z'.coord :=
  ⟨hm.choose, hm.choose_spec.1⟩

variable (F)

lemma glued_symm {z z' : IdealPoint τ} (h : g.Glued z.1 z'.1) : g.Glued z'.1 z.1 := by
  obtain ⟨a, ha, ht, hc⟩ := h
  have e : (z'.1.1, g.vertexMap (z.1.1, a) a) = g.partner (z.1.1, a) :=
    Prod.ext ht.symm (g.vertexMap_self _)
  refine ⟨g.vertexMap (z.1.1, a) a, (hc a).trans ha, ?_, fun c => ?_⟩
  · rw [e, g.partner_partner]
  · rw [e, g.vertexMap_partner, Equiv.Perm.coe_inv]
    refine ((hc _).symm.trans ?_)
    rw [Equiv.apply_symm_apply]

include F

lemma exists_close_of_glued {z z' x : IdealPoint τ} {δ : ℝ} (h : g.Glued z.1 z'.1)
    (hgap : Gap δ x.coord) (hx : Close δ z x) :
    ∃ x' m, g.idealMk x' = g.idealMk x ∧ Gap δ x'.coord ∧ Close δ z' x' ∧ F.Match z z' m ∧
      F.Match x x' m := by
  obtain ⟨a, ha, ht, hc⟩ := h
  have hxa : x.coord a = 0 := by_contra fun hne => Close.ne_zero hgap hx hne ha
  obtain ⟨m, hm⟩ := F.exists_match (z.1.1, a)
  set pm := g.vertexMap (z.1.1, a) with hpm
  let x' : IdealPoint τ := ⟨⟨z'.1.1, ⟨fun i => x.coord (pm.symm i), fun i => x.1.2.2.1 _,
    (Equiv.sum_comp pm.symm x.coord).trans x.1.2.2.2⟩⟩, fun i => x.2 _⟩
  have hc' : ∀ c, x'.coord (pm c) = x.coord c := fun c => congrArg x.coord (pm.symm_apply_apply c)
  have hcar : Carries pm x.coord x'.coord := by
    have := g.carries_of_glued F.isOrdered (z := x) (z' := x') (a := a) hxa
    rw [← hx.1] at this
    exact this hc'
  refine ⟨x', m, ?_, hgap.carries hcar, ⟨rfl, fun i => ?_⟩, ⟨pm, ?_, fun i hi => ?_⟩,
    ⟨pm, hcar, fun i hi => ?_⟩⟩
  · refine (Subtype.ext (Quot.sound ⟨a, hxa, ?_, ?_⟩)).symm
    · show (g.partner (x.1.1, a)).1 = z'.1.1
      rw [← hx.1, ht]
    · show ∀ c, x'.coord (g.vertexMap (x.1.1, a) c) = x.coord c
      rw [← hx.1]
      exact hc'
  · rw [← pm.apply_symm_apply i, hc' _]
    show |(z'.1.2 : Fin 4 → ℝ) (pm (pm.symm i)) - x.coord (pm.symm i)| < δ
    rw [hc]
    exact hx.2 _
  · exact g.carries_of_glued F.isOrdered ha hc
  · rw [← ht]; exact hm i fun e => hi (by rw [e]; exact ha)
  · rw [← hx.1]
    show m • F.frame z'.1.1 (pm i) = _
    rw [← ht]; exact hm i fun e => hi (by rw [e]; exact hxa)

/-- Identified points have matching neighbours and a common change of frame. -/
lemma exists_close {z z' x : IdealPoint τ} {δ : ℝ} (h : g.idealMk z = g.idealMk z')
    (hgap : Gap δ x.coord) (hx : Close δ z x) :
    ∃ x' m, g.idealMk x' = g.idealMk x ∧ Gap δ x'.coord ∧ Close δ z' x' ∧ F.Match z z' m ∧
      F.Match x x' m := by
  let R : IdealPoint τ → IdealPoint τ → Prop := fun z z' =>
    ∀ (x : IdealPoint τ) (δ : ℝ), Gap δ x.coord → Close δ z x →
      ∃ x' m, g.idealMk x' = g.idealMk x ∧ Gap δ x'.coord ∧ Close δ z' x' ∧ F.Match z z' m ∧
        F.Match x x' m
  refine (g.idealMk_induction (R := fun a b => R a b ∧ R b a) (fun a => ?_) (fun a b hab => hab.symm)
    (fun a b c hab hbc => ?_) (fun a b hab => ?_) h).1 x δ hgap hx
  · have : R a a := fun x δ hgap hx => ⟨x, 1, rfl, hgap, hx, Match.refl a, Match.refl x⟩
    exact ⟨this, this⟩
  · have : ∀ {a b c}, R a b → R b c → R a c := fun h₁ h₂ x δ hgap hx => by
      obtain ⟨x', m, e, hg', hx', hm, hmx⟩ := h₁ x δ hgap hx
      obtain ⟨x'', m', e', hg'', hx'', hm', hmx'⟩ := h₂ x' δ hg' hx'
      exact ⟨x'', m * m', e'.trans e, hg'', hx'', hm.trans hm', hmx.trans hmx'⟩
    exact ⟨this hab.1 hbc.1, this hbc.2 hab.2⟩
  · exact ⟨fun x δ hgap hx => F.exists_close_of_glued hab hgap hx,
      fun x δ hgap hx => F.exists_close_of_glued (glued_symm hab) hgap hx⟩

lemma exists_match_of_eq {z z' : IdealPoint τ} (h : g.idealMk z = g.idealMk z') :
    ∃ m, F.Match z z' m := by
  obtain ⟨δ, hδ⟩ := exists_gap z.coord
  obtain ⟨_, m, -, -, -, hm, -⟩ := F.exists_close h hδ (close_self hδ.1 z)
  exact ⟨m, hm⟩

/-- Two representatives of one point close to one point are equal. -/
lemma eq_of_close {δ : ℝ} {x x' y : IdealPoint τ} (hgap : Gap δ x.coord)
    (h : g.idealMk x = g.idealMk x') (hx : Close δ y x) (hx' : Close δ y x') : x = x' := by
  obtain ⟨m, hm⟩ := F.exists_match_of_eq h
  obtain ⟨φ, hφ⟩ := hm.carries
  refine IdealPoint.ext (hx.1.symm.trans hx'.1) (funext fun k => by_contra fun hne => ?_)
  have e : x'.coord k = x.coord (φ.symm k) := by rw [← hφ.1, φ.apply_symm_apply]
  have h1 := hgap.2.2.1 k (φ.symm k) (e ▸ hne)
  rw [← e] at h1
  have h2 := abs_sub_le (x.coord k) (y.coord k) (x'.coord k)
  rw [abs_sub_comm (x.coord k) (y.coord k)] at h2
  linarith [hx.2 k, hx'.2 k]

/-- A chosen representative of a point. -/
def chosenRep (p : ↥(g.idealVerticesᶜ)) : IdealPoint τ :=
  (g.idealMk_surjective p).choose

/-- The frame at a representative, read in that at the chosen representative. -/
def change (z : IdealPoint τ) : G :=
  (F.exists_match_of_eq
    (z := chosenRep (g.idealMk z)) (z' := z) (g.idealMk_surjective _).choose_spec).choose

lemma change_eq {z z' : IdealPoint τ} (h : g.idealMk z = g.idealMk z') {m : G}
    (hm : F.Match z z' m) : F.change z' = F.change z * m := by
  have hz : F.Match (chosenRep (g.idealMk z)) z (F.change z) :=
    (F.exists_match_of_eq (g.idealMk_surjective (g.idealMk z)).choose_spec).choose_spec
  have hz' : F.Match (chosenRep (g.idealMk z')) z' (F.change z') :=
    (F.exists_match_of_eq (g.idealMk_surjective (g.idealMk z')).choose_spec).choose_spec
  rw [← h] at hz'
  exact hz'.unique (hz.trans hm)

/-- The points with a representative within `δ` of a representative of the point of `x`. -/
def nearSet (δ : ℝ) (x : IdealPoint τ) : Set ↥(g.idealVerticesᶜ) :=
  {p | ∃ y x', g.idealMk y = p ∧ g.idealMk x' = g.idealMk x ∧ Close δ y x'}

lemma gap_of_eq {δ : ℝ} {x x' : IdealPoint τ} (hgap : Gap δ x.coord)
    (h : g.idealMk x' = g.idealMk x) : Gap δ x'.coord := by
  obtain ⟨m, hm⟩ := F.exists_match_of_eq h.symm
  exact hgap.carries hm.carries.choose_spec

/-- Every representative of a point near `x` is close to a representative of `x`. -/
lemma exists_close_rep {δ : ℝ} {x : IdealPoint τ} (hgap : Gap δ x.coord) {z : IdealPoint τ}
    (h : g.idealMk z ∈ nearSet δ x) : ∃ x', g.idealMk x' = g.idealMk x ∧ Close δ z x' := by
  obtain ⟨y, x', hy, hx', hc⟩ := h
  obtain ⟨x'', -, e, -, hc'', -, -⟩ := F.exists_close hy (F.gap_of_eq hgap hx') hc
  exact ⟨x'', e.trans hx', hc''⟩

lemma isOpen_nearSet {δ : ℝ} {x : IdealPoint τ} (hgap : Gap δ x.coord) :
    IsOpen (nearSet (g := g) δ x) := by
  rw [← g.isQuotientMap_idealMk.isOpen_preimage]
  refine isOpen_iff_forall_mem_open.2 fun z hz => ?_
  obtain ⟨x', e, hc⟩ := F.exists_close_rep hgap hz
  exact ⟨{w | Close δ w x'}, fun w hw => ⟨w, x', rfl, e, hw⟩, isOpen_close _ _, hc⟩

open scoped Classical in
/-- The change of frame from a point to one near it. -/
def nearChange (δ : ℝ) (x : IdealPoint τ) (p : ↥(g.idealVerticesᶜ)) : G :=
  if h : p ∈ nearSet δ x then F.change h.choose_spec.choose * (F.change h.choose)⁻¹ else 1

lemma nearChange_eq {δ : ℝ} {x y x' : IdealPoint τ} (hgap : Gap δ x.coord)
    (hx' : g.idealMk x' = g.idealMk x) (hc : Close δ y x') :
    F.nearChange δ x (g.idealMk y) = F.change x' * (F.change y)⁻¹ := by
  have h : g.idealMk y ∈ nearSet δ x := ⟨y, x', rfl, hx', hc⟩
  rw [nearChange, dif_pos h]
  obtain ⟨h1, h2, h3⟩ := h.choose_spec.choose_spec
  obtain ⟨x'', m, e, hg'', hc'', hm, hmx⟩ := F.exists_close h1.symm (F.gap_of_eq hgap hx') hc
  have := F.eq_of_close hg'' (e.trans (hx'.trans h2.symm)) hc'' h3
  rw [← this, F.change_eq h1.symm hm, F.change_eq e.symm hmx]
  group

omit F in
lemma exists_margin {δ : ℝ} {y x : IdealPoint τ} (h : Close δ y x) :
    ∃ δ', 0 < δ' ∧ δ' < δ ∧ Close δ' y x := by
  have hM := (Finset.sup'_lt_iff Finset.univ_nonempty
    (f := fun i => |y.coord i - x.coord i|)).2 fun i _ => h.2 i
  set M := Finset.univ.sup' Finset.univ_nonempty fun i => |y.coord i - x.coord i|
  have hle : ∀ i, |y.coord i - x.coord i| ≤ M := fun i =>
    Finset.le_sup' (fun i => |y.coord i - x.coord i|) (Finset.mem_univ i)
  have h0 : 0 ≤ M := (abs_nonneg _).trans (hle 0)
  exact ⟨(M + δ) / 2, by linarith, by linarith, h.1, fun i => by linarith [hle i]⟩

/-- The local primitives: over the points close to a representative of `x`, the change from the
frame at `x` to that at the point. -/
def primitives : LocalPrimitives {a : IdealPoint τ × ℝ // Gap a.2 a.1.coord}
    ↥(g.idealVerticesᶜ) G where
  U a := nearSet a.1.2 a.1.1
  g a := F.nearChange a.1.2 a.1.1
  isOpen_U a := F.isOpen_nearSet a.2
  exists_mem_U p := by
    obtain ⟨z, rfl⟩ := g.idealMk_surjective p
    obtain ⟨δ, hδ⟩ := exists_gap z.coord
    exact ⟨⟨(z, δ), hδ⟩, z, z, rfl, rfl, close_self hδ.1 z⟩
  eventually_eq a b p hpa hpb := by
    obtain ⟨z, rfl⟩ := g.idealMk_surjective p
    obtain ⟨xa, hxa, hca⟩ := F.exists_close_rep a.2 hpa
    obtain ⟨xb, hxb, hcb⟩ := F.exists_close_rep b.2 hpb
    obtain ⟨δa, ha0, ha, hca'⟩ := exists_margin hca
    obtain ⟨δb, hb0, hb, hcb'⟩ := exists_margin hcb
    obtain ⟨ε, hε⟩ := exists_gap z.coord
    set d := min ε (min (a.1.2 - δa) (b.1.2 - δb))
    have hd : Gap d z.coord :=
      hε.mono (lt_min hε.1 (lt_min (sub_pos.2 ha) (sub_pos.2 hb))) (min_le_left _ _)
    refine ⟨nearSet d z, (F.isOpen_nearSet hd).mem_nhds ⟨z, z, rfl, rfl, close_self hd.1 z⟩, ?_⟩
    rintro q ⟨y, z', rfl, hz', hc⟩ - -
    obtain ⟨xa', ma, ea, hga, hca'', hmz, hmxa⟩ :=
      F.exists_close hz'.symm ((F.gap_of_eq a.2 hxa).mono ha0 ha.le) hca'
    obtain ⟨xb', mb, eb, hgb, hcb'', hmz', hmxb⟩ :=
      F.exists_close hz'.symm ((F.gap_of_eq b.2 hxb).mono hb0 hb.le) hcb'
    have hya : Close a.1.2 y xa' := ⟨hc.1.trans hca''.1, fun i => by
      have := abs_sub_le (y.coord i) (z'.coord i) (xa'.coord i)
      linarith [hc.2 i, hca''.2 i, min_le_right ε (min (a.1.2 - δa) (b.1.2 - δb)),
        min_le_left (a.1.2 - δa) (b.1.2 - δb)]⟩
    have hyb : Close b.1.2 y xb' := ⟨hc.1.trans hcb''.1, fun i => by
      have := abs_sub_le (y.coord i) (z'.coord i) (xb'.coord i)
      linarith [hc.2 i, hcb''.2 i, min_le_right ε (min (a.1.2 - δa) (b.1.2 - δb)),
        min_le_right (a.1.2 - δa) (b.1.2 - δb)]⟩
    rw [F.nearChange_eq b.2 (eb.trans hxb) hyb, F.nearChange_eq a.2 (ea.trans hxa) hya,
      F.nearChange_eq b.2 hxb hcb, F.nearChange_eq a.2 hxa hca, F.change_eq ea.symm hmxa,
      F.change_eq eb.symm hmxb, hmz.unique hmz']
    group

/-- The holonomy of a path with a lift to the tetrahedra. -/
theorem hol_eq_of_lift {p q : ↥(g.idealVerticesᶜ)} (γ : Path p q) {z : I → IdealPoint τ}
    (hz : Continuous z) (hγ : ∀ s, g.idealMk (z s) = γ s) :
    F.primitives.hol γ = F.change (z 0) * (F.change (z 1))⁻¹ := by
  let Γ : I → F.primitives.Total := fun s =>
    ⟨γ s, F.change (z 0) * (F.change (z s))⁻¹⟩
  have hΓ : Continuous Γ := by
    refine continuous_iff_continuousAt.2 fun s₀ => ?_
    obtain ⟨δ, hδ⟩ := exists_gap (z s₀).coord
    have hev : ∀ᶠ s in 𝓝 s₀, Close δ (z s) (z s₀) :=
      hz.continuousAt.preimage_mem_nhds ((isOpen_close δ _).mem_nhds (close_self hδ.1 _))
    let a : {a : IdealPoint τ × ℝ // Gap a.2 a.1.coord} := ⟨(z s₀, δ), hδ⟩
    set k := F.change (z 0) * (F.change (z s₀))⁻¹
    have hmem : γ s₀ ∈ F.primitives.U a := ⟨z s₀, z s₀, hγ s₀, rfl, close_self hδ.1 _⟩
    have hsec : ContinuousAt (fun s => (⟨γ s, k * F.primitives.g a (γ s)⟩ : F.primitives.Total))
        s₀ := by
      have hon : ContinuousOn (fun s => (⟨γ s, k * F.primitives.g a (γ s)⟩ : F.primitives.Total))
          (γ ⁻¹' F.primitives.U a) :=
        continuousOn_iff_continuous_domRestrict.2 ((F.primitives.continuous_section a k).comp
          ((γ.continuous.comp continuous_subtype_val).subtype_mk fun s => s.2))
      exact hon.continuousAt (γ.continuous.continuousAt.preimage_mem_nhds
        ((F.primitives.isOpen_U a).mem_nhds hmem))
    refine hsec.congr (hev.mono fun s hs => ?_)
    show (⟨γ s, k * F.primitives.g a (γ s)⟩ : F.primitives.Total) = Γ s
    rw [← hγ s, show F.primitives.g a (g.idealMk (z s)) = _ from F.nearChange_eq hδ rfl hs]
    simp only [Γ, k, a, hγ, mul_assoc, inv_mul_cancel_left]
  have h : Γ = F.primitives.lift γ := by
    refine (F.primitives.isCoveringMap_pt.eq_liftPath_iff _).2 ⟨hΓ, funext fun _ => rfl, ?_⟩
    simp [Γ, γ.source]
  rw [← show (Γ 1).val = F.primitives.hol γ by rw [h]; rfl]

/-- The holonomy of a path of one tetrahedron. -/
lemma hol_map_path {x y : IdealPoint τ} (γ : Path x y) :
    F.primitives.hol (γ.map g.continuous_idealMk) = F.change x * (F.change y)⁻¹ := by
  rw [F.hol_eq_of_lift _ γ.continuous fun _ => rfl, γ.source, γ.target]

/-- The points near the vertices. -/
def cornerSet : Set ↥(g.idealVerticesᶜ) :=
  {p | ∃ z i, g.idealMk z = p ∧ 2 / 3 < z.coord i}

open scoped Classical in
/-- The element at the vertex near a point, read in the frame at the point. -/
def corner [Nonempty Q] (p : ↥(g.idealVerticesᶜ)) : Q :=
  if h : p ∈ cornerSet then F.change h.choose • F.frame h.choose.1.1 h.choose_spec.choose
  else Classical.arbitrary Q

lemma corner_eq [Nonempty Q] {z : IdealPoint τ} {i : Fin 4} (hi : 2 / 3 < z.coord i) :
    F.corner (g.idealMk z) = F.change z • F.frame z.1.1 i := by
  have h : g.idealMk z ∈ cornerSet := ⟨z, i, rfl, hi⟩
  rw [corner, dif_pos h]
  obtain ⟨h1, h2⟩ := h.choose_spec.choose_spec
  set y := h.choose
  set j := h.choose_spec.choose
  obtain ⟨m, hm⟩ := F.exists_match_of_eq h1.symm
  rw [F.change_eq h1.symm hm, mul_smul]
  obtain ⟨φ, hφ, hh⟩ := hm
  have hj : φ i = j := IdealPoint.eq_of_two_thirds_lt y (by rwa [hφ.1]) (by linarith)
  rw [← hj, hh i (by linarith : z.coord i > 0).ne']

/-- A path near the vertices carries the element at its end to that at its start. -/
theorem hol_smul_corner [Nonempty Q] {p q : ↥(g.idealVerticesᶜ)} (γ : Path p q)
    (hγ : ∀ s, γ s ∈ cornerSet) : F.primitives.hol γ • F.corner q = F.corner p := by
  let V : I → Q := fun s => (F.primitives.lift γ s).val • F.corner (γ s)
  have hV : IsLocallyConstant V := by
    refine IsLocallyConstant.iff_eventually_eq V |>.2 fun s₀ => ?_
    obtain ⟨z, i, hz, hi⟩ := hγ s₀
    obtain ⟨δ, hδ⟩ := exists_gap z.coord
    let a : {a : IdealPoint τ × ℝ // Gap a.2 a.1.coord} := ⟨(z, δ), hδ⟩
    have hmem : γ s₀ ∈ F.primitives.U a := ⟨z, z, hz, rfl, close_self hδ.1 z⟩
    have h0 : F.primitives.g a (γ s₀) = 1 := by
      rw [← hz]
      exact (F.nearChange_eq hδ rfl (close_self hδ.1 z)).trans (mul_inv_cancel _)
    filter_upwards [F.primitives.eventually_lift_val_eq γ s₀ a hmem,
      γ.continuous.continuousAt.preimage_mem_nhds ((F.primitives.isOpen_U a).mem_nhds hmem)]
      with s hs hsU
    obtain ⟨y, x', hy, hx', hc⟩ := hsU
    obtain ⟨w, j, hw, hj⟩ := hγ s
    obtain ⟨m', φ', hφ', -⟩ := F.exists_match_of_eq (hw.trans hy.symm)
    obtain ⟨m, φ, hφ, -⟩ := F.exists_match_of_eq hx'.symm
    have hx'i : 2 / 3 < x'.coord (φ i) := by rwa [hφ.1]
    have hyj : 2 / 3 < y.coord (φ' j) := by rwa [hφ'.1]
    have hij : φ' j = φ i := IdealPoint.eq_of_two_thirds_lt y hyj (by
      linarith [(abs_lt.1 (hc.2 (φ i))).1, hδ.2.1])
    show (F.primitives.lift γ s).val • F.corner (γ s) = _
    rw [hs, h0, inv_one, mul_one, ← hy,
      show F.primitives.g a (g.idealMk y) = _ from F.nearChange_eq hδ hx' hc,
      F.corner_eq hyj, ← mul_smul, hc.1, hij]
    simp only [V]
    rw [← hz, ← hx', F.corner_eq hx'i, ← mul_smul]
    congr 1
    group
  have h := hV.apply_eq_of_preconnectedSpace 1 0
  simp only [V, F.primitives.lift_zero, F.primitives.lift_one, γ.source, γ.target, one_smul] at h
  exact h

end FrameSystem

end TetrahedralGluing

end
