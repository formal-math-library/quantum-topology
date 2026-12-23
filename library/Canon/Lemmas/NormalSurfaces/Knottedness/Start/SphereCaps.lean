/-
The caps of the first stage of an exterior make spheres.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Counting
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.ConnectedBoundary

/-!
# The caps of the first stage

A cap is the triangle of a tetrahedron at a vertex off the boundary.  The caps at one vertex make
a component of the boundary, the link of the vertex: its polygons are the tetrahedra at the
vertex and its points the edges there.

## Main results

* `IsStageData.hasSphereCaps_start`.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles PatternedComplex TruncatedTetrahedron Stage

namespace TruncatedTetrahedron

/-- The far end of the tetrahedral edge at one end of a dart of a triangle. -/
def cornerEnd (t : Dart) (e : Bool) : Fin 4 :=
  if e then heading t else farEnd t

/-- The short edges in the rim of a triangle and across it. -/
theorem triangle_dart : ∀ (t : Dart) (a : Fin 4), region t = .triangle a →
    t.2.1 ≠ t.2.2 ∧ t.1 = a ∧ (flip t).1 = a ∧ farEnd (flip t) = heading t ∧
      heading (flip t) = farEnd t ∧ farEnd (rot (flip t)) = heading t := by
  decide +kernel

/-- Each triangle has three darts. -/
theorem card_triangle_darts : ∀ a : Fin 4,
    (Finset.univ.filter fun t : Dart => region t = .triangle a).card = 3 := by
  decide +kernel

/-- A triangle has a corner at each edge at its vertex. -/
theorem exists_cornerEnd : ∀ a b : Fin 4, b ≠ a →
    ∃ t e, region t = .triangle a ∧ cornerEnd t e = b := by
  decide +kernel

/-- Beside a hexagon at a vertex the triangle has its corners at the two edges of the face
there. -/
theorem exists_cornerEnd_short : ∀ a b c : Fin 4, a ≠ c → b ≠ c → b ≠ a →
    ∃ t e, region t = .triangle a ∧ region (flip t) = .hexagon c ∧ cornerEnd t e = b := by
  decide +kernel

/-- At most two flags of a triangle lie at one of its corners. -/
theorem eq_of_cornerEnd_eq : ∀ (t t' : Dart) (e e' : Bool) (a : Fin 4), region t = .triangle a →
    region t' = .triangle a → cornerEnd t e = cornerEnd t' e' →
      t' = t ∧ e' = e ∨ e = true ∧ e' = false ∧ t' = rot (flip t) ∨
        e' = true ∧ e = false ∧ t = rot (flip t') := by
  decide +kernel

/-- The ends at a triangle differ from its vertex. -/
theorem cornerEnd_ne : ∀ (t : Dart) (e : Bool), cornerEnd t e ≠ t.1 := by
  decide +kernel

end TruncatedTetrahedron

namespace IsStageData

variable {V : Type*} [DecidableEq V] {n : ℕ} {v : Fin n → Fin 4 → V} (h : IsStageData v)

/-- The named darts differ. -/
theorem tetraDart_inj {i j : Fin n} {s t : Dart} (e : h.tetraDart i s = h.tetraDart j t) :
    i = j ∧ s = t := by
  have e' : ((dartEquiv n).symm (i, s) : Fin (n * 36)) = (dartEquiv n).symm (j, t) :=
    TruncDart.old.inj ((truncEquiv (C := stage v h) (boundaryBridge v)).injective e)
  exact Prod.mk.inj ((dartEquiv n).symm.injective e')

/-- A cap is the triangle of a tetrahedron at a vertex off the boundary. -/
theorem exists_tetraDart_of_cap {u : Fin h.start.size} (hu : h.start.kind u = .cap) :
    ∃ i t, u = h.tetraDart i t ∧ region t = .triangle t.1 ∧ ¬ OnBoundary v (v i t.1) := by
  have hE := isTruncatable_boundaryBridge h
  obtain ⟨w, rfl⟩ := (truncEquiv (C := stage v h) (boundaryBridge v)).surjective u
  rw [show h.start.kind (truncEquiv _ w) = _ from truncate_kind hE w] at hu
  rcases w with d | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · revert d
    show ∀ d : Fin (n * 36), _
    intro d hd
    change kindOf v (dartEquiv n d) = .cap at hd
    cases hr : region (dartEquiv n d).2 with
    | hexagon a => simp only [kindOf, hr] at hd; split at hd <;> simp at hd
    | triangle a =>
      have ha := fst_eq_of_region_eq_triangle _ _ hr
      refine ⟨(dartEquiv n d).1, (dartEquiv n d).2, (h.tetraDart_dartEquiv d).symm,
        hr.trans (by rw [ha]), ?_⟩
      rw [ha]
      simp only [kindOf, hr] at hd
      split at hd
      · simp at hd
      · assumption
  · simp [truncKind] at hu
  · simp [truncKind] at hu
  · revert e
    show ∀ (e : Fin (n * 36)) (_ : boundaryBridge v e = true), _
    intro e he hd
    change kindOf v (dartEquiv n (turn n (turn n e))) = .cap at hd
    rw [kindOf_third_of_boundaryBridge h he] at hd
    simp at hd

/-- The flag is one of the triangles at a vertex `x`, in the tetrahedron `i` with the end `y`. -/
def IsLinkFlag (x : V) (φ : h.start.BoundaryFlag) (i : Fin n) (y : V) : Prop :=
  ∃ t, φ.1.1 = h.tetraDart i t ∧ region t = .triangle t.1 ∧ v i t.1 = x ∧
    y = v i (cornerEnd t φ.2)

variable {x : V}

/-- Tetrahedron and end are those of the flag. -/
theorem isLinkFlag_unique {φ : h.start.BoundaryFlag} {i j : Fin n} {y z : V}
    (hi : h.IsLinkFlag x φ i y) (hj : h.IsLinkFlag x φ j z) : i = j ∧ y = z := by
  obtain ⟨t, ht, -, -, rfl⟩ := hi
  obtain ⟨s, hs, -, -, rfl⟩ := hj
  obtain ⟨rfl, rfl⟩ := h.tetraDart_inj (ht.symm.trans hs)
  exact ⟨rfl, rfl⟩

/-- The rim of a cap runs round its triangle. -/
theorem next_tetraDart_cap (hx : ¬ OnBoundary v x) {i : Fin n} {t : Dart}
    (hr : region t = .triangle t.1) (hv : v i t.1 = x) :
    h.start.next (h.tetraDart i t) =
      h.tetraDart i (TruncatedTetrahedron.rot (TruncatedTetrahedron.flip t)) := by
  have hk : kindOf v (i, t) = .cap := by simp [kindOf, hr, hv, hx]
  refine (truncate_next (isTruncatable_boundaryBridge h) _).trans (congrArg _ ?_)
  have hb : boundaryBridge v (turn n (turn n (reverse n ((dartEquiv n).symm (i, t))))) ≠ true := by
    intro hb
    have h3 := kindOf_third_of_boundaryBridge h hb
    simp only [dartEquiv_lift, apply_symm_apply] at h3
    rw [show TruncatedTetrahedron.rot (TruncatedTetrahedron.rot (TruncatedTetrahedron.rot
      (TruncatedTetrahedron.rot (TruncatedTetrahedron.flip t)))) =
        TruncatedTetrahedron.rot (TruncatedTetrahedron.flip t) from rotFun_rotFun_rotFun _] at h3
    have : kindOf v (i, TruncatedTetrahedron.rot (TruncatedTetrahedron.flip t)) = .cap := by
      simp only [kindOf, region_rot_flip] at hk ⊢
      exact hk
    rw [this] at h3
    simp at h3
  refine (dif_neg hb).trans (congrArg TruncDart.old ((dartEquiv n).injective ?_))
  show dartEquiv n (turn n (reverse n ((dartEquiv n).symm (i, t)))) = _
  simp [dartEquiv_lift]

/-- The corner keeps the tetrahedron and the end. -/
theorem isLinkFlag_cornerPerm (hx : ¬ OnBoundary v x) {φ : h.start.BoundaryFlag} {i : Fin n}
    {y : V} (hφ : h.IsLinkFlag x φ i y) : h.IsLinkFlag x (h.start.cornerPerm φ) i y := by
  obtain ⟨t, ht, hr, hv, rfl⟩ := hφ
  obtain ⟨⟨d, hd⟩, e⟩ := φ
  subst ht
  cases e
  · -- back along the rim
    obtain ⟨k, hk⟩ := (TruncatedTetrahedron.flip.trans TruncatedTetrahedron.rot).surjective t
    change TruncatedTetrahedron.rot (TruncatedTetrahedron.flip k) = t at hk
    subst hk
    rw [region_rot_flip] at hr
    obtain ⟨-, hk₁, -, -, -, hk₄⟩ := triangle_dart _ _ hr
    have ht : (TruncatedTetrahedron.rot (TruncatedTetrahedron.flip k)).1 = k.1 := hk₁.symm
    refine ⟨k, ?_, hk₁ ▸ hr, ht ▸ hv, ?_⟩
    · rw [cornerPerm_tail]
      show h.start.next.symm _ = _
      rw [symm_apply_eq, h.next_tetraDart_cap hx (hk₁ ▸ hr) (ht ▸ hv)]
    · rw [cornerPerm_tail]
      exact congrArg (v i) hk₄
  · obtain ⟨-, -, -, -, -, h₄⟩ := triangle_dart t _ hr
    refine ⟨TruncatedTetrahedron.rot (TruncatedTetrahedron.flip t), ?_, ?_, ?_, ?_⟩
    · exact h.next_tetraDart_cap hx hr hv
    · rw [region_rot_flip, hr]
      exact congrArg Region.triangle (fst_eq_of_region_eq_triangle _ _
        ((region_rot_flip t).trans hr)).symm
    · rw [fst_eq_of_region_eq_triangle _ _ ((region_rot_flip t).trans hr), hv]
    · exact congrArg (v i) h₄.symm

/-- The mate keeps the end and moves to a tetrahedron with a common face there. -/
theorem exists_isLinkFlag_matePerm (hx : ¬ OnBoundary v x) {φ : h.start.BoundaryFlag} {i : Fin n}
    {y : V} (hφ : h.IsLinkFlag x φ i y) : ∃ j, h.IsLinkFlag x (h.start.matePerm φ) j y := by
  obtain ⟨t, ht, hr, hv, rfl⟩ := hφ
  obtain ⟨⟨d, hd⟩, e⟩ := φ
  subst ht
  obtain ⟨hshort, -, hf₁, hf₂, hf₃, -⟩ := triangle_dart t _ hr
  set s := TruncatedTetrahedron.flip t with hs'
  have hfs : TruncatedTetrahedron.flip s = t := flipFun_flipFun t
  obtain ⟨b, hb, hab⟩ := hexagon_of_flip_triangle s t.1 (by rw [hfs, hr])
  obtain ⟨q, hq⟩ : ∃ q, partner v (i, b) = some q := by
    cases hp : partner v (i, b) with
    | some q => exact ⟨q, rfl⟩
    | none => exact absurd ⟨_, hp, hv ▸ Finset.mem_image_of_mem _
        (Finset.mem_erase.2 ⟨hab, Finset.mem_univ _⟩)⟩ hx
  have e' := (partner_eq_some_iff h).1 hq
  obtain ⟨hk, hgl, -⟩ := glueFun_of_matched h (d := (i, s)) (a := b) hb e'
  have hflip : h.start.flip (h.tetraDart i t) = h.tetraDart i s := h.flip_tetraDart hshort
  have hlong : (mapDart (matchPerm h e') t).2.1 ≠ (mapDart (matchPerm h e') t).2.2 := fun hc => by
    obtain ⟨-, g₂, g₃⟩ := ends_mapDart (matchPerm h e') t
    refine hshort ((Fin.succAbove_right_inj (p := t.1)).1 ((matchPerm h e').injective ?_))
    rw [show t.1.succAbove t.2.1 = farEnd t from rfl, ← g₂,
      show t.1.succAbove t.2.2 = heading t from rfl, ← g₃]
    exact congrArg _ hc
  have hmate : h.start.boundaryMate (h.tetraDart i t) =
      h.tetraDart q.1 (mapDart (matchPerm h e') s) := by
    rw [h.hasSteadyBridges_start.boundaryMate_eq_flip_glue_flip hd
      (by rw [hflip, h.kind_tetraDart]; exact hk), hflip, h.glue_tetraDart, hgl, hfs,
      h.flip_tetraDart hlong, ← mapDart_flip]
  have hreg : region (mapDart (matchPerm h e') s) = .triangle (matchPerm h e' t.1) := by
    have := region_mapDart (matchPerm h e') (sign_matchPerm h e') t
    rwa [hr] at this
  obtain ⟨g₁, g₂, g₃⟩ := ends_mapDart (matchPerm h e') s
  have hvert : ∀ c, c ≠ b → v q.1 (matchPerm h e' c) = v i c := fun c hc =>
    (matchFun_spec h e' hc).2
  obtain ⟨-, hfar, hhead⟩ := ne_of_region_eq_hexagon _ _ hb
  refine ⟨q.1, mapDart (matchPerm h e') s, hmate, ?_, ?_, ?_⟩
  · rw [hreg, g₁, hf₁]
  · rw [g₁, hf₁, hvert _ hab, hv]
  · cases e
    · show v i (farEnd t) = v q.1 (heading (mapDart (matchPerm h e') s))
      rw [g₃, hvert _ hhead, hf₃]
    · show v i (heading t) = v q.1 (farEnd (mapDart (matchPerm h e') s))
      rw [g₂, hvert _ hfar, hf₂]

/-- Each end of a dart of a triangle at an inner vertex is a flag of a cap. -/
theorem exists_flag_tetraDart (hx : ¬ OnBoundary v x) {i : Fin n} {t : Dart} (e : Bool)
    (hr : region t = .triangle t.1) (hv : v i t.1 = x) :
    ∃ φ : h.start.BoundaryFlag, φ.1.1 = h.tetraDart i t ∧ φ.2 = e := by
  refine ⟨(⟨h.tetraDart i t, ?_⟩, e), rfl, rfl⟩
  rw [h.kind_tetraDart]
  simp [kindOf, hr, hv, hx]

/-- The flags of one tetrahedron at a vertex are round one polygon. -/
theorem circleSetoid_of_isLinkFlag_left {φ ψ : h.start.BoundaryFlag} {i : Fin n} {y z : V}
    (hφ : h.IsLinkFlag x φ i y) (hψ : h.IsLinkFlag x ψ i z) :
    circleSetoid h.start.endPerm h.start.cornerPerm φ ψ := by
  obtain ⟨t, ht, hr, hv, -⟩ := hφ
  obtain ⟨s, hs, hr', hv', -⟩ := hψ
  have hts : t.1 = s.1 := h.injective i (hv.trans hv'.symm)
  have hsame := h.sameRegion_tetraDart i (x := t) (y := s) (by rw [hr, hr', hts])
  rw [← ht, ← hs] at hsame
  obtain ⟨k, hk⟩ := hsame.exists_iterate
  clear hsame hts hv' hr' hs hr hv ht
  induction k generalizing φ with
  | zero =>
    obtain ⟨a, e⟩ := φ
    obtain ⟨b, e'⟩ := ψ
    obtain rfl : a = b := Subtype.ext hk
    by_cases hee : e = e'
    · rw [hee]
    · refine Relation.EqvGen.rel _ _ (Or.inl (Prod.ext rfl ?_))
      cases e <;> cases e' <;> first | rfl | exact absurd rfl hee
  | succ k ih =>
    obtain ⟨a, e⟩ := φ
    rw [Function.iterate_succ_apply] at hk
    refine Setoid.trans' _ ?_
      (ih (φ := (⟨h.start.next a.1, (kind_next_ne_iff a.1).2 a.2⟩, false)) hk)
    refine Setoid.trans' _ (?_ : circleSetoid h.start.endPerm h.start.cornerPerm _ (a, true))
      (Relation.EqvGen.rel _ _ (Or.inr (cornerPerm_head a).symm))
    cases e
    · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    · exact Setoid.refl' _ _

/-- **The flags at one edge at an inner vertex are round one point.** -/
theorem circleSetoid_of_isLinkFlag_right (hX : IsExteriorData v) (hx : ¬ OnBoundary v x)
    {φ ψ : h.start.BoundaryFlag} {i j : Fin n} {y : V} (hφ : h.IsLinkFlag x φ i y)
    (hψ : h.IsLinkFlag x ψ j y) : circleSetoid h.start.cornerPerm h.start.matePerm φ ψ := by
  have key : ∀ {φ ψ i y}, h.IsLinkFlag x φ i y → h.IsLinkFlag x ψ i y →
      circleSetoid h.start.cornerPerm h.start.matePerm φ ψ := by
    rintro ⟨⟨d, hd⟩, e⟩ ⟨⟨d', hd'⟩, e'⟩ i y ⟨t, ht, hr, hv, hy⟩
      ⟨s, hs, hr', hv', hy'⟩
    subst ht hs
    have hts : t.1 = s.1 := h.injective i (hv.trans hv'.symm)
    rcases eq_of_cornerEnd_eq t s e e' t.1 hr (hts ▸ hr')
        (h.injective i (hy.symm.trans hy')) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl, hst⟩ | ⟨rfl, rfl, hst⟩
    · exact Setoid.refl' _ _
    · refine Relation.EqvGen.rel _ _ (Or.inl (Prod.ext (Subtype.ext ?_) rfl))
      subst hst
      exact (h.next_tetraDart_cap hx hr hv).symm
    · refine Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inl (Prod.ext (Subtype.ext ?_) rfl)))
      subst hst
      exact (h.next_tetraDart_cap hx hr' hv').symm
  obtain ⟨t, ht, hr, hv, hy⟩ := hφ
  obtain ⟨s, hs, hr', hv', hy'⟩ := hψ
  have hxy : x ≠ y := fun hxy =>
    cornerEnd_ne t φ.2 (h.injective i (hy.symm.trans (hxy.symm.trans hv.symm)))
  refine (hX.edge_star
    (fun k => ∀ χ, h.IsLinkFlag x χ k y →
      circleSetoid h.start.cornerPerm h.start.matePerm φ χ) x y hxy
    (fun p q e hxp hyp => ?_) i t.1 (cornerEnd t φ.2) j s.1 (cornerEnd s ψ.2) hv hy.symm hv'
    hy'.symm).1 (fun χ hχ => key ⟨t, ht, hr, hv, hy⟩ hχ) ψ ⟨s, hs, hr', hv', hy'⟩
  obtain ⟨a, ha, hxa⟩ := Finset.mem_image.1 hxp
  obtain ⟨b, hb, hyb⟩ := Finset.mem_image.1 hyp
  have hba : b ≠ a := fun e' => hxy (hxa.symm.trans (e' ▸ hyb))
  obtain ⟨u, c, hu, hfu, hc⟩ := exists_cornerEnd_short a b p.2 (Finset.mem_erase.1 ha).1
    (Finset.mem_erase.1 hb).1 hba
  have hu₁ := fst_eq_of_region_eq_triangle _ _ hu
  obtain ⟨χ, hχ, hχe⟩ :=
    h.exists_flag_tetraDart hx (i := p.1) (t := u) c (hu₁.symm ▸ hu) (hu₁.symm ▸ hxa)
  have hlink : h.IsLinkFlag x χ p.1 y :=
    ⟨u, hχ, hu₁.symm ▸ hu, hu₁.symm ▸ hxa, by rw [hχe, hc]; exact hyb.symm⟩
  obtain ⟨k, hk⟩ := h.exists_isLinkFlag_matePerm hx hlink
  obtain rfl : k = q.1 := by
    obtain ⟨hshort, -, -, -, -, -⟩ := triangle_dart u _ hu
    obtain ⟨t', ht', -⟩ := hk
    change h.start.boundaryMate χ.1.1 = _ at ht'
    rw [hχ, h.hasSteadyBridges_start.boundaryMate_eq_flip_glue_flip
      (hχ ▸ χ.1.2) (by
        rw [h.flip_tetraDart hshort, h.kind_tetraDart]
        exact (glueFun_of_matched h (d := (p.1, _)) hfu e).1),
      h.flip_tetraDart hshort, h.glue_tetraDart,
      (glueFun_of_matched h (d := (p.1, _)) hfu e).2.1] at ht'
    have hcell := congrArg h.cellIndex ht'
    rw [h.cellIndex_eq_of_cellSetoid (circleSetoid_right _ _ _)] at hcell
    have hci : ∀ i t, h.cellIndex (h.tetraDart i t) = i := fun i t => by
      show (truncVertex v h ((truncEquiv (C := stage v h) (boundaryBridge v)).symm
        (truncEquiv (C := stage v h) (boundaryBridge v) (.old _)))).1 = _
      rw [symm_apply_apply]
      show (dartEquiv n ((dartEquiv n).symm (i, t))).1 = i
      rw [apply_symm_apply]
    rw [hci, hci] at hcell
    exact hcell.symm
  have hstep : circleSetoid h.start.cornerPerm h.start.matePerm χ (h.start.matePerm χ) :=
    circleSetoid_right _ _ _
  constructor
  · exact fun hr χ' hχ' => Setoid.trans' _ (Setoid.trans' _ (hr χ hlink) hstep) (key hk hχ')
  · exact fun hr χ' hχ' => Setoid.trans' _
      (Setoid.trans' _ (hr _ hk) (Setoid.symm' _ hstep)) (key hlink hχ')

/-- Round a polygon the tetrahedron stays. -/
theorem exists_isLinkFlag_iff_left (hx : ¬ OnBoundary v x) {φ ψ : h.start.BoundaryFlag}
    (hφψ : circleSetoid h.start.endPerm h.start.cornerPerm φ ψ) (i : Fin n) :
    (∃ y, h.IsLinkFlag x φ i y) ↔ ∃ y, h.IsLinkFlag x ψ i y := by
  have hF := h.start.isFlagSurface_boundary
  have h0 : ∀ φ, (∃ y, h.IsLinkFlag x φ i y) →
      ∃ y, h.IsLinkFlag x (h.start.endPerm φ) i y := by
    rintro φ ⟨y, t, ht, hr, hv, -⟩
    exact ⟨_, t, ht, hr, hv, rfl⟩
  have h1 : ∀ φ, (∃ y, h.IsLinkFlag x φ i y) →
      ∃ y, h.IsLinkFlag x (h.start.cornerPerm φ) i y :=
    fun φ ⟨y, hy⟩ => ⟨y, h.isLinkFlag_cornerPerm hx hy⟩
  exact Iff.of_eq (circleSetoid_le (r := Setoid.ker fun φ => ∃ y, h.IsLinkFlag x φ i y)
    (fun φ => propext ⟨h0 φ, fun hh => by simpa [hF.invol₀ φ] using h0 _ hh⟩)
    (fun φ => propext ⟨h1 φ, fun hh => by simpa [hF.invol₁ φ] using h1 _ hh⟩) hφψ)

/-- Round a point the end stays. -/
theorem exists_isLinkFlag_iff_right (hx : ¬ OnBoundary v x) {φ ψ : h.start.BoundaryFlag}
    (hφψ : circleSetoid h.start.cornerPerm h.start.matePerm φ ψ) (y : V) :
    (∃ i, h.IsLinkFlag x φ i y) ↔ ∃ i, h.IsLinkFlag x ψ i y := by
  have hF := h.start.isFlagSurface_boundary
  have h1 : ∀ φ, (∃ i, h.IsLinkFlag x φ i y) →
      ∃ i, h.IsLinkFlag x (h.start.cornerPerm φ) i y :=
    fun φ ⟨i, hi⟩ => ⟨i, h.isLinkFlag_cornerPerm hx hi⟩
  have h2 : ∀ φ, (∃ i, h.IsLinkFlag x φ i y) →
      ∃ i, h.IsLinkFlag x (h.start.matePerm φ) i y :=
    fun φ ⟨_, hi⟩ => h.exists_isLinkFlag_matePerm hx hi
  exact Iff.of_eq (circleSetoid_le (r := Setoid.ker fun φ => ∃ i, h.IsLinkFlag x φ i y)
    (fun φ => propext ⟨h1 φ, fun hh => by simpa [hF.invol₁ φ] using h1 _ hh⟩)
    (fun φ => propext ⟨h2 φ, fun hh => by simpa only [hF.invol₂ φ] using h2 _ hh⟩) hφψ)

/-- **The component of a flag at an inner vertex is the link of the vertex.** -/
theorem mem_component_iff (hX : IsExteriorData v) (hx : ¬ OnBoundary v x)
    {φ₀ : h.start.BoundaryFlag} {i₀ : Fin n} {y₀ : V}
    (hlink₀ : h.IsLinkFlag x φ₀ i₀ y₀)
    (φ : h.start.BoundaryFlag) :
    φ ∈ FlagMove.Component h.start.endPerm h.start.cornerPerm h.start.matePerm φ₀ ↔
      ∃ i y, h.IsLinkFlag x φ i y := by
  have hP : ∀ φ, (∃ i y, h.IsLinkFlag x φ i y) →
      (∃ i y, h.IsLinkFlag x (h.start.endPerm φ) i y) ∧
        (∃ i y, h.IsLinkFlag x (h.start.cornerPerm φ) i y) ∧
        ∃ i y, h.IsLinkFlag x (h.start.matePerm φ) i y := by
    rintro φ ⟨i, y, hφ⟩
    obtain ⟨j, hj⟩ := h.exists_isLinkFlag_matePerm hx hφ
    refine ⟨?_, ⟨i, y, h.isLinkFlag_cornerPerm hx hφ⟩, j, y, hj⟩
    obtain ⟨t, ht, hr, hv, -⟩ := hφ
    exact ⟨i, _, t, ht, hr, hv, rfl⟩
  have hF := h.start.isFlagSurface_boundary
  have hclass : ∀ φ ψ,
      FlagSurface.flagSetoid h.start.endPerm h.start.cornerPerm h.start.matePerm φ ψ →
      ((∃ i y, h.IsLinkFlag x φ i y) ↔ ∃ i y, h.IsLinkFlag x ψ i y) := fun φ ψ hφψ =>
    Iff.of_eq <| (FlagSurface.flagSetoid_le
      (r := Setoid.ker fun φ => ∃ i y, h.IsLinkFlag x φ i y)
      (fun φ => propext ⟨fun hh => (hP φ hh).1, fun hh => by
        simpa [hF.invol₀ φ] using (hP _ hh).1⟩)
      (fun φ => propext ⟨fun hh => (hP φ hh).2.1, fun hh => by
        simpa [hF.invol₁ φ] using (hP _ hh).2.1⟩)
      (fun φ => propext ⟨fun hh => (hP φ hh).2.2, fun hh => by
        simpa only [hF.invol₂ φ] using (hP _ hh).2.2⟩) hφψ)
  refine ⟨fun hφ => (hclass φ₀ φ hφ).1 ⟨_, _, hlink₀⟩, fun ⟨j, y, hφ⟩ => ?_⟩
  obtain ⟨t₀, ht₀, hr₀, hv₀, -⟩ := id hlink₀
  obtain ⟨t, ht, hr, hv, -⟩ := hφ
  refine (hX.vertex_star (fun k => ∀ χ z, h.IsLinkFlag x χ k z →
    FlagSurface.flagSetoid h.start.endPerm h.start.cornerPerm h.start.matePerm φ₀ χ) x
    (fun p q e hxp => ?_) i₀ t₀.1 j t.1 hv₀ hv).1
    (fun χ z hχ => (le_sup_left : circleSetoid _ _ ≤ _)
      (h.circleSetoid_of_isLinkFlag_left hlink₀ hχ)) φ _
    ⟨t, ht, hr, hv, rfl⟩
  obtain ⟨a, ha, hxa⟩ := Finset.mem_image.1 hxp
  obtain ⟨b, hba, hb⟩ : ∃ b, b ≠ a ∧ b ≠ p.2 :=
    (by decide : ∀ a c : Fin 4, ∃ b, b ≠ a ∧ b ≠ c) a p.2
  have hyb : v p.1 b ∈ faceSet v p :=
    Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hb, Finset.mem_univ _⟩)
  obtain ⟨a', -, hxa'⟩ := Finset.mem_image.1 (e.2.symm ▸ hxp)
  obtain ⟨b', -, hyb'⟩ := Finset.mem_image.1 (e.2.symm ▸ hyb)
  have hne : ∀ {k : Fin n} {c d : Fin 4}, v k c = x → v k d = v p.1 b → d ≠ c := by
    intro k c d hc hd hdc
    exact hba (h.injective p.1 (hd.symm.trans ((hdc ▸ hc).trans hxa.symm)))
  have mk : ∀ (k : Fin n) (c d : Fin 4), v k c = x → v k d = v p.1 b →
      ∃ χ, h.IsLinkFlag x χ k (v p.1 b) := fun k c d hc hd => by
    obtain ⟨u, e', hu, hue⟩ := exists_cornerEnd c d (hne hc hd)
    have hu₁ := fst_eq_of_region_eq_triangle _ _ hu
    obtain ⟨χ, hχ, hχe⟩ :=
      h.exists_flag_tetraDart hx (i := k) (t := u) e' (hu₁.symm ▸ hu) (hu₁.symm ▸ hc)
    exact ⟨χ, u, hχ, hu₁.symm ▸ hu, hu₁.symm ▸ hc, by rw [hχe, hue, hd]⟩
  obtain ⟨χp, hχp⟩ := mk p.1 a b hxa rfl
  obtain ⟨χq, hχq⟩ := mk q.1 a' b' hxa' hyb'
  have h12 : FlagSurface.flagSetoid h.start.endPerm h.start.cornerPerm h.start.matePerm χp χq :=
    (le_sup_right : circleSetoid h.start.cornerPerm h.start.matePerm ≤ _)
      (h.circleSetoid_of_isLinkFlag_right hX hx hχp hχq)
  constructor
  · exact fun hr' χ z hχ => Setoid.trans' _ (Setoid.trans' _ (hr' χp _ hχp) h12)
      ((le_sup_left : circleSetoid h.start.endPerm h.start.cornerPerm ≤ _)
        (h.circleSetoid_of_isLinkFlag_left hχq hχ))
  · exact fun hr' χ z hχ => Setoid.trans' _
      (Setoid.trans' _ (hr' χq _ hχq) (Setoid.symm' _ h12))
      ((le_sup_left : circleSetoid h.start.endPerm h.start.cornerPerm ≤ _)
        (h.circleSetoid_of_isLinkFlag_left hχp hχ))

/-- The polygons of a link are the tetrahedra at its vertex. -/
theorem numCircles_link_polygons (hx : ¬ OnBoundary v x) {φ₀ : h.start.BoundaryFlag}
    (hK : ∀ φ,
      φ ∈ FlagMove.Component h.start.endPerm h.start.cornerPerm h.start.matePerm φ₀ ↔
      ∃ i y, h.IsLinkFlag x φ i y) :
    numCircles (FlagMove.componentPerm₀ h.start.endPerm h.start.cornerPerm h.start.matePerm φ₀)
      (FlagMove.componentPerm₁ h.start.endPerm h.start.cornerPerm h.start.matePerm φ₀) =
      Nat.card {i : Fin n // ∃ a, v i a = x} := by
  have hex : ∀ i : {i : Fin n // ∃ a, v i a = x},
      ∃ u : FlagMove.Component h.start.endPerm h.start.cornerPerm h.start.matePerm φ₀,
        ∃ y, h.IsLinkFlag x u.1 i.1 y := by
    rintro ⟨i, a, ha⟩
    obtain ⟨u, hu⟩ := (exists_region_eq a).1
    have hu₁ := fst_eq_of_region_eq_triangle _ _ hu
    obtain ⟨φ, hφ, hφe⟩ :=
      h.exists_flag_tetraDart hx (i := i) (t := u) false (hu₁.symm ▸ hu) (hu₁.symm ▸ ha)
    have hl : h.IsLinkFlag x φ i (v i (cornerEnd u φ.2)) :=
      ⟨u, hφ, hu₁.symm ▸ hu, hu₁.symm ▸ ha, rfl⟩
    exact ⟨⟨φ, (hK φ).2 ⟨_, _, hl⟩⟩, _, hl⟩
  rw [numCircles, FlagMove.componentPerm₀, FlagMove.componentPerm₁,
    FlagMove.circleSetoid_subtypePerm]
  refine (Nat.card_congr (Equiv.ofBijective (fun i => Quotient.mk _ (hex i).choose)
    ⟨fun i j hij => ?_, fun q => ?_⟩)).symm
  · obtain ⟨yi, hi⟩ := (hex i).choose_spec
    simp only at hij
    have hrel := Quotient.exact hij
    obtain ⟨yj, hj⟩ := (h.exists_isLinkFlag_iff_left hx hrel i.1).1 ⟨yi, hi⟩
    obtain ⟨zj, hj'⟩ := (hex j).choose_spec
    exact Subtype.ext (h.isLinkFlag_unique hj hj').1
  · induction q using Quotient.inductionOn with
    | _ u =>
      obtain ⟨i, y, hu⟩ := (hK u.1).1 u.2
      have hiS : ∃ a, v i a = x := by
        obtain ⟨t, -, -, hv, -⟩ := hu
        exact ⟨_, hv⟩
      refine ⟨⟨i, hiS⟩, Quotient.sound ?_⟩
      obtain ⟨z, hz⟩ := (hex ⟨i, hiS⟩).choose_spec
      exact h.circleSetoid_of_isLinkFlag_left hz hu

/-- The points of a link are the edges at its vertex. -/
theorem numCircles_link_points (hX : IsExteriorData v) (hx : ¬ OnBoundary v x)
    {φ₀ : h.start.BoundaryFlag}
    (hK : ∀ φ,
      φ ∈ FlagMove.Component h.start.endPerm h.start.cornerPerm h.start.matePerm φ₀ ↔
      ∃ i y, h.IsLinkFlag x φ i y) :
    numCircles (FlagMove.componentPerm₁ h.start.endPerm h.start.cornerPerm h.start.matePerm φ₀)
      (FlagMove.componentPerm₂ h.start.endPerm h.start.cornerPerm h.start.matePerm φ₀) =
      Nat.card {y // y ≠ x ∧ ∃ i a b, v i a = x ∧ v i b = y} := by
  have hex : ∀ y : {y // y ≠ x ∧ ∃ i a b, v i a = x ∧ v i b = y},
      ∃ u : FlagMove.Component h.start.endPerm h.start.cornerPerm h.start.matePerm φ₀,
        ∃ i, h.IsLinkFlag x u.1 i y.1 := by
    rintro ⟨y, hne, i, a, b, ha, hb⟩
    obtain ⟨u, e, hu, hue⟩ := exists_cornerEnd a b fun e => hne (hb.symm.trans (e ▸ ha))
    have hu₁ := fst_eq_of_region_eq_triangle _ _ hu
    obtain ⟨φ, hφ, hφe⟩ :=
      h.exists_flag_tetraDart hx (i := i) (t := u) e (hu₁.symm ▸ hu) (hu₁.symm ▸ ha)
    have hl : h.IsLinkFlag x φ i y :=
      ⟨u, hφ, hu₁.symm ▸ hu, hu₁.symm ▸ ha, by rw [hφe, hue, hb]⟩
    exact ⟨⟨φ, (hK φ).2 ⟨_, _, hl⟩⟩, _, hl⟩
  rw [numCircles, FlagMove.componentPerm₁, FlagMove.componentPerm₂,
    FlagMove.circleSetoid_subtypePerm]
  refine (Nat.card_congr (Equiv.ofBijective (fun y => Quotient.mk _ (hex y).choose)
    ⟨fun y z hyz => ?_, fun q => ?_⟩)).symm
  · obtain ⟨i, hi⟩ := (hex y).choose_spec
    simp only at hyz
    have hrel := Quotient.exact hyz
    obtain ⟨j, hj⟩ := (h.exists_isLinkFlag_iff_right hx hrel y.1).1 ⟨i, hi⟩
    obtain ⟨j', hj'⟩ := (hex z).choose_spec
    exact Subtype.ext (h.isLinkFlag_unique hj hj').2
  · induction q using Quotient.inductionOn with
    | _ u =>
      obtain ⟨i, y, hu⟩ := (hK u.1).1 u.2
      have hyY : y ≠ x ∧ ∃ i a b, v i a = x ∧ v i b = y := by
        obtain ⟨t, -, -, hv, hy⟩ := hu
        exact ⟨fun e => cornerEnd_ne t u.1.2 (h.injective i (hy.symm.trans (e.trans hv.symm))),
          i, _, _, hv, hy.symm⟩
      refine ⟨⟨y, hyY⟩, Quotient.sound ?_⟩
      obtain ⟨j, hj⟩ := (hex ⟨y, hyY⟩).choose_spec
      exact h.circleSetoid_of_isLinkFlag_right hX hx hj hu

/-- A link has six flags in each tetrahedron at its vertex. -/
theorem card_link_flags (hx : ¬ OnBoundary v x) {φ₀ : h.start.BoundaryFlag}
    (hK : ∀ φ,
      φ ∈ FlagMove.Component h.start.endPerm h.start.cornerPerm h.start.matePerm φ₀ ↔
      ∃ i y, h.IsLinkFlag x φ i y) :
    Nat.card (FlagMove.Component h.start.endPerm h.start.cornerPerm h.start.matePerm φ₀) =
      6 * Nat.card {i : Fin n // ∃ a, v i a = x} := by
  choose a ha using fun i : {i : Fin n // ∃ a, v i a = x} => i.2
  let T :=
    (Σ i : {i : Fin n // ∃ a, v i a = x}, {t : Dart // region t = .triangle (a i)}) × Bool
  have hfl : ∀ p : T,
      ∃ u : FlagMove.Component h.start.endPerm h.start.cornerPerm h.start.matePerm φ₀,
        u.1.1.1 = h.tetraDart p.1.1.1 p.1.2.1 ∧ u.1.2 = p.2 := by
    rintro ⟨⟨i, t, ht⟩, e⟩
    have ht₁ := fst_eq_of_region_eq_triangle _ _ ht
    obtain ⟨φ, hφ, hφe⟩ :=
      h.exists_flag_tetraDart hx (i := i.1) (t := t) e (ht₁.symm ▸ ht) (ht₁.symm ▸ ha i)
    exact ⟨⟨φ, (hK φ).2 ⟨_, _, t, hφ, ht₁.symm ▸ ht, ht₁.symm ▸ ha i, rfl⟩⟩, hφ, hφe⟩
  choose F hF₁ hF₂ using hfl
  have hbij : Function.Bijective F := by
    refine ⟨fun p q hpq => ?_, fun u => ?_⟩
    · obtain ⟨⟨i, t, ht⟩, e⟩ := p
      obtain ⟨⟨j, s, hs⟩, e'⟩ := q
      have h2 : e = e' := (hF₂ _).symm.trans ((congrArg (fun w => w.1.2) hpq).trans (hF₂ _))
      obtain ⟨hij, hts⟩ := h.tetraDart_inj
        ((hF₁ ⟨⟨i, t, ht⟩, e⟩).symm.trans
          ((congrArg (fun w => w.1.1.1) hpq).trans (hF₁ _)))
      obtain rfl : i = j := Subtype.ext hij
      obtain rfl : t = s := hts
      rw [h2]
    · obtain ⟨i, y, t, ht, hr, hv, -⟩ := (hK u.1).1 u.2
      have hta : t.1 = a ⟨i, t.1, hv⟩ := h.injective i (hv.trans (ha ⟨i, t.1, hv⟩).symm)
      exact ⟨⟨⟨⟨i, t.1, hv⟩, t, hta ▸ hr⟩, u.1.2⟩,
        Subtype.ext (Prod.ext (Subtype.ext ((hF₁ _).trans ht.symm)) (hF₂ _))⟩
  rw [← Nat.card_congr (Equiv.ofBijective F hbij), Nat.card_prod, Nat.card_sigma,
    Finset.sum_const_nat (m := 3) fun i _ => ?_, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, Finset.card_univ, ← Nat.card_eq_fintype_card]
  · ring
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_triangle_darts]

/-- **The caps of the first stage of an exterior make spheres.** -/
theorem hasSphereCaps_start (hX : IsExteriorData v) : h.start.HasSphereCaps := by
  classical
  intro φ₀ hφ₀
  obtain ⟨i₀, t₀, ht₀, hr₀, hx⟩ := h.exists_tetraDart_of_cap hφ₀
  set x := v i₀ t₀.1 with hx'
  have hlink₀ : h.IsLinkFlag x φ₀ i₀ (v i₀ (cornerEnd t₀ φ₀.2)) :=
    ⟨t₀, ht₀, hr₀, rfl, rfl⟩
  have hK := h.mem_component_iff hX hx hlink₀
  have hsides :=
    (FlagMove.isFlagSurface_component h.start.isFlagSurface_boundary φ₀).card_eq_four_mul
  have hcard := h.card_link_flags hx hK
  have hY := hX.sphere_link x i₀ t₀.1 rfl hx
  unfold IsSphereAt FlagSurface.eulerChar
  rw [h.numCircles_link_points hX hx hK, h.numCircles_link_polygons hx hK]
  have e₂ : (numCircles (FlagMove.componentPerm₀ h.start.endPerm h.start.cornerPerm
      h.start.matePerm φ₀) (FlagMove.componentPerm₂ h.start.endPerm h.start.cornerPerm
      h.start.matePerm φ₀) : ℤ) * 4 = 6 * Nat.card {i : Fin n // ∃ a, v i a = x} := by
    exact_mod_cast (mul_comm _ _).trans (hsides.symm.trans hcard)
  omega

end IsStageData

end NormalSurfaces.Knottedness
