/-
Generalized framed links with heights in the open unit interval.
-/
import Canon.Lemmas.Skein.RogerYang.Stack.Isotopy

/-!
# Heights in the open unit interval

The heights of a generalized framed link are arbitrary reals.  Every link is isotopic to one whose
heights lie in `(0, 1)`, and links of this kind that are isotopic are isotopic through such links.
Hence the classes of links with heights in `(0, 1)` are the classes of all links.

## Main results

* `Skein.RogerYang.Link.exists_isotopicB_heights`: a link is isotopic to one with heights in
  `(0, 1)`.
* `Skein.RogerYang.Link.eqvGen_isotopicInSlab_iff`: two such links have the same class if and
  only if a chain of isotopies keeping the heights in `(0, 1)` joins them.
* `Skein.RogerYang.LinkClass.slabEquiv`: the classes of such links are the classes of all links.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RogerYang

open TangleStack

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}

namespace Link

variable (V) in
/-- The generalized framed links whose heights lie in `(0, 1)`. -/
abbrev InSlab : Type _ :=
  {L : Link V // ∀ p ∈ L.1, p.2 ∈ Ioo (0 : ℝ) 1}

/-- Isotopy of links with heights in `(0, 1)` through links of this kind. -/
def IsotopicInSlab (L L' : InSlab V) : Prop :=
  ∃ (n m : ℕ) (c : ℝ → Fin n → ℝ × ℝ → Sbar × ℝ) (a : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ),
    IsSmoothBandDeformation ((𝓡 2).prod 𝓘(ℝ, ℝ)) c a ∧
    (∀ u ∈ Icc (0 : ℝ) 1, IsLinkParam V (c u) (a u)) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandSystemSet (c u) (a u), p.2 ∈ Ioo (0 : ℝ) 1) ∧
    L.1.1 = bandSystemSet (c 0) (a 0) ∧ L'.1.1 = bandSystemSet (c 1) (a 1)

/-- The image of a link under a change of heights with positive derivative. -/
def mapHeights (L : Link V) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (hd : ∀ t, 0 < deriv h t) :
    Link V :=
  ⟨Prod.map id h '' L.1, by
    obtain ⟨n, m, c, a, hc, e⟩ := L.2
    exact ⟨n, m, _, _, hc.prodMap_id hh hd, by rw [bandSystemSet_comp, e]⟩⟩

/-- The increasing change of heights of the real line onto heights in `(0, 1)`. -/
def squash (t : ℝ) : ℝ := Height.up (Height.down t)

theorem squash_mem (t : ℝ) : squash t ∈ Ioo (0 : ℝ) 1 :=
  ⟨Height.up_down_pos t, Height.up_down_lt_one t⟩

theorem contDiff_squash : ContDiff ℝ ∞ squash :=
  Height.contDiff_up.comp Height.contDiff_down

theorem deriv_squash_pos (t : ℝ) : 0 < deriv squash t :=
  Height.deriv_up_comp_down_pos t

/-- The link with heights in `(0, 1)` given by squashing the heights of a link. -/
def toSlab (L : Link V) : InSlab V :=
  ⟨L.mapHeights squash contDiff_squash deriv_squash_pos, by
    rintro _ ⟨p, -, rfl⟩
    exact squash_mem p.2⟩

theorem isotopicB_toSlab (L : Link V) : L.IsotopicB L.toSlab.1 := by
  refine isotopicB_push L _ _ (Hf := Height.mix id squash)
    (Height.contDiff_mix contDiff_id contDiff_squash)
    (Height.deriv_mix_pos differentiable_id (contDiff_squash.differentiable (by simp))
      (fun t => by simp) deriv_squash_pos) ?_ ?_
  · rw [show Height.mix id squash 0 = id from funext (Height.mix_zero _ _)]
    simp
  · rw [show Height.mix id squash 1 = squash from funext (Height.mix_one _ _)]
    rfl

/-- Every generalized framed link is isotopic to one with all its heights in `(0, 1)`. -/
theorem exists_isotopicB_heights (L : Link V) :
    ∃ L' : Link V, (∀ p ∈ L'.1, p.2 ∈ Ioo (0 : ℝ) 1) ∧ L.IsotopicB L' :=
  ⟨L.toSlab.1, L.toSlab.2, L.isotopicB_toSlab⟩

theorem IsotopicInSlab.isotopicB {L L' : InSlab V} (h : IsotopicInSlab L L') :
    L.1.IsotopicB L'.1 :=
  let ⟨n, m, c, a, hs, ht, _, e, e'⟩ := h
  ⟨n, m, c, a, hs, ht, e, e'⟩

/-- Isotopic links have squashed links that are isotopic among links with heights in `(0, 1)`. -/
theorem IsotopicB.toSlab {L L' : Link V} (h : L.IsotopicB L') :
    IsotopicInSlab L.toSlab L'.toSlab := by
  obtain ⟨n, m, c, a, hs, ht, e, e'⟩ := h
  refine ⟨n, m, fun u i => Prod.map id squash ∘ c u i, fun u j => Prod.map id squash ∘ a u j,
    isSmoothBandDeformation_push hs (contDiff_squash.comp contDiff_snd),
    fun u hu => (ht u hu).prodMap_id contDiff_squash deriv_squash_pos, fun u _ p hp => ?_, ?_, ?_⟩
  · rw [bandSystemSet_comp] at hp
    obtain ⟨q, -, rfl⟩ := hp
    exact squash_mem q.2
  · show Prod.map id squash '' L.1 = _
    rw [e, bandSystemSet_comp]
  · show Prod.map id squash '' L'.1 = _
    rw [e', bandSystemSet_comp]

/-- A link with heights in `(0, 1)` is isotopic to its squashed link among links of this kind. -/
theorem isotopicInSlab_toSlab (L : InSlab V) : IsotopicInSlab L L.1.toSlab := by
  obtain ⟨n, m, c, a, hc, e⟩ := L.1.2
  have hH := Height.contDiff_mix contDiff_id contDiff_squash
  have hd := Height.deriv_mix_pos differentiable_id (contDiff_squash.differentiable (by simp))
    (fun t => by simp) deriv_squash_pos
  refine ⟨n, m, fun u i => Prod.map id (Height.mix id squash u) ∘ c i,
    fun u j => Prod.map id (Height.mix id squash u) ∘ a j,
    isSmoothBandDeformation_push hc.isSmoothBandDeformation_const hH,
    fun u _ => hc.prodMap_id (Height.contDiff_mix_apply contDiff_id contDiff_squash u) (hd u),
    fun u _ p hp => ?_, ?_, ?_⟩
  · rw [bandSystemSet_comp, ← e] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact convex_Ioo (0 : ℝ) 1 (L.2 q hq) (squash_mem q.2)
      (sub_nonneg.2 (Real.smoothTransition.le_one u)) (Real.smoothTransition.nonneg u)
      (sub_add_cancel _ _)
  · rw [bandSystemSet_comp, show Height.mix id squash 0 = id from funext (Height.mix_zero _ _)]
    simpa using e
  · rw [bandSystemSet_comp, show Height.mix id squash 1 = squash from funext (Height.mix_one _ _),
      ← e]
    rfl

/-- Two links with heights in `(0, 1)` have the same class exactly when a chain of isotopies that
keep the heights in `(0, 1)` joins them. -/
theorem eqvGen_isotopicInSlab_iff (L L' : InSlab V) :
    Relation.EqvGen IsotopicInSlab L L' ↔ LinkClass.mk L.1 = LinkClass.mk L'.1 := by
  constructor
  · intro h
    induction h with
    | rel x y h => exact Quot.sound h.isotopicB
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  · intro h
    have key : ∀ {A B : Link V}, Relation.EqvGen IsotopicB A B →
        Relation.EqvGen IsotopicInSlab A.toSlab B.toSlab := by
      intro A B h
      induction h with
      | rel x y h => exact .rel _ _ h.toSlab
      | refl x => exact .refl _
      | symm x y _ ih => exact .symm _ _ ih
      | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'
    exact .trans _ _ _ (.rel _ _ (isotopicInSlab_toSlab L))
      (.trans _ _ _ (key (Quot.eqvGen_exact h)) (.symm _ _ (.rel _ _ (isotopicInSlab_toSlab L'))))

end Link

variable (V) in
/-- The isotopy classes of the links with heights in `(0, 1)` are those of all links. -/
def LinkClass.slabEquiv : Quot (Link.IsotopicInSlab (V := V)) ≃ LinkClass V where
  toFun := Quot.lift (fun L => LinkClass.mk L.1) fun _ _ h => Quot.sound h.isotopicB
  invFun := Quot.lift (fun L => Quot.mk _ L.toSlab) fun _ _ h => Quot.sound h.toSlab
  left_inv := Quot.ind fun L => (Quot.sound (Link.isotopicInSlab_toSlab L)).symm
  right_inv := Quot.ind fun L => (Quot.sound L.isotopicB_toSlab).symm

end Skein.RogerYang
