/-
The pieces of a sheet cut along the crossing and their ends.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.ForwardField
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.ChiMinus
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap.EulerBox
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap.Labels

/-!
# Pieces of a cut sheet

A piece is an open and closed part of the second sheet off the crossing.  Its two ends are the
parts of the crossing next to which it lies on either side.  A piece trimmed next to the crossing
keeps its Euler characteristic.

## Main definitions

* `Manifold3.JunkSwap.cutSheet`, `Manifold3.JunkSwap.IsSheetPiece`
* `Manifold3.JunkSwap.endSet`, `Manifold3.JunkSwap.band`, `Manifold3.JunkSwap.endBands`

## Main results

* `Manifold3.JunkSwap.IsSheetPiece.exists_hasEulerChar`
* `Manifold3.JunkSwap.IsSheetPiece.hasEulerChar_endBands`
* `Manifold3.JunkSwap.IsSheetPiece.hasEulerChar_trimmed`
-/

noncomputable section

open Set Filter Topology Real Metric
open scoped Manifold ContDiff
open Circle (phase CrossingFlows crossingBox crossingSet)

namespace Manifold3.JunkSwap

open Canon

/-- Two parts in disjoint open sets have the sum of their Euler characteristics. -/
theorem hasEulerChar_union_of_separated {M : Type} [TopologicalSpace M] {A A₁ A₂ O₁ O₂ : Set M}
    (hA : A = A₁ ∪ A₂) (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) (h₁ : A₁ ⊆ O₁) (h₂ : A₂ ⊆ O₂)
    (hd : Disjoint O₁ O₂) {a b : ℤ} (ha : HasEulerChar A₁ a) (hb : HasEulerChar A₂ b) :
    HasEulerChar A (a + b) := by
  have e₁ : A ∩ O₁ = A₁ := by
    rw [hA, union_inter_distrib_right, inter_eq_left.2 h₁,
      (hd.symm.mono_left h₂).inter_eq, union_empty]
  have e₂ : A ∩ O₂ = A₂ := by
    rw [hA, union_inter_distrib_right, inter_eq_left.2 h₂,
      (hd.mono_left h₁).inter_eq, empty_union]
  have : IsEmpty ↥(A ∩ (O₁ ∩ O₂)) := (isEmpty_subtype _).2 fun x hx => hd.le_bot hx.2
  have h := HasEulerChar.of_split hO₁ hO₂ (A := A) (hA ▸ union_subset_union h₁ h₂)
    (e₁.symm ▸ ha) (e₂.symm ▸ hb) hasEulerChar_of_isEmpty
  rwa [sub_zero] at h

variable {N : Type} [TopologicalSpace N] {f g : C(N, Circle)} {r : ℝ}

/-- The second sheet off the crossing. -/
def cutSheet (f g : C(N, Circle)) : Set N :=
  {x | g x = 1 ∧ f x ≠ 1}

/-- An open and closed part of the cut sheet. -/
structure IsSheetPiece (f g : C(N, Circle)) (X : Set N) : Prop where
  subset : X ⊆ cutSheet f g
  isClopen : IsClopen (Subtype.val ⁻¹' X : Set (cutSheet f g))

/-- The whole cut sheet is a piece. -/
theorem isSheetPiece_cutSheet (f g : C(N, Circle)) : IsSheetPiece f g (cutSheet f g) :=
  ⟨Subset.rfl, by rw [Subtype.coe_preimage_self]; exact isClopen_univ⟩

/-- The difference of two pieces is a piece. -/
theorem IsSheetPiece.diff {X Y : Set N} (hX : IsSheetPiece f g X) (hY : IsSheetPiece f g Y) :
    IsSheetPiece f g (X \ Y) :=
  ⟨sdiff_subset.trans hX.subset, hX.isClopen.diff hY.isClopen⟩

variable [ChartedSpace (EuclideanHalfSpace 3) N]

/-- The part of the crossing next to which a piece lies on one side. -/
def endSet (D : CrossingFlows f g r) (X : Set N) (s : Bool) : Set N :=
  {c | c ∈ crossingSet f g ∧ D.place c (arcEnd r s, 0) ∈ X}

/-- The part of the second sheet over a part of the crossing with first phase in `I`. -/
def band (D : CrossingFlows f g r) (K : Set N) (I : Set ℝ) : Set N :=
  {x | g x = 1 ∧ |phase f x| < r ∧ D.foot x ∈ K ∧ phase f x ∈ I}

/-- The part of a piece next to the crossing with first phase in `I` or `J`. -/
def endBands (D : CrossingFlows f g r) (X : Set N) (I J : Set ℝ) : Set N :=
  band D (endSet D X true) I ∪ band D (endSet D X false) J

variable (D : CrossingFlows f g r)

include D in
/-- A point of the second sheet with small first phase lies in the crossing box. -/
theorem mem_crossingBox_of_level {x : N} (hg : g x = 1) (hu : |phase f x| < r) :
    x ∈ crossingBox f g r :=
  ⟨hu, by rw [Circle.phase_eq_zero_iff.2 hg, abs_zero]; exact D.pos⟩

/-- A band is the crossing part times the phases. -/
theorem hasEulerChar_band {K : Set N} (hK : K ⊆ crossingSet f g) {I : Set ℝ}
    (hI : Convex ℝ I) (hne : I.Nonempty) (hIr : ∀ t ∈ I, |t| < r) {k : ℤ}
    (hk : HasEulerChar K k) : HasEulerChar (band D K I) k := by
  have : ContractibleSpace I := hI.contractibleSpace hne
  have h0 : |((0 : ℝ))| < r := by rw [abs_zero]; exact D.pos
  have hbox : ∀ x : band D K I, (x : N) ∈ crossingBox f g r :=
    fun x => mem_crossingBox_of_level D x.2.1 x.2.2.1
  refine (hk.prod_contractible (Y := I)).of_homeomorph
    { toFun := fun p => ⟨D.place p.1 (p.2, 0), ?_⟩
      invFun := fun x => (⟨D.foot x, x.2.2.2.1⟩, ⟨phase f (x : N), x.2.2.2.2⟩)
      left_inv := fun p => ?_
      right_inv := fun x => Subtype.ext ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · obtain ⟨e1, e2⟩ := D.phase_place (hK p.1.2) (q := ((p.2 : ℝ), 0)) (hIr _ p.2.2) h0
    exact ⟨Circle.phase_eq_zero_iff.1 e2, by rw [e1]; exact hIr _ p.2.2,
      by rw [D.foot_place (hK p.1.2) (hIr _ p.2.2) h0]; exact p.1.2, by rw [e1]; exact p.2.2⟩
  · obtain ⟨e1, -⟩ := D.phase_place (hK p.1.2) (q := ((p.2 : ℝ), 0)) (hIr _ p.2.2) h0
    exact Prod.ext (Subtype.ext (D.foot_place (hK p.1.2) (hIr _ p.2.2) h0)) (Subtype.ext e1)
  · have h := D.place_foot (x := (x : N))
    rwa [Circle.phase_eq_zero_iff.2 x.2.1] at h
  · exact (D.continuous_place.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_const))).subtype_mk _
  · have hfoot : Continuous fun x : band D K I => D.foot x := continuous_iff_continuousAt.2
      fun x => ((D.continuousOn_foot x (hbox x)).continuousAt
        ((Circle.isOpen_crossingBox f g r).mem_nhds (hbox x))).comp
          continuous_subtype_val.continuousAt
    have hu : Continuous fun x : band D K I => phase f (x : N) := continuous_iff_continuousAt.2
      fun x => ContinuousAt.comp (g := phase f)
        (Circle.continuousAt_phase f.continuous (D.abs_lt_half (hbox x).1))
        continuous_subtype_val.continuousAt
    exact (hfoot.subtype_mk _).prodMk (hu.subtype_mk _)

/-- Where the first phase has one sign the point is in an open set disjoint from the other. -/
theorem hasEulerChar_band_union {K L : Set N} (hK : K ⊆ crossingSet f g)
    (hL : L ⊆ crossingSet f g) {I J : Set ℝ} (hI : Convex ℝ I) (hIne : I.Nonempty)
    (hIr : I ⊆ Ioo 0 r) (hJ : Convex ℝ J) (hJne : J.Nonempty) (hJr : J ⊆ Ioo (-r) 0) {k l : ℤ}
    (hk : HasEulerChar K k) (hl : HasEulerChar L l) :
    HasEulerChar ↥(band D K I ∪ band D L J) (k + l) := by
  have hIr' : ∀ t ∈ I, |t| < r := fun t ht =>
    abs_lt.2 ⟨by linarith [(hIr ht).1, D.pos], (hIr ht).2⟩
  have hJr' : ∀ t ∈ J, |t| < r := fun t ht =>
    abs_lt.2 ⟨(hJr ht).1, by linarith [(hJr ht).2, D.pos]⟩
  refine hasEulerChar_union_of_separated rfl
    (O₁ := {x : N | 0 < (f x : ℂ).im}) (O₂ := {x : N | (f x : ℂ).im < 0})
    (isOpen_lt continuous_const
      (Complex.continuous_im.comp (continuous_subtype_val.comp f.continuous)))
    (isOpen_lt (Complex.continuous_im.comp (continuous_subtype_val.comp f.continuous))
      continuous_const) (fun x hx => ?_) (fun x hx => ?_)
    (disjoint_left.2 fun x (h : 0 < (f x : ℂ).im) (h' : (f x : ℂ).im < 0) => lt_asymm h h')
    (hasEulerChar_band D hK hI hIne hIr' hk) (hasEulerChar_band D hL hJ hJne hJr' hl)
  · exact (Circle.im_pos_iff (D.abs_lt_half hx.2.1)).2 (hIr hx.2.2.2).1
  · show (f x : ℂ).im < 0
    have hneg : phase f x < 0 := (hJr hx.2.2.2).2
    have h2 := D.abs_lt_half hx.2.1
    rw [← Circle.exp_phase f x, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos, (abs_lt.1 h2).1])

namespace IsSheetPiece

variable {X : Set N} (hX : IsSheetPiece f g X)

include hX

/-- Next to the crossing a piece is decided by its ends. -/
theorem mem_iff_foot {x : N} (hg : g x = 1) (hu : |phase f x| < r) (hne : phase f x ≠ 0) :
    x ∈ X ↔ D.foot x ∈ endSet D X (decide (0 < phase f x)) := by
  set c := D.foot x
  have hc : c ∈ crossingSet f g := D.foot_mem (mem_crossingBox_of_level D hg hu)
  set s := decide (0 < phase f x) with hs
  set I : Set ℝ := if s then Ioo 0 r else Ioo (-r) 0 with hI
  have hIc : IsPreconnected I := by
    rw [hI]; split_ifs <;> exact isPreconnected_Ioo
  have hIr : ∀ t ∈ I, |t| < r ∧ t ≠ 0 := fun t ht => by
    rw [hI] at ht
    split_ifs at ht
    · exact ⟨abs_lt.2 ⟨by linarith [ht.1, D.pos], ht.2⟩, ht.1.ne'⟩
    · exact ⟨abs_lt.2 ⟨ht.1, by linarith [ht.2, D.pos]⟩, ht.2.ne⟩
  have hxI : phase f x ∈ I := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hu
    rw [hI, hs]
    split_ifs with h
    · exact ⟨of_decide_eq_true h, h2⟩
    · exact ⟨h1, lt_of_le_of_ne (not_lt.1 fun hh => h (decide_eq_true hh)) hne⟩
  have heI : arcEnd r s ∈ I := by
    rw [hI]
    cases s <;> simp only [arcEnd, if_true, if_false, Bool.false_eq_true] <;> constructor <;>
      linarith [D.pos]
  have key := mem_iff_mem_of_isPreconnected hX.isClopen
    (hIc.image (fun t => D.place c (t, 0)) (D.continuous_place.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))).continuousOn)
    (by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨e1, e2⟩ := D.phase_place hc (q := (t, 0)) (hIr t ht).1 (by simpa using D.pos)
      exact ⟨Circle.phase_eq_zero_iff.1 e2, fun h => (hIr t ht).2
        (e1.symm.trans (Circle.phase_eq_zero_iff.2 h))⟩)
    (a := x) (b := D.place c (arcEnd r s, 0))
    ⟨phase f x, hxI, by
      conv_rhs => rw [← D.place_foot (x := x), Circle.phase_eq_zero_iff.2 hg]⟩
    (mem_image_of_mem _ heI)
  exact key.trans ⟨fun h => ⟨hc, h⟩, fun h => h.2⟩

/-- An end of a piece is a part of the crossing. -/
theorem isCrossingPart_endSet (s : Bool) : IsCrossingPart f g (endSet D X s) := by
  have hmem : ∀ c : crossingSet f g, D.place c (arcEnd r s, 0) ∈ cutSheet f g := fun c => by
    obtain ⟨e1, e2⟩ := D.phase_place c.2 (q := (arcEnd r s, 0))
      (by rw [abs_arcEnd D]; linarith [D.pos]) (by simpa using D.pos)
    refine ⟨Circle.phase_eq_zero_iff.1 e2, fun h => ?_⟩
    rw [Circle.phase_eq_zero_iff.2 h] at e1
    have := abs_arcEnd D s
    rw [show arcEnd r s = 0 from e1.symm, abs_zero] at this
    linarith [D.pos]
  let F : crossingSet f g → cutSheet f g := fun c => ⟨_, hmem c⟩
  have hF : Continuous F :=
    (D.continuous_place.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _
  refine ⟨fun c hc => hc.1, ?_⟩
  rw [show (Subtype.val ⁻¹' endSet D X s : Set (crossingSet f g)) = F ⁻¹' (Subtype.val ⁻¹' X) from
    Set.ext fun c => ⟨fun h => h.2, fun h => ⟨c.2, h⟩⟩]
  exact hX.isClopen.preimage hF

/-- The part of a piece with small first phase in two sets of either sign. -/
theorem inter_eq_endBands {I J : Set ℝ} (hI : I ⊆ Ioo 0 r) (hJ : J ⊆ Ioo (-r) 0) :
    X ∩ {x | |phase f x| < r ∧ phase f x ∈ I ∪ J} = endBands D X I J := by
  ext x
  constructor
  · rintro ⟨hx, hu, ht⟩
    have hg := (hX.subset hx).1
    rcases ht with ht | ht
    · have := (hX.mem_iff_foot D hg hu (hI ht).1.ne').1 hx
      rw [decide_eq_true (hI ht).1] at this
      exact Or.inl ⟨hg, hu, this, ht⟩
    · have := (hX.mem_iff_foot D hg hu (hJ ht).2.ne).1 hx
      rw [decide_eq_false (not_lt.2 (hJ ht).2.le)] at this
      exact Or.inr ⟨hg, hu, this, ht⟩
  · rintro (⟨hg, hu, hk, ht⟩ | ⟨hg, hu, hk, ht⟩)
    · exact ⟨(hX.mem_iff_foot D hg hu (hI ht).1.ne').2 (by rwa [decide_eq_true (hI ht).1]), hu,
        Or.inl ht⟩
    · exact ⟨(hX.mem_iff_foot D hg hu (hJ ht).2.ne).2
        (by rwa [decide_eq_false (not_lt.2 (hJ ht).2.le)]), hu, Or.inr ht⟩

omit hX in
/-- The bands at the two ends have the sum of the Euler characteristics of the ends. -/
theorem hasEulerChar_endBands {I J : Set ℝ} (hI : Convex ℝ I) (hIne : I.Nonempty)
    (hIr : I ⊆ Ioo 0 r) (hJ : Convex ℝ J) (hJne : J.Nonempty) (hJr : J ⊆ Ioo (-r) 0) {a b : ℤ}
    (ha : HasEulerChar (endSet D X true) a) (hb : HasEulerChar (endSet D X false) b) :
    HasEulerChar (endBands D X I J) (a + b) :=
  hasEulerChar_band_union D (fun _ hc => hc.1) (fun _ hc => hc.1) hI hIne hIr hJ hJne hJr ha hb

variable [T2Space N] [CompactSpace N] [IsManifold (𝓡∂ 3) ∞ N]
  (hfg : Circle.IsTransversePair f g) (o : Manifold.Orientation (𝓡∂ 3) N)

include D hfg o in
/-- A piece has an Euler characteristic. -/
theorem exists_hasEulerChar : ∃ p, HasEulerChar X p := by
  obtain ⟨c, hc⟩ := Circle.exists_hasChiMinus_fibre o hfg.contMDiff_right 1 fun x hx => by
    obtain ⟨Y, hY0, hY, -⟩ := hfg.exists_pos_right x hx
    exact ⟨Y, hY0, hY.ne'⟩
  have hS : IsClosed (g ⁻¹' {1}) := isClosed_singleton.preimage g.continuous
  obtain ⟨χ, hχ, -⟩ := DoubleSum.EulerBound.of_hasChiMinus hc (g ⁻¹' {1}) hS
    ⟨univ, isOpen_univ, (inter_univ _).symm⟩
  have hC := isSheetPiece_cutSheet f g
  obtain ⟨a, ha⟩ := (hC.isCrossingPart_endSet D true).exists_hasEulerChar D hfg.contMDiff_left
    hfg.contMDiff_right
  obtain ⟨b, hb⟩ := (hC.isCrossingPart_endSet D false).exists_hasEulerChar D hfg.contMDiff_left
    hfg.contMDiff_right
  have hr := D.pos
  have hne1 : (Ioo 0 r).Nonempty := nonempty_Ioo.2 hr
  have hne2 : (Ioo (-r) 0).Nonempty := nonempty_Ioo.2 (by linarith)
  have hI := hasEulerChar_endBands D (convex_Ioo _ _) hne1 Subset.rfl (convex_Ioo _ _) hne2
    Subset.rfl ha hb
  have e : g ⁻¹' {1} ∩ ({x | f x ≠ 1} ∩ {x | |phase f x| < r}) =
      endBands D (cutSheet f g) (Ioo 0 r) (Ioo (-r) 0) := by
    rw [← hC.inter_eq_endBands D Subset.rfl Subset.rfl]
    ext x
    constructor
    · rintro ⟨hg, hf, hu⟩
      refine ⟨⟨hg, hf⟩, hu, ?_⟩
      have hne : phase f x ≠ 0 := fun h => hf (Circle.phase_eq_zero_iff.1 h)
      obtain ⟨h1, h2⟩ := abs_lt.1 (show |phase f x| < r from hu)
      exact (lt_or_gt_of_ne hne).elim (fun h => Or.inr ⟨h1, h⟩) fun h => Or.inl ⟨h, h2⟩
    · rintro ⟨⟨hg, hf⟩, hu, -⟩
      exact ⟨hg, hf, hu⟩
  obtain ⟨u, v, hu, -, -⟩ := hχ.exists_split (U := {x | f x ≠ 1}) (V := {x | |phase f x| < r})
    (isOpen_ne_fun f.continuous continuous_const)
    (isOpen_lt (Circle.continuous_abs_phase f.continuous) continuous_const)
    (fun x _ => by
      by_cases h : f x = 1
      · right
        show |phase f x| < r
        rw [Circle.phase_eq_zero_iff.2 h, abs_zero]
        exact hr
      · exact Or.inl h)
    (c := a + b) (e ▸ hI)
  exact exists_hasEulerChar_of_isClopen hX.subset hX.isClopen hu

omit [T2Space N] [CompactSpace N] [IsManifold (𝓡∂ 3) ∞ N] in
/-- A piece trimmed next to the crossing keeps its Euler characteristic. -/
theorem hasEulerChar_trimmed {I J : Set ℝ} {ρ : ℝ} (hρ : ρ ∈ Ioo 0 r) (hI : Convex ℝ I)
    (hI₁ : Ioo ρ r ⊆ I) (hI₂ : I ⊆ Ioo 0 r) (hJ : Convex ℝ J) (hJ₁ : Ioo (-r) (-ρ) ⊆ J)
    (hJ₂ : J ⊆ Ioo (-r) 0) {a b p : ℤ} (ha : HasEulerChar (endSet D X true) a)
    (hb : HasEulerChar (endSet D X false) b) (hp : HasEulerChar X p) :
    HasEulerChar ↥{x | x ∈ X ∧ (|phase f x| < r → phase f x ∈ I ∪ J)} p := by
  set A := {x | x ∈ X ∧ (|phase f x| < r → phase f x ∈ I ∪ J)}
  set V : Set N := {x | |phase f x| < r}
  set W : Set N := {x | ρ < |phase f x|}
  have hV : IsOpen V := isOpen_lt (Circle.continuous_abs_phase f.continuous) continuous_const
  have hW : IsOpen W := isOpen_lt continuous_const (Circle.continuous_abs_phase f.continuous)
  have hcov : ∀ x, x ∈ V ∪ W := fun x => by
    rcases lt_or_ge |phase f x| r with h | h
    · exact Or.inl h
    · exact Or.inr (show ρ < _ by linarith [hρ.2])
  have hAW : A ∩ W = X ∩ W := Set.ext fun x => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hu => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hu
    rcases lt_abs.1 (show ρ < |phase f x| from h.2) with h3 | h3
    · exact Or.inl (hI₁ ⟨h3, h2⟩)
    · exact Or.inr (hJ₁ ⟨h1, by linarith⟩)⟩, h.2⟩⟩
  have hAV : A ∩ V = endBands D X I J := by
    rw [← hX.inter_eq_endBands D hI₂ hJ₂]
    exact Set.ext fun x => ⟨fun h => ⟨h.1.1, h.2, h.1.2 h.2⟩,
      fun h => ⟨⟨h.1, fun _ => h.2.2⟩, h.2.1⟩⟩
  have hXV : X ∩ V = endBands D X (Ioo 0 r) (Ioo (-r) 0) := by
    rw [← hX.inter_eq_endBands D Subset.rfl Subset.rfl]
    refine Set.ext fun x => ⟨fun h => ⟨h.1, h.2, ?_⟩, fun h => ⟨h.1, h.2.1⟩⟩
    obtain ⟨h1, h2⟩ := abs_lt.1 (show |phase f x| < r from h.2)
    have hne : phase f x ≠ 0 := fun h0 => (hX.subset h.1).2 (Circle.phase_eq_zero_iff.1 h0)
    exact (lt_or_gt_of_ne hne).elim (fun h => Or.inr ⟨h1, h⟩) fun h => Or.inl ⟨h, h2⟩
  have hXVW : X ∩ (V ∩ W) = endBands D X (Ioo ρ r) (Ioo (-r) (-ρ)) := by
    rw [← hX.inter_eq_endBands D (Ioo_subset_Ioo_left hρ.1.le)
      (Ioo_subset_Ioo_right (by linarith [hρ.1]))]
    refine Set.ext fun x => ⟨fun h => ⟨h.1, h.2.1, ?_⟩, fun h => ⟨h.1, h.2.1, ?_⟩⟩
    · obtain ⟨h1, h2⟩ := abs_lt.1 (show |phase f x| < r from h.2.1)
      exact (lt_abs.1 (show ρ < |phase f x| from h.2.2)).imp (fun h => ⟨h, h2⟩)
        fun h => ⟨h1, by linarith⟩
    · show ρ < |phase f x|
      exact lt_abs.2 (h.2.2.imp (fun h => h.1) fun h => by linarith [h.2])
  have hne : ∀ {l u : ℝ}, l < u → (Ioo l u).Nonempty := fun h => nonempty_Ioo.2 h
  have hmid := hasEulerChar_endBands D (convex_Ioo _ _) (hne hρ.2)
    (Ioo_subset_Ioo_left hρ.1.le) (convex_Ioo _ _) (hne (show -r < -ρ by linarith [hρ.2]))
    (Ioo_subset_Ioo_right (by linarith [hρ.1])) ha hb
  obtain ⟨u, v, hu, hv, hsum⟩ := hp.exists_split (U := V) (V := W) hV hW (fun x _ => hcov x)
    (hXVW ▸ hmid)
  have hu' := hasEulerChar_endBands D (convex_Ioo _ _) (hne D.pos) Subset.rfl (convex_Ioo _ _)
    (hne (by linarith [D.pos])) Subset.rfl ha hb
  rw [hXV] at hu
  have huab := hu.unique hu'
  have h1 : HasEulerChar ↥(A ∩ V) (a + b) := hAV ▸ hasEulerChar_endBands D hI
    ((hne hρ.2).mono hI₁) hI₂ hJ ((hne (show -r < -ρ by linarith [hρ.2])).mono hJ₁) hJ₂ ha hb
  have h2 : HasEulerChar ↥(A ∩ W) v := hAW.symm ▸ hv
  have h3 : HasEulerChar ↥(A ∩ (V ∩ W)) (a + b) := by
    rw [show A ∩ (V ∩ W) = X ∩ (V ∩ W) by
      rw [inter_comm V W, ← inter_assoc, hAW, inter_assoc]]
    exact hXVW ▸ hmid
  have := HasEulerChar.of_split hV hW (fun x _ => hcov x) h1 h2 h3
  rwa [show a + b + v - (a + b) = p by omega] at this

end IsSheetPiece

end Manifold3.JunkSwap

end
