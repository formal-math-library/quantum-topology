/-
Chains of annuli and of a disc on the moduli spaces of surfaces with closed boundaries.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.DeformedPairs
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.OrientedPieces
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.SingleSurfaces
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.SurfaceCounts
import Canon.Models.FurtherNotions.FilledAnnulus

/-!
# Chains of annuli and discs

An annulus has no cohomology relative to its outgoing circle, and the constant function `1`
generates the cohomology of a disc.  So both give chains on the moduli spaces.

## Main definitions

* `FurtherNotions.OpenClosedModuli.annulus`: the chain of an annulus.
* `FurtherNotions.OpenClosedModuli.cap`: the chain of a disc with one incoming circle.

## Main results

* `FurtherNotions.OpenClosedModuli.comp_annulus_annulus`, `FurtherNotions.OpenClosedModuli.comp_cap_annulus`
-/

open Set Topology TopologicalSpace Manifold Function StatementNotions.OpenModuli
open StatementNotions.OpenModuli.ThinAnnulus (fullAnnulus)
open scoped Manifold ContDiff unitInterval

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

namespace RoundHoles

variable (E : RoundHoles 1)

/-- The factor by which the annulus is stretched from the centre of its hole. -/
def stretch (t : I) (x : E.region) : ℝ :=
  1 + t * (max 1 (3 / ‖centred x.1 - E.point 0‖) - 1)

theorem one_le_stretch (t : I) (x : E.region) : 1 ≤ E.stretch t x :=
  le_add_of_nonneg_right (mul_nonneg t.2.1 (sub_nonneg.2 (le_max_left _ _)))

/-- The points of the annulus are moved away from the centre of the hole. -/
def moved (t : I) (x : E.region) : ℂ := E.point 0 + E.stretch t x * (centred x.1 - E.point 0)

theorem norm_moved_sub (t : I) (x : E.region) :
    ‖E.moved t x - E.point 0‖ = E.stretch t x * ‖centred x.1 - E.point 0‖ := by
  rw [moved, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (zero_le_one.trans (E.one_le_stretch t x))]

theorem norm_moved_lt (t : I) (x : E.region) : ‖E.moved t x‖ < 8 := by
  have hr : 0 < ‖centred x.1 - E.point 0‖ := norm_pos_iff.2 (E.sub_ne_zero x)
  obtain h | h := le_total 3 ‖centred x.1 - E.point 0‖
  · rw [moved, stretch, max_eq_left ((div_le_one hr).2 h), sub_self, mul_zero, add_zero,
      Complex.ofReal_one, one_mul, add_sub_cancel]
    exact (E.mem_region.1 x.2).1
  · have h1 := norm_sub_norm_le (E.moved t x) (E.point 0)
    have h2 : E.stretch t x ≤ 3 / ‖centred x.1 - E.point 0‖ := by
      rw [stretch, max_eq_right ((one_le_div hr).2 h)]
      nlinarith [t.2.1, t.2.2, (one_le_div hr).2 h]
    have h3 := (le_div_iff₀ hr).1 h2
    rw [norm_moved_sub] at h1
    linarith [E.norm_point_lt]

theorem moved_mem (t : I) (x : E.region) : ofCentred (E.moved t x) ∈ E.region := by
  refine E.mem_region.2 ?_
  rw [centred_ofCentred ((E.norm_moved_lt t x).le.trans (by norm_num))]
  refine ⟨E.norm_moved_lt t x, fun i => ?_⟩
  rw [Subsingleton.elim i 0, norm_moved_sub]
  exact ((E.mem_region.1 x.2).2 0).trans_le (le_mul_of_one_le_left (norm_nonneg _)
    (E.one_le_stretch t x))

theorem one_lt_norm_moved {t : I} {x : E.region} (hx : 1 < ‖centred x.1‖) :
    1 < ‖E.moved t x‖ := by
  have h1 := E.one_le_stretch t x
  have h2 := norm_add_le (E.moved t x) (((E.stretch t x - 1 : ℝ) : ℂ) * E.point 0)
  rw [show E.moved t x + ((E.stretch t x - 1 : ℝ) : ℂ) * E.point 0 = E.stretch t x * centred x.1 by
    rw [moved]; push_cast; ring, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (zero_le_one.trans h1), Real.norm_of_nonneg (sub_nonneg.2 h1)] at h2
  have h3 := mul_lt_mul_of_pos_left hx (one_pos.trans_le h1)
  have h4 := mul_le_mul_of_nonneg_left E.norm_point_lt.le (sub_nonneg.2 h1)
  linarith

theorem one_lt_norm_moved_one (x : E.region) : 1 < ‖E.moved 1 x‖ := by
  have hr : 0 < ‖centred x.1 - E.point 0‖ := norm_pos_iff.2 (E.sub_ne_zero x)
  have h1 := norm_sub_le (E.moved 1 x) (E.point 0)
  have h2 : 3 ≤ E.stretch 1 x * ‖centred x.1 - E.point 0‖ := by
    rw [stretch, Icc.coe_one, one_mul, add_sub_cancel]
    exact (div_le_iff₀ hr).1 (le_max_right _ _)
  rw [norm_moved_sub] at h1
  linarith [E.norm_point_lt]

theorem continuous_moved : Continuous fun q : I × E.region => E.moved q.1 q.2 := by
  have h : Continuous fun q : I × E.region => centred q.2.1 :=
    continuous_centred.comp (continuous_subtype_val.comp continuous_snd)
  refine continuous_const.add (.mul (Complex.continuous_ofReal.comp (continuous_const.add
    ((continuous_subtype_val.comp continuous_fst).mul (.sub (.max continuous_const (.div
      continuous_const (h.sub continuous_const).norm fun q => ?_)) continuous_const))))
        (h.sub continuous_const))
  exact (norm_pos_iff.2 (E.sub_ne_zero q.2)).ne'

variable (L : Type u) (n : ℕ)

theorem mem_outgoingEnds {b : ExtendedSimplex n} {x : E.region} :
    (b, x) ∈ outgoingEnds (E.family L n) ↔ 1 < ‖centred x.1‖ := by
  refine mk_mem_outgoingEnds_iff.trans ⟨?_, fun h => ?_⟩
  · rintro ⟨⟨k | k, z⟩, h⟩
    · exact h ▸ one_lt_norm_centred z
    · exact k.elim0
  · have h8 := (E.mem_region.1 x.2).1
    rw [norm_centred] at h h8
    exact ⟨⟨.inl (0 : Fin 1), ⟨x.1, h, h8⟩⟩, rfl⟩

variable {n}

/-- The deformation of the annulus into its outer part. -/
def move : C(I × E.region, E.region) where
  toFun q := ⟨ofCentred (E.moved q.1 q.2), E.moved_mem q.1 q.2⟩
  continuous_toFun := (continuous_ofCentred.comp E.continuous_moved).subtype_mk _

theorem centred_move (q : I × E.region) : centred (E.move q).1 = E.moved q.1 q.2 :=
  centred_ofCentred ((E.norm_moved_lt q.1 q.2).le.trans (by norm_num))

theorem move_zero (x : E.region) : E.move (0, x) = x := by
  refine Subtype.ext (centred_injective ?_)
  rw [centred_move, moved, stretch, Icc.coe_zero, zero_mul, add_zero, Complex.ofReal_one, one_mul,
    add_sub_cancel]

/-- An annulus can be deformed into its outer part. -/
theorem exists_isOne_of_forall_mem_iff {A : Set (ExtendedSimplex n × E.region)}
    (hA : ∀ q, q ∈ A ↔ 1 < ‖centred q.2.1‖) : ∃ o : PairOrientation A, o.IsOne := by
  let F : C(I × (ExtendedSimplex n × E.region), ExtendedSimplex n × E.region) :=
    .prodMk (.comp .fst .snd) (E.move.comp (.prodMk .fst (.comp .snd .snd)))
  let g : C(ExtendedSimplex n × E.region, ExtendedSimplex n × E.region) :=
    F.comp (.prodMk (.const _ 1) (.id _))
  let H : (ContinuousMap.id (ExtendedSimplex n × E.region)).Homotopy g :=
    { toContinuousMap := F
      map_zero_left := fun q => Prod.ext rfl (E.move_zero q.2)
      map_one_left := fun _ => rfl }
  have h0 (t : I) (q : ExtendedSimplex n × E.region) (hq : q ∈ A) : H (t, q) ∈ A := by
    rw [hA] at hq ⊢
    exact (E.centred_move (t, q.2)).symm ▸ E.one_lt_norm_moved hq
  have h1 (q : ExtendedSimplex n × E.region) : g q ∈ A := by
    rw [hA]
    exact (E.centred_move (1, q.2)).symm ▸ E.one_lt_norm_moved_one q.2
  exact PairOrientation.exists_isOne_of_homotopy H h0 h1

variable (n)

/-- An annulus has no cohomology relative to its outgoing circle. -/
theorem exists_isOne : ∃ o : PairOrientation (outgoingEnds (E.family L n)), o.IsOne :=
  E.exists_isOne_of_forall_mem_iff fun _ => E.mem_outgoingEnds L n

end RoundHoles

section Gluing

variable {L : Type u} {α β γ : OpenClosedBoundary L} {n : ℕ}

/-- Gluing surfaces without cohomology relative to their outgoing boundaries gives such a surface. -/
theorem isComposite_of_isOne {x : OrientedFamily α β n} {y : OrientedFamily β γ n}
    {z : OrientedFamily α γ n} {i j} (h : OpenClosedFamily.IsComposite x.1 y.1 z.1 i j)
    (hx : x.2.IsOne) (hy : y.2.IsOne) (hz : z.2.IsOne) : x.IsComposite y z := by
  have H := isPairGluing_composite h
  obtain ⟨o, ho⟩ := H.exists_isGlued x.2 y.2
  suffices o = z.2 from ⟨i, j, h, this ▸ ho⟩
  obtain ⟨X, a⟩ := x
  obtain ⟨Y, b⟩ := y
  obtain ⟨a, rfl⟩ := a.exists_toPair_eq
  obtain ⟨b, rfl⟩ := b.exists_toPair_eq
  have := H.nonempty_res
  obtain ⟨o, rfl⟩ := o.exists_toPair_eq
  exact (Orientation.isOne_toPair.2 (H.isOne (H.isGlued_toPair_iff.1 ho)
    (Orientation.isOne_toPair.1 hx) (Orientation.isOne_toPair.1 hy))).unique hz

/-- Gluing to a surface without cohomology relative to its outgoing boundaries preserves the
orientation given by a positive function. -/
theorem isComposite_of_isPositive {x : OrientedFamily α β n} {Y : OpenClosedFamily β γ n}
    {Z : OpenClosedFamily α γ n} {i j} (h : OpenClosedFamily.IsComposite x.1 Y Z i j)
    (hx : x.2.IsOne) {b : Orientation (relCoboundary (outgoingEnds Y))} (hb : b.IsPositive)
    {c : Orientation (relCoboundary (outgoingEnds Z))} (hc : c.IsPositive) :
    x.IsComposite ⟨Y, b.toPair⟩ ⟨Z, c.toPair⟩ := by
  have H := isPairGluing_composite h
  obtain ⟨o, ho⟩ := H.exists_isGlued x.2 b.toPair
  suffices o = c.toPair from ⟨i, j, h, this ▸ ho⟩
  obtain ⟨X, a⟩ := x
  obtain ⟨a, rfl⟩ := a.exists_toPair_eq
  have := H.nonempty_res
  obtain ⟨o, rfl⟩ := o.exists_toPair_eq
  exact congrArg Orientation.toPair ((H.isPositive_of_left (H.isGlued_toPair_iff.1 ho)
    (Orientation.isOne_toPair.1 hx) hb).unique hc)

end Gluing

section Chains

variable (K : Type u) [CommRing K] (d : ℤ) (L : Type u)

/-- The boundary type of `k` circles. -/
abbrev circles (k : ℕ) : OpenClosedBoundary L := ⟨k, 0, Fin.elim0, Fin.elim0⟩

/-- The chain of the annulus with the hole `E`. -/
def annulus (E : RoundHoles 1) : SurfaceChains (det K d (circles L 1) (circles L 1)) :=
  surfaceChain (ofOriented ⟨E.family L 0, (E.exists_isOne L 0).choose⟩)

/-- Annuli are glued to annuli. -/
theorem comp_annulus_annulus (D E : RoundHoles 1) :
    comp K d _ _ _ (annulus K d L E) (annulus K d L D) = annulus K d L (D.comp E) :=
  comp_surfaceChain_ofOriented (isComposite_of_isOne (D.isComposite E L 0)
    (D.exists_isOne L 0).choose_spec (E.exists_isOne L 0).choose_spec
    ((D.comp E).exists_isOne L 0).choose_spec)

/-- An annulus is the thinnest one only if its hole is the unit disc. -/
theorem annulus_eq_thin_iff [Nontrivial K] {E : RoundHoles 1} :
    annulus K d L E = thin K d (.refl (circles L 1)) ↔ E.point 0 = 0 ∧ E.factor 0 = 1 := by
  refine ⟨fun h => ?_, fun ⟨h0, h1⟩ => ?_⟩
  · have key {w : ℂ} (h1 : 1 < ‖w‖) (h8 : ‖w‖ < 8) : E.point 0 + E.factor 0 * w = w := by
      obtain ⟨z, rfl⟩ := exists_centred_eq h1 h8
      by_contra hz
      refine surfaceChain_ne_thin (x := ⟨E.family L 0, _⟩) (b := Classical.arbitrary _)
        (p := ⟨.inl (0 : Fin 1), z⟩) (fun H => hz ?_) h
      exact ((congrArg (fun x : E.region => centred x.1) H).trans (E.centred_incoming 0 z)).symm
    have h2 := key (w := 2) (by norm_num) (by norm_num)
    have h3 := key (w := 3) (by norm_num) (by norm_num)
    exact ⟨by linear_combination 3 * h2 - 2 * h3, by linear_combination h3 - h2⟩
  · have h (z : fullAnnulus) : E.outgoing z = E.incoming 0 z := by
      refine Subtype.ext (centred_injective ?_)
      rw [RoundHoles.centred_incoming, RoundHoles.place, h0, h1, one_mul, zero_add]
      rfl
    refine surfaceChain_ofOriented_of_isThin ⟨⟨fun b p => ?_, fun b x => ?_⟩,
      (E.exists_isOne L 0).choose_spec⟩
    · rw [EndPoint.map_refl]
      obtain ⟨k | k, z⟩ := p
      · obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact h z
      · exact k.elim0
    · obtain ⟨z, hz⟩ := RoundHoles.exists_incoming_eq (D := E) (i := 0) (x := x) (by
        rw [h0, h1, sub_zero, norm_one, mul_one]
        exact (E.mem_region.1 (show E.region from x).2).1)
      exact ⟨⟨.inl (0 : Fin 1), z⟩, hz⟩

theorem exists_isPositive_disc :
    ∃ o : Orientation (relCoboundary (outgoingEnds (CircleDisc.family L 0))), o.IsPositive := by
  have : SimplyConnectedSpace (ExtendedSimplex 0 × CircleDisc.disc) := SimplyConnectedSpace.prod
  refine Orientation.exists_isPositive (S := ExtendedSimplex 0 × CircleDisc.disc)
    (A := outgoingEnds (CircleDisc.family L 0)) fun q hq => ?_
  obtain ⟨k | k, -⟩ := OpenClosedModuli.mem_outgoingEnds.1 hq <;> exact k.elim0

/-- The chain of the disc with one incoming circle. -/
def cap : SurfaceChains (det K d (circles L 1) (circles L 0)) :=
  surfaceChain (ofOriented ⟨CircleDisc.family L 0, (exists_isPositive_disc L).choose.toPair⟩)

/-- A disc that is glued to an annulus remains a disc. -/
theorem comp_cap_annulus (E : RoundHoles 1) :
    comp K d _ _ _ (cap K d L) (annulus K d L E) = cap K d L := by
  have ho := (exists_isPositive_disc L).choose_spec
  have h := isComposite_of_isPositive (x := ⟨E.family L 0, (E.exists_isOne L 0).choose⟩)
    (E.isComposite_disc L 0) (E.exists_isOne L 0).choose_spec ho ho
  exact comp_surfaceChain_ofOriented h

/-- The disc is no boundary. -/
theorem boundary_ne_cap [Nontrivial K] (c : SurfaceChains (det K d (circles L 1) (circles L 0))) :
    SurfaceChains.boundary (det K d (circles L 1) (circles L 0)) c ≠ cap K d L := fun h => by
  have : SimplyConnectedSpace (CircleDisc.family L 0).carrier :=
    inferInstanceAs (SimplyConnectedSpace CircleDisc.disc)
  have : IsEmpty (Fin (circles L 0).numClosed ⊕ Fin (circles L 0).numOpen) :=
    inferInstanceAs (IsEmpty (Fin 0 ⊕ Fin 0))
  obtain ⟨o, ho⟩ := exists_boundary_ne_of_simplyConnected K d (CircleDisc.family L 0)
  have := nonempty_res_outgoingEnds (CircleDisc.family L 0)
  obtain h1 | h1 := PairOrientation.eq_or_eq_neg (exists_isPositive_disc L).choose.toPair o
  · exact ho c (h1 ▸ h)
  · refine ho (((d.negOnePow : ℤ) : K) • c) ?_
    rw [map_smul, h, cap, h1, ← surfaceChain_ofOriented_neg ⟨_, -o⟩]
    exact congrArg (fun o => surfaceChain (ofOriented ⟨_, o⟩)) (PairOrientation.neg_neg o)

/-- The chain of a disc with round holes, oriented by `o`. -/
def holes {m : ℕ} [NeZero m] (D : RoundHoles m)
    (o : PairOrientation (outgoingEnds (D.family L 0))) :
    SurfaceChains (det K d (circles L m) (circles L 1)) :=
  surfaceChain (ofOriented ⟨D.family L 0, o⟩)

/-- An annulus that is glued to the outer circle moves the holes. -/
theorem exists_comp_annulus_holes {m : ℕ} [NeZero m] (D : RoundHoles m) (E : RoundHoles 1)
    (o : PairOrientation (outgoingEnds (D.family L 0))) : ∃ o',
      comp K d _ _ _ (annulus K d L E) (holes K d L D o) = holes K d L (D.comp E) o' := by
  have h := D.isComposite E L 0
  obtain ⟨o', ho⟩ := (isPairGluing_composite h).exists_isGlued o (E.exists_isOne L 0).choose
  exact ⟨o', comp_surfaceChain_ofOriented ⟨_, _, h, ho⟩⟩

end Chains

end FurtherNotions.OpenClosedModuli

end
