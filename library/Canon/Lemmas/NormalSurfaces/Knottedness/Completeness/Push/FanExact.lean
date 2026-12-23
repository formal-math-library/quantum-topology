/-
Closed cochains on the fan of a disc.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.FanZone
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.Potentials
import Canon.Lemmas.NormalSurfaces.Knottedness.Disc
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeSide

/-!
# Cochains on a fan

A closed cochain on the fan of a disc has values round the polygons. Along the edges that lose their
points these are corrected from the lakes at their ends, so that at the old points they come from a
potential of the disc; in the zones the links of the vertices, which are trees where every corner
holds a chosen end, carry them on. So the cochain is the change of values at the points.

## Main results

* `PatternedComplex.IsFanEnds.isExact_fan`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.IsFanEnds

open Equiv Function StateCircles

variable {C : PatternedComplex} {U : Finset (Fin C.size)} (h : IsFanEnds U) (Q : C.Pattern)
include h

/-- A closed cochain on the links of the vertices, equal across glued regions and zero at corners
without a chosen end, is the change of values kept across glued regions. -/
theorem exists_linkPotential {z : Fin C.size → ZMod 2}
    (hcorner : ∀ d, (∃ u ∈ U, C.vertexSetoid d u) → ∃ a ∈ U, C.rot.SameCycle d a)
    (hthird : ∀ a ∈ U, C.kind (C.rot (C.rot a)) ≠ .glued)
    (hclosed : ∀ d, z d + z (C.rot d) + z (C.rot (C.rot d)) = 0)
    (hglue : ∀ d, C.kind d = .glued → z (C.next (C.glue d)) = z d)
    (hbare : ∀ d, (∀ a ∈ U, ¬ C.rot.SameCycle d a) → z d = 0) :
    ∃ g : Fin C.size → ZMod 2, (∀ d, C.kind d = .glued → g (C.flip (C.glue d)) = g d) ∧
      ∀ d, z d = g d + g (C.rot⁻¹ d) := by
  let g : Fin C.size → ZMod 2 := fun d => if d ∈ U then 0
    else if C.rot⁻¹ d ∈ U then z d else if C.rot d ∈ U then z (C.rot d) else 0
  have hnone : ∀ {d}, d ∉ U → C.rot⁻¹ d ∉ U → C.rot d ∉ U →
      ∀ a ∈ U, ¬ C.rot.SameCycle d a := fun {d} h₁ h₂ h₃ a ha hda => by
    rw [rot_inv_apply] at h₂
    rcases sameCycle_rot_iff.1 hda with rfl | rfl | rfl
    exacts [h₁ ha, h₃ ha, h₂ ha]
  have hr : ∀ d, C.rot⁻¹ (C.rot⁻¹ d) = C.rot d := fun d => by
    rw [rot_inv_apply, rot_inv_apply, C.rot_rot_rot]
  have hr' : ∀ d, C.rot (C.rot⁻¹ d) = d := C.rot.apply_symm_apply
  refine ⟨g, fun d hk => ?_, fun d => ?_⟩
  · by_cases h₁ : d ∈ U
    · simp only [g, if_pos h₁, if_pos ((h.glue_mem d hk).2 h₁)]
    have h₁' : C.flip (C.glue d) ∉ U := fun e => h₁ ((h.glue_mem d hk).1 e)
    have hy : C.rot (C.flip (C.glue d)) = C.next (C.glue d) := rfl
    have hr₂ : C.rot⁻¹ (C.flip (C.glue d)) = C.rot (C.next (C.glue d)) := by
      rw [← hy, rot_inv_apply]
    by_cases h₂ : C.rot⁻¹ d ∈ U
    · have hyU : C.next (C.glue d) ∈ U := by
        rw [← h.glue_mem _ (kind_next_glue hk), flip_glue_next_glue hk]
        exact h₂
      simp only [g, if_neg h₁, if_pos h₂, if_neg h₁', hr₂, if_neg (h.corner _ hyU), hy,
        if_pos hyU, hglue d hk]
    by_cases h₃ : C.rot d ∈ U
    · exact absurd hk fun e => hthird _ h₃ (by rw [C.rot_rot_rot]; exact e)
    simp only [g, if_neg h₁, if_neg h₂, if_neg h₃, if_neg h₁']
    have hnot : ∀ a ∈ U, ¬ C.vertexSetoid d a := fun a ha hda => by
      obtain ⟨b, hb, hdb⟩ := hcorner d ⟨a, ha, hda⟩
      exact hnone h₁ h₂ h₃ b hb hdb
    have hv' : ∀ x, C.rot.SameCycle (C.flip (C.glue d)) x → x ∉ U := fun x hx hxU => by
      refine hnot x hxU (Setoid.trans' _ (Relation.EqvGen.rel _ _ (Or.inr ⟨hk, rfl⟩)) ?_)
      have hone : ∀ y, C.vertexSetoid y (C.rot y) := fun y =>
        Relation.EqvGen.rel _ _ (Or.inl rfl)
      show C.vertexSetoid (C.rot (C.flip (C.glue d))) x
      refine Setoid.trans' _ (Setoid.symm' _ (hone _)) ?_
      rcases sameCycle_rot_iff.1 hx with rfl | rfl | rfl
      exacts [Setoid.refl' _ _, hone _, Setoid.trans' _ (hone _) (hone _)]
    rw [if_neg (hv' _ (sameCycle_rot_iff.2 (.inr (.inr (rot_inv_apply _))))),
      if_neg (hv' _ (sameCycle_rot_iff.2 (.inr (.inl rfl))))]
  · by_cases h₁ : d ∈ U
    · have hn : C.rot d ∉ U := h.corner d h₁
      simp only [g, if_pos h₁, if_neg (h.rot_inv_notMem h₁), hr, if_neg hn, hr', zero_add]
    by_cases h₂ : C.rot⁻¹ d ∈ U
    · simp only [g, if_neg h₁, if_pos h₂, add_zero]
    by_cases h₃ : C.rot d ∈ U
    · have := hclosed d
      rw [← rot_inv_apply] at this
      simp only [g, if_neg h₁, if_neg h₂, if_pos h₃, hr]
      revert this
      generalize z d = u, z (C.rot d) = v, z (C.rot⁻¹ d) = w
      revert u v w
      decide
    simp only [g, if_neg h₁, if_neg h₂, if_neg h₃, hr, hr', hbare d (hnone h₁ h₂ h₃),
      add_zero]

/-- Values round the polygons of a fan are corrected at the old points from the ends in lakes of
the edges that lose their points. -/
private theorem exists_fanChain {H : Point (h.fan Q).count → ZMod 2}
    (hH : ∀ q, H ((h.fan Q).flipPoint q) = H q)
    (hlake : ∀ d ∈ U, ∃ u, C.endSetoid d u ∧ C.kind u = .lake) :
    ∃ a : Point Q.count → ZMod 2, (∀ p, a (Q.gluePoint p) = a p) ∧
      (∀ p, a p + a (Q.flipPoint p) = H (h.fanPoint Q p) + H (h.fanPoint Q (Q.flipPoint p))) ∧
      ∀ p, ¬ IsFanLost U p.1 → a (Q.flipPoint p) = a p := by
  let f : Point Q.count → ZMod 2 := fun p =>
    H (h.fanPoint Q p) + H (h.fanPoint Q (Q.flipPoint p))
  have hfree : ∀ p : Point Q.count, ¬ IsFanLost U p.1 → f p = 0 := fun p hp => by
    refine (congrArg (H (h.fanPoint Q p) + H ·) (h.flipPoint_fanPoint_of_free Q hp).symm).trans ?_
    exact (congrArg (H (h.fanPoint Q p) + ·) (hH _)).trans (CharTwo.add_self_eq_zero _)
  obtain ⟨a, haG, haF⟩ := exists_chainPotential (a := Q.flipPoint) (b := Q.gluePoint)
    Q.flipPoint_flipPoint Q.flipPoint_ne Q.gluePoint_gluePoint f
    (fun p => by simp only [f, Q.flipPoint_flipPoint, add_comm]) fun p hp => by
      have hlost : IsFanLost U p.1 := by_contra fun e => hp (hfree p e)
      have hedge : ∀ {d e}, C.endSetoid d e → circleSetoid C.flip C.glue d e := fun he =>
        Setoid.eqvGen_le (s := circleSetoid C.flip C.glue) (fun x _ ⟨_, e⟩ => e ▸
          Setoid.trans' _ (circleSetoid_right _ _ x) (circleSetoid_left _ _ _)) he
      obtain ⟨u, hu, hku⟩ : ∃ u, circleSetoid C.flip C.glue p.1 u ∧ C.kind u = .lake := by
        rcases hlost with hl | hl
        · obtain ⟨u, hu, hku⟩ := hlake _ hl
          exact ⟨u, hedge hu, hku⟩
        · obtain ⟨u, hu, hku⟩ := hlake _ hl
          exact ⟨u, Setoid.trans' _ (circleSetoid_left _ _ p.1) (hedge hu), hku⟩
      obtain ⟨q, hq, hpq⟩ := Q.exists_point_of_edge hu p rfl
      exact ⟨q, hpq, Q.gluePoint_eq_self (by rw [hq, hku]; decide)⟩
  refine ⟨a, haG, haF, fun p hp => (CharTwo.add_eq_zero.1 ?_).symm⟩
  rw [haF p, hfree p hp]

/-- The corrected values at the old points are up to a potential of the disc the cochain. -/
private theorem exists_oldPotential (hQ : Q.IsDisc) {z H : Point (h.fan Q).count → ZMod 2}
    (hz : (h.fan Q).IsClosedCochain z) (hHz : ∀ q, H q + H ((h.fan Q).arc q) = z q)
    {a : Point Q.count → ZMod 2} (haG : ∀ p, a (Q.gluePoint p) = a p)
    (haF : ∀ p, a p + a (Q.flipPoint p) = H (h.fanPoint Q p) + H (h.fanPoint Q (Q.flipPoint p))) :
    ∃ φ : Point Q.count → ZMod 2, (∀ p, φ (Q.flipPoint p) = φ p) ∧
      (∀ p, φ (Q.gluePoint p) = φ p) ∧
      ∀ p, φ p + φ (Q.arc p) = z (h.fanPoint Q p) + a p + a (Q.arc p) := by
  let T := h.fan Q
  let fp : Point Q.count → Point T.count := h.fanPoint Q
  obtain ⟨ψ', hψ'⟩ : ∃ ψ : Point Q.count → Multiplicative (ZMod 2),
      ∀ p, ψ p = .ofAdd (H (fp p) + a p) := ⟨_, fun _ => rfl⟩
  have hψside : ∀ p, z (fp p) + a p + a (Q.arc p) = H (fp p) + a p + (H (fp (Q.arc p)) +
      a (Q.arc p)) := fun p => by
    rw [← hHz, show T.arc (fp p) = fp (Q.arc p) from h.fan_arc_fanPoint Q p]
    ring
  obtain ⟨φ', hφF, hφG, hφA⟩ := Q.isBorderedSurface.exists_potential hQ.1.flags
    hQ.2.1 (hQ.2.2.imp fun p hp => Q.gluePoint_eq_self (by rw [hp]; decide)) (ψ := ψ')
    (fun p => by
      have := haF p
      rw [hψ', hψ']
      congr 1
      revert this
      simp only [fp]
      generalize H (h.fanPoint Q p) = u, H (h.fanPoint Q (Q.flipPoint p)) = v, a p = w,
        a (Q.flipPoint p) = t
      revert u v w t
      decide) fun p => by
      have h₁ := hψside p
      have h₂ := hψside (Q.gluePoint p)
      rw [Q.arc_gluePoint, haG, haG, show fp (Q.gluePoint p) = T.gluePoint (fp p) from
        (h.gluePoint_fanPoint Q p).symm, hz.glue] at h₂
      rw [Q.arc_gluePoint, hψ', hψ', hψ', hψ', haG, haG,
        show fp (Q.gluePoint p) = T.gluePoint (fp p) from (h.gluePoint_fanPoint Q p).symm,
        ← ofAdd_neg, ← ofAdd_add, ← ofAdd_neg, ← ofAdd_add]
      congr 1
      simp only [CharTwo.neg_eq]
      exact h₂.symm.trans h₁
  refine ⟨fun p => Multiplicative.toAdd (φ' p), fun p => congrArg Multiplicative.toAdd (hφF p),
    fun p => congrArg Multiplicative.toAdd (hφG p), fun p => ?_⟩
  have e := congrArg Multiplicative.toAdd (hφA p)
  simp only [hψ', toAdd_mul, toAdd_inv, toAdd_ofAdd, CharTwo.neg_eq] at e
  rw [hψside]
  exact e

omit h in
/-- The old point of a given number from the head of a dart. -/
private def oldPoint {i : ℕ} {d : Fin C.size} (hi : i < Q.count d) : Point Q.count :=
  ⟨d, ⟨Q.count d - 1 - i, by omega⟩⟩

open scoped Classical in
/-- The value of a number in a link: at a chosen end that of the old point, elsewhere that of the
zone. -/
private noncomputable def linkValue (H : Point (h.fan Q).count → ZMod 2)
    (a : Point Q.count → ZMod 2) (i : ℕ) (d : Fin C.size) : ZMod 2 :=
  if hi : i < fanLevel U Q.count d then
    if hd : d ∈ U then
      H (h.fanPoint Q (oldPoint Q (i := i) (d := d) (by rwa [← (h.fanLevel_mem Q hd).1]))) +
        a (oldPoint Q (i := i) (d := d) (by rwa [← (h.fanLevel_mem Q hd).1]))
    else H (h.zonePoint Q hi hd)
  else 0

/-- The change of the values of a number at a dart of a link. -/
private noncomputable def linkChange (H : Point (h.fan Q).count → ZMod 2)
    (a : Point Q.count → ZMod 2) (i : ℕ) (d : Fin C.size) : ZMod 2 :=
  h.linkValue Q H a i d + h.linkValue Q H a i (C.rot⁻¹ d)

section Links

variable {H : Point (h.fan Q).count → ZMod 2} {a : Point Q.count → ZMod 2}
  (hH : ∀ q, H ((h.fan Q).flipPoint q) = H q)
include hH

omit hH in
private theorem linkValue_zonePoint {i : ℕ} {d : Fin C.size} (hi : i < fanLevel U Q.count d)
    (hd : d ∉ U) : h.linkValue Q H a i d = H (h.zonePoint Q hi hd) := by
  simp only [linkValue, dif_pos hi, dif_neg hd]

/-- Beside a chosen end the changes are the corrections at its old points. -/
private theorem linkChange_of_mem
    (haF : ∀ p, a p + a (Q.flipPoint p) = H (h.fanPoint Q p) + H (h.fanPoint Q (Q.flipPoint p)))
    {i : ℕ} {d : Fin C.size} (hd : d ∈ U) (hi : i < Q.count d) :
    h.linkChange Q H a i d = a (oldPoint Q hi) ∧
      h.linkChange Q H a i (C.rot d) = a (Q.flipPoint (oldPoint Q hi)) := by
  have hl := (h.fanLevel_mem Q hd).1
  obtain ⟨e₁, e₂⟩ := h.fanPoint_flipPoint_of_mem Q (p := oldPoint Q hi) hd
  have hidx : Q.count (oldPoint Q hi).1 - 1 - (oldPoint Q hi).2.1 = i := by
    simp only [oldPoint]; omega
  have hvd : h.linkValue Q H a i d = H (h.fanPoint Q (oldPoint Q hi)) + a (oldPoint Q hi) := by
    simp only [linkValue, dif_pos (show i < fanLevel U Q.count d by omega), dif_pos hd]
  have hva : h.linkValue Q H a i (C.rot⁻¹ d) = H (h.fanPoint Q (oldPoint Q hi)) := by
    rw [h.linkValue_zonePoint Q (by rw [h.fanLevel_rot_inv Q]; omega) (h.rot_inv_notMem hd),
      ← hH (h.fanPoint Q _)]
    refine congrArg H ?_
    rw [e₂]
    exact h.zonePoint_congr Q rfl hidx.symm
  have hvb : h.linkValue Q H a i (C.rot d) =
      H (h.fanPoint Q (Q.flipPoint (oldPoint Q hi))) := by
    rw [h.linkValue_zonePoint Q (by rw [h.fanLevel_rot Q]; omega) (h.corner _ hd)]
    refine congrArg H ?_
    rw [e₁]
    exact h.zonePoint_congr Q rfl hidx.symm
  have := haF (oldPoint Q hi)
  constructor
  · simp only [linkChange, hvd, hva]
    generalize H (h.fanPoint Q (oldPoint Q hi)) = u, a (oldPoint Q hi) = w
    revert u w
    decide
  · simp only [linkChange]
    rw [show C.rot⁻¹ (C.rot d) = d from C.rot.symm_apply_apply d, hvd, hvb]
    revert this
    generalize H (h.fanPoint Q (oldPoint Q hi)) = u,
      H (h.fanPoint Q (Q.flipPoint (oldPoint Q hi))) = v, a (oldPoint Q hi) = w,
      a (Q.flipPoint (oldPoint Q hi)) = t
    revert u v w t
    decide

/-- Away from the chosen ends the changes are the cochain at the zone. -/
private theorem linkChange_zonePoint {z : Point (h.fan Q).count → ZMod 2}
    (hHz : ∀ q, H q + H ((h.fan Q).arc q) = z q) {i : ℕ} {d : Fin C.size}
    (hi : i < fanLevel U Q.count d) (hd : d ∉ U) (hd' : C.rot⁻¹ d ∉ U) :
    h.linkChange Q H a i d = z (h.zonePoint Q hi hd) := by
  simp only [linkChange]
  rw [h.linkValue_zonePoint Q hi hd,
    h.linkValue_zonePoint Q (by rwa [h.fanLevel_rot_inv Q]) hd', ← hHz,
    show (h.fan Q).arc _ = _ from h.arc_zonePoint Q hi hd hd', hH]

/-- Glued regions see the same changes. -/
private theorem linkChange_next_glue {z : Point (h.fan Q).count → ZMod 2}
    (hz : (h.fan Q).IsClosedCochain z) (hHz : ∀ q, H q + H ((h.fan Q).arc q) = z q)
    (haG : ∀ p, a (Q.gluePoint p) = a p)
    (haF : ∀ p, a p + a (Q.flipPoint p) = H (h.fanPoint Q p) + H (h.fanPoint Q (Q.flipPoint p)))
    {i : ℕ} {d : Fin C.size} (hk : C.kind d = .glued) :
    h.linkChange Q H a i (C.next (C.glue d)) = h.linkChange Q H a i d := by
  have hd' : C.next (C.glue d) = C.rot (C.flip (C.glue d)) := rfl
  by_cases hi : i < fanLevel U Q.count d
  swap
  · have hv0 : ∀ {x}, ¬ i < fanLevel U Q.count x → h.linkValue Q H a i x = 0 := fun hx => by
      simp only [linkValue, dif_neg hx]
    simp only [linkChange, hd']
    rw [show C.rot⁻¹ (C.rot (C.flip (C.glue d))) = C.flip (C.glue d) from
      C.rot.symm_apply_apply _]
    rw [hv0 hi, hv0 (x := C.rot⁻¹ d) (by rwa [h.fanLevel_rot_inv Q]),
      hv0 (x := C.rot _) (by rwa [h.fanLevel_rot Q, h.fanLevel_flip_glue Q hk]),
      hv0 (x := C.flip _) (by rwa [h.fanLevel_flip_glue Q hk])]
  have key : ∀ x, C.kind x = .glued → x ∈ U → i < Q.count x →
      h.linkChange Q H a i (C.next (C.glue x)) = h.linkChange Q H a i x := by
    intro x hkx hx hix
    have hx' := (h.glue_mem x hkx).2 hx
    have hcnt : Q.count (C.flip (C.glue x)) = Q.count x := by rw [Q.count_flip, Q.count_glue]
    show h.linkChange Q H a i (C.rot (C.flip (C.glue x))) = _
    rw [(h.linkChange_of_mem Q hH haF hx' (by rwa [hcnt])).2,
      (h.linkChange_of_mem Q hH haF hx hix).1]
    refine (congrArg a (Point.ext_val (q := Q.gluePoint (oldPoint Q hix)) ?_ ?_)).trans (haG _)
    · simp [oldPoint, C.flip_flip]
    · rw [Pattern.val_flipPoint, Pattern.val_gluePoint _ (by exact hkx)]
      simp only [oldPoint]
      omega
  by_cases hd : d ∈ U
  · exact key d hk hd (by rwa [← (h.fanLevel_mem Q hd).1])
  by_cases hr : C.rot⁻¹ d ∈ U
  · have he : C.next (C.glue d) ∈ U := by
      rw [← h.glue_mem _ (kind_next_glue hk), flip_glue_next_glue hk]
      exact hr
    have := key _ (kind_next_glue hk) he (by
      rw [← (h.fanLevel_mem Q he).1, hd', h.fanLevel_rot Q, h.fanLevel_flip_glue Q hk]
      exact hi)
    rw [next_glue_next_glue hk] at this
    exact this.symm
  · have he : C.next (C.glue d) ∉ U := fun e => hr <| by
      rw [← flip_glue_next_glue hk]
      exact (h.glue_mem _ (kind_next_glue hk)).2 e
    have he' : C.rot⁻¹ (C.next (C.glue d)) ∉ U := by
      rw [show C.rot⁻¹ (C.next (C.glue d)) = C.flip (C.glue d) from C.rot.symm_apply_apply _]
      exact fun e => hd ((h.glue_mem d hk).1 e)
    have hie : i < fanLevel U Q.count (C.next (C.glue d)) := by
      rw [hd', h.fanLevel_rot Q, h.fanLevel_flip_glue Q hk]
      exact hi
    rw [h.linkChange_zonePoint Q hH hHz hi hd hr, h.linkChange_zonePoint Q hH hHz hie he he',
      ← hz.glue (h.zonePoint Q hi hd), ← hz.arc (h.zonePoint Q hie he)]
    refine congrArg z ?_
    rw [show (h.fan Q).arc _ = _ from h.arc_zonePoint Q hie he he',
      show (h.fan Q).gluePoint _ = _ from h.gluePoint_zonePoint Q hi hd hk]
    exact congrArg (h.fan Q).flipPoint (h.zonePoint_congr Q (C.rot.symm_apply_apply _) rfl)

end Links

omit h in
open scoped Classical in
private theorem exists_mem_of_lt {i : ℕ} {d : Fin C.size} (hi : i < fanLevel U Q.count d) :
    ∃ u ∈ U, C.vertexSetoid d u := by
  by_contra hne
  push Not at hne
  rw [fanLevel_eq_zero Q hne] at hi
  omega

/-- For each number there are values round the vertices with the changes of the links, and with
those of a potential at the chosen ends. -/
private theorem exists_vertexPotential {H : Point (h.fan Q).count → ZMod 2}
    {a φ : Point Q.count → ZMod 2}
    (hcorner : ∀ d, (∃ u ∈ U, C.vertexSetoid d u) → ∃ a ∈ U, C.rot.SameCycle d a)
    (hthird : ∀ a ∈ U, C.kind (C.rot (C.rot a)) ≠ .glued)
    (hglue : ∀ i d, C.kind d = .glued →
      h.linkChange Q H a i (C.next (C.glue d)) = h.linkChange Q H a i d)
    (hφF : ∀ p, φ (Q.flipPoint p) = φ p) (hφG : ∀ p, φ (Q.gluePoint p) = φ p) :
    ∃ g₁ : ℕ → Fin C.size → ZMod 2,
      (∀ i d, C.kind d = .glued → i < fanLevel U Q.count d →
        g₁ i (C.flip (C.glue d)) = g₁ i d) ∧
      (∀ i d, i < fanLevel U Q.count d →
        g₁ i d + g₁ i (C.rot⁻¹ d) = h.linkChange Q H a i d) ∧
      ∀ i u (_ : u ∈ U) (hi : i < Q.count u), g₁ i u = φ (oldPoint Q hi) := by
  classical
  let zi := h.linkChange Q H a
  have hclosed : ∀ i d, zi i d + zi i (C.rot d) + zi i (C.rot (C.rot d)) = 0 := fun i d => by
    simp only [zi, linkChange, rot_inv_apply, C.rot_rot_rot]
    generalize h.linkValue Q H a i d = u, h.linkValue Q H a i (C.rot d) = v,
      h.linkValue Q H a i (C.rot (C.rot d)) = w
    revert u v w
    decide
  have hbare : ∀ i d, (∀ a ∈ U, ¬ C.rot.SameCycle d a) → zi i d = 0 := fun i d hd => by
    have h0 : ¬ i < fanLevel U Q.count d := fun hi => by
      obtain ⟨a, ha, hda⟩ := hcorner d (exists_mem_of_lt Q hi)
      exact hd a ha hda
    simp only [zi, linkChange, linkValue, dif_neg h0, h.fanLevel_rot_inv Q, add_zero]
  have hpot := fun i => h.exists_linkPotential hcorner hthird (hclosed i) (hglue i) (hbare i)
  choose g hgend hg using hpot
  let K : ℕ → Fin C.size → ZMod 2 := fun i u =>
    g i u + if hi : i < Q.count u then φ (oldPoint Q hi) else 0
  have hK : ∀ i {u v}, C.endSetoid u v → K i u = K i v := by
    intro i u v huv
    refine Setoid.eqvGen_le (s := Setoid.ker (K i)) ?_ huv
    rintro x _ ⟨hkx, rfl⟩
    have hcnt : Q.count (C.flip (C.glue x)) = Q.count x := by rw [Q.count_flip, Q.count_glue]
    show K i x = K i _
    simp only [K, hgend i x hkx, hcnt]
    split_ifs with hi
    · refine congrArg (g i x + ·) ?_
      rw [← hφG (oldPoint Q hi), ← hφF (Q.gluePoint (oldPoint Q hi))]
      refine congrArg φ (Point.ext_val (by simp [oldPoint]) ?_)
      rw [Pattern.val_flipPoint, Pattern.val_gluePoint _ (by exact hkx)]
      simp [oldPoint, Q.count_glue]
      omega
    · rfl
  let g₁ : ℕ → Fin C.size → ZMod 2 := fun i d =>
    g i d + if hi : ∃ u ∈ U, C.vertexSetoid d u then K i hi.choose else 0
  have hg₁ : ∀ i {d u}, u ∈ U → C.vertexSetoid d u → g₁ i d = g i d + K i u := by
    intro i d u hu hdu
    have hex : ∃ u ∈ U, C.vertexSetoid d u := ⟨u, hu, hdu⟩
    simp only [g₁, dif_pos hex]
    exact congrArg (g i d + ·) (hK i (h.unique _ hex.choose_spec.1 u hu
      (Setoid.trans' _ (Setoid.symm' _ hex.choose_spec.2) hdu)))
  refine ⟨g₁, fun i d hk hi => ?_, fun i d hi => ?_, fun i u hu hi => ?_⟩
  · obtain ⟨u, hu, hdu⟩ := exists_mem_of_lt Q hi
    have hv : C.vertexSetoid (C.flip (C.glue d)) u :=
      Setoid.trans' _ (Setoid.trans' _ (vertexSetoid_next _)
        (Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inr ⟨hk, rfl⟩)))) hdu
    rw [hg₁ i hu hv, hg₁ i hu hdu, hgend i d hk]
  · obtain ⟨u, hu, hdu⟩ := exists_mem_of_lt Q hi
    have hv : C.vertexSetoid (C.rot⁻¹ d) u := Setoid.trans' _
      (Relation.EqvGen.rel _ _ (Or.inl (C.rot.apply_symm_apply d).symm)) hdu
    rw [hg₁ i hu hv, hg₁ i hu hdu, show h.linkChange Q H a i d = _ from hg i d]
    generalize g i d = x, g i (C.rot⁻¹ d) = y, K i u = w
    revert x y w
    decide
  · rw [hg₁ i hu (Setoid.refl' _ _)]
    simp only [K, dif_pos hi, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

open scoped Classical in
/-- Values of a fan from values of the links and values of the old points. -/
private noncomputable def fanValue (g₁ : ℕ → Fin C.size → ZMod 2) (b : Point Q.count → ZMod 2)
    (q : Point (h.fan Q).count) : ZMod 2 :=
  if hl : q.2.1 < fanLevel U Q.count q.1 then g₁ q.2.1 q.1
  else if hh : fanCount U Q.count q.1 ≤ q.2.1 + fanLevel U Q.count (C.flip q.1) then
    g₁ (fanCount U Q.count q.1 - 1 - q.2.1) (C.flip q.1)
  else b ⟨q.1, ⟨q.2.1 - fanLevel U Q.count q.1, by
    have := fanCount_of_free Q (not_isFanLost_of_point Q (q : Point (fanCount U Q.count)))
    have : q.2.1 < fanCount U Q.count q.1 := q.2.2
    omega⟩⟩

private theorem fanValue_zonePoint {g₁ : ℕ → Fin C.size → ZMod 2} {b : Point Q.count → ZMod 2}
    {i : ℕ} {d : Fin C.size} (hi : i < fanLevel U Q.count d) (hd : d ∉ U) :
    h.fanValue Q g₁ b (h.zonePoint Q hi hd) = g₁ i d :=
  dif_pos hi

private theorem fanValue_flipPoint_zonePoint {g₁ : ℕ → Fin C.size → ZMod 2}
    {b : Point Q.count → ZMod 2} {i : ℕ} {d : Fin C.size} (hi : i < fanLevel U Q.count d)
    (hd : d ∉ U) : h.fanValue Q g₁ b ((h.fan Q).flipPoint (h.zonePoint Q hi hd)) = g₁ i d := by
  have := fanCount_of_free Q (h.free_of_level Q (by omega) hd)
  have e₁ : ((h.fan Q).flipPoint (h.zonePoint Q hi hd)).1 = C.flip d := Pattern.fst_flipPoint _ _
  have e₂ : ((h.fan Q).flipPoint (h.zonePoint Q hi hd)).2.1 = fanCount U Q.count d - 1 - i :=
    Pattern.val_flipPoint _ _
  have l₁ := congrArg (fanLevel U Q.count) e₁
  have l₂ := congrArg (fun x => fanLevel U Q.count (C.flip x)) e₁
  have l₃ := congrArg (fanCount U Q.count) e₁
  rw [C.flip_flip] at l₂
  rw [fanCount_flip] at l₃
  simp only [fanValue]
  rw [dif_neg (by omega), dif_pos (by omega)]
  exact congrArg₂ g₁ (by omega) (by rw [e₁, C.flip_flip])

section Values

variable {H : Point (h.fan Q).count → ZMod 2} {a φ : Point Q.count → ZMod 2}
  {g₁ : ℕ → Fin C.size → ZMod 2}
  (hg₁end : ∀ i d, C.kind d = .glued → i < fanLevel U Q.count d →
    g₁ i (C.flip (C.glue d)) = g₁ i d)
  (hφG : ∀ p, φ (Q.gluePoint p) = φ p) (haG : ∀ p, a (Q.gluePoint p) = a p)
include hg₁end hφG haG

omit hg₁end hφG haG in
/-- At an old point the value is that of the corrected potential. -/
private theorem fanValue_fanPoint (hH : ∀ q, H ((h.fan Q).flipPoint q) = H q)
    (haF : ∀ p, a p + a (Q.flipPoint p) = H (h.fanPoint Q p) + H (h.fanPoint Q (Q.flipPoint p)))
    (hg₁rot : ∀ i d, i < fanLevel U Q.count d →
      g₁ i d + g₁ i (C.rot⁻¹ d) = h.linkChange Q H a i d)
    (hg₁mem : ∀ i u (_ : u ∈ U) (hi : i < Q.count u), g₁ i u = φ (oldPoint Q hi))
    (hφF : ∀ p, φ (Q.flipPoint p) = φ p) (p : Point Q.count) :
    h.fanValue Q g₁ (fun p => φ p + a p) (h.fanPoint Q p) = φ p + a p := by
  have hp := p.2.2
  by_cases h₁ : p.1 ∈ U
  · have hi : Q.count p.1 - 1 - p.2.1 < Q.count p.1 := by omega
    have hpt : oldPoint Q hi = p := Point.ext_val rfl (by simp only [oldPoint]; omega)
    have hl := (h.fanLevel_mem Q h₁).1
    rw [← (h.fan Q).flipPoint_flipPoint (h.fanPoint Q p),
      show (h.fan Q).flipPoint (h.fanPoint Q p) = _ from (h.fanPoint_flipPoint_of_mem Q h₁).2,
      h.fanValue_flipPoint_zonePoint]
    have := hg₁rot (Q.count p.1 - 1 - p.2.1) p.1 (by omega)
    rw [(h.linkChange_of_mem Q hH haF h₁ hi).1, hg₁mem _ _ h₁ hi, hpt] at this
    rw [← this, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  by_cases h₂ : C.flip p.1 ∈ U
  · obtain ⟨p₀, rfl, h₀⟩ : ∃ p₀, Q.flipPoint p₀ = p ∧ p₀.1 ∈ U :=
      ⟨Q.flipPoint p, Q.flipPoint_flipPoint p, by rwa [Pattern.fst_flipPoint]⟩
    have hp₀ := p₀.2.2
    have hi : Q.count p₀.1 - 1 - p₀.2.1 < Q.count p₀.1 := by omega
    have hpt : oldPoint Q hi = p₀ := Point.ext_val rfl (by simp only [oldPoint]; omega)
    have hl := (h.fanLevel_mem Q h₀).1
    rw [show h.fanPoint Q (Q.flipPoint p₀) = _ from (h.fanPoint_flipPoint_of_mem Q h₀).1,
      h.fanValue_zonePoint, hφF]
    have := hg₁rot (Q.count p₀.1 - 1 - p₀.2.1) (C.rot p₀.1)
      (by rw [h.fanLevel_rot Q]; omega)
    rw [(h.linkChange_of_mem Q hH haF h₀ hi).2, hpt,
      show C.rot⁻¹ (C.rot p₀.1) = p₀.1 from C.rot.symm_apply_apply _, hg₁mem _ _ h₀ hi, hpt]
      at this
    rw [← this]
    linear_combination -CharTwo.add_self_eq_zero (φ p₀)
  · obtain ⟨e₁, e₂, -⟩ := h.fanPoint_of_free Q (not_or.2 ⟨h₁, h₂⟩)
    have l₁ := congrArg (fanLevel U Q.count) e₁
    have l₂ := congrArg (fun x => fanLevel U Q.count (C.flip x)) e₁
    have l₃ := congrArg (fanCount U Q.count) e₁
    have := fanCount_of_free Q (d := p.1) (not_or.2 ⟨h₁, h₂⟩)
    simp only [fanValue]
    rw [dif_neg (by omega), dif_neg (by omega)]
    congr 2 <;> exact Point.ext_val e₁ (by simp only; omega)

omit hg₁end hφG haG in
/-- The values are the same across the edges. -/
private theorem fanValue_flipPoint
    (hold : ∀ p, h.fanValue Q g₁ (fun p => φ p + a p) (h.fanPoint Q p) = φ p + a p)
    (hφF : ∀ p, φ (Q.flipPoint p) = φ p)
    (haf : ∀ p, ¬ IsFanLost U p.1 → a (Q.flipPoint p) = a p) (q : Point (h.fan Q).count) :
    h.fanValue Q g₁ (fun p => φ p + a p) ((h.fan Q).flipPoint q) =
      h.fanValue Q g₁ (fun p => φ p + a p) q := by
  rcases h.point_cases Q q with ⟨d, i, hi, hd, rfl | e⟩ | ⟨p, hp, rfl⟩
  · rw [h.fanValue_flipPoint_zonePoint, h.fanValue_zonePoint]
  · rw [e, h.fanValue_zonePoint, ← (h.fan Q).flipPoint_flipPoint q, e,
      h.fanValue_flipPoint_zonePoint]
  · rw [h.flipPoint_fanPoint_of_free Q hp, hold, hold, hφF, haf p hp]

/-- The values are the same across glued regions. -/
private theorem fanValue_gluePoint
    (hold : ∀ p, h.fanValue Q g₁ (fun p => φ p + a p) (h.fanPoint Q p) = φ p + a p)
    (hflip : ∀ q, h.fanValue Q g₁ (fun p => φ p + a p) ((h.fan Q).flipPoint q) =
      h.fanValue Q g₁ (fun p => φ p + a p) q) (q : Point (h.fan Q).count) :
    h.fanValue Q g₁ (fun p => φ p + a p) ((h.fan Q).gluePoint q) =
      h.fanValue Q g₁ (fun p => φ p + a p) q := by
  let T := h.fan Q
  let G := h.fanValue Q g₁ fun p => φ p + a p
  show G (T.gluePoint q) = G q
  have hzone : ∀ {i d} (hi : i < fanLevel U Q.count d) (hd : d ∉ U),
      G (T.gluePoint (h.zonePoint Q hi hd)) = g₁ i d := by
    intro i d hi hd
    by_cases hk : C.kind d = .glued
    · rw [show T.gluePoint _ = _ from h.gluePoint_zonePoint Q hi hd hk]
      exact (h.fanValue_flipPoint_zonePoint Q _ _).trans (hg₁end i d hk hi)
    · rw [T.gluePoint_eq_self (p := h.zonePoint Q hi hd) (by exact hk)]
      exact h.fanValue_zonePoint Q hi hd
  rcases h.point_cases Q q with ⟨d, i, hi, hd, rfl | e⟩ | ⟨p, hp, rfl⟩
  · exact (hzone hi hd).trans (h.fanValue_zonePoint Q hi hd).symm
  · have hG : G q = g₁ i d := by
      refine (hflip q).symm.trans ?_
      rw [e]
      exact h.fanValue_zonePoint Q hi hd
    by_cases hk : C.kind q.1 = .glued
    swap
    · rw [T.gluePoint_eq_self hk]
    have hd₀ : C.flip q.1 = d := by
      rw [← Pattern.fst_flipPoint T q, show T.flipPoint q = _ from e]
      rfl
    have hk' : C.kind (C.glue q.1) = .glued := by rw [C.kind_glue, hk]
    have hxd : C.flip (C.glue (C.glue q.1)) = d := by rw [C.glue_glue, hd₀]
    have hix : i < fanLevel U Q.count (C.glue q.1) := by
      rwa [← h.fanLevel_flip_glue Q hk', hxd]
    have hxU : C.glue q.1 ∉ U := fun e' => hd (hxd ▸ (h.glue_mem _ hk').2 e')
    have eq : q = T.gluePoint (h.zonePoint Q hix hxU) := by
      rw [show T.gluePoint _ = _ from h.gluePoint_zonePoint Q hix hxU hk',
        h.zonePoint_congr Q (he := hd) (hj := hi) hxd rfl, ← show T.flipPoint q = _ from e,
        T.flipPoint_flipPoint]
    rw [eq, T.gluePoint_gluePoint, hzone]
    exact h.fanValue_zonePoint Q _ _
  · rw [show T.gluePoint _ = _ from h.gluePoint_fanPoint Q p]
    show h.fanValue Q g₁ _ (h.fanPoint Q _) = h.fanValue Q g₁ _ (h.fanPoint Q p)
    rw [hold, hold, hφG, haG]

end Values

/-- On a fan of a disc every closed cochain is exact, when every chosen end reaches a lake. -/
theorem isExact_fan (hQ : Q.IsDisc)
    (hcorner : ∀ d, (∃ u ∈ U, C.vertexSetoid d u) → ∃ a ∈ U, C.rot.SameCycle d a)
    (hthird : ∀ a ∈ U, C.kind (C.rot (C.rot a)) ≠ .glued)
    (hlake : ∀ d ∈ U, ∃ u, C.endSetoid d u ∧ C.kind u = .lake) : (h.fan Q).IsExact := by
  intro z hz
  let T := h.fan Q
  obtain ⟨H, hH, hHz⟩ := hz.exists_polygonPotential
  obtain ⟨a, haG, haF, haf⟩ := h.exists_fanChain Q hH hlake
  obtain ⟨φ, hφF, hφG, hφA⟩ := h.exists_oldPotential Q hQ hz hHz haG haF
  obtain ⟨g₁, hg₁end, hg₁rot, hg₁mem⟩ := h.exists_vertexPotential Q hcorner hthird
    (fun i d hk => h.linkChange_next_glue Q hH hz hHz haG haF hk) hφF hφG
  let G := h.fanValue Q g₁ fun p => φ p + a p
  have hold : ∀ p, G (h.fanPoint Q p) = φ p + a p :=
    h.fanValue_fanPoint Q hH haF hg₁rot hg₁mem hφF
  have hflip := h.fanValue_flipPoint Q hold hφF haf
  refine ⟨G, hflip, h.fanValue_gluePoint Q hg₁end hφG haG hold hflip, fun q => ?_⟩
  have key : ∀ {i d} (hi : i < fanLevel U Q.count d) (hd : d ∉ U) (_ : C.rot⁻¹ d ∉ U),
      z (h.zonePoint Q hi hd) =
        G (h.zonePoint Q hi hd) + G (T.arc (h.zonePoint Q hi hd)) := by
    intro i d hi hd hd'
    rw [show T.arc _ = _ from h.arc_zonePoint Q hi hd hd']
    simp only [G, h.fanValue_zonePoint, h.fanValue_flipPoint_zonePoint]
    rw [hg₁rot i d hi, h.linkChange_zonePoint Q hH hHz hi hd hd']
  rcases h.corner_or_fanPoint Q q with hq | ⟨p, rfl⟩
  · rcases hq with ⟨hl, hd⟩ | ⟨hh, hd⟩
    · have hfree' := not_isFanLost_of_point Q q
      exact key (d := q.1) hl (fun e => hfree' (Or.inl e)) (by rwa [← flip_prev])
    · obtain ⟨hl, hd'⟩ := h.cornerMate_head_spec Q hh hd
      have e : T.arc q = h.cornerMate Q q := h.fan_arc_of_isCornerPoint Q (Or.inr ⟨hh, hd⟩)
      have hfree' := not_isFanLost_of_point Q (h.cornerMate Q q)
      have k := key (d := (h.cornerMate Q q).1) hl (fun e => hfree' (Or.inl e))
        (by rwa [← flip_prev])
      change z (h.cornerMate Q q) = G (h.cornerMate Q q) + G (T.arc (h.cornerMate Q q)) at k
      rw [← e, T.arc_arc, hz.arc] at k
      rw [k, add_comm]
  · show z (h.fanPoint Q p) = G (h.fanPoint Q p) + G (T.arc (h.fanPoint Q p))
    rw [show T.arc (h.fanPoint Q p) = h.fanPoint Q (Q.arc p) from h.fan_arc_fanPoint Q p, hold,
      hold, show φ p + a p + (φ (Q.arc p) + a (Q.arc p)) =
        φ p + φ (Q.arc p) + (a p + a (Q.arc p)) by ring, hφA]
    generalize z (h.fanPoint Q p) = u, a p = w, a (Q.arc p) = t
    revert u w t
    decide

end NormalSurfaces.Knottedness.PatternedComplex.IsFanEnds
