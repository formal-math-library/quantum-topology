/-
A fanned disc is a disc.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.FanExact

/-!
# The fan of a disc

The zones at one vertex are joined through the link of the vertex, so a fan of a connected
surface is connected. Where every corner at such a vertex holds a chosen end the links are trees,
and the disc is simply connected, hence a closed cochain on the fan is the change of values at its
points, and a fan of a disc is a disc.

## Main results

* `PatternedComplex.IsFanEnds.isConnected_fan`.
* `PatternedComplex.IsFanEnds.isDisc_fan`: the fan of a disc is a disc.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.IsFanEnds

open Equiv Function StateCircles

variable {C : PatternedComplex} {U : Finset (Fin C.size)} (h : IsFanEnds U) (Q : C.Pattern)
include h

/-- The zone of a dart, or of the dart after a chosen one. -/
def zoneRep (i : ℕ) (d : Fin C.size) (hi : i < fanLevel U Q.count d) :
    Point (h.fan Q).count :=
  if hd : d ∈ U then h.zonePoint Q (d := C.rot d) (i := i) (by rwa [h.fanLevel_rot Q])
    (h.corner _ hd)
  else h.zonePoint Q hi hd

/-- The points of a fan joined by its sides, edges and glued regions. -/
private def joinedSetoid : Setoid (Point (h.fan Q).count) :=
  Relation.EqvGen.setoid fun x y => y = (h.fan Q).arc x ∨ y = (h.fan Q).flipPoint x ∨
    y = (h.fan Q).gluePoint x

private theorem joined_arc (x : Point (h.fan Q).count) :
    h.joinedSetoid Q x ((h.fan Q).arc x) :=
  .rel _ _ (Or.inl rfl)

private theorem joined_flipPoint (x : Point (h.fan Q).count) :
    h.joinedSetoid Q x ((h.fan Q).flipPoint x) :=
  .rel _ _ (Or.inr (Or.inl rfl))

private theorem joined_gluePoint (x : Point (h.fan Q).count) :
    h.joinedSetoid Q x ((h.fan Q).gluePoint x) :=
  .rel _ _ (Or.inr (Or.inr rfl))

/-- Round a free corner the zones are joined. -/
private theorem joined_rot_inv {d : Fin C.size} {i : ℕ} (hi : i < fanLevel U Q.count d)
    (hd : d ∉ U) (hd' : C.rot⁻¹ d ∉ U) :
    h.joinedSetoid Q (h.zonePoint Q hi hd) (h.zonePoint Q (d := C.rot⁻¹ d) (i := i)
      (by rwa [h.fanLevel_rot_inv Q]) hd') := by
  have := h.joined_arc Q (h.zonePoint Q hi hd)
  rw [h.arc_zonePoint Q hi hd hd'] at this
  exact Setoid.trans' _ this (Setoid.symm' _ (h.joined_flipPoint Q _))

/-- One step of the rotation joins the zones of a vertex. -/
private theorem joined_zoneRep_rot (d : Fin C.size) (i : ℕ) (hi : i < fanLevel U Q.count d)
    (hj : i < fanLevel U Q.count (C.rot d)) :
    h.joinedSetoid Q (h.zoneRep Q i d hi) (h.zoneRep Q i (C.rot d) hj) := by
  by_cases hd : d ∈ U
  · rw [zoneRep, dif_pos hd, zoneRep, dif_neg (h.corner _ hd)]
  by_cases hr : C.rot d ∈ U
  · rw [zoneRep, dif_neg hd, zoneRep, dif_pos hr]
    have hd' : C.rot⁻¹ d ∉ U := by rw [rot_inv_apply]; exact h.corner _ hr
    have := h.joined_rot_inv Q hi hd hd'
    rwa [h.zonePoint_congr Q (rot_inv_apply d) rfl] at this
  · rw [zoneRep, dif_neg hd, zoneRep, dif_neg hr]
    have e : C.rot⁻¹ (C.rot d) = d := C.rot.symm_apply_apply d
    have := h.joined_rot_inv Q hj hr (by rwa [e])
    rw [h.zonePoint_congr Q (he := hd) (hj := hi) e rfl] at this
    exact Setoid.symm' _ this

/-- Glued regions join the zones of a vertex. -/
private theorem joined_zoneRep_glue (d : Fin C.size) (i : ℕ) (hk : C.kind d = .glued)
    (hi : i < fanLevel U Q.count d) (hj : i < fanLevel U Q.count (C.flip (C.glue d))) :
    h.joinedSetoid Q (h.zoneRep Q i d hi) (h.zoneRep Q i (C.flip (C.glue d)) hj) := by
  have free : ∀ (x : Fin C.size) (_ : C.kind x = .glued) (hx : i < fanLevel U Q.count x)
      (hxU : x ∉ U), h.joinedSetoid Q (h.zonePoint Q hx hxU)
        (h.zonePoint Q (d := C.flip (C.glue x)) (i := i)
          (by rwa [h.fanLevel_flip_glue Q ‹_›]) fun e => hxU ((h.glue_mem x ‹_›).1 e)) := by
    intro x hkx hx hxU
    have := h.joined_gluePoint Q (h.zonePoint Q hx hxU)
    rw [h.gluePoint_zonePoint Q hx hxU hkx] at this
    exact Setoid.trans' _ this (Setoid.symm' _ (h.joined_flipPoint Q _))
  by_cases hd : d ∈ U
  · have hd' := (h.glue_mem d hk).2 hd
    rw [zoneRep, dif_pos hd, zoneRep, dif_pos hd']
    have hk' : C.kind (C.rot (C.flip (C.glue d))) = .glued := kind_next_glue hk
    have e : C.flip (C.glue (C.rot (C.flip (C.glue d)))) = C.rot⁻¹ d := flip_glue_next_glue hk
    have h₁ := free _ hk' (by rwa [h.fanLevel_rot Q]) (h.corner _ hd')
    rw [h.zonePoint_congr Q (he := h.rot_inv_notMem hd) (hj := by rwa [h.fanLevel_rot_inv Q])
      e rfl] at h₁
    have hr : C.rot⁻¹ (C.rot⁻¹ d) = C.rot d := by
      rw [rot_inv_apply, rot_inv_apply, C.rot_rot_rot]
    have h₂ := h.joined_rot_inv Q (d := C.rot⁻¹ d) (by rwa [h.fanLevel_rot_inv Q])
      (h.rot_inv_notMem hd) (by rw [hr]; exact h.corner _ hd)
    rw [h.zonePoint_congr Q (he := h.corner _ hd) (hj := by rwa [h.fanLevel_rot Q]) hr rfl]
      at h₂
    exact Setoid.symm' _ (Setoid.trans' _ h₁ h₂)
  · rw [zoneRep, dif_neg hd, zoneRep, dif_neg fun e => hd ((h.glue_mem d hk).1 e)]
    exact free d hk hi hd

/-- The zones at one vertex are joined. -/
private theorem joined_zoneRep {d e : Fin C.size} (hde : C.vertexSetoid d e) :
    ∀ i (hi : i < fanLevel U Q.count d) (hj : i < fanLevel U Q.count e),
      h.joinedSetoid Q (h.zoneRep Q i d hi) (h.zoneRep Q i e hj) := by
  induction hde with
  | rel a b hab =>
    intro i hi hj
    rcases hab with rfl | ⟨hk, rfl⟩
    · exact h.joined_zoneRep_rot Q a i hi hj
    · exact Setoid.trans' _ (h.joined_zoneRep_glue Q a i hk hi
        (by rwa [h.fanLevel_flip_glue Q hk])) (h.joined_zoneRep_rot Q _ i _ hj)
  | refl a => exact fun i hi hj => Setoid.refl' _ _
  | symm a b _ ih => exact fun i hi hj => Setoid.symm' _ (ih i hj hi)
  | trans a b c hab _ ih ih' =>
    exact fun i hi hj => Setoid.trans' _ (ih i hi (by rwa [← h.fanLevel_congr Q hab]))
      (ih' i _ hj)

/-- A chosen end joins the two sides of a point on it. -/
private theorem joined_fanPoint_flipPoint {p : Point Q.count} (hp : p.1 ∈ U) :
    h.joinedSetoid Q (h.fanPoint Q p) (h.fanPoint Q (Q.flipPoint p)) := by
  obtain ⟨e₁, e₂⟩ := h.fanPoint_flipPoint_of_mem Q hp
  rw [e₁]
  refine Setoid.trans' _ (h.joined_flipPoint Q _) ?_
  rw [e₂]
  have hr : C.rot⁻¹ (C.rot⁻¹ p.1) = C.rot p.1 := by
    rw [rot_inv_apply, rot_inv_apply, C.rot_rot_rot]
  have := h.joined_rot_inv Q (d := C.rot⁻¹ p.1) (i := Q.count p.1 - 1 - p.2.1)
    (by rw [h.fanLevel_rot_inv Q, (h.fanLevel_mem Q hp).1]; have := p.2.2; omega)
    (h.rot_inv_notMem hp) (by rw [hr]; exact h.corner _ hp)
  rwa [h.zonePoint_congr Q hr rfl] at this

/-- A fan of a connected surface is connected. -/
theorem isConnected_fan (hQ : Q.IsConnected) : (h.fan Q).IsConnected := by
  classical
  let R := h.joinedSetoid Q
  have hold : ∀ p q, R (h.fanPoint Q p) (h.fanPoint Q q) := by
    intro p q
    induction hQ p q with
    | rel a b hab =>
      rcases hab with rfl | rfl | rfl
      · have := h.joined_arc Q (h.fanPoint Q a)
        rwa [h.fan_arc_fanPoint Q a] at this
      · by_cases ha : a.1 ∈ U
        · exact h.joined_fanPoint_flipPoint Q ha
        by_cases ha' : C.flip a.1 ∈ U
        · have := h.joined_fanPoint_flipPoint Q (p := Q.flipPoint a)
            (by rwa [Pattern.fst_flipPoint])
          rw [Q.flipPoint_flipPoint] at this
          exact Setoid.symm' R this
        · have := h.joined_flipPoint Q (h.fanPoint Q a)
          rwa [h.flipPoint_fanPoint_of_free Q (not_or.2 ⟨ha, ha'⟩)] at this
      · have := h.joined_gluePoint Q (h.fanPoint Q a)
        rwa [h.gluePoint_fanPoint Q a] at this
    | refl a => exact Setoid.refl' R _
    | symm a b _ ih => exact Setoid.symm' R ih
    | trans a b c _ _ ih ih' => exact Setoid.trans' R ih ih'
  have hall : ∀ q, ∃ p, R q (h.fanPoint Q p) := by
    intro q
    rcases h.point_cases Q q with ⟨d, i, hi, hd, hq⟩ | ⟨p, -, hp⟩
    · obtain ⟨u, hu, hdu⟩ : ∃ u ∈ U, C.vertexSetoid d u := by
        by_contra hne
        push Not at hne
        rw [fanLevel_eq_zero Q hne] at hi
        omega
      have hl := h.fanLevel_eq Q hu hdu
      let p : Point Q.count := ⟨u, ⟨Q.count u - 1 - i, by omega⟩⟩
      refine ⟨Q.flipPoint p, Setoid.trans' R ?_ (Setoid.trans' R (h.joined_zoneRep Q hdu i hi
        (by rw [(h.fanLevel_mem Q hu).1]; omega)) ?_)⟩
      · rw [zoneRep, dif_neg hd]
        rcases hq with rfl | e
        · exact Setoid.refl' R _
        · rw [← e]
          exact h.joined_flipPoint Q q
      · rw [(h.fanPoint_flipPoint_of_mem Q (p := p) hu).1, zoneRep, dif_pos hu,
          h.zonePoint_congr Q (hj := by
            rw [h.fanLevel_rot Q, (h.fanLevel_mem Q hu).1]; simp only [p]; omega)
            (he := h.corner _ hu) (e := C.rot p.1) (j := Q.count p.1 - 1 - p.2.1) rfl
            (by simp only [p]; omega)]
    · exact ⟨p, hp ▸ Setoid.refl' R _⟩
  intro x y
  obtain ⟨p, hp⟩ := hall x
  obtain ⟨q, hq⟩ := hall y
  exact Setoid.trans' R hp (Setoid.trans' R (hold p q) (Setoid.symm' R hq))

/-- **The fan of a disc is a disc**, when every chosen end reaches a lake. -/
theorem isDisc_fan (hQ : Q.IsDisc)
    (hcorner : ∀ d, (∃ u ∈ U, C.vertexSetoid d u) → ∃ a ∈ U, C.rot.SameCycle d a)
    (hthird : ∀ a ∈ U, C.kind (C.rot (C.rot a)) ≠ .glued)
    (hlake : ∀ d ∈ U, ∃ u, C.endSetoid d u ∧ C.kind u = .lake) : (h.fan Q).IsDisc := by
  refine (h.isExact_fan Q hQ hcorner hthird hlake).isDisc (h.isConnected_fan Q hQ.1) ?_
  obtain ⟨-, -, p, hp⟩ := hQ
  refine ⟨h.fanPoint Q p, ?_⟩
  rw [← hp]
  exact (C.kind_eq_of_sameRegion (h.sameRegion_fanPoint Q p)).trans rfl

end NormalSurfaces.Knottedness.PatternedComplex.IsFanEnds
