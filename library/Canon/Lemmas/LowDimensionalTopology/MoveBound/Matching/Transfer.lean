/-
Comparing sheets with the same points and the same chords between points.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.EulerCount

/-!
# Sheets with the same points and links

Two sheets, perhaps on different rims, have the same interior points, and two points are joined by
a chord of one when they are by a chord of the other.  Then their doubles have equally many
components.  So if also flags less four times polygons agree, one is spherical with the other.

## Main definitions

* `LowDimensionalTopology.Matching.pointClass`: the point of the surface of a point of a level.
* `LowDimensionalTopology.Matching.Sheet.LinksInto`: the chords join points joined in another sheet.

## Main results

* `LowDimensionalTopology.Matching.Sheet.isSpherical_of_linksInto`.
-/

namespace LowDimensionalTopology.Matching

open Equiv StateCircles FlagSurface NormalSurfaces.Knottedness

variable {n : ℕ}

/-- The point of the surface: an interior point or a vertex. -/
def pointClass : Point n → (Fin n × ℤ) ⊕ Fin n :=
  Sum.map id Prod.fst

namespace Sheet

variable {R R' : Rim n}

/-- Every chord joins two points joined by some chord of the other sheet. -/
def LinksInto (S : Sheet R) (S' : Sheet R') : Prop :=
  ∀ k, ∀ p ∈ R.levelPts S.pts k, ∃ k' p', p' ∈ R'.levelPts S'.pts k' ∧
    pointClass p' = pointClass p ∧ pointClass (S'.mate k' p') = pointClass (S.mate k p)

variable (S : Sheet R) (S' : Sheet R') [NeZero n]

/-- Two flags at one point in one copy lie in one component of the double. -/
theorem double_of_pointClass_eq {x y : R.Flag S.pts} (h : pointClass x.1.2.1 = pointClass y.1.2.1)
    (t : Bool) : flagSetoid S.doubleEnd (doublePerm (R.changeSide S.pts)) S.doublePolygon
      (x, t) (y, t) := by
  set L := flagSetoid S.doubleEnd (doublePerm (R.changeSide S.pts)) S.doublePolygon
  have hp : S.pointOf x = S.pointOf y := by
    obtain ⟨⟨k, p, b⟩, hx⟩ := x
    obtain ⟨⟨k', p', b'⟩, hy⟩ := y
    rcases p with q | q <;> rcases p' with q' | q' <;>
      simp only [pointClass, Sum.map_inl, Sum.map_inr, id_eq, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq] at h
    · subst h; rw [pointOf_inl, pointOf_inl]
    · rw [pointOf_inr, pointOf_inr, h]
  have hle : circleSetoid (R.changeSide S.pts) (R.changePolygon S.pts) ≤
      L.comap fun u => (u, t) := by
    refine circleSetoid_le (fun u => ?_) fun u => ?_ <;> rw [Setoid.comap_rel]
    · exact flagSetoid_apply₁ S.doubleEnd (doublePerm (R.changeSide S.pts)) S.doublePolygon (u, t)
    · by_cases hu : R.changePolygon S.pts u = u
      · rw [hu]
      · have := flagSetoid_apply₂ S.doubleEnd (doublePerm (R.changeSide S.pts)) S.doublePolygon
          (u, t)
        rwa [show S.doublePolygon (u, t) = (R.changePolygon S.pts u, t) by
          rw [doubleSwap_apply, if_neg hu]] at this
  exact hle (S.circle_of_pointOf_eq hp)

omit [NeZero n] in
/-- Every point has a flag. -/
theorem exists_flag_pointClass {pts : Finset (Fin n × ℤ)} (hpts : pts = S.pts)
    (x : R'.Flag pts) : ∃ y : R.Flag S.pts, pointClass y.1.2.1 = pointClass x.1.2.1 := by
  obtain ⟨⟨k, p, b⟩, hx⟩ := x
  rcases p with q | q
  · refine ⟨⟨(0, .inl q, true), ?_, R.meets_inl q _⟩, rfl⟩
    rw [Rim.inl_mem_levelPts, ← hpts]
    exact (R'.inl_mem_levelPts pts k).1 hx.1
  · obtain ⟨y, hy, -⟩ := S.exists_boundary_flag q.1
    exact ⟨y, by rw [hy]; rfl⟩

/-- The double of a sheet whose chords join points joined in another has no fewer components. -/
theorem card_components_le (hpts : S'.pts = S.pts) (h : S.LinksInto S') :
    Nat.card (Quotient (flagSetoid S'.doubleEnd (doublePerm (R'.changeSide S'.pts))
        S'.doublePolygon)) ≤
      Nat.card (Quotient (flagSetoid S.doubleEnd (doublePerm (R.changeSide S.pts))
        S.doublePolygon)) := by
  set L' := flagSetoid S'.doubleEnd (doublePerm (R'.changeSide S'.pts)) S'.doublePolygon
  have hex : ∀ x : R.Flag S.pts, ∃ y : R'.Flag S'.pts,
      pointClass y.1.2.1 = pointClass x.1.2.1 :=
    fun x => exists_flag_pointClass S' hpts.symm x
  choose rep hrep using hex
  have hle : flagSetoid S.doubleEnd (doublePerm (R.changeSide S.pts)) S.doublePolygon ≤
      L'.comap fun u => (rep u.1, u.2) := by
    refine flagSetoid_le (fun u => ?_) (fun u => ?_) fun u => ?_ <;> rw [Setoid.comap_rel]
    · obtain ⟨k', p', hp', e₁, e₂⟩ := h _ _ u.1.2.1
      obtain ⟨b, hb⟩ : ∃ b, R'.Meets p' b := by
        rcases R'.meets_or p' true with hb | hb
        exacts [⟨_, hb⟩, ⟨_, hb⟩]
      let z : R'.Flag S'.pts := ⟨(k', p', b), hp', hb⟩
      refine Setoid.trans' _ (S'.double_of_pointClass_eq (y := z) ((hrep _).trans e₁.symm) u.2)
        (Setoid.trans' _ (flagSetoid_apply₀ S'.doubleEnd _ _ (z, u.2))
          (S'.double_of_pointClass_eq ?_ u.2))
      simp only [z, changeEnd_val, e₂, hrep, Equiv.prodCongr_apply, Prod.map,
        Equiv.coe_refl, id_eq]
    · refine S'.double_of_pointClass_eq ?_ u.2
      obtain ⟨⟨⟨k, p, b⟩, hx⟩, t⟩ := u
      simp only [hrep, doublePerm, Equiv.prodCongr_apply, Prod.map]
      cases b <;> rcases p with q | q <;> rfl
    · rw [doubleSwap_apply]
      by_cases hu : R.changePolygon S.pts u.1 = u.1
      · rw [if_pos hu]
        -- the boundary lies at vertices
        have hfix := (R.changePolygon_eq_self_iff _ _).1 hu
        obtain ⟨s, hs⟩ : ∃ s, pointClass u.1.1.2.1 = .inr s := by
          rcases hp : u.1.1.2.1 with q | q
          · rw [hp] at hfix; exact absurd (R.meets_inl q _) hfix
          · exact ⟨q.1, rfl⟩
        obtain ⟨z, hz, hzfix⟩ := S'.exists_boundary_flag s
        have hzc : pointClass (rep u.1).1.2.1 = pointClass z.1.2.1 := by rw [hrep, hs, hz]; rfl
        have hflip := flagSetoid_apply₂ S'.doubleEnd (doublePerm (R'.changeSide S'.pts))
          S'.doublePolygon (z, u.2)
        rw [show S'.doublePolygon (z, u.2) = (z, !u.2) by
          rw [doubleSwap_apply, if_pos hzfix]] at hflip
        exact Setoid.trans' _ (S'.double_of_pointClass_eq hzc u.2) (Setoid.trans' _ hflip
          (S'.double_of_pointClass_eq hzc.symm _))
      · rw [if_neg hu]
        refine S'.double_of_pointClass_eq ?_ u.2
        rw [hrep, hrep, Rim.changePolygon_val]
        split <;> rfl
  refine Nat.card_le_card_of_surjective (Quotient.lift (fun u => (Quotient.mk L' (rep u.1, u.2)))
    fun u v e => Quotient.sound (hle e)) fun q => ?_
  induction q using Quotient.inductionOn with
  | _ w =>
    obtain ⟨y, hy⟩ := exists_flag_pointClass S hpts w.1
    exact ⟨Quotient.mk _ (y, w.2),
      Quotient.sound (S'.double_of_pointClass_eq ((hrep y).trans hy) w.2)⟩

variable {S S'}

/-- **Sheets with the same points and links**, and with flags less four times the polygons the same,
are spherical together. -/
theorem isSpherical_of_linksInto (hpts : S'.pts = S.pts) (h : S.LinksInto S')
    (h' : S'.LinksInto S)
    (hcount : Nat.card (R'.Flag S'.pts) + 4 * numCircles S.changeEnd (R.changeSide S.pts) =
      Nat.card (R.Flag S.pts) + 4 * numCircles S'.changeEnd (R'.changeSide S'.pts))
    (hS : S.IsSpherical) : S'.IsSpherical := by
  classical
  have h₁ := S.four_mul_eulerChar
  have h₂ := S'.four_mul_eulerChar
  rw [congrArg Finset.card hpts] at h₂
  have hχ : eulerChar S'.changeEnd (R'.changeSide S'.pts) (R'.changePolygon S'.pts) =
      eulerChar S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts) := by omega
  have hc := le_antisymm (S.card_components_le S' hpts h) (S'.card_components_le S hpts.symm h')
  unfold IsSpherical NormalSurfaces.FlagMove.IsSpherical NormalSurfaces.FlagMove.defect at hS ⊢
  rw [S.isBorderedSurface.eulerChar_double] at hS
  rw [S'.isBorderedSurface.eulerChar_double, hc, hχ]
  exact hS

end Sheet

end LowDimensionalTopology.Matching
