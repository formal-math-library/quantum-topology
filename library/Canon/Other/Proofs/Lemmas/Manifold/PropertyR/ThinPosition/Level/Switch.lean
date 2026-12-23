import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.MovedDisc
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.Exclusion

/-!
# The switch from low to high discs

A diffeomorphism that keeps the knot, brings a level down to a lower one and moves no point of a
set to another point of it brings a high disc of the set to the lower level, where it meets a low
disc of the set only on the knot. So along a chain of levels joined by such diffeomorphisms, from
a low disc at the first to no low disc at the last, some level has no disc of the set at all,
unless the knot is not thin or is the unknot.

## Main definitions

* `Canon.ThinPosition.LevelDrop`: a diffeomorphism bringing one level down to another off a set.
* `Canon.ThinPosition.LevelDiscs`: discs at the levels in a set, a high one meeting a low one at
  a lower level only on the knot.

## Main results

* `Canon.ThinPosition.IsThin.not_isLow_of_levelDrop`
* `Canon.ThinPosition.IsThin.exists_forall_not_mem_levelDiscs`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.ThinPosition

variable {K : Knot}

/-- A diffeomorphism that keeps the knot, takes the level `r'` to the level `r`, keeps what lies
above on the knot above, and moves no point of the set `T` to another point of it. -/
structure LevelDrop (K : Knot) (T : Set SphereThree) (r r' : ℝ) where
  /-- The diffeomorphism. -/
  toDiffeomorph : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree
  mem_knot_iff : ∀ x, toDiffeomorph x ∈ K.1.sphereImage ↔ x ∈ K.1.sphereImage
  height_eq : ∀ x, x.1 3 = r' → (toDiffeomorph x).1 3 = r
  lt_height : ∀ x ∈ K.1.sphereImage, r' < x.1 3 → r < (toDiffeomorph x).1 3
  eq_or_notMem : ∀ x ∈ T, toDiffeomorph x = x ∨ toDiffeomorph x ∉ T

/-- The arc of a disc lies in the open three space, so its level is not the height of the north
pole. -/
theorem LevelDisc.level_ne_one {r : ℝ} (D : LevelDisc K r) : r ≠ 1 := by
  obtain ⟨y, hy, hyz⟩ := D.image_arc.superset
    (mem_image_of_mem (fun x : ℝ => D.thick ((x : ℂ), 0)) (⟨by norm_num, le_rfl⟩ : (1 : ℝ) ∈ Icc _ _))
  intro h
  have h3 : (toSphereThree y).1 3 = 1 := by
    rw [hyz, D.height_diameter 1 ⟨by norm_num, le_rfl⟩, h]
  have : toSphereThree y ∈ range toSphereThree := mem_range_self y
  rw [range_toSphereThree] at this
  exact this ((SphereThree.eq_northPole_iff _).2 h3)

/-- A dropped high disc is high and lies in the image of the set. -/
theorem LevelDisc.exists_dropped {T : Set SphereThree} {r r' : ℝ} (h : LevelDrop K T r r')
    (hr : r ≠ 1) {D : LevelDisc K r'} (hD : D.IsHigh) :
    ∃ D' : LevelDisc K r, D'.IsHigh ∧ D'.disc = h.toDiffeomorph '' D.disc := by
  obtain ⟨D', hthick, hdisc, -⟩ := D.exists_moved h.toDiffeomorph.toHomeomorph h.mem_knot_iff
    h.height_eq hr fun x _ => ⟨univ, Filter.univ_mem,
      fun y => h.toDiffeomorph (toSphereThree (D.arc y)),
      (h.toDiffeomorph.contMDiff.comp (contMDiff_toSphereThree.comp
        D.contDiff_arc.contMDiff)).contMDiffOn,
      fun y _ => rfl⟩
  refine ⟨D', fun z hz him => ?_, hdisc⟩
  have hK : D.thick (z, 0) ∈ K.1.sphereImage :=
    (D.inter_knot.superset (mem_image_of_mem _ hz)).2
  rw [congrFun hthick (z, 0)]
  exact h.lt_height _ hK (hD z hz him)

/-- A high disc in the set above and a low disc in it below a drop contradict thinness. -/
theorem IsThin.not_isLow_of_levelDrop (hK : IsThin K) (hunk : ¬ IsUnknotInSphere K.1.sphereImage)
    {T : Set SphereThree} {r r' : ℝ} (hr : r ∉ height K '' critical K) (h : LevelDrop K T r r')
    {D : LevelDisc K r'} {D' : LevelDisc K r} (hD : D.IsHigh)
    (hDT : D.disc ⊆ T ∪ K.1.sphereImage) (hD'T : D'.disc ⊆ T ∪ K.1.sphereImage)
    (hDD' : D.disc ∩ D'.disc ⊆ K.1.sphereImage) : ¬ D'.IsLow := fun hlow => by
  obtain ⟨E, hE, hEdisc⟩ := D.exists_dropped h D'.level_ne_one hD
  refine hK.not_subset_sphereImage hunk hr hE hlow ?_
  rintro y ⟨hy, hy'⟩
  rw [hEdisc] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  refine (hD'T hy').elim (fun hyT => ?_) id
  refine (hDT hx).elim (fun hxT => ?_) (h.mem_knot_iff x).2
  exact (h.eq_or_notMem x hxT).elim
    (fun e => (h.mem_knot_iff x).2 (hDD' ⟨hx, by rwa [e] at hy'⟩)) (absurd hyT)

/-- Discs at all levels of a knot in one set, a high one meeting a low one at a lower level only on
the knot. -/
structure LevelDiscs (K : Knot) (T : Set SphereThree) where
  /-- The discs at a level. -/
  discs : ∀ r, Set (LevelDisc K r)
  disc_subset : ∀ r, ∀ D ∈ discs r, D.disc ⊆ T ∪ K.1.sphereImage
  isHigh_or_isLow : ∀ r, ∀ D ∈ discs r, D.IsHigh ∨ D.IsLow
  inter_subset : ∀ r r', r < r' → ∀ D ∈ discs r', ∀ D' ∈ discs r,
    D.IsHigh → D'.IsLow → D.disc ∩ D'.disc ⊆ K.1.sphereImage

/-- Along a chain of regular levels joined by drops, from one with a low disc to one without a
low disc, some level has none of the discs, as a high disc drops below no low one. -/
theorem IsThin.exists_forall_not_mem_levelDiscs (hK : IsThin K)
    (hunk : ¬ IsUnknotInSphere K.1.sphereImage) {T : Set SphereThree} (𝒟 : LevelDiscs K T)
    {n : ℕ} (t : ℕ → ℝ) (ht : ∀ i ≤ n, t i ∉ height K '' critical K)
    (hlt : ∀ i < n, t i < t (i + 1)) (hdrop : ∀ i < n, Nonempty (LevelDrop K T (t i) (t (i + 1))))
    (hlow : ∃ D ∈ 𝒟.discs (t 0), D.IsLow) (hlast : ∀ D ∈ 𝒟.discs (t n), ¬ D.IsLow) :
    ∃ i ≤ n, ∀ D, D ∉ 𝒟.discs (t i) := by
  by_contra! hall
  have key : ∀ i ≤ n, ∃ D ∈ 𝒟.discs (t i), D.IsLow := by
    intro i
    induction i with
    | zero => exact fun _ => hlow
    | succ i ih =>
      intro hi
      obtain ⟨D', hD', hD'l⟩ := ih (by omega)
      obtain ⟨D, hD⟩ := hall (i + 1) hi
      refine ⟨D, hD, (𝒟.isHigh_or_isLow _ D hD).resolve_left fun hDh => ?_⟩
      obtain ⟨h⟩ := hdrop i (by omega)
      exact hK.not_isLow_of_levelDrop hunk (ht i (by omega)) h hDh (𝒟.disc_subset _ D hD)
        (𝒟.disc_subset _ D' hD') (𝒟.inter_subset _ _ (hlt i (by omega)) D hD D' hD' hDh hD'l) hD'l
  obtain ⟨D', hD', hD'l⟩ := key n le_rfl
  exact hlast D' hD' hD'l

end Canon.ThinPosition

end
