/-
The cylinder over a closed manifold, cut at height zero, and a framed knot of the thickened
torus.
-/
import Canon.Lemmas.WRT.HeegaardCollar
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Skein.TorusSlopeBand
import Canon.Lemmas.Skein.Augmentation
import Canon.Lemmas.Skein.EmptyClass
import Canon.Skein.Algebra
import Canon.Surface.Torus

/-!
# The cylinder over a closed manifold as a separating collar

The cylinder `S × ℝ` over a manifold `S` is cut by the level `S × {0}` into the lower half
`S × (-∞, 0)` and the upper half `S × (0, ∞)`.  The identity is a two-sided collar of the level
surface, and `(x, t) ↦ (x, -1 / (1 + exp t))` is a collar of the end of the lower half.  For the
torus `Circle × Circle` this is the thickened torus cut in two, and the longitude
`{(z, 1)} × [-1, 1]` is a framed knot of it.

At the unit `-1` of the integers every framed link of a Hausdorff manifold has a nonzero class
in the skein module, and the class of a nonempty framed link is not the class of the empty
link: the augmentation sends a framed link with `k` components to `(-2) ^ k`.

## Main definitions and results

* `WRT.Cylinder.lowerHalf`, `WRT.Cylinder.upperHalf`: the two halves of the cylinder, as open
  subsets.
* `WRT.Cylinder.lowerHalfCollar`: the collar of the end of the lower half.
* `WRT.Cylinder.lowerHalfOrientation`, `WRT.Cylinder.upperHalfOrientation`: the orientations of
  the halves.
* `WRT.Cylinder.isSplittingCollar`: the identity is a separating collar.
* `WRT.Cylinder.torusLongitude`, `WRT.Cylinder.lowerLongitude`, `WRT.Cylinder.collarLongitude`:
  the longitude of the thickened torus and its copy in the collar of the lower half.
* `WRT.mk_ne_zero_int`, `WRT.mk_ne_mk_empty_int`: classes of framed links at the unit `-1` of
  the integers.
-/

namespace WRT

open scoped Manifold ContDiff
open Skein Set

noncomputable section

namespace Cylinder

section Halves

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {S : Type*} [TopologicalSpace S] [ChartedSpace G S] [IsManifold J ∞ S]

/-- The lower half of the cylinder `S × ℝ`: the points of negative height. -/
def lowerHalf (S : Type*) [TopologicalSpace S] : TopologicalSpace.Opens (S × ℝ) :=
  ⟨{q | q.2 < 0}, isOpen_lt continuous_snd continuous_const⟩

/-- The upper half of the cylinder `S × ℝ`: the points of positive height. -/
def upperHalf (S : Type*) [TopologicalSpace S] : TopologicalSpace.Opens (S × ℝ) :=
  ⟨{q | 0 < q.2}, isOpen_lt continuous_const continuous_snd⟩

/-- The collar of the end of the lower half of the cylinder: the map
`(x, t) ↦ (x, -1 / (1 + exp t))`, which squeezes the heights into the interval from `-1`
to `0`. -/
def lowerHalfCollar (S : Type*) [TopologicalSpace S] (q : S × ℝ) : lowerHalf S :=
  ⟨(q.1, lowerCollar q.2), lowerCollar_neg q.2⟩

/-- The orientation of the lower half of the cylinder over an oriented manifold: the restriction
of the orientation of the thickened manifold, manifold first and line upwards. -/
def lowerHalfOrientation (oS : Manifold.Orientation J S) :
    Manifold.Orientation (J.prod 𝓘(ℝ, ℝ)) (lowerHalf S) :=
  (thickenedOrientation oS).restrictOpens (lowerHalf S)

/-- The orientation of the upper half of the cylinder over an oriented manifold: the restriction
of the orientation of the thickened manifold, manifold first and line upwards. -/
def upperHalfOrientation (oS : Manifold.Orientation J S) :
    Manifold.Orientation (J.prod 𝓘(ℝ, ℝ)) (upperHalf S) :=
  (thickenedOrientation oS).restrictOpens (upperHalf S)

/-- The identity of the cylinder over an oriented manifold is a two-sided collar of the level
surface of height zero, separating the lower half from the upper half. -/
theorem isSplittingCollar (oS : Manifold.Orientation J S) :
    IsSplittingCollar oS
      ((Module.Basis.singleton (Fin 1) ℝ).reindex
        (finCongr (Module.finrank_self ℝ).symm)).orientation
      (thickenedOrientation oS) id (lowerHalf S) (upperHalf S) where
  isLocalDiffeomorph := (Diffeomorph.refl (J.prod 𝓘(ℝ, ℝ)) (S × ℝ) ∞).isLocalDiffeomorph
  injective := Function.injective_id
  preserves := Manifold.Orientation.Preserves.id (thickenedOrientation oS)
  mem_left_iff := fun _ _ => Iff.rfl
  mem_right_iff := fun _ _ => Iff.rfl
  disjoint := Set.disjoint_left.2 fun q (h1 : q.2 < 0) (h2 : 0 < q.2) => lt_asymm h1 h2

/-- The inclusion of the lower half of the cylinder preserves orientation. -/
theorem preserves_lowerHalfOrientation (oS : Manifold.Orientation J S) :
    (lowerHalfOrientation oS).Preserves (thickenedOrientation oS)
      (Subtype.val : lowerHalf S → S × ℝ) :=
  Manifold.Orientation.restrictOpens_preserves _ _

/-- The inclusion of the upper half of the cylinder preserves orientation. -/
theorem preserves_upperHalfOrientation (oS : Manifold.Orientation J S) :
    (upperHalfOrientation oS).Preserves (thickenedOrientation oS)
      (Subtype.val : upperHalf S → S × ℝ) :=
  Manifold.Orientation.restrictOpens_preserves _ _

end Halves

section Torus

/-- The longitude of the thickened torus, as a framed knot: the band over the curve of the
points `(z, 1)` of the torus `Circle × Circle`, between the heights `-1` and `1`. -/
def torusLongitude :
    FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ) where
  carrier := torusCurve 1 0 ×ˢ Icc (-1) 1
  exists_bands := exists_isBandFamily_torusCurve_prod_Icc isCoprime_one_left (by norm_num)

/-- The points of the longitude: the curve of the points `(z, 1)` times the heights from `-1`
to `1`. -/
theorem coe_torusLongitude :
    (torusLongitude : Set ((Circle × Circle) × ℝ)) = torusCurve 1 0 ×ˢ Icc (-1) 1 :=
  rfl

/-- The copy of the longitude of the thickened torus in the collar of the end of the lower
half: its image under `WRT.Cylinder.lowerHalfCollar`. -/
def lowerLongitude :
    FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (lowerHalf (Circle × Circle)) :=
  torusLongitude.map (lowerHalfCollar (Circle × Circle))

/-- The points of the copy of the longitude in the collar of the lower half. -/
theorem coe_lowerLongitude :
    (lowerLongitude : Set (lowerHalf (Circle × Circle))) =
      lowerHalfCollar (Circle × Circle) '' (torusLongitude : Set ((Circle × Circle) × ℝ)) :=
  FramedLink.coe_map
    ((isSplittingCollar Surface.torusOrientation).contMDiff_collar fun _ => rfl)
    ((isSplittingCollar Surface.torusOrientation).injective_collar fun _ => rfl)
    ((isSplittingCollar Surface.torusOrientation).preserves_collar
      (preserves_lowerHalfOrientation Surface.torusOrientation) fun _ => rfl)
    torusLongitude

/-- The copy of the longitude in the collar of the lower half is not empty. -/
theorem lowerLongitude_nonempty :
    (lowerLongitude : Set (lowerHalf (Circle × Circle))).Nonempty := by
  rw [coe_lowerLongitude, coe_torusLongitude]
  exact ⟨_, ((1, 1), 0), ⟨⟨1, by simp⟩, by norm_num⟩, rfl⟩

/-- The copy of the longitude in the collar, as a framed knot of the thickened torus: the image
of `WRT.Cylinder.lowerLongitude` under the inclusion of the lower half. -/
def collarLongitude :
    FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ) :=
  lowerLongitude.map Subtype.val

/-- The points of the copy of the longitude in the collar. -/
theorem coe_collarLongitude :
    (collarLongitude : Set ((Circle × Circle) × ℝ)) =
      Subtype.val '' (lowerLongitude : Set (lowerHalf (Circle × Circle))) :=
  FramedLink.coe_map contMDiff_subtype_val Subtype.val_injective
    (preserves_lowerHalfOrientation Surface.torusOrientation) lowerLongitude

/-- The copy of the longitude in the collar is not empty. -/
theorem collarLongitude_nonempty :
    (collarLongitude : Set ((Circle × Circle) × ℝ)).Nonempty := by
  rw [coe_collarLongitude]
  exact lowerLongitude_nonempty.image _

end Torus

end Cylinder

section Integers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

omit [IsManifold I ∞ M] in
/-- A nonempty framed link of a Hausdorff manifold has at least one component. -/
theorem numComponents_ne_zero {L : FramedLink I M} (hL : (L : Set M).Nonempty) :
    L.numComponentsB ≠ 0 := by
  obtain ⟨n, b, hb, hLb⟩ := L.exists_bands
  have hLb' : (L : Set M) = bandSet b := hLb
  rw [FramedLink.numComponents_eq hb hLb']
  rintro rfl
  rw [hLb', (bandSet_eq_empty_iff b).2 rfl] at hL
  exact Set.not_nonempty_empty hL

/-- The augmentation of the skein module over the integers at the unit `-1` sends the class of
a framed link with `k` components to `(-2) ^ k`. -/
theorem augmentation_mk_int (o : Manifold.Orientation I M) (L : FramedLink I M) :
    SkeinModule.augmentation o ℤ (-1) (by norm_num) (SkeinModule.mk o ℤ (-1) L) =
      (-2) ^ L.numComponentsB := by
  rw [SkeinModule.augmentation_mk]
  norm_num

/-- Over the integers at the unit `-1`, the class of a framed link of a Hausdorff manifold in
the skein module is not zero. -/
theorem mk_ne_zero_int (o : Manifold.Orientation I M) (L : FramedLink I M) :
    SkeinModule.mk o ℤ (-1) L ≠ 0 := by
  intro h
  have h1 := augmentation_mk_int o L
  rw [h, map_zero] at h1
  exact pow_ne_zero _ (by norm_num) h1.symm

/-- Over the integers at the unit `-1`, the class of a nonempty framed link of a Hausdorff
manifold is not the class of the empty link. -/
theorem mk_ne_mk_empty_int (o : Manifold.Orientation I M) {L : FramedLink I M}
    (hL : (L : Set M).Nonempty) : SkeinModule.mk o ℤ (-1) L ≠ SkeinModule.mk o ℤ (-1) ∅ := by
  intro h
  have h1 := augmentation_mk_int o L
  rw [h, augmentation_mk_int, FramedLink.numComponents_empty, pow_zero] at h1
  have h2 : (2 : ℕ) ^ L.numComponentsB = 1 := by
    have := congrArg Int.natAbs h1
    rw [Int.natAbs_pow] at this
    norm_num at this
    exact this.symm
  have h4 : 1 < 2 ^ L.numComponentsB := Nat.one_lt_two_pow (numComponents_ne_zero hL)
  omega

end Integers

end

end WRT
