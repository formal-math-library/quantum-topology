/-
A manifold cut into pieces along tori, with data on the pieces which agree at the seams.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Datum

/-!
# Cutting along tori

A cut of a manifold presents it as pieces whose ends are joined in pairs: the inner parts of the
pieces, below the height `0` of their ends, and the middle tori at height `0` fill it without
overlap.  Data on the pieces are matched when they have one strength and at every seam the linear
coordinates of the two ends differ by the flip of the second and third coordinate.  Then every
seam is the middle of a collar of every width in the coordinates of its first side.

## Main definitions

* `SeibergWitten.TorsionSide.TorusManifold.inner`: the part below the ends.
* `SeibergWitten.TorsionSide.TorusCut`: the cuts.
* `SeibergWitten.TorsionSide.TorusCut.IsMatched`: matched data.
* `SeibergWitten.TorsionSide.TorusCut.seamCollar`: the collar of a seam.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.IsMatched.isTorusCollar_seamCollar`: it is a collar.
* `SeibergWitten.TorsionSide.TorusCut.IsMatched.disjoint_seamCollar`: seams are disjoint.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Manifold

noncomputable section

namespace SeibergWitten.TorsionSide

open Cylinder

namespace TorusManifold

variable (P : TorusManifold)

/-- The part below the height `0` of all ends. -/
def inner : Set P.carrier :=
  (⋃ i, P.torusEnd i '' {p | 0 ≤ p.2})ᶜ

theorem isOpen_inner : IsOpen P.inner :=
  (isClosed_iUnion_of_finite fun i => P.isClosed_image_torusEnd i).isOpen_compl

theorem torusEnd_mem_inner_iff (i : Fin P.numEnds) (p : Torus × ℝ) :
    P.torusEnd i p ∈ P.inner ↔ p.2 < 0 := by
  refine ⟨fun h => not_le.1 fun hp => h (mem_iUnion.2 ⟨i, p, hp, rfl⟩), fun hp h => ?_⟩
  obtain ⟨j, q, hq, e⟩ := mem_iUnion.1 h
  obtain rfl : j = i := by
    by_contra hne
    exact disjoint_left.1 (P.disjoint_torusEnd hne) ⟨q, rfl⟩ ⟨p, e.symm⟩
  rw [(P.isOpenEmbedding_torusEnd j).injective e] at hq
  exact (not_le.2 hp) hq

/-- An end in linear coordinates which keep the coordinate along it is a collar of every
width. -/
theorem isTorusCollar_endMap (i : Fin P.numEnds) (A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (hA : ∀ y, A y 2 = y 2) (ℓ : ℝ) :
    IsTorusCollar (𝓡 3) (P.endMap i A)
      (torusPeriods.map (A.symm : (Fin 3 → ℝ) →+ (Fin 3 → ℝ))) ℓ := by
  have hs : ∀ y, A.symm y 2 = y 2 := fun y => by
    conv_rhs => rw [← A.apply_symm_apply y]
    exact (hA _).symm
  set u : Fin 3 → ℝ := A.symm (Pi.single 0 1) with hu
  set v : Fin 3 → ℝ := A.symm (Pi.single 1 1) with hv
  have hzero : ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0 := fun a b h => by
    have h' := congrArg A h
    rw [map_add, map_smul, map_smul, hu, hv, A.apply_symm_apply, A.apply_symm_apply,
      map_zero] at h'
    exact ⟨by simpa using congrFun h' 0, by simpa using congrFun h' 1⟩
  have hdet : u 0 * v 1 - u 1 * v 0 ≠ 0 := fun h => by
    have hu2 : u 2 = 0 := by simp [hu, hs]
    have hv2 : v 2 = 0 := by simp [hv, hs]
    have h1 : v 1 • u + (-u 1) • v = 0 := by
      funext j
      fin_cases j <;> simp [hu2, hv2] <;> linarith
    have h0 : v 0 • u + (-u 0) • v = 0 := by
      funext j
      fin_cases j <;> simp [hu2, hv2] <;> linarith
    obtain ⟨-, ha⟩ := hzero _ _ h1
    obtain ⟨-, hb⟩ := hzero _ _ h0
    refine one_ne_zero (α := ℝ) (hzero 1 0 ?_).1
    funext j
    fin_cases j <;> simp [hu2, neg_eq_zero.1 ha, neg_eq_zero.1 hb]
  have h := (P.isTorusCollar_endCollar i ℓ).comp_linear A.symm hs
    ⟨![u, v], by simpa using hdet, fun l => by
      simp only [AddSubgroup.mem_map, mem_torusPeriods]
      constructor
      · rintro ⟨m, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, by simp [hu, hv, map_add, map_smul]⟩
      · rintro ⟨n, rfl⟩
        exact ⟨_, ⟨n, rfl⟩, by simp [hu, hv, map_add, map_smul]⟩⟩
  rwa [A.symm_symm] at h

end TorusManifold

/-- The change of coordinates between the two sides of a seam: it keeps the first coordinate and
reverses the other two. -/
def seamFlip (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![y 0, -y 1, -y 2]

@[simp] theorem seamFlip_seamFlip (y : Fin 3 → ℝ) : seamFlip (seamFlip y) = y := by
  funext i
  fin_cases i <;> simp [seamFlip]

/-- `M` cut into the pieces `P` along tori. -/
structure TorusCut (M : TorusManifold) {ι : Type} (P : ι → TorusManifold) where
  /-- The embeddings of the pieces. -/
  incl : ∀ a, C((P a).carrier, M.carrier)
  /-- They are open. -/
  isOpenEmbedding_incl : ∀ a, Topology.IsOpenEmbedding (incl a)
  /-- They are smooth, as are their inverses. -/
  isLocalDiffeomorph_incl : ∀ a, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (incl a)
  /-- They preserve orientation. -/
  preserves_incl : ∀ a, (P a).orientation.Preserves M.orientation (incl a)
  /-- The number of seams. -/
  numSeams : ℕ
  /-- The two sides of the seams are all the ends of the pieces; `false` is the first side. -/
  side : Fin numSeams × Bool ≃ Σ a, Fin (P a).numEnds
  /-- The inner parts and the middle tori cover. -/
  cover : ∀ x, (∃ a, ∃ z ∈ (P a).inner, incl a z = x) ∨ ∃ k p, p.2 = 0 ∧
    incl (side (k, false)).1 ((P _).torusEnd (side (k, false)).2 p) = x
  /-- The inner parts of different pieces are apart. -/
  eq_of_incl_eq : ∀ a b, ∀ z ∈ (P a).inner, ∀ z' ∈ (P b).inner, incl a z = incl b z' → a = b
  /-- They are apart from the middle tori. -/
  incl_ne_middle : ∀ a, ∀ z ∈ (P a).inner, ∀ k p, p.2 = 0 →
    incl a z ≠ incl (side (k, false)).1 ((P _).torusEnd (side (k, false)).2 p)
  /-- The middle tori are apart. -/
  eq_of_middle_eq : ∀ k l p q, p.2 = 0 → q.2 = 0 →
    incl (side (k, false)).1 ((P _).torusEnd (side (k, false)).2 p) =
      incl (side (l, false)).1 ((P _).torusEnd (side (l, false)).2 q) → k = l

namespace TorusCut

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} (C : TorusCut M P)
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H}

/-- A side of a seam in the coordinates of the datum of its piece. -/
def sideMap (d : ∀ a, (P a).Data (b a)) (s : Fin C.numSeams × Bool) (y : Fin 3 → ℝ) :
    M.carrier :=
  C.incl (C.side s).1 ((P _).endMap (C.side s).2 ((d _).endCoord (C.side s).2) y)

/-- The collar of a seam, in the coordinates of its first side. -/
def seamCollar (d : ∀ a, (P a).Data (b a)) (k : Fin C.numSeams) : (Fin 3 → ℝ) → M.carrier :=
  C.sideMap d (k, false)

/-- The periods of the collar of a seam. -/
def seamPeriods (d : ∀ a, (P a).Data (b a)) (k : Fin C.numSeams) : AddSubgroup (Fin 3 → ℝ) :=
  torusPeriods.map (((d _).endCoord (C.side (k, false)).2).symm : (Fin 3 → ℝ) →+ (Fin 3 → ℝ))

/-- Data on the pieces of one strength, whose coordinates at every seam differ by the flip. -/
structure IsMatched (d : ∀ a, (P a).Data (b a)) (r : ℝ) : Prop where
  /-- They have the strength `r`. -/
  strength_eq : ∀ a, (d a).strength = r
  /-- At a seam the coordinates differ by the flip. -/
  sideMap_flip : ∀ k y, C.sideMap d (k, false) y = C.sideMap d (k, true) (seamFlip y)

variable {C} {d : ∀ a, (P a).Data (b a)} {r : ℝ}

theorem sideMap_eq_incl_torusEnd (s : Fin C.numSeams × Bool) (y : Fin 3 → ℝ) :
    ∃ p : Torus × ℝ, p.2 = y 2 ∧
      C.sideMap d s y = C.incl (C.side s).1 ((P _).torusEnd (C.side s).2 p) :=
  ⟨torusCover ((d _).endCoord (C.side s).2 y), (d _).endCoord_two _ y, rfl⟩

theorem sideMap_mem_inner (s : Fin C.numSeams × Bool) {y : Fin 3 → ℝ} (hy : y 2 < 0) :
    (P _).endMap (C.side s).2 ((d _).endCoord (C.side s).2) y ∈ (P (C.side s).1).inner := by
  refine ((P _).torusEnd_mem_inner_iff _ _).2 ?_
  show (d _).endCoord (C.side s).2 y 2 < 0
  rwa [(d _).endCoord_two]

namespace IsMatched

variable (h : C.IsMatched d r)
include h

theorem seamCollar_eq_sideMap_true (k : Fin C.numSeams) (y : Fin 3 → ℝ) :
    C.seamCollar d k y = C.sideMap d (k, true) (seamFlip y) :=
  h.sideMap_flip k y

omit h in
/-- A point of a collar below the middle is an inner point of the first side, above it of the
second. -/
theorem sideMap_eq_of_inner {s s' : Fin C.numSeams × Bool} {y z : Fin 3 → ℝ} (hy : y 2 < 0)
    (hz : z 2 < 0) (he : C.sideMap d s y = C.sideMap d s' z) : s = s' := by
  have ha := C.eq_of_incl_eq _ _ _ (sideMap_mem_inner s hy) _ (sideMap_mem_inner s' hz) he
  refine C.side.injective ?_
  obtain ⟨q, -, hq⟩ := sideMap_eq_incl_torusEnd (d := d) s y
  obtain ⟨q', -, hq'⟩ := sideMap_eq_incl_torusEnd (d := d) s' z
  rw [hq, hq'] at he
  have key : ∀ (σ σ' : Σ a, Fin (P a).numEnds), σ.1 = σ'.1 →
      C.incl σ.1 ((P _).torusEnd σ.2 q) = C.incl σ'.1 ((P _).torusEnd σ'.2 q') → σ = σ' := by
    rintro ⟨a, i⟩ ⟨a', i'⟩ (rfl : a = a') e
    by_contra hne
    exact disjoint_left.1 ((P a).disjoint_torusEnd fun hi => hne (by subst hi; rfl)) ⟨q, rfl⟩
      ⟨q', ((C.isOpenEmbedding_incl a).injective e).symm⟩
  exact key _ _ ha he

omit h in
/-- **The collar of a seam is a collar of every width.** -/
theorem isTorusCollar_seamCollar (k : Fin C.numSeams) (ℓ : ℝ) :
    IsTorusCollar (𝓡 3) (C.seamCollar d k) (C.seamPeriods d k) ℓ := by
  have hΦ := (P _).isTorusCollar_endMap (C.side (k, false)).2
    ((d _).endCoord (C.side (k, false)).2) ((d _).endCoord_two _) ℓ
  have hι := C.isLocalDiffeomorph_incl (C.side (k, false)).1
  refine ⟨hι.contMDiff.comp_contMDiffOn hΦ.contMDiffOn, fun y hy => ?_, hΦ.horizontal,
    fun y hy z hz => ((C.isOpenEmbedding_incl _).injective.eq_iff.trans (hΦ.eq_iff y hy z hz)),
    hΦ.exists_basis⟩
  have hd := (hι.mdifferentiable (by simp) _).hasMFDerivAt.comp y
    ((hΦ.contMDiffAt hy).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [show C.seamCollar d k = C.incl _ ∘ (P _).endMap (C.side (k, false)).2
    ((d _).endCoord (C.side (k, false)).2) from rfl, hd.mfderiv]
  exact ((hι _).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
    (hΦ.bijective_mfderiv y hy)

/-- A point lies on one seam only. -/
theorem eq_of_seamCollar_eq {k l : Fin C.numSeams} {y z : Fin 3 → ℝ}
    (he : C.seamCollar d k y = C.seamCollar d l z) : k = l := by
  -- a point off the middle read from the side where it is inner
  have hside : ∀ (m : Fin C.numSeams) (w : Fin 3 → ℝ), w 2 ≠ 0 → ∃ c w', w' 2 < 0 ∧
      C.seamCollar d m w = C.sideMap d (m, c) w' := fun m w hw => by
    rcases hw.lt_or_gt with hw | hw
    · exact ⟨false, w, hw, rfl⟩
    · exact ⟨true, seamFlip w, by simpa [seamFlip] using hw, h.seamCollar_eq_sideMap_true m w⟩
  have hmid : ∀ (m m' : Fin C.numSeams) (w w' : Fin 3 → ℝ), w 2 ≠ 0 → w' 2 = 0 →
      C.seamCollar d m w ≠ C.seamCollar d m' w' := fun m m' w w' hw hw' => by
    obtain ⟨c, v, hv, e⟩ := hside m w hw
    obtain ⟨q, hq, e'⟩ := sideMap_eq_incl_torusEnd (d := d) (m', false) w'
    rw [e, seamCollar, e']
    exact C.incl_ne_middle _ _ (sideMap_mem_inner _ hv) _ _ (hq.trans hw')
  by_cases hy : y 2 = 0 <;> by_cases hz : z 2 = 0
  · obtain ⟨p, hp, ep⟩ := sideMap_eq_incl_torusEnd (d := d) (k, false) y
    obtain ⟨q, hq, eq'⟩ := sideMap_eq_incl_torusEnd (d := d) (l, false) z
    rw [seamCollar, seamCollar, ep, eq'] at he
    exact C.eq_of_middle_eq k l p q (hp.trans hy) (hq.trans hz) he
  · exact absurd he.symm (hmid l k z y hz hy)
  · exact absurd he (hmid k l y z hy hz)
  · obtain ⟨c, y', hy', ey⟩ := hside k y hy
    obtain ⟨c', z', hz', ez⟩ := hside l z hz
    rw [ey, ez] at he
    exact congrArg Prod.fst (sideMap_eq_of_inner hy' hz' he)

/-- **Seams are disjoint.** -/
theorem disjoint_seamCollar :
    Pairwise fun k l => Disjoint (range (C.seamCollar d k)) (range (C.seamCollar d l)) :=
  fun _ _ hkl => disjoint_left.2 fun _ ⟨_, hy⟩ ⟨_, hz⟩ =>
    hkl (h.eq_of_seamCollar_eq (hy.trans hz.symm))

end IsMatched

end TorusCut

end SeibergWitten.TorsionSide

end
