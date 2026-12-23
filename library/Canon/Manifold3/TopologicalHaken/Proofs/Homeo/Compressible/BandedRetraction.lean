/-
The banded list retracts onto the list off the middle discs of its prisms.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.BandedPrisms
import Mathlib.Analysis.Convex.Contractible

/-!
# The banded list off its middle discs

The middle discs of the prisms of a banded list are off the list and simply connected.  Off them,
each point of a prism is pushed along its prism to the nearer end, so a set that is invariant
along the prisms is joined to the list there, and a path of it between points of the list is
homotopic to a path in the list.

## Main definitions and results

* `LowDimensionalTopology.DiscDatum.middleCut`: the cut along the middle discs.
* `LowDimensionalTopology.DiscDatum.homotopic_of_mem_middleCut_surface`.
* `LowDimensionalTopology.DiscDatum.exists_joinedIn_list`, `LowDimensionalTopology.DiscDatum.exists_path_list`.
-/

open Set Metric Function Topology
open Manifold3 (tetrahedraSpace IsTetrahedronList)
open Canon (TwoSidedCut)

noncomputable section

namespace LowDimensionalTopology.DiscDatum

open CylinderPush (Disc)

variable {P : ℕ × List (List ℕ)} {bands : List (List ℕ)} (hP : IsTetrahedronList P)
  (hB : isBands P bands = true)

/-- The cut along the middle discs. -/
abbrev middleCut : TwoSidedCut (tetrahedraSpace (banded P bands)) :=
  (bandedDiscs hP hB).toTwoSidedCut

/-- The middle discs are off the list. -/
theorem middleCut_surface_disjoint {x} (hx : x ∈ (middleCut hP hB).surface) :
    x.1 ∉ tetrahedraSpace P := by
  obtain ⟨q, rfl⟩ := hx
  exact bandMap_notMem hP hB _

/-- A point of a prism is on the middle disc exactly at height one half. -/
theorem prismMap_mem_middleCut_surface_iff {q : Fin bands.length × Disc × Icc (0 : ℝ) 1} :
    prismMap hP hB q ∈ (middleCut hP hB).surface ↔ (q.2.2 : ℝ) = 1 / 2 := by
  have h0 : (levelPoint 0 : ℝ) = 1 / 2 := by simp [levelPoint, level]
  constructor
  · rintro ⟨r, hr⟩
    have h : prismMap hP hB (r.1, r.2, levelPoint 0) = prismMap hP hB q := hr
    rw [← prismMap_injective hP hB h]
    exact h0
  · intro hq
    refine ⟨(q.1, q.2.1), ?_⟩
    show prismMap hP hB (q.1, q.2.1, levelPoint 0) = prismMap hP hB q
    exact congrArg (fun s => prismMap hP hB (q.1, q.2.1, s)) (Subtype.ext (h0.trans hq.symm))

/-- Paths in the middle discs with the same ends are homotopic. -/
theorem homotopic_of_mem_middleCut_surface {z w} (η ζ : Path z w)
    (hη : ∀ t, η t ∈ (middleCut hP hB).surface) (hζ : ∀ t, ζ t ∈ (middleCut hP hB).surface) :
    η.Homotopic ζ := by
  let f : Fin bands.length × Disc → tetrahedraSpace (banded P bands) := fun q =>
    (bandedDiscs hP hB).band (q.1, q.2, 0)
  have hf : IsEmbedding f := (bandedDiscs hP hB).isEmbedding_discs
  let e := hf.toHomeomorph
  let a : C(unitInterval, Fin bands.length × Disc) :=
    ⟨fun t => e.symm ⟨η t, hη t⟩, by fun_prop⟩
  let b : C(unitInterval, Fin bands.length × Disc) :=
    ⟨fun t => e.symm ⟨ζ t, hζ t⟩, by fun_prop⟩
  have ha : ∀ t, f (a t) = η t := fun t =>
    congrArg Subtype.val (e.apply_symm_apply ⟨η t, hη t⟩)
  have hb : ∀ t, f (b t) = ζ t := fun t =>
    congrArg Subtype.val (e.apply_symm_apply ⟨ζ t, hζ t⟩)
  have h0 : a 0 = b 0 := hf.injective (by rw [ha, hb, η.source, ζ.source])
  have h1 : a 1 = b 1 := hf.injective (by rw [ha, hb, η.target, ζ.target])
  have hia : ∀ t, (a t).1 = (a 0).1 := fun t =>
    PreconnectedSpace.constant inferInstance (continuous_fst.comp a.continuous)
  have hib : ∀ t, (b t).1 = (a 0).1 := fun t => (PreconnectedSpace.constant inferInstance
    (continuous_fst.comp b.continuous) (y := 0)).trans (congrArg Prod.fst h0.symm)
  have : ContractibleSpace Disc :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  let p : Path (a 0).2 (a 1).2 := ⟨⟨fun t => (a t).2, by fun_prop⟩, rfl, rfl⟩
  let q : Path (a 0).2 (a 1).2 :=
    ⟨⟨fun t => (b t).2, by fun_prop⟩, congrArg Prod.snd h0.symm, congrArg Prod.snd h1.symm⟩
  let g : C(Disc, tetrahedraSpace (banded P bands)) :=
    ⟨fun d => f ((a 0).1, d), hf.continuous.comp (by fun_prop)⟩
  have hz : z = g (a 0).2 := by rw [← η.source, ← ha]; rfl
  have hw : w = g (a 1).2 := by
    rw [← η.target, ← ha]
    exact congrArg f (Prod.ext (hia 1) rfl)
  have hp : (p.map g.continuous).cast hz hw = η := by
    refine Path.ext (funext fun t => ?_)
    show f ((a 0).1, (a t).2) = η t
    rw [← hia t]
    exact ha t
  have hq : (q.map g.continuous).cast hz hw = ζ := by
    refine Path.ext (funext fun t => ?_)
    show f ((a 0).1, (b t).2) = ζ t
    rw [← hib t]
    exact hb t
  rw [← hp, ← hq]
  exact (((SimplyConnectedSpace.paths_homotopic p q).map g)).pathCast hz hw

/-- The ends of the prisms are in the list. -/
theorem prismMap_mem_list {q : Fin bands.length × Disc × Icc (0 : ℝ) 1}
    (hq : (q.2.2 : ℝ) = 0 ∨ (q.2.2 : ℝ) = 1) : (prismMap hP hB q).1 ∈ tetrahedraSpace P := by
  by_contra h
  obtain ⟨r, hr⟩ : prismMap hP hB q ∈ range (bandMap hP hB) := (range_bandMap hP hB).ge h
  have hr' : prismMap hP hB (r.1, r.2.1, levelPoint r.2.2) = prismMap hP hB q := hr
  rw [← prismMap_injective hP hB hr'] at hq
  have := level_mem_Ioo r.2.2
  rcases hq with hq | hq <;> simp only [levelPoint] at hq <;> linarith [this.1, this.2]

/-- A point of a prism in the list is at an end. -/
theorem eq_zero_or_one_of_prismMap_mem {q : Fin bands.length × Disc × Icc (0 : ℝ) 1}
    (hq : (prismMap hP hB q).1 ∈ tetrahedraSpace P) : (q.2.2 : ℝ) = 0 ∨ (q.2.2 : ℝ) = 1 := by
  by_contra h
  rw [not_or] at h
  exact bandPoint_notMem hP hB q.1 (norm_disc_le q.2.1)
    ⟨q.2.2.2.1.lt_of_ne (Ne.symm h.1), q.2.2.2.2.lt_of_ne h.2⟩ hq

/-- The nearer end of a height. -/
def nearEnd (s : ℝ) : ℝ := if s ≤ 1 / 2 then 0 else 1

/-- A height moved towards its nearer end. -/
def endPush (r : unitInterval) (s : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨(1 - (r : ℝ)) * s + r * nearEnd s, by
    have := r.2.1
    have := r.2.2
    have := s.2.1
    have := s.2.2
    constructor <;> rw [nearEnd] <;> split_ifs <;> nlinarith⟩

theorem endPush_ne_half (r : unitInterval) {s : Icc (0 : ℝ) 1} (hs : (s : ℝ) ≠ 1 / 2) :
    (endPush r s : ℝ) ≠ 1 / 2 := by
  have := r.2.1
  have := r.2.2
  have := s.2.1
  have := s.2.2
  simp only [endPush, nearEnd]
  split_ifs with h
  · have := lt_of_le_of_ne h hs
    intro
    nlinarith
  · rw [not_le] at h
    intro
    nlinarith

theorem endPush_zero (s : Icc (0 : ℝ) 1) : endPush 0 s = s :=
  Subtype.ext (by simp [endPush])

theorem endPush_one (s : Icc (0 : ℝ) 1) :
    (endPush 1 s : ℝ) = 0 ∨ (endPush 1 s : ℝ) = 1 := by
  simp only [endPush, nearEnd]
  split_ifs <;> simp

theorem endPush_of_end (r : unitInterval) {s : Icc (0 : ℝ) 1}
    (hs : (s : ℝ) = 0 ∨ (s : ℝ) = 1) : endPush r s = s := by
  refine Subtype.ext ?_
  rcases hs with hs | hs <;> norm_num [endPush, nearEnd, hs]

/-- Off the middle the push is continuous. -/
theorem continuous_endPush :
    Continuous fun x : unitInterval × {s : Icc (0 : ℝ) 1 // (s : ℝ) ≠ 1 / 2} =>
      endPush x.1 x.2.1 := by
  have h : Continuous fun s : {s : Icc (0 : ℝ) 1 // (s : ℝ) ≠ 1 / 2} => nearEnd (s.1 : ℝ) :=
    continuous_if_le (by fun_prop) continuous_const continuousOn_const continuousOn_const
      fun s hs => absurd hs s.2
  exact Continuous.subtype_mk (((continuous_const.sub (continuous_subtype_val.comp
    continuous_fst)).mul (continuous_subtype_val.comp (continuous_subtype_val.comp
      continuous_snd))).add ((continuous_subtype_val.comp continuous_fst).mul
        (h.comp continuous_snd))) _

variable {A : Set (tetrahedraSpace (banded P bands))}
  (hA : ∀ i z s s', prismMap hP hB (i, z, s) ∈ A → prismMap hP hB (i, z, s') ∈ A)
include hA

/-- An invariant set is joined to the list off the middle discs. -/
theorem exists_joinedIn_list {x} (hx : x ∈ A \ (middleCut hP hB).surface) :
    ∃ y, y ∈ A ∧ y.1 ∈ tetrahedraSpace P ∧
      JoinedIn (A \ (middleCut hP hB).surface) x y := by
  by_cases hxP : x.1 ∈ tetrahedraSpace P
  · exact ⟨x, hx.1, hxP, JoinedIn.refl hx⟩
  obtain ⟨q, rfl⟩ : x ∈ range (bandMap hP hB) := (range_bandMap hP hB).ge hxP
  set s : Icc (0 : ℝ) 1 := levelPoint q.2.2
  have hs : (s : ℝ) ≠ 1 / 2 := fun h => hx.2
    ((prismMap_mem_middleCut_surface_iff hP hB (q := (q.1, q.2.1, s))).2 h)
  let γ : C(unitInterval, tetrahedraSpace (banded P bands)) :=
    ⟨fun r => prismMap hP hB (q.1, q.2.1, endPush r s), (continuous_prismMap hP hB).comp
      (continuous_const.prodMk (continuous_const.prodMk
        (continuous_endPush.comp (continuous_id.prodMk
          (continuous_const (y := (⟨s, hs⟩ : {s : Icc (0 : ℝ) 1 // (s : ℝ) ≠ 1 / 2})))))))⟩
  refine ⟨γ 1, hA _ _ s _ hx.1, prismMap_mem_list hP hB (endPush_one s),
    ⟨γ, ?_, rfl⟩, fun r => ⟨hA _ _ s _ hx.1, fun h => endPush_ne_half r hs
      ((prismMap_mem_middleCut_surface_iff hP hB).1 h)⟩⟩
  show prismMap hP hB (q.1, q.2.1, endPush 0 s) = _
  rw [endPush_zero]
  rfl

/-- A path between points of the list in an invariant set off the middle discs is homotopic to a
path in the list. -/
theorem exists_path_list {x y} (hx : x.1 ∈ tetrahedraSpace P) (hy : y.1 ∈ tetrahedraSpace P)
    (γ : Path x y) (hγ : ∀ t, γ t ∈ A \ (middleCut hP hB).surface) :
    ∃ η : Path x y, (∀ t, η t ∈ A ∧ (η t).1 ∈ tetrahedraSpace P) ∧ γ.Homotopic η := by
  classical
  let φ := ((continuous_prismMap hP hB).isClosedEmbedding
    (prismMap_injective hP hB)).isEmbedding.toHomeomorph
  have hφ : ∀ p h, prismMap hP hB (φ.symm ⟨p, h⟩) = p := fun p h =>
    congrArg Subtype.val (φ.apply_symm_apply ⟨p, h⟩)
  -- the push of a point towards the ends
  let F : tetrahedraSpace (banded P bands) → unitInterval → tetrahedraSpace (banded P bands) :=
    fun p r => if h : p ∈ range (prismMap hP hB) then
      prismMap hP hB ((φ.symm ⟨p, h⟩).1, (φ.symm ⟨p, h⟩).2.1,
        endPush r (φ.symm ⟨p, h⟩).2.2) else p
  have hfix : ∀ p r, p.1 ∈ tetrahedraSpace P → F p r = p := fun p r hp => by
    by_cases h : p ∈ range (prismMap hP hB)
    · simp only [F, dif_pos h]
      rw [endPush_of_end r (eq_zero_or_one_of_prismMap_mem hP hB (by rw [hφ p h]; exact hp))]
      exact hφ p h
    · simp only [F, dif_neg h]
  have hrange : ∀ p, p.1 ∉ tetrahedraSpace P → p ∈ range (prismMap hP hB) := fun p hp => by
    obtain ⟨q, hq⟩ : p ∈ range (bandMap hP hB) := (range_bandMap hP hB).ge hp
    exact ⟨_, hq⟩
  have hzero : ∀ p, F p 0 = p := fun p => by
    by_cases h : p ∈ range (prismMap hP hB)
    · simp only [F, dif_pos h]
      rw [endPush_zero]
      exact hφ p h
    · simp only [F, dif_neg h]
  have hmem : ∀ p r, p ∈ A → F p r ∈ A := fun p r hp => by
    by_cases h : p ∈ range (prismMap hP hB)
    · simp only [F, dif_pos h]
      exact hA _ _ _ _ ((hφ p h).symm ▸ hp)
    · simp only [F, dif_neg h]
      exact hp
  have hone : ∀ p, (F p 1).1 ∈ tetrahedraSpace P := fun p => by
    by_cases h : p ∈ range (prismMap hP hB)
    · simp only [F, dif_pos h]
      exact prismMap_mem_list hP hB (endPush_one _)
    · simp only [F, dif_neg h]
      by_contra hp
      exact h (hrange p hp)
  let K : Set (unitInterval × unitInterval) := {q | γ q.2 ∈ range (prismMap hP hB)}
  let L : Set (unitInterval × unitInterval) := {q | (γ q.2).1 ∈ tetrahedraSpace P}
  have hK : IsClosed K :=
    (isCompact_range (continuous_prismMap hP hB)).isClosed.preimage (by fun_prop)
  have hL : IsClosed L := (isCompact_listSpace P).isClosed.preimage (by fun_prop)
  let G : unitInterval × unitInterval → tetrahedraSpace (banded P bands) := fun q => F (γ q.2) q.1
  have hcL : ContinuousOn G L :=
    (Continuous.continuousOn (f := fun q : unitInterval × unitInterval => γ q.2)
      (by fun_prop)).congr
      fun q hq => hfix _ _ hq
  have hcK : ContinuousOn G K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hu : Continuous fun q : K => φ.symm ⟨γ q.1.2, q.2⟩ :=
      φ.symm.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
    have hne : ∀ q : K, ((φ.symm ⟨γ q.1.2, q.2⟩).2.2 : ℝ) ≠ 1 / 2 := fun q h => by
      refine (hγ q.1.2).2 ?_
      rw [← hφ (γ q.1.2) q.2]
      exact (prismMap_mem_middleCut_surface_iff hP hB).2 h
    refine (Continuous.congr ((continuous_prismMap hP hB).comp ((continuous_fst.comp hu).prodMk
      ((continuous_fst.comp (continuous_snd.comp hu)).prodMk (continuous_endPush.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp (continuous_snd.comp hu)).subtype_mk hne)))))) fun q => ?_)
    show _ = F (γ q.1.2) q.1.1
    simp only [F, dif_pos (show γ q.1.2 ∈ range (prismMap hP hB) from q.2)]
    rfl
  have hG : Continuous G := continuousOn_univ.1 ((hcK.union_of_isClosed hcL hK hL).mono
    fun q _ => (em (q ∈ L)).elim Or.inr fun h => Or.inl (hrange _ h))
  refine ⟨⟨⟨fun t => G (1, t), by fun_prop⟩, ?_, ?_⟩,
    fun t => ⟨hmem _ _ (hγ t).1, hone _⟩,
    ⟨{ toFun := G, continuous_toFun := hG,
       map_zero_left := fun t => hzero _, map_one_left := fun t => rfl,
       prop' := fun r t ht => ?_ }⟩⟩
  · show F (γ 0) 1 = x
    rw [γ.source, hfix _ _ hx]
  · show F (γ 1) 1 = y
    rw [γ.target, hfix _ _ hy]
  · show F (γ t) r = γ t
    rcases ht with rfl | rfl
    · rw [γ.source, hfix _ _ hx]
    · rw [γ.target, hfix _ _ hy]

end LowDimensionalTopology.DiscDatum

end
