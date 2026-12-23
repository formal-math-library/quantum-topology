import Canon.Other.Proofs.Lemmas.Manifold.GluedTriangulation
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerProdFinite
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Constructions

/-!
# The open flag regions of a gluing

A set of vertices of a tetrahedron is on top at a point when its barycentric coordinates are
positive and larger than all the others. For a set `ks` of sizes, the points of a glued space off
the truncation triangles and the interior vertices at which some set of each size is on top form
an open set, and this set shrinks onto the flags of top sets up to gluing: one point for each
class of flags.

## Main results

* `Canon.TetrahedralGluing.hasEulerChar_topRegion`: the Euler characteristic of a region is the
  number of classes of flags.
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace Canon.TetrahedralGluing

/-- The vertices in `A` have positive coordinates, larger than those of the other vertices. -/
def IsTopSet (A : Finset (Fin 4)) (x : Fin 4 → ℝ) : Prop :=
  (∀ a ∈ A, ∀ b ∉ A, x b < x a) ∧ ∀ a ∈ A, 0 < x a

/-- A set on top avoids the vanishing coordinates. -/
theorem IsTopSet.notMem {A : Finset (Fin 4)} {x : Fin 4 → ℝ} (h : IsTopSet A x) {i : Fin 4}
    (hi : x i = 0) : i ∉ A := fun hA ↦ (h.2 i hA).ne' hi

/-- Of two sets on top the one with fewer vertices lies in the other. -/
theorem IsTopSet.subset {A B : Finset (Fin 4)} {x : Fin 4 → ℝ} (hA : IsTopSet A x)
    (hB : IsTopSet B x) (h : A.card ≤ B.card) : A ⊆ B := by
  by_contra hsub
  obtain ⟨a, haA, haB⟩ := Finset.not_subset.1 hsub
  obtain ⟨b, hbB, hbA⟩ := Finset.not_subset.1 fun hBA : B ⊆ A ↦
    hsub (Finset.eq_of_subset_of_card_le hBA h ▸ subset_rfl)
  exact lt_asymm (hA.1 a haA b hbA) (hB.1 b hbB a haB)

/-- A set on top is carried along by a permutation of the coordinates. -/
theorem IsTopSet.map {A : Finset (Fin 4)} {x y : Fin 4 → ℝ} (h : IsTopSet A x)
    {e : Equiv.Perm (Fin 4)} (hy : ∀ v, y (e v) = x v) : IsTopSet (A.map e.toEmbedding) y := by
  refine ⟨fun a ha b hb ↦ ?_, fun a ha ↦ ?_⟩ <;> rw [Finset.mem_map_equiv] at *
  · rw [← e.apply_symm_apply a, ← e.apply_symm_apply b, hy, hy]
    exact h.1 _ ha _ hb
  · rw [← e.apply_symm_apply a, hy]
    exact h.2 _ ha

/-- A set is on top along a segment between two points at which it is. -/
theorem IsTopSet.lineMap {A : Finset (Fin 4)} {x y : Fin 4 → ℝ} (hx : IsTopSet A x)
    (hy : IsTopSet A y) (s : I) : IsTopSet A (AffineMap.lineMap x y (s : ℝ)) := by
  have key : ∀ {p q : ℝ}, 0 < p → 0 < q → 0 < (1 - (s : ℝ)) * p + s * q := fun {p q} hp hq ↦ by
    rcases s.2.2.lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hp) (mul_nonneg s.2.1 hq.le)
    · rw [h]; linarith
  refine ⟨fun a ha b hb ↦ ?_, fun a ha ↦ ?_⟩ <;> rw [AffineMap.lineMap_apply_module]
  · have := key (sub_pos.2 (hx.1 a ha b hb)) (sub_pos.2 (hy.1 a ha b hb))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  · simpa using key (hx.2 a ha) (hy.2 a ha)

/-- The points at which a set is on top form an open set. -/
theorem isOpen_isTopSet (A : Finset (Fin 4)) : IsOpen {x : Fin 4 → ℝ | IsTopSet A x} := by
  simp only [IsTopSet, ofPred_and, ofPred_forall]
  exact .inter (isOpen_iInter_of_finite fun a ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_iInter_of_finite fun b ↦ isOpen_iInter_of_finite fun _ ↦
        isOpen_lt (continuous_apply b) (continuous_apply a))
    (isOpen_iInter_of_finite fun a ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_lt continuous_const (continuous_apply a))

/-- A nested choice of a set of vertices of each size in `ks`. -/
abbrev TopFlag (ks : Finset ℕ) : Type :=
  {F : (k : ks) → {A : Finset (Fin 4) // A.card = k} //
    ∀ k l : ks, (k : ℕ) ≤ l → (F k).1 ⊆ (F l).1}

namespace TopFlag

variable {ks : Finset ℕ}

/-- A flag moved by a permutation of the vertices. -/
def map (e : Equiv.Perm (Fin 4)) (F : TopFlag ks) : TopFlag ks :=
  ⟨fun k ↦ ⟨(F.1 k).1.map e.toEmbedding, (Finset.card_map _).trans (F.1 k).2⟩,
    fun k l h ↦ Finset.map_subset_map.2 (F.2 k l h)⟩

/-- The flags at whose sets a point has its largest coordinates are equal. -/
theorem eq_of_isTopSet {F G : TopFlag ks} {x : Fin 4 → ℝ} (hF : ∀ k, IsTopSet (F.1 k).1 x)
    (hG : ∀ k, IsTopSet (G.1 k).1 x) : F = G := by
  refine Subtype.ext (funext fun k ↦ Subtype.ext ?_)
  exact Finset.eq_of_subset_of_card_le ((hF k).subset (hG k) ((F.1 k).2.trans (G.1 k).2.symm).le)
    ((F.1 k).2.trans (G.1 k).2.symm).ge

/-- The centre of a flag: the coordinate of a vertex is proportional to the number of its sets
that contain it. -/
def centre (F : TopFlag ks) (v : Fin 4) : ℝ :=
  (Finset.univ.filter fun k : ks ↦ v ∈ (F.1 k).1).card / ∑ k : ks, (k : ℝ)

/-- The centre moved along with the flag. -/
theorem centre_map (e : Equiv.Perm (Fin 4)) (F : TopFlag ks) (v : Fin 4) :
    (F.map e).centre (e v) = F.centre v := by
  simp [centre, map]

variable [Nonempty ks] (hks : ∀ k ∈ ks, 2 ≤ k) (F : TopFlag ks)
include hks

/-- The sizes have a positive sum. -/
theorem sum_pos : (0 : ℝ) < ∑ k : ks, (k : ℝ) :=
  Finset.sum_pos (fun k _ ↦ by exact_mod_cast (hks k k.2).trans_lt' two_pos) Finset.univ_nonempty

/-- The centre is a point of the tetrahedron. -/
theorem centre_mem : F.centre ∈ stdSimplex ℝ (Fin 4) := by
  refine ⟨fun v ↦ div_nonneg (Nat.cast_nonneg _) (sum_pos hks).le, ?_⟩
  simp only [centre, ← Finset.sum_div, div_eq_one_iff_eq (sum_pos hks).ne', Finset.card_filter,
    Nat.cast_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Nat.cast_sum, ← Finset.card_filter, Finset.filter_univ_mem, (F.1 k).2]

/-- All coordinates of the centre are at most a half. -/
theorem centre_le (v : Fin 4) : F.centre v ≤ 1 / 2 := by
  rw [centre, div_le_div_iff₀ (sum_pos hks) two_pos, one_mul]
  calc ((Finset.univ.filter fun k : ks ↦ v ∈ (F.1 k).1).card : ℝ) * 2
      ≤ (Finset.univ : Finset ks).card * (2 : ℝ) := by
        gcongr
        exact Finset.filter_subset _ _
    _ = ∑ _k : ks, (2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k : ks, (k : ℝ) := Finset.sum_le_sum fun k _ ↦ by exact_mod_cast hks k k.2

/-- The sets of a flag are on top at its centre. -/
theorem isTopSet_centre (k : ks) : IsTopSet (F.1 k).1 F.centre := by
  refine ⟨fun a ha b hb ↦ div_lt_div_of_pos_right (Nat.cast_lt.2 (Finset.card_lt_card ?_))
    (sum_pos hks), fun a ha ↦ div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨k, by simpa⟩))
    (sum_pos hks)⟩
  refine (Finset.ssubset_iff_of_subset fun l hl ↦ ?_).2 ⟨k, by simpa, by simpa⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
  rcases le_total (k : ℕ) l with h | h
  · exact F.2 k l h ha
  · exact (hb (F.2 l k h hl)).elim

end TopFlag

variable (T : TetrahedralGluing) (ks : Finset ℕ)

/-- Flags of two tetrahedra are glued when a face gluing off their sets takes one to the other. -/
def TopFlagRel (a b : T.Tetrahedron × TopFlag ks) : Prop :=
  ∃ i, (∀ k, i ∉ (a.2.1 k).1) ∧
    b = ((T.partner (a.1, i)).1, a.2.map (T.vertexMap (a.1, i)))

/-- The flags of a gluing: flags of its tetrahedra, identified by the face gluings. -/
abbrev TopFlagClass : Type := Quot (T.TopFlagRel ks)

variable {T}

/-- A point is inner when it is off the truncation triangles and is no vertex. -/
def IsInner (p : T.TruncatedPieces) : Prop :=
  ∀ v, (p.1.2 : Fin 4 → ℝ) v < 1 ∧
    (T.IsIdealCorner p.1.1 v → (p.1.2 : Fin 4 → ℝ) v < 2 / 3)

/-- An inner point with a set of every size in `ks` on top. -/
def InRegion (p : T.TruncatedPieces) : Prop :=
  IsInner p ∧ ∀ k ∈ ks, ∃ A : Finset (Fin 4), A.card = k ∧ IsTopSet A p.1.2

/-- Gluing preserves inner points. -/
theorem IsInner.glue {p q : T.TruncatedPieces} (hp : IsInner p) (h : T.PointRel p q) :
    IsInner q := by
  obtain ⟨i, hi, hq, hv⟩ := h
  intro w
  obtain ⟨v, rfl⟩ := (T.vertexMap (p.1.1, i)).surjective w
  rw [hv]
  refine ⟨(hp v).1, fun hc ↦ ?_⟩
  by_cases hvi : v = i
  · rw [hvi, hi]; norm_num
  · exact (hp v).2 ((T.isIdealCorner_glue (p.1.1, i) v hvi).2 (hq ▸ hc))

/-- Gluing preserves the regions. -/
theorem inRegion_iff_of_pointRel {p q : T.TruncatedPieces} (h : T.PointRel p q) :
    InRegion ks p ↔ InRegion ks q := by
  suffices ∀ {p q : T.TruncatedPieces}, InRegion ks p → T.PointRel p q → InRegion ks q from
    ⟨(this · h), (this · (T.pointRel_symm h))⟩
  rintro p q ⟨hp, hk⟩ hpq
  refine ⟨hp.glue hpq, fun k hk' ↦ ?_⟩
  obtain ⟨A, hA, hAt⟩ := hk k hk'
  obtain ⟨i, -, -, hv⟩ := hpq
  exact ⟨_, (Finset.card_map _).trans hA, hAt.map hv⟩

variable (T) in
/-- The points of the glued space in the region of `ks`. -/
def topRegion : Set T.GluedSpace :=
  Quot.lift (InRegion ks) fun _ _ h ↦ propext (inRegion_iff_of_pointRel ks h)

variable (T) in
/-- The coordinates of a point of a piece are continuous. -/
theorem continuous_coords : Continuous fun p : T.TruncatedPieces ↦ (p.1.2 : Fin 4 → ℝ) :=
  (continuous_sigma fun _ ↦ continuous_subtype_val :
    Continuous fun p : Σ _ : T.Tetrahedron, stdSimplex ℝ (Fin 4) ↦ (p.2 : Fin 4 → ℝ)).comp
    continuous_subtype_val

/-- Regions of two families of sizes meet in the region of their union. -/
theorem topRegion_inter (ls : Finset ℕ) :
    T.topRegion ks ∩ T.topRegion ls = T.topRegion (ks ∪ ls) := by
  ext y
  induction y using Quot.ind with
  | _ p =>
    show InRegion ks p ∧ InRegion ls p ↔ InRegion (ks ∪ ls) p
    simp only [InRegion, Finset.mem_union]
    grind

/-- The regions are open. -/
theorem isOpen_topRegion : IsOpen (T.topRegion ks) := by
  refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
  show IsOpen {p : T.TruncatedPieces | InRegion ks p}
  refine isOpen_iff_mem_nhds.2 fun ⟨⟨t, x⟩, hx⟩ ⟨hin, hk⟩ ↦ ?_
  have hval := continuous_coords T
  have ht : IsOpen {p : T.TruncatedPieces | p.1.1 = t} :=
    isOpen_sigma_fst_preimage {t} |>.preimage continuous_subtype_val
  choose A hA hAt using hk
  have hlt : ∀ (v : Fin 4) (c : ℝ), IsOpen {p : T.TruncatedPieces | (p.1.2 : Fin 4 → ℝ) v < c} :=
    fun v c ↦ isOpen_lt ((continuous_apply v).comp hval) continuous_const
  classical
  let U : Set T.TruncatedPieces := {p | p.1.1 = t} ∩
    (⋂ v, {p | (p.1.2 : Fin 4 → ℝ) v < 1} ∩
      if T.IsIdealCorner t v then {p | (p.1.2 : Fin 4 → ℝ) v < 2 / 3} else univ) ∩
    ⋂ k : ks, (fun p : T.TruncatedPieces ↦ (p.1.2 : Fin 4 → ℝ)) ⁻¹' {x | IsTopSet (A k k.2) x}
  have hU : IsOpen U := (ht.inter (isOpen_iInter_of_finite fun v ↦ (hlt v 1).inter (by
    split_ifs; exacts [hlt v _, isOpen_univ]))).inter
    (isOpen_iInter_of_finite fun k ↦ (isOpen_isTopSet _).preimage hval)
  refine Filter.mem_of_superset (hU.mem_nhds ?_) ?_
  · refine ⟨⟨rfl, mem_iInter.2 fun v ↦ ⟨(hin v).1, ?_⟩⟩, mem_iInter.2 fun k ↦ hAt k k.2⟩
    split_ifs with hc
    exacts [(hin v).2 hc, trivial]
  · rintro p ⟨⟨hpt, hp⟩, hpk⟩
    refine ⟨fun v ↦ ⟨(mem_iInter.1 hp v).1, fun hc ↦ ?_⟩,
      fun k hk ↦ ⟨A k hk, hA k hk, mem_iInter.1 hpk ⟨k, hk⟩⟩⟩
    have := (mem_iInter.1 hp v).2
    rw [if_pos (show T.IsIdealCorner t v from hpt ▸ hc)] at this
    exact this

variable {ks}

/-- The flag of the top sets at a point of a region. -/
def InRegion.flag {p : T.TruncatedPieces} (h : InRegion ks p) : TopFlag ks :=
  ⟨fun k ↦ ⟨(h.2 k k.2).choose, (h.2 k k.2).choose_spec.1⟩, fun k l hkl ↦
    (h.2 k k.2).choose_spec.2.subset (h.2 l l.2).choose_spec.2
      (by rw [(h.2 k k.2).choose_spec.1, (h.2 l l.2).choose_spec.1]; exact hkl)⟩

/-- The sets of the flag of a point are on top there. -/
theorem InRegion.isTopSet_flag {p : T.TruncatedPieces} (h : InRegion ks p) (k : ks) :
    IsTopSet (h.flag.1 k).1 p.1.2 :=
  (h.2 k k.2).choose_spec.2

/-- The flags of glued points are glued. -/
theorem InRegion.exists_flag_eq {p q : T.TruncatedPieces} (hp : InRegion ks p)
    (hq : InRegion ks q) (h : T.PointRel p q) :
    ∃ i, (∀ k, i ∉ (hp.flag.1 k).1) ∧ (p.1.2 : Fin 4 → ℝ) i = 0 ∧
      q.1.1 = (T.partner (p.1.1, i)).1 ∧
      hq.flag = hp.flag.map (T.vertexMap (p.1.1, i)) ∧
      ∀ v, (q.1.2 : Fin 4 → ℝ) (T.vertexMap (p.1.1, i) v) = (p.1.2 : Fin 4 → ℝ) v := by
  obtain ⟨i, hi, hq', hv⟩ := h
  exact ⟨i, fun k ↦ (hp.isTopSet_flag k).notMem hi, hi, hq',
    TopFlag.eq_of_isTopSet hq.isTopSet_flag fun k ↦ (hp.isTopSet_flag k).map hv, hv⟩

open Classical in
/-- The class of flags of a point, if it lies in the region. -/
def topClassOfPiece (ks : Finset ℕ) (p : T.TruncatedPieces) : Option (T.TopFlagClass ks) :=
  if h : InRegion ks p then some (Quot.mk _ (p.1.1, h.flag)) else none

/-- Glued points have one class of flags. -/
theorem topClassOfPiece_eq {p q : T.TruncatedPieces} (h : T.PointRel p q) :
    topClassOfPiece ks p = topClassOfPiece ks q := by
  by_cases hp : InRegion ks p
  · have hq := (inRegion_iff_of_pointRel ks h).1 hp
    obtain ⟨i, hi, -, hq', hfl, -⟩ := hp.exists_flag_eq hq h
    simp only [topClassOfPiece, dif_pos hp, dif_pos hq, Option.some.injEq]
    exact Quot.sound ⟨i, hi, Prod.ext hq' hfl⟩
  · simp only [topClassOfPiece, dif_neg hp,
      dif_neg fun hq ↦ hp ((inRegion_iff_of_pointRel ks h).2 hq)]

variable [Nonempty ks] (hks : ∀ k ∈ ks, 2 ≤ k)
include hks

/-- A point of a region moved towards the centre of its flag. -/
def slide {p : T.TruncatedPieces} (h : InRegion ks p) (s : I) : T.TruncatedPieces :=
  ⟨⟨p.1.1, AffineMap.lineMap (p.1.2 : Fin 4 → ℝ) h.flag.centre (s : ℝ),
    (convex_stdSimplex ℝ (Fin 4)).lineMap_mem p.1.2.2 (h.flag.centre_mem hks) s.2⟩, fun v hv ↦ by
      show AffineMap.lineMap (p.1.2 : Fin 4 → ℝ) h.flag.centre (s : ℝ) v ≤ 2 / 3
      rw [AffineMap.lineMap_apply_module]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [p.2 v hv, h.flag.centre_le hks v, s.2.1, s.2.2]⟩

/-- A slid point stays in the region. -/
theorem inRegion_slide {p : T.TruncatedPieces} (h : InRegion ks p) (s : I) :
    InRegion ks (slide hks h s) := by
  refine ⟨fun v ↦ ?_, fun k hk ↦ ⟨_, (h.flag.1 ⟨k, hk⟩).2, (h.isTopSet_flag ⟨k, hk⟩).lineMap
    (h.flag.isTopSet_centre hks ⟨k, hk⟩) s⟩⟩
  have key : ∀ c : ℝ, (p.1.2 : Fin 4 → ℝ) v < c → 1 / 2 < c →
      ((slide hks h s).1.2 : Fin 4 → ℝ) v < c := fun c hc hc' ↦ by
    show AffineMap.lineMap (p.1.2 : Fin 4 → ℝ) h.flag.centre (s : ℝ) v < c
    rw [AffineMap.lineMap_apply_module]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases s.2.2.lt_or_eq with h1 | h1
    · nlinarith [h.flag.centre_le hks v, s.2.1]
    · rw [h1]; linarith [h.flag.centre_le hks v]
  exact ⟨key 1 (h.1 v).1 (by norm_num), fun hc ↦ key _ ((h.1 v).2 hc) (by norm_num)⟩

open Classical in
/-- The glued point to which a point slides; points off the region stay. -/
def slidePiece (s : I) (p : T.TruncatedPieces) : T.GluedSpace :=
  if h : InRegion ks p then Quot.mk _ (slide hks h s) else Quot.mk _ p

/-- Glued points slide to glued points. -/
theorem slidePiece_eq (s : I) {p q : T.TruncatedPieces} (h : T.PointRel p q) :
    slidePiece hks s p = slidePiece hks s q := by
  by_cases hp : InRegion ks p
  · have hq := (inRegion_iff_of_pointRel ks h).1 hp
    obtain ⟨i, hi, hpi, hq', hfl, hv⟩ := hp.exists_flag_eq hq h
    refine (dif_pos hp).trans (Eq.trans ?_ (dif_pos hq).symm)
    refine Quot.sound ⟨i, ?_, hq', fun v ↦ ?_⟩
    · show AffineMap.lineMap (p.1.2 : Fin 4 → ℝ) hp.flag.centre (s : ℝ) i = 0
      simp [AffineMap.lineMap_apply_module, hpi, TopFlag.centre, hi]
    · show AffineMap.lineMap (q.1.2 : Fin 4 → ℝ) hq.flag.centre (s : ℝ) (T.vertexMap (p.1.1, i) v) =
        AffineMap.lineMap (p.1.2 : Fin 4 → ℝ) hp.flag.centre (s : ℝ) v
      simp [AffineMap.lineMap_apply_module, hv, hfl, TopFlag.centre_map]
  · refine (dif_neg hp).trans (Eq.trans ?_
      (dif_neg fun hq ↦ hp ((inRegion_iff_of_pointRel ks h).2 hq)).symm)
    exact Quot.sound h

omit hks [Nonempty ks] in
/-- The flag of a point is constant nearby. -/
theorem eventually_flag_eq (p : {p : T.TruncatedPieces // InRegion ks p}) :
    ∀ᶠ q : {q : T.TruncatedPieces // InRegion ks q} in 𝓝 p,
      q.1.1.1 = p.1.1.1 ∧ q.2.flag = p.2.flag := by
  have hfst : ∀ᶠ q : {q : T.TruncatedPieces // InRegion ks q} in 𝓝 p, q.1.1.1 = p.1.1.1 :=
    (((isOpen_sigma_fst_preimage {p.1.1.1}).preimage continuous_subtype_val).preimage
      continuous_subtype_val).mem_nhds rfl
  filter_upwards [hfst, Filter.eventually_all.2 fun k : ks ↦ ((isOpen_isTopSet _).preimage
    ((continuous_coords T).comp continuous_subtype_val)).mem_nhds (p.2.isTopSet_flag k)]
    with q hq hk
  exact ⟨hq, TopFlag.eq_of_isTopSet q.2.isTopSet_flag hk⟩

/-- A region shrinks onto its classes of flags. -/
theorem hasEulerChar_topRegion :
    HasEulerChar ↥(T.topRegion ks) (Nat.card (T.TopFlagClass ks)) := by
  classical
  let _ : TopologicalSpace (T.TopFlagClass ks) := ⊥
  have : DiscreteTopology (T.TopFlagClass ks) := ⟨rfl⟩
  let O := T.topRegion ks
  let P := Quot.mk T.PointRel ⁻¹' O
  let q' : P → O := O.restrictPreimage (Quot.mk T.PointRel)
  have hq' : IsQuotientMap q' :=
    isQuotientMap_quot_mk.restrictPreimage_isOpen (isOpen_topRegion ks)
  -- the class of flags of a point
  let cls : T.GluedSpace → Option (T.TopFlagClass ks) :=
    Quot.lift (topClassOfPiece ks) fun _ _ ↦ topClassOfPiece_eq
  have hcls : ∀ p : P, cls (q' p).1 = some (Quot.mk _ (p.1.1.1, p.2.flag)) := fun p ↦
    dif_pos (show InRegion ks p.1 from p.2)
  have hsome : ∀ y : O, (cls y.1).isSome := fun y ↦ by
    obtain ⟨p, rfl⟩ := hq'.surjective y
    rw [hcls]; rfl
  let toClass : O → T.TopFlagClass ks := fun y ↦ (cls y.1).get (hsome y)
  have htoClass : ∀ p : P, toClass (q' p) = Quot.mk _ (p.1.1.1, p.2.flag) := fun p ↦
    Option.get_of_eq_some _ (hcls p)
  -- the centres
  have hcentre : ∀ a : T.Tetrahedron × TopFlag ks, T.IsUntruncated a.1 a.2.centre := fun a v _ ↦
    (a.2.centre_le hks v).trans (by norm_num)
  let centre : T.Tetrahedron × TopFlag ks → T.TruncatedPieces := fun a ↦
    ⟨⟨a.1, a.2.centre, a.2.centre_mem hks⟩, hcentre a⟩
  have hcentreO : ∀ a, InRegion ks (centre a) := fun a ↦
    ⟨fun v ↦ ⟨(a.2.centre_le hks v).trans_lt (by norm_num),
      fun _ ↦ (a.2.centre_le hks v).trans_lt (by norm_num)⟩,
      fun k hk ↦ ⟨_, (a.2.1 ⟨k, hk⟩).2, a.2.isTopSet_centre hks ⟨k, hk⟩⟩⟩
  let fromClass : T.TopFlagClass ks → O :=
    Quot.lift (fun a ↦ q' ⟨centre a, hcentreO a⟩) fun a b ⟨i, hi, hb⟩ ↦ by
      subst hb
      refine Subtype.ext (Quot.sound ⟨i, ?_, rfl, fun v ↦ a.2.centre_map _ v⟩)
      show a.2.centre i = 0
      simp [TopFlag.centre, hi]
  -- the slide
  let slid : I → T.GluedSpace → T.GluedSpace := fun s ↦
    Quot.lift (slidePiece hks s) fun _ _ ↦ slidePiece_eq hks s
  have hslid : ∀ s (p : P), slid s (q' p).1 = (q' ⟨slide hks p.2 s, inRegion_slide hks p.2 s⟩).1 :=
    fun s p ↦ dif_pos (show InRegion ks p.1 from p.2)
  have hmem : ∀ s (y : O), slid s y.1 ∈ O := fun s y ↦ by
    obtain ⟨p, rfl⟩ := hq'.surjective y
    rw [hslid]
    exact (q' _).2
  have hc1 : Continuous toClass := hq'.continuous_iff.2 <| continuous_iff_continuousAt.2 fun p ↦
    continuousAt_const.congr (f := fun _ ↦ toClass (q' p)) <| by
      filter_upwards [eventually_flag_eq (ks := ks) p] with p' hp'
      show toClass (q' p) = toClass (q' p')
      rw [htoClass, htoClass, hp'.1, hp'.2]
  have hc2 : Continuous fun x : I × O ↦ (⟨slid x.1 x.2.1, hmem x.1 x.2⟩ : O) := by
    refine hq'.continuous_lift_prod_right ?_
    refine (continuous_iff_continuousAt.2 fun x ↦ ?_ :
      Continuous fun x : I × P ↦ (⟨slid x.1 (q' x.2).1, hmem x.1 (q' x.2)⟩ : O))
    rw [IsInducing.subtypeVal.continuousAt_iff]
    let G : I × P → T.GluedSpace := fun y ↦ slidePiece hks y.1 y.2.1
    show ContinuousAt G x
    obtain ⟨s, p⟩ := x
    have hev : ∀ᶠ y : I × P in 𝓝 (s, p), y.2.1.1.1 = p.1.1.1 ∧ y.2.2.flag = p.2.flag :=
      (continuous_snd.tendsto (s, p)).eventually (eventually_flag_eq (ks := ks) p)
    -- near the point the slide is affine in one tetrahedron
    let U : Set (I × P) := {y | y.2.1.1.1 = p.1.1.1 ∧ y.2.2.flag = p.2.flag}
    let z : U → T.TruncatedPieces := fun y ↦ slide hks y.1.2.2 y.1.1
    have hz : Continuous z := by
      let w : U → Fin 4 → ℝ := fun y ↦
        AffineMap.lineMap (y.1.2.1.1.2 : Fin 4 → ℝ) p.2.flag.centre (y.1.1 : ℝ)
      have hw : Continuous w := by
        simp only [w, AffineMap.lineMap_apply_module]
        exact ((continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp
          continuous_subtype_val))).smul ((continuous_coords T).comp (continuous_subtype_val.comp
            (continuous_snd.comp continuous_subtype_val)))).add
          ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).smul
            continuous_const)
      have hwz : ∀ y : U, ((z y).1.2 : Fin 4 → ℝ) = w y := fun y ↦ by
        show AffineMap.lineMap (y.1.2.1.1.2 : Fin 4 → ℝ) y.1.2.2.flag.centre (y.1.1 : ℝ) = w y
        rw [y.2.2]
      refine IsInducing.subtypeVal.continuous_iff.2 ?_
      have : Subtype.val ∘ z = fun y ↦ Sigma.mk p.1.1.1 ((z y).1.2) := funext fun y ↦
        Sigma.ext y.2.1 HEq.rfl
      refine (congrArg Continuous this).mpr ?_
      exact continuous_sigmaMk.comp (IsInducing.subtypeVal.continuous_iff.2
        ((congrArg Continuous (funext hwz)).mpr hw))
    have hGU : ContinuousOn G U := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_quot_mk.comp hz).congr fun y ↦ by
        show Quot.mk T.PointRel (z y) = slidePiece hks y.1.1 y.1.2.1
        refine Eq.trans ?_ (dif_pos (show InRegion ks y.1.2.1 from y.1.2.2)).symm
        rfl
    exact hGU.continuousAt hev
  let H : C(I × O, O) := ⟨fun x ↦ ⟨slid x.1 x.2.1, hmem x.1 x.2⟩, hc2⟩
  refine (((hasEulerChar_of_contractible (X := Unit)).prod_finite (T.TopFlagClass ks)).of_homeomorph
    (Homeomorph.uniqueProd Unit _)).of_homotopyEquiv (ContinuousMap.HomotopyEquiv.symm
    { toFun := ⟨toClass, hc1⟩
      invFun := ⟨fromClass, continuous_of_discreteTopology⟩
      left_inv := ⟨{
        toFun := fun x ↦ H (unitInterval.symm x.1, x.2)
        continuous_toFun := by fun_prop
        map_zero_left := fun y ↦ ?_
        map_one_left := fun y ↦ ?_ }⟩
      right_inv := ?_ }) |> (by simpa using ·)
  · obtain ⟨p, rfl⟩ := hq'.surjective y
    refine Subtype.ext ?_
    show slid (unitInterval.symm 0) (q' p).1 = (fromClass (toClass (q' p))).1
    rw [hslid, htoClass, unitInterval.symm_zero]
    exact congrArg (Quot.mk _) (Subtype.ext (Sigma.ext rfl (heq_of_eq (Subtype.ext
      (AffineMap.lineMap_apply_one _ _)))))
  · obtain ⟨p, rfl⟩ := hq'.surjective y
    refine Subtype.ext ?_
    show slid (unitInterval.symm 1) (q' p).1 = (q' p).1
    rw [hslid, unitInterval.symm_one]
    exact congrArg (Quot.mk _) (Subtype.ext (Sigma.ext rfl (heq_of_eq (Subtype.ext
      (AffineMap.lineMap_apply_zero _ _)))))
  · refine ⟨ContinuousMap.Homotopy.cast (.refl _) rfl (ContinuousMap.ext fun c ↦ ?_)⟩
    induction c using Quot.ind with
    | _ a =>
      show toClass (q' ⟨centre a, hcentreO a⟩) = Quot.mk _ a
      rw [htoClass]
      exact congrArg (fun F ↦ Quot.mk _ (a.1, F)) (TopFlag.eq_of_isTopSet
        (InRegion.isTopSet_flag (hcentreO a)) fun k ↦ a.2.isTopSet_centre hks k)

end Canon.TetrahedralGluing
