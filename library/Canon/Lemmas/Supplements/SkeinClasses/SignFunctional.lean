/-
A functional on the skein module of a marked surface in characteristic two which sees the order
of the ends over a marked point.
-/
import Canon.Lemmas.Supplements.SkeinClasses.BandPairing
import Canon.Lemmas.Skein.HalfTwistBand
import Canon.Lemmas.Skein.MarkedRetraction

/-!
# Signs at the ends of the links of a marked surface

Let `F` be a surface with a finite set `B` of marked points on its boundary.  The ends of a link
of `(F, B)` are its points over marked points, and the ends over one marked point are ordered by
their heights.  Let signs in `ℤ/2` be given to the ends, depending on the marked point and on the
place of the end in this order.  In characteristic two at `A = 1` the relations of the skein module
of `(F, B)` read `L₊ = L₀ + L∞` and `L ⊔ O = 0`, and they are respected by the function which is `1`
on the links without closed components whose components join ends of different signs, and `0` on
all other links.

The resulting functional sees which of two arcs is the upper one over a common marked point.  So
the skein algebra of a marked surface is not commutative as soon as two arcs join two marked points
to a third one, for example in the half-plane with three marked points.

## Main definitions and statements

* `endRank`, `endSign`: the place of an end among the ends over its marked point, and its sign.
* `joinsOpposite_iff_of_isotopicB`, `joinsOpposite_iff_xor_of_isSkeinTriple`,
  `not_joinsOpposite_of_isTrivialUnion`: joining opposite signs is invariant under isotopy and
  respects the skein relations.
* `exists_signFunctional`: the functional.
* `mk_mul_mk_ne`, `mk_mul_mk_ne_of_arcBand`: two arcs over one marked point do not commute.
-/

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace Supplements.SkeinClasses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {B : Set F}

/-- The number of points of the set `X` which lie under the point `x`, over the same point of the
surface. -/
def endRank (X : Set (F × ℝ)) (x : F × ℝ) : ℕ :=
  {y ∈ X | y.1 = x.1 ∧ y.2 < x.2}.ncard

/-- The sign of an end `x` of the link `X`: the sign which `s` gives to the point of the surface
under `x` and the number of ends of `X` that lie over the same point and lower than `x`. -/
def endSign (s : F → ℕ → ZMod 2) (X : Set (F × ℝ)) (x : F × ℝ) : ZMod 2 :=
  s x.1 (endRank X x)

/-- The ends of the rectangles of a link of a marked surface are marked by the points over marked
points. -/
theorem exists_marksEnds (hbd : B ⊆ I.boundary F) {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    {a : Fin m → ℝ × ℝ → F × ℝ} (h : IsMarkedLinkParam I B c a) :
    ∃ p : Fin m × Bool → F × ℝ, MarksEnds (Prod.fst ⁻¹' B) c a p := by
  choose q hq hq' using fun e : Fin m × Bool => h.2.2.1 e.1 (endParam e.2) (endParam_mem e.2)
  refine ⟨fun e => a e.1 (q e), fun e => ⟨(q e).2, (hq e).1.2, ?_⟩, ?_⟩
  · exact congrArg (a e.1) (Prod.ext (hq e).2.1.symm rfl)
  · refine Subset.antisymm ?_ ?_
    · rintro x ⟨hx, hxB⟩
      have hxb : x ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ) := mem_boundary_of_fst_mem (hbd hxB)
      rcases hx with hx | hx
      · exact absurd hxb (((I.prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint x).1
          (HalfPlaneBand.bandSet_subset_interior h.1.1 hx))
      · obtain ⟨j, r, hr, rfl⟩ := mem_iUnion.1 hx
        obtain ⟨b, hb⟩ : ∃ b, r.1 = endParam b := by
          rcases (h.1.2.2.2.2.1 j r hr).1 hxb with h0 | h0
          exacts [⟨false, h0⟩, ⟨true, h0⟩]
        exact ⟨(j, b), congrArg (a j) (hq' (j, b) r ⟨hr, hb, hxB⟩).symm⟩
    · rintro _ ⟨e, rfl⟩
      exact ⟨Or.inr (mem_iUnion.2 ⟨e.1, _, (hq e).1, rfl⟩), (hq e).2.2⟩

/-- A link of a marked surface is a marked system of bands. -/
theorem isMarkedSystem (hbd : B ⊆ I.boundary F) (L : MarkedLink I B) :
    IsMarkedSystem (I.prod 𝓘(ℝ, ℝ)) (Prod.fst ⁻¹' B) L.1 := by
  obtain ⟨n, m, c, a, h, hL⟩ := L.2
  obtain ⟨p, hp⟩ := exists_marksEnds hbd h
  exact ⟨n, m, c, a, p, h.1, hp, hL⟩

/-- A link of a marked surface is closed. -/
theorem isClosed_markedLink [T2Space F] (L : MarkedLink I B) : IsClosed L.1 := by
  obtain ⟨n, m, c, a, h, hL⟩ := L.2
  exact hL ▸ isClosed_bandSystemSet h.1

/-- The number of ends of a link under the end `p e`, over the same marked point. -/
theorem endRank_apply {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
    {p : Fin m × Bool → F × ℝ} (h : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a)
    (hp : MarksEnds (Prod.fst ⁻¹' B) c a p) (e : Fin m × Bool) :
    endRank (bandSystemSet c a) (p e) = {e' | (p e').1 = (p e).1 ∧ (p e').2 < (p e).2}.ncard := by
  rw [← ncard_image_of_injective _ (hp.injective h)]
  have hB : (p e).1 ∈ B := (hp.2.symm.subset (mem_range_self e)).2
  refine congrArg Set.ncard (Set.ext fun y => ?_)
  constructor
  · rintro ⟨hy, h1, h2⟩
    obtain ⟨e', rfl⟩ : y ∈ range p := hp.2 ▸ ⟨hy, show y.1 ∈ B from h1 ▸ hB⟩
    exact ⟨e', ⟨h1, h2⟩, rfl⟩
  · rintro ⟨e', he', rfl⟩
    exact ⟨(hp.2.symm.subset (mem_range_self e')).1, he'⟩

/-- **The signs at the ends are invariant under isotopy.**  During an isotopy an end stays over its
marked point, and two ends over one marked point keep their order. -/
theorem joinsOpposite_iff_of_isotopicB [T2Space F] (hB : B.Finite) (hbd : B ⊆ I.boundary F)
    (s : F → ℕ → ZMod 2) {L L' : MarkedLink I B} (h : L.IsotopicB L') :
    JoinsOpposite (Prod.fst ⁻¹' B) (endSign s L.1) L.1 ↔
      JoinsOpposite (Prod.fst ⁻¹' B) (endSign s L'.1) L'.1 := by
  obtain ⟨n, m, c, a, hsm, hP, h0, h1⟩ := h
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hmid : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have : Nonempty (Fin m × Bool → F × ℝ) := ⟨fun e => a 0 e.1 0⟩
  choose! p hp using fun u (hu : u ∈ Icc (0 : ℝ) 1) => exists_marksEnds hbd (hP u hu)
  have hpB : ∀ u ∈ Icc (0 : ℝ) 1, ∀ e, (p u e).1 ∈ B := fun u hu e =>
    ((hp u hu).2.symm.subset (mem_range_self e)).2
  have hcont : ∀ j, ContinuousOn (fun x : ℝ × ℝ × ℝ => (a x.1 j x.2).1) (univ ×ˢ bandRect) :=
    fun j => continuous_fst.comp_continuousOn (hsm.2 j).continuousOn
  -- an end stays over its marked point
  have hbase : ∀ u ∈ Icc (0 : ℝ) 1, ∀ e, (p u e).1 = (p 0 e).1 := by
    intro u hu e
    obtain ⟨t, ht, hte⟩ := (hp 0 z0).1 e
    obtain ⟨q, hq, hqt, hqb⟩ := HalfPlaneBand.exists_end_over_of_deformation hB (hcont e.1)
      (fun u hu => (hP u hu).2.2.1 e.1 (endParam e.2) (endParam_mem e.2)) (hpB 0 z0 e) z0
      ⟨_, endParam_mem_bandRect e.2 ht, rfl, congrArg Prod.fst hte⟩ hu
    obtain ⟨t', ht', hte'⟩ := (hp u hu).1 e
    have hq' := ((hP u hu).2.2.1 e.1 (endParam e.2) (endParam_mem e.2)).unique
      ⟨hq, hqt, show (a u e.1 q).1 ∈ B from hqb ▸ hpB 0 z0 e⟩
      ⟨endParam_mem_bandRect e.2 ht', rfl, by simpa only [hte'] using hpB u hu e⟩
    rw [← hqb, hq', ← hte']
  -- its height is the height of the whole end of the rectangle
  have hheight : ∀ u ∈ Icc (0 : ℝ) 1, ∀ e, (p u e).2 = (a u e.1 (endParam e.2, 0)).2 := by
    intro u hu e
    obtain ⟨t, ht, hte⟩ := (hp u hu).1 e
    rw [← hte]
    exact (hP u hu).2.1 e.1 _ (endParam_mem_bandRect e.2 ht) _ (endParam_mem_bandRect e.2 hmid) rfl
      (endParam_mem e.2)
  have hheightc : ∀ e : Fin m × Bool,
      ContinuousOn (fun u : ℝ => (a u e.1 (endParam e.2, 0)).2) (Icc 0 1) := fun e => by
    refine continuous_snd.comp_continuousOn ?_
    exact (hsm.2 e.1).continuousOn.comp (f := fun u : ℝ => (u, (endParam e.2, (0 : ℝ))))
      (by fun_prop) fun u _ => ⟨mem_univ _, endParam_mem_bandRect e.2 hmid⟩
  -- two ends over one marked point keep their order
  have horder : ∀ u₀ ∈ Icc (0 : ℝ) 1, ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ e e',
      (p u₀ e').1 = (p u₀ e).1 ∧ (p u₀ e').2 < (p u₀ e).2 →
        (p u₁ e').1 = (p u₁ e).1 ∧ (p u₁ e').2 < (p u₁ e).2 := by
    rintro u₀ hu₀ u₁ hu₁ e e' ⟨h1, h2⟩
    have hb : ∀ u ∈ Icc (0 : ℝ) 1, (p u e').1 = (p u e).1 := fun u hu => by
      rw [hbase u hu, hbase u hu, ← hbase u₀ hu₀, ← hbase u₀ hu₀, h1]
    refine ⟨hb u₁ hu₁, ?_⟩
    rw [hheight u₁ hu₁, hheight u₁ hu₁, ← sub_pos]
    refine pos_of_continuousOn_of_ne_zero (f := fun u => (a u e.1 (endParam e.2, 0)).2 -
      (a u e'.1 (endParam e'.2, 0)).2) ((hheightc e).sub (hheightc e')) (fun u hu h3 => ?_)
      hu₀ hu₁ (by rwa [← hheight u₀ hu₀, ← hheight u₀ hu₀, sub_pos])
    rw [← hheight u hu, ← hheight u hu, sub_eq_zero] at h3
    have he := (hp u hu).injective (hP u hu).1 (Prod.ext (hb u hu) h3.symm)
    rw [he] at h2
    exact lt_irrefl _ h2
  have hsign : ∀ e, endSign s (bandSystemSet (c 0) (a 0)) (p 0 e) =
      endSign s (bandSystemSet (c 1) (a 1)) (p 1 e) := by
    intro e
    unfold endSign
    rw [endRank_apply (hP 0 z0).1 (hp 0 z0), endRank_apply (hP 1 z1).1 (hp 1 z1)]
    exact congrArg₂ s (hbase 1 z1 e).symm (congrArg Set.ncard (Set.ext fun e' =>
      ⟨horder 0 z0 1 z1 e e', horder 1 z1 0 z0 e e'⟩))
  rw [h0, h1, (hp 0 z0).joinsOpposite_iff (hP 0 z0).1, (hp 1 z1).joinsOpposite_iff (hP 1 z1).1]
  simp only [hsign]

/-! ### The skein relations -/

section Relations

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] {o : Manifold.Orientation I F}

/-- A trivial framed knot has no end, so the union with it does not join opposite signs. -/
theorem not_joinsOpposite_of_isTrivialUnion (hbd : B ⊆ I.boundary F) (σ : F × ℝ → ZMod 2)
    {L L' : MarkedLink I B} (h : MarkedLink.IsTrivialUnion o L L') :
    ¬JoinsOpposite (Prod.fst ⁻¹' B) σ L'.1 := by
  obtain ⟨φ, hφ, hd, h'⟩ := h
  refine not_joinsOpposite σ (K₁ := φ '' standardAnnulus) (K₂ := L.1)
    (isCompact_standardAnnulus.image hφ.1.continuous).isClosed (isClosed_markedLink L)
    (hd.mono_left (image_mono standardAnnulus_subset_standardBall))
    (h'.subset.trans (union_comm _ _).subset) (disjoint_left.2 ?_) ?_
  · rintro _ ⟨x, -, rfl⟩ hx
    exact disjoint_left.1 hφ.disjoint_boundary (mem_range_self x) (mem_boundary_of_fst_mem (hbd hx))
  · obtain ⟨x, hx⟩ := isConnected_standardAnnulus.nonempty
    exact ⟨φ x, h' ▸ Or.inr (mem_image_of_mem φ hx), mem_image_of_mem φ hx⟩

/-- Joining opposite signs depends only on the signs of the marked points of the set. -/
theorem joinsOpposite_congr {M : Type*} [TopologicalSpace M] {Q X : Set M} {σ σ' : M → ZMod 2}
    (h : ∀ x ∈ Q, σ x = σ' x) : JoinsOpposite Q σ X ↔ JoinsOpposite Q σ' X :=
  and_congr_right fun _ => forall₂_congr fun x hx => forall₂_congr fun x' hx' => by
    rw [h x hx, h x' hx']

/-- **The signs at the ends and the skein relation.**  In a skein triple the link with the crossing
joins opposite signs exactly when one and only one of its two smoothings does. -/
theorem joinsOpposite_iff_xor_of_isSkeinTriple (hbd : B ⊆ I.boundary F) (s : F → ℕ → ZMod 2)
    {Lp L0 Li : MarkedLink I B} (h : MarkedLink.IsSkeinTriple o Lp L0 Li) :
    JoinsOpposite (Prod.fst ⁻¹' B) (endSign s Lp.1) Lp.1 ↔
      Xor (JoinsOpposite (Prod.fst ⁻¹' B) (endSign s L0.1) L0.1)
        (JoinsOpposite (Prod.fst ⁻¹' B) (endSign s Li.1) Li.1) := by
  have hsign : ∀ L : MarkedLink I B, (∀ b ∈ B, L.1 ∩ Prod.fst ⁻¹' {b} = Lp.1 ∩ Prod.fst ⁻¹' {b}) →
      ∀ x ∈ Prod.fst ⁻¹' B, endSign s L.1 x = endSign s Lp.1 x := by
    intro L hL x hx
    refine congrArg (s x.1) (congrArg Set.ncard (Set.ext fun y => ?_))
    have key := Set.ext_iff.1 (hL x.1 hx) y
    exact ⟨fun hy => ⟨(key.1 ⟨hy.1, hy.2.1⟩).1, hy.2⟩, fun hy => ⟨(key.2 ⟨hy.1, hy.2.1⟩).1, hy.2⟩⟩
  rw [joinsOpposite_congr (hsign L0 fun b hb => (h.inter_fst_preimage_eq (hbd hb)).1),
    joinsOpposite_congr (hsign Li fun b hb => (h.inter_fst_preimage_eq (hbd hb)).2)]
  obtain ⟨φ, hφ, ⟨n, m, c, a, hP, hL, hover, hunder⟩, hp, h0, hi, hout0, houti⟩ := h
  obtain ⟨p, hpm⟩ := exists_marksEnds hbd hP
  rw [hL] at hp hout0 houti ⊢
  refine joinsOpposite_iff_xor hP.1 hpm hφ.1.continuous hφ.2.2 (disjoint_left.2 ?_) ?_ hp
    ⟨?_, hout0⟩ ⟨?_, houti⟩ (isMarkedSystem hbd L0) (isMarkedSystem hbd Li)
  · rintro _ ⟨x, -, rfl⟩ hx
    exact disjoint_left.1 hφ.disjoint_boundary (mem_range_self x) (mem_boundary_of_fst_mem (hbd hx))
  · rintro (_ | _)
    exacts [hunder, hover]
  · rw [h0, zeroSmoothing_inter_standardBall, union_comm, neg_neg]
  · rw [hi, inftySmoothing_inter_standardBall]

open Classical in
/-- **The functional of the signs at the ends.**  Let `F` be an oriented surface with a finite set
`B` of marked points on the boundary, and let `s` give signs to the ends of the links of `(F, B)`,
depending on the marked point and on the number of ends below.  Over a ring of characteristic two
at `A = 1`, the skein module of `(F, B)` has a linear functional which is `1` on the class of a link
without closed components whose components all join two ends of different signs, and `0` on the
class of every other link. -/
theorem exists_signFunctional (o : Manifold.Orientation I F) (hB : B.Finite)
    (hbd : B ⊆ I.boundary F) (R : Type*) [CommRing R] [CharP R 2] (s : F → ℕ → ZMod 2) :
    ∃ f : MarkedSkeinModule o B R 1 →ₗ[R] R, ∀ L : MarkedLink I B,
      f (MarkedSkeinModule.mk o R 1 L) =
        if JoinsOpposite (Prod.fst ⁻¹' B) (endSign s L.1) L.1 then 1 else 0 := by
  have h2 : (1 : R) + 1 = 0 := CharTwo.add_self_eq_zero 1
  refine MarkedSkeinModule.exists_lift o R 1
    (fun L => if JoinsOpposite (Prod.fst ⁻¹' B) (endSign s L.1) L.1 then 1 else 0)
    (fun L L' h => by rw [joinsOpposite_iff_of_isotopicB hB hbd s h]) (fun Lp L0 Li h => ?_)
    fun L L' h => ?_
  · rw [joinsOpposite_iff_xor_of_isSkeinTriple hbd s h]
    by_cases h0 : JoinsOpposite (Prod.fst ⁻¹' B) (endSign s L0.1) L0.1 <;>
      by_cases hi : JoinsOpposite (Prod.fst ⁻¹' B) (endSign s Li.1) Li.1 <;> simp [h0, hi, h2]
  · rw [if_neg (not_joinsOpposite_of_isTrivialUnion hbd _ h)]
    simp [h2]

end Relations

/-! ### Two arcs over one marked point do not commute -/

section Arcs

/-- The union of two disjoint closed sets joins opposite signs exactly when both do. -/
theorem joinsOpposite_union {M : Type*} [TopologicalSpace M] {Q X X' : Set M} {σ : M → ZMod 2}
    (hX : IsClosed X) (hX' : IsClosed X') (hd : Disjoint X X') :
    JoinsOpposite Q σ (X ∪ X') ↔ JoinsOpposite Q σ X ∧ JoinsOpposite Q σ X' := by
  have key : ∀ {X X' : Set M}, IsClosed X → IsClosed X' → Disjoint X X' → ∀ {y y' : M}, y ∈ X →
      (Skein.Joined (X ∪ X') y y' ↔ Skein.Joined X y y') := by
    intro X X' hX hX' hd y y' hy
    refine ⟨fun h => ?_, fun h => h.mono subset_union_left⟩
    exact Joined.of_isPreconnected isPreconnected_connectedComponentIn (fun z hz =>
      mem_of_joined hX hX' hd subset_rfl hz hy) (mem_connectedComponentIn (Or.inl hy)) h
  have key' : ∀ {y y' : M}, y ∈ X' → (Skein.Joined (X ∪ X') y y' ↔ Skein.Joined X' y y') :=
    fun hy => by rw [union_comm]; exact key hX' hX hd.symm hy
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun y hy => ?_, fun x hx x' hx' hne hj => ?_⟩, fun y hy => ?_,
      fun x hx x' hx' hne hj => ?_⟩
    · obtain ⟨x, hx, hj⟩ := h1 y (Or.inl hy)
      exact ⟨x, hx, (key hX hX' hd hy).1 hj⟩
    · exact h2 x hx x' hx' hne (hj.mono subset_union_left)
    · obtain ⟨x, hx, hj⟩ := h1 y (Or.inr hy)
      exact ⟨x, hx, (key' hy).1 hj⟩
    · exact h2 x hx x' hx' hne (hj.mono subset_union_right)
  · rintro ⟨⟨h1, h2⟩, h1', h2'⟩
    refine ⟨?_, fun x hx x' hx' hne hj => ?_⟩
    · rintro y (hy | hy)
      · obtain ⟨x, hx, hj⟩ := h1 y hy
        exact ⟨x, hx, hj.mono subset_union_left⟩
      · obtain ⟨x, hx, hj⟩ := h1' y hy
        exact ⟨x, hx, hj.mono subset_union_right⟩
    · rcases hj.mem_left with h | h
      · exact h2 x hx x' hx' hne ((key hX hX' hd h).1 hj)
      · exact h2' x hx x' hx' hne ((key' h).1 hj)

variable [T2Space F]

/-- A connected link of a marked surface with two ends has no other end. -/
theorem eq_or_eq_of_isPreconnected (hbd : B ⊆ I.boundary F) (L : MarkedLink I B)
    (hL : IsPreconnected L.1) {x y z : F × ℝ} (hx : x ∈ L.1) (hy : y ∈ L.1) (hz : z ∈ L.1)
    (hxB : x.1 ∈ B) (hyB : y.1 ∈ B) (hzB : z.1 ∈ B) (hxy : x ≠ y) : z = x ∨ z = y := by
  obtain ⟨n, m, c, a, p, h, hp, e⟩ := isMarkedSystem hbd L
  by_cases hzx : z = x
  · exact Or.inl hzx
  · rw [e] at hL hx hy hz
    exact Or.inr (hp.eq_of_joined_of_joined h hxB hzB hyB hzx hxy.symm
      (Joined.of_isPreconnected hL subset_rfl hx hz) (Joined.of_isPreconnected hL subset_rfl hx hy))

/-- A connected link of a marked surface with two ends joins opposite signs exactly when the two
ends have different signs. -/
theorem joinsOpposite_iff_of_isPreconnected (hbd : B ⊆ I.boundary F) (L : MarkedLink I B)
    (hL : IsPreconnected L.1) {x y : F × ℝ} (hx : x ∈ L.1) (hy : y ∈ L.1) (hxB : x.1 ∈ B)
    (hyB : y.1 ∈ B) (hxy : x ≠ y) (σ : F × ℝ → ZMod 2) :
    JoinsOpposite (Prod.fst ⁻¹' B) σ L.1 ↔ σ x ≠ σ y := by
  constructor
  · exact fun h => h.2 x hxB y hyB hxy (Joined.of_isPreconnected hL subset_rfl hx hy)
  · refine fun h => ⟨fun z hz => ⟨x, hxB, Joined.of_isPreconnected hL subset_rfl hz hx⟩,
      fun z hz z' hz' hne hj => ?_⟩
    rcases eq_or_eq_of_isPreconnected hbd L hL hx hy hj.mem_left hxB hyB hz hxy with rfl | rfl <;>
      rcases eq_or_eq_of_isPreconnected hbd L hL hx hy hj.mem_right hxB hyB hz' hxy with rfl | rfl
    exacts [absurd rfl hne, h, h.symm, absurd rfl hne]

/-- **The signs at the ends of a stack of two arcs over one marked point.**  Let `L₁` join `b₁` to
`b` and `L₂` join `b₂` to `b`.  In the stack the end of `L₂` over `b` lies above the end of `L₁`. -/
theorem joinsOpposite_stack_iff (hbd : B ⊆ I.boundary F) (s : F → ℕ → ZMod 2)
    {L₁ L₂ : MarkedLink I B} (h₁ : IsPreconnected L₁.1) (h₂ : IsPreconnected L₂.1) {b b₁ b₂ : F}
    (hb : b ∈ B) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hne : b₁ ≠ b₂) (hne₁ : b₁ ≠ b) (hne₂ : b₂ ≠ b)
    {z₁ w₁ z₂ w₂ : ℝ} (hz₁ : (b₁, z₁) ∈ L₁.1) (hw₁ : (b, w₁) ∈ L₁.1) (hz₂ : (b₂, z₂) ∈ L₂.1)
    (hw₂ : (b, w₂) ∈ L₂.1) :
    JoinsOpposite (Prod.fst ⁻¹' B) (endSign s (L₁.stack L₂).1) (L₁.stack L₂).1 ↔
      s b₂ 0 ≠ s b 1 ∧ s b₁ 0 ≠ s b 0 := by
  let U : MarkedLink I B := ⟨_, L₂.2.prodMap_id Height.contDiff_up Height.deriv_up_pos⟩
  let D : MarkedLink I B := ⟨_, L₁.2.prodMap_id Height.contDiff_down Height.deriv_down_pos⟩
  have hstack : (L₁.stack L₂).1 = U.1 ∪ D.1 := rfl
  have hU : IsPreconnected U.1 := h₂.image _
    (continuous_id.prodMap Height.contDiff_up.continuous).continuousOn
  have hD : IsPreconnected D.1 := h₁.image _
    (continuous_id.prodMap Height.contDiff_down.continuous).continuousOn
  have u₁ : (b₂, Height.up z₂) ∈ U.1 := ⟨_, hz₂, rfl⟩
  have u₂ : (b, Height.up w₂) ∈ U.1 := ⟨_, hw₂, rfl⟩
  have d₁ : (b₁, Height.down z₁) ∈ D.1 := ⟨_, hz₁, rfl⟩
  have d₂ : (b, Height.down w₁) ∈ D.1 := ⟨_, hw₁, rfl⟩
  have hlt : Height.down w₁ < Height.up w₂ := (Height.down_neg _).trans (Height.up_pos _)
  -- the four ends of the stack
  have hends : ∀ y ∈ (L₁.stack L₂).1, y.1 ∈ B → y = (b₂, Height.up z₂) ∨ y = (b, Height.up w₂) ∨
      y = (b₁, Height.down z₁) ∨ y = (b, Height.down w₁) := by
    rintro y (hy | hy) hyB
    · rcases eq_or_eq_of_isPreconnected hbd U hU u₁ u₂ hy hb₂ hb hyB
        (fun h => hne₂ (congrArg Prod.fst h)) with h | h
      exacts [Or.inl h, Or.inr (Or.inl h)]
    · rcases eq_or_eq_of_isPreconnected hbd D hD d₁ d₂ hy hb₁ hb hyB
        (fun h => hne₁ (congrArg Prod.fst h)) with h | h
      exacts [Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]
  have hrank : ∀ {x : F × ℝ} {P : Set (F × ℝ)}, x.1 ∈ B →
      (∀ y, y ∈ (L₁.stack L₂).1 ∧ y.1 = x.1 ∧ y.2 < x.2 ↔ y ∈ P) →
      endSign s (L₁.stack L₂).1 x = s x.1 P.ncard := fun _ h =>
    congrArg (s _) (congrArg Set.ncard (Set.ext h))
  have e₁ : endSign s (L₁.stack L₂).1 (b₂, Height.up z₂) = s b₂ 0 := by
    rw [hrank (P := ∅) hb₂, ncard_empty]
    rintro y
    refine ⟨?_, False.elim⟩
    rintro ⟨hy, h3, h4⟩
    rcases hends y hy (h3 ▸ hb₂) with rfl | rfl | rfl | rfl
    exacts [lt_irrefl _ h4, hne₂ h3.symm, hne h3, hne₂ h3.symm]
  have e₂ : endSign s (L₁.stack L₂).1 (b, Height.up w₂) = s b 1 := by
    rw [hrank (P := {(b, Height.down w₁)}) hb, ncard_singleton]
    rintro y
    constructor
    · rintro ⟨hy, h3, h4⟩
      rcases hends y hy (h3 ▸ hb) with rfl | rfl | rfl | rfl
      exacts [absurd h3 hne₂, absurd h4 (lt_irrefl _), absurd h3 hne₁, rfl]
    · rintro rfl
      exact ⟨Or.inr d₂, rfl, hlt⟩
  have e₃ : endSign s (L₁.stack L₂).1 (b₁, Height.down z₁) = s b₁ 0 := by
    rw [hrank (P := ∅) hb₁, ncard_empty]
    rintro y
    refine ⟨?_, False.elim⟩
    rintro ⟨hy, h3, h4⟩
    rcases hends y hy (h3 ▸ hb₁) with rfl | rfl | rfl | rfl
    exacts [hne h3.symm, hne₁ h3.symm, lt_irrefl _ h4, hne₁ h3.symm]
  have e₄ : endSign s (L₁.stack L₂).1 (b, Height.down w₁) = s b 0 := by
    rw [hrank (P := ∅) hb, ncard_empty]
    rintro y
    refine ⟨?_, False.elim⟩
    rintro ⟨hy, h3, h4⟩
    rcases hends y hy (h3 ▸ hb) with rfl | rfl | rfl | rfl
    exacts [hne₂ h3, hlt.asymm h4, hne₁ h3, lt_irrefl _ h4]
  rw [hstack, joinsOpposite_union (isClosed_markedLink U) (isClosed_markedLink D)
      (Height.disjoint_image_up_down _ _),
    ← hstack, joinsOpposite_iff_of_isPreconnected hbd U hU u₁ u₂ hb₂ hb
      (fun h => hne₂ (congrArg Prod.fst h)), joinsOpposite_iff_of_isPreconnected hbd D hD d₁ d₂ hb₁
      hb (fun h => hne₁ (congrArg Prod.fst h)), e₁, e₂, e₃, e₄]

/-- **Two arcs over one marked point do not commute in the skein algebra.**  Let `L₁` and `L₂` be
connected links of a marked surface which join two different marked points `b₁` and `b₂` to a
third marked point `b`.  Over a ring of characteristic two at `A = 1` the two products of their
classes are different. -/
theorem mk_mul_mk_ne [FiniteDimensional ℝ E] [IsManifold I ∞ F] (o : Manifold.Orientation I F)
    (hB : B.Finite) (hbd : B ⊆ I.boundary F) (R : Type*) [CommRing R] [CharP R 2]
    {L₁ L₂ : MarkedLink I B} (h₁ : IsPreconnected L₁.1) (h₂ : IsPreconnected L₂.1) {b b₁ b₂ : F}
    (hb : b ∈ B) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hne : b₁ ≠ b₂) (hne₁ : b₁ ≠ b) (hne₂ : b₂ ≠ b)
    {z₁ w₁ z₂ w₂ : ℝ} (hz₁ : (b₁, z₁) ∈ L₁.1) (hw₁ : (b, w₁) ∈ L₁.1) (hz₂ : (b₂, z₂) ∈ L₂.1)
    (hw₂ : (b, w₂) ∈ L₂.1) :
    MarkedSkeinModule.mk o R 1 L₁ * MarkedSkeinModule.mk o R 1 L₂ ≠
      MarkedSkeinModule.mk o R 1 L₂ * MarkedSkeinModule.mk o R 1 L₁ := by
  classical
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (v := 2) (by norm_num)
  obtain ⟨f, hf⟩ := exists_signFunctional o hB hbd R
    fun c r => if c = b₁ then 1 else if c = b₂ then 0 else (r : ZMod 2)
  rw [MarkedSkeinModule.mk_mul_mk, MarkedSkeinModule.mk_mul_mk]
  intro h
  have h' := congrArg f h
  rw [hf, hf, if_pos ((joinsOpposite_stack_iff hbd _ h₁ h₂ hb hb₁ hb₂ hne hne₁ hne₂ hz₁ hw₁ hz₂
      hw₂).2 (by simp [hne.symm, hne₁.symm, hne₂.symm])),
    if_neg (mt (joinsOpposite_stack_iff hbd _ h₂ h₁ hb hb₂ hb₁ hne.symm hne₂ hne₁ hz₂ hw₂ hz₁
      hw₁).1 (by simp [hne₁.symm, hne₂.symm]))] at h'
  exact one_ne_zero h'

end Arcs

/-! ### The semicircular bands of the half-plane -/

open HalfPlaneBand in
/-- The classes of the semicircular bands of scales `1` and `3/2`, which end over the same marked
point `(0, 1)` of the half-plane, do not commute in the skein algebra of the half-plane with three
marked points over a ring of characteristic two at `A = 1`. -/
theorem mk_mul_mk_ne_of_arcBand (o : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2))
    (R : Type*) [CommRing R] [CharP R 2] {z₁ z₂ : ℝ} (L₁ L₂ : MarkedLink (𝓡∂ 2) markedThree)
    (h₁ : L₁.1 = (arcBand 1 fun _ => z₁) '' bandRect)
    (h₂ : L₂.1 = (arcBand (3 / 2) fun _ => z₂) '' bandRect) :
    MarkedSkeinModule.mk o R 1 L₁ * MarkedSkeinModule.mk o R 1 L₂ ≠
      MarkedSkeinModule.mk o R 1 L₂ * MarkedSkeinModule.mk o R 1 L₁ := by
  have hbd : markedThree ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
    rintro _ (rfl | rfl | rfl) <;> exact pt_mem_boundary_iff.2 le_rfl
  have hpt : ∀ {s t : ℝ}, s ≠ t → pt 0 s ≠ pt 0 t := fun h h' => h (pt_eq_iff.1 h').2
  have hmem : ∀ {lam z t s : ℝ} {x : EuclideanHalfSpace 2}, t ∈ Icc (0 : ℝ) 1 →
      s ∈ Icc (-1 : ℝ) 1 → (arcBand lam (fun _ => z) (t, s)).1 = x →
      (x, z) ∈ (arcBand lam fun _ => z) '' bandRect := fun ht hs h =>
    ⟨_, ⟨ht, hs⟩, Prod.ext h rfl⟩
  have t0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have t1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine mk_mul_mk_ne o finite_markedThree hbd R (h₁ ▸ isPreconnected_arcBand one_pos z₁)
    (h₂ ▸ isPreconnected_arcBand (by norm_num) z₂) (b := pt 0 1) (b₁ := pt 0 (-(3 / 4)))
    (b₂ := pt 0 (-(3 / 2))) (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl))
    (hpt (by norm_num)) (hpt (by norm_num)) (hpt (by norm_num))
    (h₁ ▸ hmem t0 (s := -(1 / 2)) ⟨by norm_num, by norm_num⟩ ?_)
    (h₁ ▸ hmem t1 (s := 1 / 2) ⟨by norm_num, by norm_num⟩ (arcBand_one_fst_half _))
    (h₂ ▸ hmem t0 (s := 1 / 2) ⟨by norm_num, by norm_num⟩ ?_)
    (h₂ ▸ hmem t1 (s := -(5 / 6)) ⟨by norm_num, by norm_num⟩ (arcBand_three_halves_fst _))
  · rw [arcBand_zero_fst, rho_neg_half, one_mul]
  · rw [arcBand_zero_fst, rho_half, mul_one]

end Supplements.SkeinClasses
