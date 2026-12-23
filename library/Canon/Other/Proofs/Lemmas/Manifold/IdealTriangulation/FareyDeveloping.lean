import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Parity
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Developing
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FareyCocycle

/-!
# Developing the Farey covering in the disc

The sheets developed from one dart with one parity of boundary turns are straight Farey triangles
which meet only as glued, so on them the developing map is an injective map into the open disc
which sends the ends of lifts to the cusps of the tessellation on the circle.
-/

noncomputable section

open scoped Topology
open Set Filter

namespace Canon.IdealTriangulation

open ModularWord FareyCusp TriangleGluing

variable {S : MarkedSurface} (T : IdealTriangulation S) (d : Fin T.numFaces × Fin 3)

/-- The position on the circle of a cusp of the Farey covering. -/
def fareyPos (c : T.Cusp T.fareyCocycle) : ℂ := circlePoint (T.cuspFarey c)

/-- The sheets over a face developed from the dart `d` with parity `c` of boundary turns. -/
def IsUnfoldedNode (c : ZMod 2) (f : Fin T.numFaces) (a : ModularWord) : Prop :=
  T.gluing.developParity d a = ((f, 0), c)

/-- An unfolded sheet is developed from the dart. -/
lemma IsUnfoldedNode.isNode {T : IdealTriangulation S} {d : Fin T.numFaces × Fin 3} {c : ZMod 2}
    {f : Fin T.numFaces} {a : ModularWord}
    (h : T.IsUnfoldedNode d c f a) : T.IsNode d f a := by
  rw [IsNode, ← fst_developParity, h]

/-- Every developed sheet has a parity. -/
lemma exists_isUnfoldedNode {f : Fin T.numFaces} {a : ModularWord} (h : T.IsNode d f a) :
    ∃ c, T.IsUnfoldedNode d c f a :=
  ⟨(T.gluing.developParity d a).2, Prod.ext (by rw [fst_developParity]; exact h) rfl⟩

open Fin.NatCast in
/-- An unfolded sheet at its `k`-th side develops the dart of that side. -/
lemma IsUnfoldedNode.developParity_side {T : IdealTriangulation S}
    {d : Fin T.numFaces × Fin 3} {c : ZMod 2} {f : Fin T.numFaces} {a : ModularWord}
    (h : T.IsUnfoldedNode d c f a) (k : Fin 3) :
    T.gluing.developParity d (a * rotGen ^ (k : ℕ)) = ((f, k), c) := by
  rw [T.gluing.developParity_mul_rotGen_pow d a (k : ℕ) h]
  simp

/-- The position of a point on a side has area zero with the ends of the side, and a mean of the
areas of the ends with any other two points. -/
lemma area_devAffine (A B : ℂ) (f : Fin T.numFaces) (a : ModularWord)
    (z : EuclideanSpace ℝ (Fin 2)) :
    area A B (devAffine T.fareyPos f a z) =
      stdTriangleCoord 0 z * area A B (circlePoint (corner a 0)) +
        stdTriangleCoord 1 z * area A B (circlePoint (corner a 1)) +
        stdTriangleCoord 2 z * area A B (circlePoint (corner a 2)) := by
  rw [← area_combination A B _ _ _ (sum_stdTriangleCoord z)]
  simp [devAffine, cornerPos, fareyPos, Complex.real_smul]

/-- A straight Farey triangle is not degenerate. -/
lemma injective_devAffine (f : Fin T.numFaces) (a : ModularWord) :
    Function.Injective (devAffine T.fareyPos f a) := by
  intro z y h
  have h0 := area_pos_iff.2 (sbtw_corner a)
  set A := circlePoint (corner a 0)
  set B := circlePoint (corner a 1)
  set C := circlePoint (corner a 2)
  have hz : ∀ z, area A B (devAffine T.fareyPos f a z) = stdTriangleCoord 2 z * area A B C ∧
      area B C (devAffine T.fareyPos f a z) = stdTriangleCoord 0 z * area A B C := by
    intro z
    constructor <;> rw [T.area_devAffine] <;>
      simp only [area, A, B, C, map_sub, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.conj_re, Complex.conj_im] <;> ring
  have e₂ : stdTriangleCoord 2 z = stdTriangleCoord 2 y :=
    mul_right_cancel₀ h0.ne' ((hz z).1.symm.trans ((congrArg (area A B) h).trans (hz y).1))
  have e₀ : stdTriangleCoord 0 z = stdTriangleCoord 0 y :=
    mul_right_cancel₀ h0.ne' ((hz z).2.symm.trans ((congrArg (area B C) h).trans (hz y).2))
  have := sum_stdTriangleCoord z
  have := sum_stdTriangleCoord y
  refine eq_of_stdTriangleCoord_eq fun j => ?_
  fin_cases j
  exacts [e₀, (by linarith : stdTriangleCoord 1 z = stdTriangleCoord 1 y), e₂]

/-- A turn vanishes only on a repeated cusp. -/
lemma eq_or_eq_of_turn_eq_zero {s t x : FareyCusp} (hst : s ≠ t) (h : turn s t x = 0) :
    x = s ∨ x = t := by
  simp only [turn, mul_eq_zero, det_eq_zero_iff] at h
  rcases h with (h | h) | h
  exacts [absurd h hst, .inr h.symm, .inl h]

/-- A straight Farey edge misses the open straight Farey triangles. -/
lemma devAffine_ne_of_mem_side (f g : Fin T.numFaces) (a b : ModularWord)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ stdTriangleInterior) (l : Fin 3)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ stdTriangleSide l) :
    devAffine T.fareyPos f a z ≠ devAffine T.fareyPos g b y := by
  intro h
  have hst : IsEdge (corner b l) (corner b (l + 1)) :=
    isEdge_corner b ((show ∀ j : Fin 3, j ≠ j + 1 by decide) l)
  set s := corner b l
  set t := corner b (l + 1)
  have hzero : area (circlePoint s) (circlePoint t) (devAffine T.fareyPos g b y) = 0 := by
    rw [← sidePath_image] at hy
    obtain ⟨r, -, rfl⟩ := hy
    rw [devAffine_sidePath]
    simp only [cornerPos, fareyPos, cuspFarey_cuspMk, s, t, Complex.real_smul, area, map_sub,
      Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [← h, T.area_devAffine] at hzero
  have hp := mem_stdTriangleInterior_iff_coord.1 hz
  set q : Fin 3 → ℝ := fun j => area (circlePoint s) (circlePoint t) (circlePoint (corner a j))
  have hall : (∀ j, q j ≤ 0) ∨ ∀ j, 0 ≤ q j := by
    by_cases hneg : ∃ i, turn s t (corner a i) < 0
    · obtain ⟨i, hi⟩ := hneg
      exact .inl fun j => area_nonpos_iff.2
        (exists_side_le (fun i j => isEdge_corner a) hst i hi j)
    · push Not at hneg
      refine .inr fun j => ?_
      show 0 ≤ area _ _ _
      rw [area_circlePoint]
      refine div_nonneg (mul_nonneg (by norm_num) (by exact_mod_cast hneg j)) ?_
      exact mul_nonneg (mul_nonneg (normSq_pos _).le (normSq_pos _).le) (normSq_pos _).le
  have hz0 : ∀ j, q j = 0 := by
    intro j
    have := hp 0; have := hp 1; have := hp 2
    rcases hall with ha | ha <;> have := ha 0 <;> have := ha 1 <;> have := ha 2 <;>
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> nlinarith
  have hmem : ∀ j, corner a j = s ∨ corner a j = t := fun j => by
    refine eq_or_eq_of_turn_eq_zero hst.ne ?_
    have := hz0 j
    simp only [q, area_circlePoint, div_eq_zero_iff] at this
    rcases this with h' | h'
    · exact_mod_cast (mul_eq_zero.1 h').resolve_left (by norm_num)
    · exact absurd h' (mul_pos (mul_pos (normSq_pos _) (normSq_pos _)) (normSq_pos _)).ne'
  have h01 := (isEdge_corner a (show (0 : Fin 3) ≠ 1 by decide)).ne
  have h02 := (isEdge_corner a (show (0 : Fin 3) ≠ 2 by decide)).ne
  have h12 := (isEdge_corner a (show (1 : Fin 3) ≠ 2 by decide)).ne
  rcases hmem 0 with e₀ | e₀ <;> rcases hmem 1 with e₁ | e₁ <;> rcases hmem 2 with e₂ | e₂ <;>
    first
      | exact h01 (e₀.trans e₁.symm)
      | exact h02 (e₀.trans e₂.symm)
      | exact h12 (e₁.trans e₂.symm)

/-- The sides of two straight Farey triangles meet only in one edge. -/
lemma side_words_eq_of_meet (f g : Fin T.numFaces) (a b : ModularWord) {k l : Fin 3}
    {z y : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ stdTriangleSide k) (hy : y ∈ stdTriangleSide l)
    (h : devAffine T.fareyPos f a z = devAffine T.fareyPos g b y) :
    b * rotGen ^ (l : ℕ) = a * rotGen ^ (k : ℕ) ∨
      b * rotGen ^ (l : ℕ) = a * rotGen ^ (k : ℕ) * flipGen := by
  have hne : ∀ j : Fin 3, j + 1 ≠ j := by decide
  have hst : IsEdge (corner a k) (corner a (k + 1)) := isEdge_corner a (hne k).symm
  have huv : IsEdge (corner b l) (corner b (l + 1)) := isEdge_corner b (hne l).symm
  set s := corner a k with hs
  set t := corner a (k + 1) with ht
  set u := corner b l with hu
  set v := corner b (l + 1) with hv
  have key : area (circlePoint s) (circlePoint t) (devAffine T.fareyPos f a z) = 0 := by
    rw [← sidePath_image] at hz
    obtain ⟨r, -, rfl⟩ := hz
    rw [devAffine_sidePath]
    simp only [cornerPos, fareyPos, cuspFarey_cuspMk, s, t, Complex.real_smul, area, map_sub,
      Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [h] at key
  rw [← sidePath_image] at hy
  obtain ⟨r, hr, rfl⟩ := hy
  rw [devAffine_sidePath, cornerPos, cornerPos, fareyPos, fareyPos, cuspFarey_cuspMk,
    cuspFarey_cuspMk, ← hu, ← hv] at key
  have hlin : area (circlePoint s) (circlePoint t)
      ((1 - r) • circlePoint u + r • circlePoint v) =
      (1 - r) * area (circlePoint s) (circlePoint t) (circlePoint u) +
        r * area (circlePoint s) (circlePoint t) (circlePoint v) := by
    simp only [Complex.real_smul, area, map_sub, Complex.mul_im, Complex.mul_re, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hlin, area_circlePoint, area_circlePoint] at key
  have hsame : 0 ≤ turn s t u * turn s t v := by
    have := hst.not_crosses huv
    rw [crosses_iff_turn, ← turn_cyclic s u t, ← turn_cyclic s v t, turn_reverse s t u,
      turn_reverse s t v, neg_mul_neg, not_lt] at this
    exact this
  have hn : ∀ x, 0 < normSq s * normSq t * normSq x := fun x =>
    mul_pos (mul_pos (normSq_pos _) (normSq_pos _)) (normSq_pos _)
  have hzero : turn s t u = 0 ∧ turn s t v = 0 := by
    set α : ℝ := (1 - r) * 4 / (normSq s * normSq t * normSq u) with hα
    set β : ℝ := r * 4 / (normSq s * normSq t * normSq v) with hβ
    have hαp : 0 < α := div_pos (mul_pos (sub_pos.2 hr.2) (by norm_num)) (hn u)
    have hβp : 0 < β := div_pos (mul_pos hr.1 (by norm_num)) (hn v)
    have hlin' : α * (turn s t u : ℝ) + β * (turn s t v : ℝ) = 0 := by
      rw [hα, hβ]
      linear_combination key
    have hsame' : (0 : ℝ) ≤ (turn s t u : ℝ) * (turn s t v : ℝ) := by exact_mod_cast hsame
    have hu0 : (turn s t u : ℝ) = 0 := by
      by_contra hne'
      have hsq : 0 < α * ((turn s t u : ℝ) * (turn s t u : ℝ)) :=
        mul_pos hαp (mul_self_pos.2 hne')
      have : 0 ≤ β * ((turn s t u : ℝ) * (turn s t v : ℝ)) := mul_nonneg hβp.le hsame'
      have : α * ((turn s t u : ℝ) * turn s t u) + β * ((turn s t u : ℝ) * turn s t v) = 0 := by
        linear_combination (turn s t u : ℝ) * hlin'
      linarith
    rw [hu0, mul_zero, zero_add] at hlin'
    exact ⟨by exact_mod_cast hu0,
      by exact_mod_cast (mul_eq_zero.1 hlin').resolve_left hβp.ne'⟩
  have hu' := eq_or_eq_of_turn_eq_zero hst.ne hzero.1
  have hv' := eq_or_eq_of_turn_eq_zero hst.ne hzero.2
  rcases hu' with hus | hut <;> rcases hv' with hvs | hvt
  · exact absurd (hus.trans hvs.symm) huv.ne
  · refine .inl (eq_of_smul_eq ?_ ?_)
    · exact hus
    · rw [← corner_succ, ← corner_succ]
      exact hvt
  · refine .inr (eq_of_smul_eq ?_ ?_)
    · rw [mul_smul (a * rotGen ^ (k : ℕ)) flipGen, flipGen_smul_infty, ← corner_succ]
      exact hut
    · rw [mul_smul (a * rotGen ^ (k : ℕ)) flipGen, flipGen_smul_zero, ← corner_succ]
      exact hvs
  · exact absurd (hut.trans hvt.symm) huv.ne

open Fin.NatCast in
/-- The unfolded sheets of one parity form a straight tiling. -/
theorem isStraightTiling_fareyPos (c : ZMod 2) :
    IsStraightTiling T.fareyPos (T.IsUnfoldedNode d c) where
  norm_pos _ := norm_circlePoint _
  cross f g k l a b hside hw hN := by
    rcases eq_or_ne (f, k) (g, l) with hp | hp
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hp
      simp only [fareyCocycle_apply] at hw
      exact mul_right_cancel hw ▸ hN
    · have hturn := T.crossingWord_eq (p := (f, k)) (q := (g, l)) hp hside hw
      have hopp : T.gluing.oppDart (f, k) = (g, l) :=
        T.gluing.oppDart_eq hside.symm (Ne.symm hp)
      have hbl : T.gluing.developParity d (b * rotGen ^ (l : ℕ)) = ((g, l), c) := by
        rw [hturn, developParity_mul_flipGen, hN.developParity_side k]
        simp only [hopp, if_neg hp.symm, add_zero]
      show T.gluing.developParity d b = ((g, 0), c)
      have hb : b = b * rotGen ^ (l : ℕ) * rotGen ^ (3 - (l : ℕ)) := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega), rotGen_pow_three, mul_one]
      rw [hb, T.gluing.developParity_mul_rotGen_pow d _ _ hbl]
      congr 2
      fin_cases l <;> rfl
  affine_injOn f a _ := (T.injective_devAffine f a).injOn
  triangle_disjoint f g a b hNa hNb z hz y hy h := by
    have hmem : ∀ (f : Fin T.numFaces) a z, z ∈ stdTriangleInterior →
        devAffine T.fareyPos f a z ∈ openTriangle (corner a 0) (corner a 1) (corner a 2) := by
      intro f a z hz
      have hp := mem_stdTriangleInterior_iff_coord.1 hz
      simpa [devAffine, cornerPos, fareyPos, Complex.real_smul] using
        mem_openTriangle (sbtw_corner a) (hp 0) (hp 1) (hp 2) (sum_stdTriangleCoord z)
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, b = a * rotGen ^ (k : ℕ) := by
      by_contra! hne
      exact disjoint_left.1 (disjoint_openTriangle hne) (hmem f a z hz) (h ▸ hmem g b y hy)
    have hg : ((g, (0 : Fin 3)), c) = ((f, k), c) :=
      hNb.symm.trans (hk ▸ hNa.developParity_side k)
    simp only [Prod.mk.injEq] at hg
    obtain ⟨⟨rfl, rfl⟩, -⟩ := hg
    simpa using hk.symm
  triangle_side f g a b _ _ z hz l y hy := T.devAffine_ne_of_mem_side f g a b hz l hy
  side_meet f g k l a b hNa hNb z hz y hy h := by
    have hbl := hNb.developParity_side l
    rcases T.side_words_eq_of_meet f g a b hz hy h with e | e
    · rw [e, hNa.developParity_side k] at hbl
      simp only [Prod.mk.injEq, and_true] at hbl
      obtain ⟨rfl, rfl⟩ := hbl
      obtain rfl : b = a := mul_right_cancel e
      exact ⟨rfl, rfl⟩
    · rw [e, developParity_mul_flipGen, hNa.developParity_side k] at hbl
      simp only [Prod.mk.injEq] at hbl
      obtain ⟨hopp, hpar⟩ := hbl
      have hne : (f, k) ≠ (g, l) := by
        intro he
        rw [if_pos (hopp.trans he.symm)] at hpar
        simp at hpar
      have hside : T.side f k = T.side g l := by
        have := T.gluing.side_oppDart (f, k)
        rw [hopp] at this
        exact this.symm
      refine ⟨hside, ?_⟩
      simp only [fareyCocycle_apply, crossingWord, ← mul_assoc, e]
      have hs : flipGen * flipGen = 1 := flipGen_mul_self
      have hp : T.primaryDart (T.side f k) = (f, k) ∨ T.primaryDart (T.side f k) = (g, l) :=
        (T.gluing.eq_or_oppDart_eq (p := (f, k)) (T.side_primaryDart _)).imp id
          fun h' => h'.trans hopp
      rcases hp with hp | hp
      · rw [if_pos hp.symm, if_neg (by rw [← hside, hp]; exact hne.symm), mul_one,
          mul_assoc, hs, mul_one]
      · rw [if_neg (by rw [hp]; exact hne), if_pos (by rw [← hside, hp]), mul_one]

variable [TopologicalSpace ModularWord] [DiscreteTopology ModularWord]

/-- At an end of a lift of an arc in the Farey covering the developing map tends to the cusp on
the circle. -/
lemma tendsto_devMap_fareyPos {X : Type*} {γ : X → S.carrier}
    {G : X → T.CrossingSpace T.fareyCocycle} {c : T.Cusp T.fareyCocycle} {l : Filter X}
    {v : S.carrier} {e₀ : ℝ} (hv : v ∈ S.marked)
    (hγ : Tendsto γ l (𝓝 v)) (hp : ∀ᶠ s in l, (T.crossingProj T.fareyCocycle (G s)).1 = γ s)
    (hc : ∀ᶠ s in l, T.HasCusp T.fareyCocycle (G s) c) :
    Tendsto (fun s => devMap T.fareyPos e₀ (G s)) l (𝓝 (circlePoint (T.cuspFarey c))) :=
  tendsto_devMap_end hv hγ hp hc fun _ => norm_circlePoint _

end Canon.IdealTriangulation

end
