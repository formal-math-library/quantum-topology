/-
Every code of a plane diagram is a code of the diagram of an even tangle, so it is planar.
-/
import Canon.Lemmas.Tangle.BendFamily
import Canon.Lemmas.Tangle.CodeChain
import Canon.Lemmas.Tangle.PresentsPlanar
import Canon.Lemmas.Tangle.ProductClass

/-!
# Codes of plane diagrams with evenly many end points on each face

A code does not see the sizes of the box of its tangle, the places of the end points on their
lines, nor the angles at which the arcs leave the faces.  So a code with `a` bottom and `b` top
end points of the plane diagram of any tangle is a code of the diagram of a tangle of height `1`
whose end points are the integer places `1, …, a` of the bottom line and `1, …, b` of the top
line and whose arcs are vertical near their end points.  For `a = 2 n` and `b = 2 m` this tangle
is an even tangle, so the code is planar.

## Main results

* `TangleB.RawPD.Presents.exists_integer_ends`: the end points moved to integer places.
* `TangleB.RawPD.Presents.exists_isEvenTangle`: a code with evenly many end points on each face
  is a code of an even tangle.
* `TangleB.RawPD.Presents.isPlanar`: such a code is planar.
-/

open Set
open scoped ContDiff

namespace TangleB

variable {k l a b : ℕ}

/-- An increasing diffeomorphism of the line fixes `0`, carries given increasing places strictly
between `0` and `w` to `1, 2, …` and carries `w` to a given larger number. -/
theorem exists_isIncrDiffeo_places {x : Fin a → ℝ} (hx : StrictMono x) {w W : ℝ} (hw : 0 < w)
    (hpos : ∀ i, 0 < x i ∧ x i < w) (hW : (a : ℝ) < W) :
    ∃ f : ℝ → ℝ, IsIncrDiffeo f ∧ f 0 = 0 ∧ f w = W ∧ ∀ i, f (x i) = (i : ℕ) + 1 := by
  have hW0 : 0 < W := (Nat.cast_nonneg a).trans_lt hW
  have hys : ∀ i : Fin a, (0 : ℝ) < (i : ℕ) + 1 ∧ ((i : ℕ) : ℝ) + 1 < W := by
    intro i
    have h1 : ((i : ℕ) : ℝ) + 1 ≤ (a : ℝ) := by
      exact_mod_cast i.isLt
    exact ⟨by positivity, h1.trans_lt hW⟩
  have hpair : ∀ (y : Fin a → ℝ) (V : ℝ), StrictMono y → 0 < V → (∀ i, 0 < y i ∧ y i < V) →
      ((0 : ℝ) :: (List.ofFn y ++ [V])).Pairwise (· < ·) := by
    intro y V hy hV hyV
    rw [List.pairwise_cons, List.pairwise_append]
    refine ⟨fun t ht => ?_, List.pairwise_ofFn.2 fun i j hij => hy hij,
      List.pairwise_singleton _ _, fun t ht v hv => ?_⟩
    · rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ht
        exact (hyV i).1
      · rw [List.mem_singleton.1 ht]
        exact hV
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ht
      rw [List.mem_singleton.1 hv]
      exact (hyV i).2
  obtain ⟨f, hf, hf0, hfm⟩ := exists_isIncrDiffeo_map_eq (List.ofFn x ++ [w])
    (List.ofFn (fun i : Fin a => ((i : ℕ) : ℝ) + 1) ++ [W]) 0 (by simp)
    (hpair x w hx hw hpos)
    (hpair _ W (fun i j hij => by
      have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
      linarith) hW0 hys)
  rw [List.map_append] at hfm
  obtain ⟨e1, e2⟩ := List.append_inj hfm (by simp)
  rw [List.map_ofFn, List.ofFn_inj] at e1
  exact ⟨f, hf, hf0 0 le_rfl, by simpa using e2, fun i => congrFun e1 i⟩

/-- Tangles that are isotopic with fixed end points have the same end points. -/
theorem FixedEndIsotopic.range_endPoint_eq {T T' : TangleB k l} (h : T.FixedEndIsotopic T') :
    range T.endPoint = range T'.endPoint := by
  obtain ⟨F, hF, hE, h0, h1⟩ := h
  have hends : (F 0).endPoint = (F 1).endPoint := by
    funext e
    obtain ⟨i, s⟩ := e
    cases s
    · exact ((hE 1 i).1).symm
    · exact ((hE 1 i).2).symm
  rw [range_endPoint_congr h0.height_eq h0.carrier_eq, hends,
    range_endPoint_congr h1.height_eq h1.carrier_eq]

namespace RawPD

/-- **End points at integer places.**  A code of the plane diagram of a tangle is a code of the
diagram of a tangle of height `1` whose end points are the first integer places of the two
lines. -/
theorem Presents.exists_integer_ends {T : TangleB k l} {P : RawPD a b} {o : P.Orientation}
    (hP : P.Presents o T) :
    ∃ T' : TangleB k l, P.Presents o T' ∧ T'.height = 1 ∧ range T'.endPoint =
      (fun i : ℕ => ((i : ℝ), (0 : ℝ), (0 : ℝ))) '' Icc 1 a ∪
        (fun i : ℕ => ((i : ℝ), (0 : ℝ), (1 : ℝ))) '' Icc 1 b := by
  obtain ⟨hT, comp, par, hM⟩ := id hP
  obtain ⟨-, -, -, -, -, -, h7, h8, h9, h10, h11, h12, -, -⟩ := hM
  have hbot : ∀ i : Fin a, ∃ e, T.curve (comp (Sum.inr (Sum.inl i))) (par (Sum.inr (Sum.inl i))) =
      T.endPoint e ∧ (T.endPoint e).2.2 = 0 := by
    intro i
    obtain ⟨e, e1, e2, -, e4⟩ := h7 i
    exact ⟨e, by rw [e1, e2]; rfl, e4⟩
  have htop : ∀ i : Fin b, ∃ e, T.curve (comp (Sum.inr (Sum.inr i))) (par (Sum.inr (Sum.inr i))) =
      T.endPoint e ∧ (T.endPoint e).2.2 = T.height := by
    intro i
    obtain ⟨e, e1, e2, -, e4⟩ := h10 i
    exact ⟨e, by rw [e1, e2]; rfl, e4⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (a + b + 1 : ℕ) := ⟨_, rfl⟩
  have hW0 : 0 < W := by
    rw [hW]
    exact_mod_cast Nat.succ_pos _
  have haW : (a : ℝ) < W := by
    rw [hW]
    exact_mod_cast (by omega : a < a + b + 1)
  have hbW : (b : ℝ) < W := by
    rw [hW]
    exact_mod_cast (by omega : b < a + b + 1)
  -- the diffeomorphisms of the two lines
  obtain ⟨f₀, hf₀, hf₀0, hf₀w, hf₀x⟩ := exists_isIncrDiffeo_places h8 T.width_pos (fun i => by
    obtain ⟨e, he, -⟩ := hbot i
    rw [he]
    exact ⟨(T.endPoint_mem_endLines e).1, (T.endPoint_mem_endLines e).2.1⟩) haW
  obtain ⟨f₁, hf₁, hf₁0, hf₁w, hf₁x⟩ := exists_isIncrDiffeo_places h11 T.width_pos (fun i => by
    obtain ⟨e, he, -⟩ := htop i
    rw [he]
    exact ⟨(T.endPoint_mem_endLines e).1, (T.endPoint_mem_endLines e).2.1⟩) hbW
  -- the map of the plane
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ × ℝ → ℝ × ℝ, ψ = fun p =>
      ((1 - p.2 / T.height) * f₀ p.1 + p.2 / T.height * f₁ p.1, p.2 / T.height) := ⟨_, rfl⟩
  have hh := T.height_pos
  have hψc : ContDiff ℝ ∞ ψ := by
    rw [hψ]
    have hq : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 / T.height := contDiff_snd.div_const _
    exact (((contDiff_const.sub hq).mul (hf₀.1.comp contDiff_fst)).add
      (hq.mul (hf₁.1.comp contDiff_fst))).prodMk hq
  have hunit : ∀ z ∈ Icc 0 T.height, z / T.height ∈ Icc (0 : ℝ) 1 := fun z hz =>
    ⟨div_nonneg hz.1 hh.le, (div_le_one hh).2 hz.2⟩
  have hmono : ∀ z ∈ Icc 0 T.height, StrictMono fun x => (ψ (x, z)).1 := by
    intro z hz x x' hxx'
    obtain ⟨hq0, hq1⟩ := hunit z hz
    rw [hψ]
    show (1 - z / T.height) * f₀ x + z / T.height * f₁ x <
      (1 - z / T.height) * f₀ x' + z / T.height * f₁ x'
    have d0 := hf₀.strictMono hxx'
    have d1 := hf₁.strictMono hxx'
    rcases eq_or_lt_of_le hq0 with h0 | h0
    · rw [← h0]
      linarith
    · have := mul_le_mul_of_nonneg_left d0.le (sub_nonneg.2 hq1)
      have := mul_lt_mul_of_pos_left d1 h0
      linarith
  have hz2 : ∀ x z, (ψ (x, z)).2 = z / T.height := fun x z => by rw [hψ]
  have hinj : InjOn ψ (Icc 0 T.width ×ˢ Icc 0 T.height) := by
    rintro ⟨x, z⟩ ⟨-, hz⟩ ⟨x', z'⟩ ⟨-, -⟩ e
    have e2 := congrArg Prod.snd e
    rw [hz2, hz2, div_left_inj' hh.ne'] at e2
    subst e2
    exact Prod.ext ((hmono z hz).injective (congrArg Prod.fst e)) rfl
  have hdet : ∀ p ∈ Icc 0 T.width ×ˢ Icc 0 T.height,
      0 < det2 (fderiv ℝ ψ p (1, 0)) (fderiv ℝ ψ p (0, 1)) := by
    rintro ⟨x, z⟩ ⟨-, hz⟩
    obtain ⟨hq0, hq1⟩ := hunit z hz
    have hd : ∀ {f : ℝ → ℝ}, IsIncrDiffeo f → HasFDerivAt (fun p : ℝ × ℝ => f p.1)
        (deriv f x • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, z) := fun {f} hf =>
      (hf.hasDerivAt x).comp_hasFDerivAt (f := Prod.fst) (x, z)
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hq : HasFDerivAt (fun p : ℝ × ℝ => p.2 / T.height)
        (T.height⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, z) := by
      simp only [div_eq_mul_inv]
      exact hasFDerivAt_snd.mul_const T.height⁻¹
    have h := (((hq.const_sub 1).mul (hd hf₀)).add (hq.mul (hd hf₁))).prodMk hq
    have he : fderiv ℝ ψ (x, z) = _ := (show HasFDerivAt ψ _ (x, z) by rw [hψ]; exact h).fderiv
    rw [he]
    simp only [det2, ContinuousLinearMap.prod_apply, add_apply, smul_apply, neg_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    have p0 := hf₀.deriv_pos x
    have p1 := hf₁.deriv_pos x
    have hmix : 0 < (1 - z / T.height) * deriv f₀ x + z / T.height * deriv f₁ x := by
      rcases eq_or_lt_of_le hq0 with h0 | h0
      · rw [← h0]
        linarith
      · have := mul_nonneg (sub_nonneg.2 hq1) p0.le
        have := mul_pos h0 p1
        linarith
    have := mul_pos hmix (inv_pos.2 hh)
    linarith
  have hopen : ∀ p ∈ Ioo 0 T.width ×ˢ Ioo 0 T.height, ψ p ∈ Ioo 0 W ×ˢ Ioo (0 : ℝ) 1 := by
    rintro ⟨x, z⟩ ⟨hx, hz⟩
    have hm := hmono z ⟨hz.1.le, hz.2.le⟩
    have e0 : (ψ (0, z)).1 = 0 := by
      simp [hψ, hf₀0, hf₁0]
    have ew : (ψ (T.width, z)).1 = W := by
      simp only [hψ, hf₀w, hf₁w]
      ring
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have := hm hx.1
      dsimp only at this
      rwa [e0] at this
    · have := hm hx.2
      dsimp only at this
      rwa [ew] at this
    · rw [hz2]
      exact ⟨div_pos hz.1 hh, (div_lt_one hh).2 hz.2⟩
  have hψ0 : ∀ x, ψ (x, 0) = (f₀ x, 0) := fun x => by simp [hψ]
  have hψ1 : ∀ x, ψ (x, T.height) = (f₁ x, 1) := fun x => by simp [hψ, hh.ne']
  have hend : ∀ x ∈ Ioo 0 T.width, ∀ z, z = 0 ∨ z = T.height →
      (ψ (x, z)).1 ∈ Ioo 0 W ∧ ((ψ (x, z)).2 = 0 ∨ (ψ (x, z)).2 = 1) := by
    intro x hx z hz
    rcases hz with rfl | rfl
    · rw [hψ0]
      exact ⟨⟨hf₀0 ▸ hf₀.strictMono hx.1, hf₀w ▸ hf₀.strictMono hx.2⟩, Or.inl rfl⟩
    · rw [hψ1]
      exact ⟨⟨hf₁0 ▸ hf₁.strictMono hx.1, hf₁w ▸ hf₁.strictMono hx.2⟩, Or.inr rfl⟩
  -- the moved tangle
  obtain ⟨T', hT', hT'h⟩ : ∃ T' : TangleB k l, (∀ i t, T'.arc i t = TangleB.planeMove ψ (T.arc i t)) ∧
      T'.height = 1 ∧ ∀ j t, T'.circle j t = TangleB.planeMove ψ (T.circle j t) :=
    ⟨T.planarImage ψ W 1 hW0 one_pos hψc hinj (fun p hp => (hdet p hp).ne') hopen hend,
      fun _ _ => rfl, rfl, fun _ _ => rfl⟩
  obtain ⟨hT'h, hT'c⟩ := hT'h
  have hbox : ∀ q ∈ proj '' T.carrier, q ∈ Icc 0 T.width ×ˢ Icc 0 T.height := by
    rintro _ ⟨p, hp, rfl⟩
    rcases hp with hp | hp
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
      exact proj_mem_of_mem_closedBox (T.arc_mem_closedBox i ht)
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
      exact proj_mem_of_mem_closedBox (T.circle_mem_closedBox j t)
  have hmove : T.IsPlaneMove T' ψ :=
    ⟨fun i t _ => hT' i t, hT'c, hinj.mono hbox,
      fun p hp => ⟨_, ((hψc.differentiable (by simp)) p).hasFDerivAt, hdet p (hbox p hp)⟩⟩
  have hendPoint : ∀ e, T'.endPoint e = TangleB.planeMove ψ (T.endPoint e) := fun e => hT' e.1 _
  have hb0 : ∀ e, (T.endPoint e).2.2 = 0 → T'.endPoint e = (f₀ (T.endPoint e).1, 0, 0) := by
    intro e he
    have hp : proj (T.endPoint e) = ((T.endPoint e).1, 0) := Prod.ext rfl he
    rw [hendPoint, TangleB.planeMove, hp, hψ0, (T.endPoint_mem_endLines e).2.2.1]
  have hb1 : ∀ e, (T.endPoint e).2.2 = T.height → T'.endPoint e = (f₁ (T.endPoint e).1, 0, 1) := by
    intro e he
    have hp : proj (T.endPoint e) = ((T.endPoint e).1, T.height) := Prod.ext rfl he
    rw [hendPoint, TangleB.planeMove, hp, hψ1, (T.endPoint_mem_endLines e).2.2.1]
  refine ⟨T', hP.planeMove_refl hmove ?_, hT'h, ?_⟩
  · intro comp' par' hM'
    have hq : ∀ d, T'.curve (comp' d) (par' d) = TangleB.planeMove ψ (T.curve (comp' d) (par' d)) :=
      fun d => hmove.curve_eq (comp' d) (fun _ _ => hM'.2.1 d)
    obtain ⟨-, -, -, -, -, -, g7, g8, -, g10, g11, -, -, -⟩ := hM'
    have hq0 : ∀ i : Fin a, T'.curve (comp' (Sum.inr (Sum.inl i))) (par' (Sum.inr (Sum.inl i))) =
        (f₀ (T.curve (comp' (Sum.inr (Sum.inl i))) (par' (Sum.inr (Sum.inl i)))).1, 0, 0) := by
      intro i
      obtain ⟨e, e1, e2, -, e4⟩ := g7 i
      have he : T.curve (comp' (Sum.inr (Sum.inl i))) (par' (Sum.inr (Sum.inl i))) =
          T.endPoint e := by
        rw [e1, e2]; rfl
      rw [hq, he, ← hendPoint, hb0 e e4]
    have hq1 : ∀ i : Fin b, T'.curve (comp' (Sum.inr (Sum.inr i))) (par' (Sum.inr (Sum.inr i))) =
        (f₁ (T.curve (comp' (Sum.inr (Sum.inr i))) (par' (Sum.inr (Sum.inr i)))).1, 0, 1) := by
      intro i
      obtain ⟨e, e1, e2, -, e4⟩ := g10 i
      have he : T.curve (comp' (Sum.inr (Sum.inr i))) (par' (Sum.inr (Sum.inr i))) =
          T.endPoint e := by
        rw [e1, e2]; rfl
      rw [hq, he, ← hendPoint, hb1 e e4]
    refine ⟨fun i => by rw [hq0], fun i j hij => ?_, fun i => by rw [hq1, hT'h],
      fun i j hij => ?_⟩
    · simp only [hq0]
      exact hf₀.strictMono (g8 hij)
    · simp only [hq1]
      exact hf₁.strictMono (g11 hij)
  · ext q
    constructor
    · rintro ⟨e, rfl⟩
      rcases (T.endPoint_mem_endLines e).2.2.2 with he | he
      · obtain ⟨i, hi⟩ := h9 e he
        refine Or.inl ⟨(i : ℕ) + 1, ⟨Nat.succ_pos _, i.isLt⟩, ?_⟩
        rw [hb0 e he, ← hi, hf₀x]
        push_cast
        rfl
      · obtain ⟨i, hi⟩ := h12 e he
        refine Or.inr ⟨(i : ℕ) + 1, ⟨Nat.succ_pos _, i.isLt⟩, ?_⟩
        rw [hb1 e he, ← hi, hf₁x]
        push_cast
        rfl
    · rintro (⟨i, ⟨hi1, hi2⟩, rfl⟩ | ⟨i, ⟨hi1, hi2⟩, rfl⟩)
      · obtain ⟨e, he, hez⟩ := hbot ⟨i - 1, by omega⟩
        refine ⟨e, ?_⟩
        rw [hb0 e hez, ← he, hf₀x]
        simp [Nat.cast_sub hi1]
      · obtain ⟨e, he, hez⟩ := htop ⟨i - 1, by omega⟩
        refine ⟨e, ?_⟩
        rw [hb1 e hez, ← he, hf₁x]
        simp [Nat.cast_sub hi1]

/-- **A code with evenly many end points on each face is a code of an even tangle.** -/
theorem Presents.exists_isEvenTangle {m n : ℕ} {T : TangleB k l} {P : RawPD (2 * n) (2 * m)}
    {o : P.Orientation} (hP : P.Presents o T) :
    ∃ T' : TangleB k l, P.Presents o T' ∧ T'.IsEvenTangle m n := by
  obtain ⟨T₁, hP₁, hh, hr⟩ := hP.exists_integer_ends
  obtain ⟨T₂, hj, hv⟩ := hP₁.1.exists_genericJoined_hasVerticalEnds
  refine ⟨T₂, hP₁.of_genericJoined hj, ?_, ?_, hv⟩
  · rw [← hj.fixedEndIsotopic.height_eq, hh]
  · rw [← hj.fixedEndIsotopic.range_endPoint_eq, hr]

/-- **The code of a plane diagram is planar.**  A raw code with `2 n` bottom and `2 m` top end
points of the plane diagram of any tangle satisfies Euler's formula for the diagram drawn on the
sphere. -/
theorem Presents.isPlanar {m n : ℕ} {T : TangleB k l} {P : RawPD (2 * n) (2 * m)}
    {o : P.Orientation} (hP : P.Presents o T) : P.IsPlanar := by
  have hcard := hP.card_ends
  have hk : k = n + m := by
    have h1 := (card_ends_eq_length_words T).1
    have h2 := (card_ends_eq_length_words T).2
    have h3 := T.length_topWord_add_length_botWord
    omega
  subst hk
  obtain ⟨T', hP', hT'⟩ := hP.exists_isEvenTangle
  exact hP'.isPlanar_of_isEvenTangle hT'

end RawPD

end TangleB
