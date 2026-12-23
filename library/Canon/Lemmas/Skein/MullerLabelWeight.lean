/-
A representation of the skein algebra of a marked surface with finitely many marked points, at
`q = -1` in characteristic three, in which arcs between differently labelled points are units.
-/
import Canon.Lemmas.Skein.EdgeClass.SideCurve
import Canon.Lemmas.Skein.EndGaugeSkein
import Canon.Lemmas.Skein.LabelWeight
import Canon.Lemmas.Skein.MullerAlgebra
import Canon.Lemmas.Skein.TangleEnds
import Canon.Lemmas.Skein.TangleStack
import Canon.Skein.TangleMonoid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Separation.Connected

/-!
# The label representation of the skein algebra of a marked surface

Let `(S, X)` be a marked surface with finitely many marked points, `R` a commutative ring with
`3 = 0` and `q = -1`.  Give every point of `S` a label in `R` and rank the marked points.  The
ends of a tangle are then ordered, first by the rank of the marked point under them and then by
their height, and the *label weight* of the tangle is the label weight of the system of its
components with ends.  It is unchanged by isotopy and by a trivial loop, it is `0` for a tangle
with a trivial arc, and it adds up to `0` on a skein triple.

The label weight of a stack is the product of the two label weights and a sign.  The sign is a
bimultiplicative function of the end parities of the two layers, which say for each point the
parity of the number of ends over it.  So the operators `f ↦ (s ↦ w ± f (s + p))` on the
functions of a parity, with the label weight `w` and the end parity `p`, give a representation of
the skein algebra.  In it the class of an arc between two points whose labels differ by a unit
is invertible.

## Main definitions and statements

* `Skein.EndGauge.ofRank`: the gauge of a ranking of the marked points.
* `Skein.StatedTangle.labelWeight`, `Skein.StatedTangle.endParity`: the label weight and the end
  parity of a tangle.
* `Skein.StatedTangle.labelWeight_stack`, `Skein.StatedTangle.endParity_stack`: their values on
  a stack.
* `Skein.MullerSkein.exists_algHom_isUnit_arc`: the representation.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {R : Type*} [CommRing R]

/-! ### The gauge of a ranking -/

/-- The gauged height of rank `k` and height `t` is below that of rank `l` and height `u` exactly
when the rank is lower, or the rank is the same and the height is lower. -/
theorem rankHeight_lt_iff (k l : ℕ) (t u : ℝ) :
    4 * (k : ℝ) + Real.arctan t < 4 * (l : ℝ) + Real.arctan u ↔ k < l ∨ k = l ∧ t < u := by
  have ht := Real.arctan_lt_pi_div_two t
  have ht' := Real.neg_pi_div_two_lt_arctan t
  have hu := Real.arctan_lt_pi_div_two u
  have hu' := Real.neg_pi_div_two_lt_arctan u
  have hpi := Real.pi_le_four
  rcases lt_trichotomy k l with h | h | h
  · have h1 : (k : ℝ) + 1 ≤ l := by exact_mod_cast h
    exact iff_of_true (by linarith) (Or.inl h)
  · subst h
    rw [add_lt_add_iff_left, Real.arctan_strictMono.lt_iff_lt]
    simp
  · have h1 : (l : ℝ) + 1 ≤ k := by exact_mod_cast h
    refine iff_of_false (by linarith) ?_
    omega

/-- The *gauge of a ranking* of finitely many points: the gauged height is ordered first by the
rank and then by the height, and all signs are `1`. -/
def EndGauge.ofRank [T2Space S] (hX : X.Finite) (r : S → ℕ) (hr : InjOn r X) : EndGauge X where
  height p := 4 * (r p.1 : ℝ) + Real.arctan p.2
  sign _ := 1
  continuousOn_height := by
    have hd := hX.isDiscrete.to_subtype
    have h1 : ContinuousOn (fun y : S => 4 * (r y : ℝ)) X :=
      continuousOn_iff_continuous_domRestrict.2 continuous_of_discreteTopology
    exact (h1.comp continuousOn_fst fun p hp => hp.1).add
      (Real.continuous_arctan.comp continuous_snd).continuousOn
  height_lt_iff p hp p' hp' hcc t u := by
    obtain rfl := eq_of_connectedComponentIn_eq_of_finite hX hp hp' hcc
    rw [rankHeight_lt_iff]
    simp
  height_ne p hp p' hp' hcc t u he := by
    refine hcc (congrArg (connectedComponentIn X) (hr hp hp' ?_))
    have h1 := rankHeight_lt_iff (r p) (r p') t u
    have h2 := rankHeight_lt_iff (r p') (r p) u t
    have h3 : ¬(r p < r p') := fun h => (h1.2 (Or.inl h)).ne he
    have h4 : ¬(r p' < r p) := fun h => (h2.2 (Or.inl h)).ne he.symm
    omega
  sign_eq _ _ _ _ _ := rfl

/-! ### The label weight and the end parity of a system of rectangles -/

/-- The label weight of a system of rectangles: that of the gauged heights of its ends and the
labels of the points under them. -/
def EndGauge.paramLabelWeight (G : EndGauge X) (x : S → R) {m : ℕ}
    (a : Fin m → ℝ × ℝ → S × ℝ) : R :=
  EndWeight.labelWeight m (G.endHeight a) fun e => x (a e.1 (endParam e.2, 0)).1

open Classical in
/-- The parity of the number of ends of a system of rectangles over a point. -/
def bandEndParity {m : ℕ} (a : Fin m → ℝ × ℝ → S × ℝ) (p : S) : ZMod 2 :=
  ∑ e : Fin m × Bool, if (a e.1 (endParam e.2, 0)).1 = p then 1 else 0

section Param

variable {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}

/-- A system of arcs whose ends correspond to those of a tangle, with the same order of the
gauged heights, the same labels and, but for one at most, the same arcs, has the label weight of
the tangle. -/
theorem IsTangleParam.paramLabelWeight_eq (h3 : (3 : R) = 0) (h' : IsTangleParam I X c' a')
    (G : EndGauge X) (x : S → R) (g : Fin m × Bool ≃ Fin m' × Bool)
    (hmid : ∀ e, a e.1 (endParam e.2, 0) ∈ endSegment a' (g e)) (s : Equiv.Perm (Fin m × Bool))
    (hg : ∀ i j : Fin m, i ≠ j → (g (s (i, false))).1 = (g (s (i, true))).1 ∨
      (g (s (j, false))).1 = (g (s (j, true))).1) :
    EndWeight.labelWeight m (G.endHeight a ∘ s)
        ((fun e => x (a e.1 (endParam e.2, 0)).1) ∘ s) =
      G.paramLabelWeight x a' := by
  rw [EndGauge.paramLabelWeight, ← EndWeight.labelWeight_comp_equiv h3 _ _ (s.trans g) hg]
  have hx : (fun e => x (a e.1 (endParam e.2, 0)).1) ∘ s =
      (fun e => x (a' e.1 (endParam e.2, 0)).1) ∘ (s.trans g) := funext fun e => by
    simp only [Function.comp_apply, Equiv.trans_apply]
    rw [h'.fst_eq_of_mem_endSegment (hmid (s e))]
  rw [hx]
  refine EndWeight.labelWeight_congr_order h3 _ fun e e' => ?_
  by_cases hee : e = e'
  · subst hee
    simp
  · exact h'.gauge_lt_iff G (fun hgg => hee ((s.trans g).injective hgg)) (hmid (s e)) (hmid (s e'))

/-- Two systems of rectangles with corresponding ends have the same end parity. -/
theorem IsTangleParam.bandEndParity_eq (h' : IsTangleParam I X c' a')
    (g : Fin m × Bool ≃ Fin m' × Bool)
    (hmid : ∀ e, a e.1 (endParam e.2, 0) ∈ endSegment a' (g e)) :
    bandEndParity a = bandEndParity a' := by
  funext p
  refine Fintype.sum_equiv g _ _ fun e => ?_
  rw [h'.fst_eq_of_mem_endSegment (hmid e)]

/-- Tangles with the same ends have the same end parity; if every rectangle of the first, but at
most one, is contained in the second, they also have the same label weight. -/
theorem IsTangleParam.labelData_eq [T2Space S] (h : IsTangleParam I X c a)
    (h' : IsTangleParam I X c' a')
    (hE : bandSystemSet c a ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) =
      bandSystemSet c' a' ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) :
    bandEndParity a = bandEndParity a' ∧
      ∀ (G : EndGauge X) (x : S → R), (3 : R) = 0 →
        (∃ j₁ : Option (Fin m), ∀ j : Fin m, some j ≠ j₁ →
          a j '' bandRect ⊆ bandSystemSet c' a') →
        G.paramLabelWeight x a = G.paramLabelWeight x a' := by
  obtain ⟨g, hg⟩ := h.exists_endEquiv h' hE
  have hmid : ∀ e, a e.1 (endParam e.2, 0) ∈ endSegment a' (g e) := fun e =>
    hg e ▸ endMid_mem a e
  refine ⟨h'.bandEndParity_eq g hmid, fun G x h3 ⟨j₁, hj₁⟩ => ?_⟩
  refine h'.paramLabelWeight_eq h3 G x g hmid 1 fun i j hij => ?_
  have key : ∀ k : Fin m, some k ≠ j₁ → (g (k, false)).1 = (g (k, true)).1 := by
    intro k hk
    exact (h'.joined_endSegment_iff (hmid (k, false)) (hmid (k, true))).1
      (Joined.of_isPreconnected (h.isPreconnected_strip k le_rfl le_rfl) (hj₁ k hk)
        ⟨_, endParam_mem_bandRect false ⟨by norm_num, by norm_num⟩, rfl⟩
        ⟨_, endParam_mem_bandRect true ⟨by norm_num, by norm_num⟩, rfl⟩)
  by_cases hi : some i = j₁
  · exact Or.inr (key j fun hj => hij (Option.some_injective _ (hi.trans hj.symm)))
  · exact Or.inl (key i hi)

/-- Joining the ends of two rectangles in another way. -/
theorem IsTangleParam.paramLabelWeight_swap_eq [T2Space S] (h3 : (3 : R) = 0)
    (h : IsTangleParam I X c a) (h' : IsTangleParam I X c' a') (G : EndGauge X) (x : S → R)
    (hE : bandSystemSet c a ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) =
      bandSystemSet c' a' ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ))
    {j j' : Fin m} (hjj : j ≠ j') (β : Bool)
    (hsub : ∀ k : Fin m, k ≠ j → k ≠ j' → a k '' bandRect ⊆ bandSystemSet c' a')
    (hJ : Joined (bandSystemSet c' a') (a j (endParam false, 0)) (a j' (endParam β, 0))) :
    EndWeight.labelWeight m (G.endHeight a ∘ Equiv.swap (j, true) (j', β))
        ((fun e => x (a e.1 (endParam e.2, 0)).1) ∘ Equiv.swap (j, true) (j', β)) =
      G.paramLabelWeight x a' := by
  obtain ⟨g, hg⟩ := h.exists_endEquiv h' hE
  have hmid : ∀ e, a e.1 (endParam e.2, 0) ∈ endSegment a' (g e) := fun e =>
    hg e ▸ endMid_mem a e
  refine h'.paramLabelWeight_eq h3 G x g hmid _ fun i i' hii' => ?_
  have key : ∀ k : Fin m, k ≠ j' → (g (Equiv.swap (j, true) (j', β) (k, false))).1 =
      (g (Equiv.swap (j, true) (j', β) (k, true))).1 := by
    intro k hk'
    by_cases hk : k = j
    · subst hk
      rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hjj]), Equiv.swap_apply_left]
      exact (h'.joined_endSegment_iff (hmid (k, false)) (hmid (j', β))).1 hJ
    · rw [Equiv.swap_apply_of_ne_of_ne (by simp [hk]) (by simp [hk']),
        Equiv.swap_apply_of_ne_of_ne (by simp [hk]) (by simp [hk'])]
      exact (h'.joined_endSegment_iff (hmid (k, false)) (hmid (k, true))).1
        (Joined.of_isPreconnected (h.isPreconnected_strip k le_rfl le_rfl) (hsub k hk hk')
          ⟨_, endParam_mem_bandRect false ⟨by norm_num, by norm_num⟩, rfl⟩
          ⟨_, endParam_mem_bandRect true ⟨by norm_num, by norm_num⟩, rfl⟩)
  by_cases hi : i = j'
  · exact Or.inr (key i' fun hi' => hii' (hi.trans hi'.symm))
  · exact Or.inl (key i hi)

end Param

/-! ### The label weight and the end parity of a tangle -/

/-- The label weight of a tangle, for a gauge of the ends and labels of the points. -/
def StatedTangle.labelWeight (G : EndGauge X) (x : S → R) (T : StatedTangle I X Unit) : R :=
  G.paramLabelWeight x T.2.choose_spec.choose_spec.choose_spec.choose

/-- The end parity of a tangle. -/
def StatedTangle.endParity (T : StatedTangle I X Unit) : S → ZMod 2 :=
  bandEndParity T.2.choose_spec.choose_spec.choose_spec.choose

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- The end parity of a tangle is that of the rectangles of every parametrisation. -/
theorem StatedTangle.endParity_eq [T2Space S] (T : StatedTangle I X Unit)
    (h : IsTangleParam I X c a) (hB : T.1.1 = bandSystemSet c a) :
    T.endParity = bandEndParity a := by
  obtain ⟨h₀, hB₀, -⟩ := T.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  exact (h₀.labelData_eq (R := ℤ) h (hB₀ ▸ hB ▸ rfl)).1

/-- The label weight of a tangle is that of the rectangles of every parametrisation. -/
theorem StatedTangle.labelWeight_eq [T2Space S] (h3 : (3 : R) = 0) (G : EndGauge X) (x : S → R)
    (T : StatedTangle I X Unit) (h : IsTangleParam I X c a) (hB : T.1.1 = bandSystemSet c a) :
    T.labelWeight G x = G.paramLabelWeight x a := by
  obtain ⟨h₀, hB₀, -⟩ := T.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  refine (h₀.labelData_eq h (hB₀ ▸ hB ▸ rfl)).2 G x h3 ⟨none, fun j _ y hy => ?_⟩
  have h1 : y ∈ T.1.1 := (Set.ext_iff.1 hB₀ y).2 (Or.inr (mem_iUnion.2 ⟨j, hy⟩))
  exact (Set.ext_iff.1 hB y).1 h1

/-- A tangle without rectangles has label weight `1` and end parity `0`. -/
theorem StatedTangle.labelData_empty [T2Space S] (h3 : (3 : R) = 0) (G : EndGauge X)
    (x : S → R) :
    (StatedTangle.empty I X Unit).labelWeight G x = 1 ∧
      (StatedTangle.empty I X Unit).endParity = 0 := by
  obtain ⟨n, m, c, a, σ, h, hB, -⟩ := (StatedTangle.empty I X Unit).2
  obtain rfl : m = 0 := by
    by_contra hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hmem : a 0 (endParam false, 0) ∈ bandSystemSet c a :=
      Or.inr (mem_iUnion.2 ⟨0, _, endParam_mem_bandRect false ⟨by norm_num, by norm_num⟩, rfl⟩)
    rw [← hB] at hmem
    exact hmem
  rw [StatedTangle.labelWeight_eq h3 G x _ h hB, StatedTangle.endParity_eq _ h hB]
  refine ⟨?_, funext fun p => ?_⟩
  · simp [EndGauge.paramLabelWeight, EndWeight.labelWeight, EndWeight.vsign]
  · simp [bandEndParity]

variable [T2Space S]

/-- The label weight and the end parity are invariant under isotopy. -/
theorem StatedTangle.IsotopicB.labelData_eq (h3 : (3 : R) = 0) (hX : X.Finite) (G : EndGauge X)
    (x : S → R) {T T' : StatedTangle I X Unit} (h : T.IsotopicB T') :
    T.labelWeight G x = T'.labelWeight G x ∧ T.endParity = T'.endParity := by
  obtain ⟨n, m, c, a, σ, hsm, hpar, hT, hT'⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [T.labelWeight_eq h3 G x (hpar 0 h0) (congrArg Prod.fst hT),
    T'.labelWeight_eq h3 G x (hpar 1 h1) (congrArg Prod.fst hT'),
    T.endParity_eq (hpar 0 h0) (congrArg Prod.fst hT),
    T'.endParity_eq (hpar 1 h1) (congrArg Prod.fst hT')]
  have hmid : ∀ e : Fin m × Bool,
      ContinuousOn (fun u : ℝ => a u e.1 (endParam e.2, 0)) (Icc 0 1) := by
    intro e
    exact (hsm.2 e.1).continuousOn.comp (f := fun u : ℝ => (u, (endParam e.2, (0 : ℝ))))
      (by fun_prop) fun u _ => ⟨mem_univ _, endParam_mem_bandRect e.2 ⟨by norm_num, by norm_num⟩⟩
  have hfix : ∀ e : Fin m × Bool,
      (a 0 e.1 (endParam e.2, 0)).1 = (a 1 e.1 (endParam e.2, 0)).1 := by
    intro e
    have hpre : IsPreconnected ((fun u : ℝ => (a u e.1 (endParam e.2, 0)).1) '' Icc 0 1) :=
      isPreconnected_Icc.image _ (continuous_fst.comp_continuousOn (hmid e))
    have hsub : (fun u : ℝ => (a u e.1 (endParam e.2, 0)).1) '' Icc 0 1 ⊆ X := by
      rintro _ ⟨u, hu, rfl⟩
      exact (hpar u hu).end_mem e
    exact eq_of_connectedComponentIn_eq_of_finite hX ((hpar 0 h0).end_mem e) ((hpar 1 h1).end_mem e)
      (connectedComponentIn_eq (hpre.subset_connectedComponentIn (mem_image_of_mem _ h0) hsub
        (mem_image_of_mem _ h1)))
  refine ⟨?_, funext fun p => Finset.sum_congr rfl fun e _ => by rw [hfix e]⟩
  rw [EndGauge.paramLabelWeight, EndGauge.paramLabelWeight]
  simp only [hfix]
  refine EndWeight.labelWeight_congr_order h3 _ fun e e' => ?_
  by_cases hee : e = e'
  · subst hee
    simp
  have hcont : ∀ e : Fin m × Bool,
      ContinuousOn (fun u : ℝ => G.endHeight (a u) e) (Icc 0 1) := fun e =>
    G.continuousOn_height.comp (hmid e) fun u hu => ⟨(hpar u hu).end_mem e, mem_univ _⟩
  have hne : ∀ u ∈ Icc (0 : ℝ) 1, G.endHeight (a u) e' - G.endHeight (a u) e ≠ 0 :=
    fun u hu h0' => (hpar u hu).gauge_ne G hee (endMid_mem (a u) e) (endMid_mem (a u) e')
      (sub_eq_zero.1 h0').symm
  have hc := (hcont e').sub (hcont e)
  rw [← sub_pos, ← sub_pos (b := G.endHeight (a 1) e)]
  exact ⟨pos_of_continuousOn_of_ne_zero hc hne h0 h1, pos_of_continuousOn_of_ne_zero hc hne h1 h0⟩

/-- Tangles with the same ends have the same end parity. -/
theorem StatedTangle.endParity_congr {T T' : StatedTangle I X Unit} (he : T.1.2 = T'.1.2) :
    T.endParity = T'.endParity := by
  obtain ⟨n, m, c, a, σ, h, hB, -⟩ := T.2
  obtain ⟨n', m', c', a', σ', h', hB', -⟩ := T'.2
  rw [T.endParity_eq h hB, T'.endParity_eq h' hB']
  refine (h.labelData_eq (R := ℤ) h' ?_).1
  rw [← hB, ← hB', ← T.ends_eq_inter_boundary, ← T'.ends_eq_inter_boundary, he]

/-- Tangles with the same ends, such that every component with ends of the first but at most one
is contained in the second, have the same label weight. -/
theorem StatedTangle.labelWeight_eq_of_subset (h3 : (3 : R) = 0) (G : EndGauge X) (x : S → R)
    {T T' : StatedTangle I X Unit} (he : T.1.2 = T'.1.2) (h : IsTangleParam I X c a)
    (hB : T.1.1 = bandSystemSet c a)
    (hsub : ∃ j₁ : Option (Fin m), ∀ j : Fin m, some j ≠ j₁ → a j '' bandRect ⊆ T'.1.1) :
    T.labelWeight G x = T'.labelWeight G x := by
  obtain ⟨n', m', c', a', σ', h', hB', -⟩ := T'.2
  rw [T.labelWeight_eq h3 G x h hB, T'.labelWeight_eq h3 G x h' hB']
  refine (h.labelData_eq h' ?_).2 G x h3 ?_
  · rw [← hB, ← hB', ← T.ends_eq_inter_boundary, ← T'.ends_eq_inter_boundary, he]
  · rw [← hB']
    exact hsub

/-- A trivial arc kills the label weight. -/
theorem StatedTangle.IsContractibleArcUnion.labelWeight_eq_zero (h3 : (3 : R) = 0)
    (hX : X.Finite) (G : EndGauge X) (x : S → R) {T T' : StatedTangle I X Unit}
    (h : T.IsContractibleArcUnion T') : T'.labelWeight G x = 0 := by
  obtain ⟨n, m, c, a, σ, j, D, hca, hT', -, hD, htop, hside, -, -⟩ := h
  rw [T'.labelWeight_eq h3 G x hca (congrArg Prod.fst hT'), EndGauge.paramLabelWeight,
    EndWeight.labelWeight]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hpre := isPreconnected_Icc.image (fun t : ℝ => (D (t, 0)).1)
    (continuous_fst.comp_continuousOn
      (hD.comp (f := fun t : ℝ => (t, (0 : ℝ))) (by fun_prop) fun t ht => ⟨ht, h0⟩))
  have hsub : (fun t : ℝ => (D (t, 0)).1) '' Icc 0 1 ⊆ X := by
    rintro _ ⟨t, ht, rfl⟩
    exact (htop t ht).2
  have heq : (D (0, 0)).1 = (D (1, 0)).1 :=
    eq_of_connectedComponentIn_eq_of_finite hX (hsub (mem_image_of_mem _ h0))
      (hsub (mem_image_of_mem _ h1)) (connectedComponentIn_eq
        (hpre.subset_connectedComponentIn (mem_image_of_mem _ h0) hsub (mem_image_of_mem _ h1)))
  rw [(hside 0 h0).1, (hside 0 h0).2] at heq
  rw [Finset.prod_eq_zero (Finset.mem_univ j)
    (show x (a j (endParam false, 0)).1 - x (a j (endParam true, 0)).1 = 0 by
      simp [endParam, heq]), zero_mul]

section Skein

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S]

/-- A trivial loop keeps the label weight. -/
theorem StatedTangle.IsTrivialLoopUnion.labelWeight_eq (h3 : (3 : R) = 0) (G : EndGauge X)
    (x : S → R) {o : Manifold.Orientation I S} {T T' : StatedTangle I X Unit}
    (h : T.IsTrivialLoopUnion o T') : T'.labelWeight G x = T.labelWeight G x := by
  obtain ⟨φ, -, -, hB, he⟩ := h
  obtain ⟨n, m, c, a, σ, hpar, hB0, he0⟩ := T.2
  refine (StatedTangle.labelWeight_eq_of_subset h3 G x he.symm hpar hB0
    ⟨none, fun j _ y hy => ?_⟩).symm
  rw [hB, hB0]
  exact Or.inl (Or.inr (mem_iUnion.2 ⟨j, hy⟩))

/-- The label weights of a skein triple add up to zero. -/
theorem StatedTangle.IsSkeinTriple.labelWeight_add_add (h3 : (3 : R) = 0) (G : EndGauge X)
    (x : S → R) {o : Manifold.Orientation I S} {Tp T0 Ti : StatedTangle I X Unit}
    (h : StatedTangle.IsSkeinTriple o Tp T0 Ti) :
    Tp.labelWeight G x + T0.labelWeight G x + Ti.labelWeight G x = 0 := by
  have ⟨_, _, _, _, _, _, _, _, he0, hei⟩ := h
  obtain ⟨n, m, c, a, hpar, hB, ⟨j₁, hj₁⟩ | ⟨j, j', β, hjj, hsub, hJ⟩⟩ :=
    h.exists_param_joined_subset
  · rw [← StatedTangle.labelWeight_eq_of_subset h3 G x he0 hpar hB
        ⟨j₁, fun k hk => (hj₁ k hk).1⟩,
      ← StatedTangle.labelWeight_eq_of_subset h3 G x hei hpar hB
        ⟨j₁, fun k hk => (hj₁ k hk).2⟩]
    linear_combination Tp.labelWeight G x * h3
  · obtain ⟨n0, m0, c0, a0, σ0, h0, hB0, -⟩ := T0.2
    obtain ⟨ni, mi, ci, ai, σi, hi, hBi, -⟩ := Ti.2
    rw [Tp.labelWeight_eq h3 G x hpar hB, T0.labelWeight_eq h3 G x h0 hB0,
      Ti.labelWeight_eq h3 G x hi hBi]
    have hE0 : bandSystemSet c a ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) =
        bandSystemSet c0 a0 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
      rw [← hB, ← hB0, ← Tp.ends_eq_inter_boundary, ← T0.ends_eq_inter_boundary, he0]
    have hEi : bandSystemSet c a ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) =
        bandSystemSet ci ai ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
      rw [← hB, ← hBi, ← Tp.ends_eq_inter_boundary, ← Ti.ends_eq_inter_boundary, hei]
    have k0 := hpar.paramLabelWeight_swap_eq h3 h0 G x hE0 hjj β
      (fun k hk hk' => hB0 ▸ (hsub k hk hk').1) (hB0 ▸ by simpa using (hJ false).1)
    have ki := hpar.paramLabelWeight_swap_eq h3 hi G x hEi hjj (!β)
      (fun k hk hk' => hBi ▸ (hsub k hk hk').2) (hBi ▸ by simpa using (hJ false).2)
    have key := EndWeight.labelWeight_add_swap_add_swap h3 (G.endHeight a)
      (fun e => x (a e.1 (endParam e.2, 0)).1) hjj false β
    rw [Bool.not_false, k0, ki] at key
    exact key

end Skein

/-! ### The sign of a stack -/

/-- The sign of a parity. -/
def paritySign (R : Type*) [CommRing R] (z : ZMod 2) : R :=
  if z = 0 then 1 else -1

/-- The sign of a sum of parities is the product of the signs. -/
theorem paritySign_add (z z' : ZMod 2) :
    paritySign R (z + z') = paritySign R z * paritySign R z' := by
  have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hz z with rfl | rfl <;> rcases hz z' with rfl | rfl <;>
    simp [paritySign, show (1 : ZMod 2) + 1 = 0 from rfl]

/-- The form of the end parities of two layers for a ranking `r` of the points of `s`: the parity
of the number of pairs of an end of the upper and an end of the lower layer, the second not
ranked above the first. -/
def stackForm (s : Finset S) (r : S → ℕ) (u v : S → ZMod 2) : ZMod 2 :=
  ∑ p ∈ s, ∑ p' ∈ s, if r p' ≤ r p then u p * v p' else 0

omit [TopologicalSpace S] [ChartedSpace H S] [T2Space S] in
/-- The form of the layers is additive in the first parity. -/
theorem stackForm_add_left (s : Finset S) (r : S → ℕ) (u u' v : S → ZMod 2) :
    stackForm s r (u + u') v = stackForm s r u v + stackForm s r u' v := by
  simp only [stackForm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
  split_ifs <;> simp [add_mul]

omit [TopologicalSpace S] [ChartedSpace H S] [T2Space S] in
/-- The form of the layers is additive in the second parity. -/
theorem stackForm_add_right (s : Finset S) (r : S → ℕ) (u v v' : S → ZMod 2) :
    stackForm s r u (v + v') = stackForm s r u v + stackForm s r u v' := by
  simp only [stackForm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
  split_ifs <;> simp [mul_add]

omit [T2Space S] in
/-- The parametrisation of a stack: the two layers side by side. -/
theorem StatedTangle.exists_param_stack {T₁ T₂ : StatedTangle I X Unit} {n₁ m₁ n₂ m₂ : ℕ}
    {c₁ : Fin n₁ → ℝ × ℝ → S × ℝ} {a₁ : Fin m₁ → ℝ × ℝ → S × ℝ}
    {c₂ : Fin n₂ → ℝ × ℝ → S × ℝ} {a₂ : Fin m₂ → ℝ × ℝ → S × ℝ}
    (h₁ : IsTangleParam I X c₁ a₁) (hB₁ : T₁.1.1 = bandSystemSet c₁ a₁)
    (h₂ : IsTangleParam I X c₂ a₂) (hB₂ : T₂.1.1 = bandSystemSet c₂ a₂) :
    ∃ c : Fin (n₁ + n₂) → ℝ × ℝ → S × ℝ, IsTangleParam I X c (Fin.append (fun j => Prod.map (id : S → S) Height.up ∘ a₁ j)
        (fun j => Prod.map (id : S → S) Height.down ∘ a₂ j)) ∧
      (T₁.stack T₂).1.1 = bandSystemSet c
        (Fin.append (fun j => Prod.map (id : S → S) Height.up ∘ a₁ j)
          (fun j => Prod.map (id : S → S) Height.down ∘ a₂ j)) := by
  refine ⟨_, TangleStack.isTangleParam_layers h₁ h₂ Height.contDiff_up Height.deriv_up_pos
    Height.contDiff_down Height.deriv_down_pos fun p _ q _ => Height.up_ne_down p.2 q.2, ?_⟩
  rw [TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp,
    TangleStack.bandSystemSet_comp, ← hB₁, ← hB₂]
  rfl

/-- The end parity of a stack is the sum of those of the layers. -/
theorem StatedTangle.endParity_stack (T₁ T₂ : StatedTangle I X Unit) :
    (T₁.stack T₂).endParity = T₁.endParity + T₂.endParity := by
  obtain ⟨n₁, m₁, c₁, a₁, σ₁, h₁, hB₁, -⟩ := T₁.2
  obtain ⟨n₂, m₂, c₂, a₂, σ₂, h₂, hB₂, -⟩ := T₂.2
  obtain ⟨c, h, hB⟩ := StatedTangle.exists_param_stack h₁ hB₁ h₂ hB₂
  rw [StatedTangle.endParity_eq _ h hB, T₁.endParity_eq h₁ hB₁, T₂.endParity_eq h₂ hB₂]
  funext p
  simp only [bandEndParity, Pi.add_apply, Fintype.sum_prod_type, Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  · rw [Fin.append_left]
    rfl
  · rw [Fin.append_right]
    rfl

/-- **The label weight of a stack**: the product of those of the layers and of the sign of the
form of their end parities. -/
theorem StatedTangle.labelWeight_stack (h3 : (3 : R) = 0) (hX : X.Finite) (r : S → ℕ)
    (hr : InjOn r X) (x : S → R) (T₁ T₂ : StatedTangle I X Unit) :
    (T₁.stack T₂).labelWeight (EndGauge.ofRank hX r hr) x =
      T₁.labelWeight (EndGauge.ofRank hX r hr) x * T₂.labelWeight (EndGauge.ofRank hX r hr) x *
        paritySign R (stackForm hX.toFinset r T₁.endParity T₂.endParity) := by
  classical
  obtain ⟨n₁, m₁, c₁, a₁, σ₁, h₁, hB₁, -⟩ := T₁.2
  obtain ⟨n₂, m₂, c₂, a₂, σ₂, h₂, hB₂, -⟩ := T₂.2
  obtain ⟨c, h, hB⟩ := StatedTangle.exists_param_stack h₁ hB₁ h₂ hB₂
  set G := EndGauge.ofRank hX r hr with hG
  rw [StatedTangle.labelWeight_eq h3 G x _ h hB, T₁.labelWeight_eq h3 G x h₁ hB₁,
    T₂.labelWeight_eq h3 G x h₂ hB₂, T₁.endParity_eq h₁ hB₁, T₂.endParity_eq h₂ hB₂]
  simp only [EndGauge.paramLabelWeight, EndWeight.labelWeight_append]
  have hsame : ∀ {k : ℕ} (b : Fin k → ℝ × ℝ → S × ℝ) (f : ℝ → ℝ), StrictMono f →
      ∀ (y : Fin k × Bool → R),
      EndWeight.labelWeight k (fun e => G.height (Prod.map (id : S → S) f
        (b e.1 (endParam e.2, 0)))) y = EndWeight.labelWeight k (G.endHeight b) y := by
    intro k b f hf y
    refine EndWeight.labelWeight_congr_order h3 y fun e e' => ?_
    simp only [hG, EndGauge.ofRank, EndGauge.endHeight, rankHeight_lt_iff, Prod.map_fst,
      Prod.map_snd, id_eq, hf.lt_iff_lt]
  -- the sign between an end of the upper and an end of the lower layer
  have hpair : ∀ (e : Fin m₁ × Bool) (e' : Fin m₂ × Bool),
      ((SignType.sign (G.height (Prod.map (id : S → S) Height.down
          (a₂ e'.1 (endParam e'.2, 0))) -
        G.height (Prod.map (id : S → S) Height.up (a₁ e.1 (endParam e.2, 0)))) : ℤ) : R) =
      paritySign R (if r (a₂ e'.1 (endParam e'.2, 0)).1 ≤ r (a₁ e.1 (endParam e.2, 0)).1
        then 1 else 0) := by
    intro e e'
    have hdu : Height.down (a₂ e'.1 (endParam e'.2, 0)).2 < Height.up (a₁ e.1 (endParam e.2, 0)).2 :=
      (Height.down_neg _).trans (Height.up_pos _)
    simp only [hG, EndGauge.ofRank, Prod.map_fst, Prod.map_snd, id_eq]
    split_ifs with hle
    · rw [sign_neg (sub_neg.2 ((rankHeight_lt_iff _ _ _ _).2
        ((lt_or_eq_of_le hle).imp id fun he => ⟨he, hdu⟩)))]
      simp [paritySign]
    · rw [sign_pos (sub_pos.2 ((rankHeight_lt_iff _ _ _ _).2 (Or.inl (not_le.1 hle))))]
      simp [paritySign]
  have hsum : ∀ {ι : Type} (t : Finset ι) (z : ι → ZMod 2),
      ∏ i ∈ t, paritySign R (z i) = paritySign R (∑ i ∈ t, z i) := by
    intro ι t z
    induction t using Finset.induction_on with
    | empty => simp [paritySign]
    | insert i t hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, paritySign_add, ih]
  -- the form counts the pairs of ends
  have hform : stackForm hX.toFinset r (bandEndParity a₁) (bandEndParity a₂) =
      ∑ e : Fin m₁ × Bool, ∑ e' : Fin m₂ × Bool,
        if r (a₂ e'.1 (endParam e'.2, 0)).1 ≤ r (a₁ e.1 (endParam e.2, 0)).1 then 1 else 0 := by
    have hterm : ∀ (e : Fin m₁ × Bool) (e' : Fin m₂ × Bool),
        (if r (a₂ e'.1 (endParam e'.2, 0)).1 ≤ r (a₁ e.1 (endParam e.2, 0)).1
          then (1 : ZMod 2) else 0) =
          ∑ p ∈ hX.toFinset, ∑ p' ∈ hX.toFinset, if r p' ≤ r p then
            (if (a₁ e.1 (endParam e.2, 0)).1 = p then 1 else 0) *
              (if (a₂ e'.1 (endParam e'.2, 0)).1 = p' then 1 else 0) else 0 := by
      intro e e'
      rw [Finset.sum_eq_single_of_mem _ (hX.mem_toFinset.2 (h₁.end_mem e)),
        Finset.sum_eq_single_of_mem _ (hX.mem_toFinset.2 (h₂.end_mem e'))]
      · simp
      · intro p' _ hp'
        simp [hp'.symm]
      · intro p _ hp
        simp [hp.symm]
    rw [Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => hterm e e',
      Finset.sum_congr rfl fun e _ => Finset.sum_comm, Finset.sum_comm, stackForm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_congr rfl fun e _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p' _ => ?_
    split_ifs with hle
    · rw [bandEndParity, bandEndParity, Finset.sum_mul_sum]
    · simp
  have hu : ∀ e : Fin m₁ × Bool, G.endHeight
      (Fin.append (fun j => Prod.map (id : S → S) Height.up ∘ a₁ j)
        (fun j => Prod.map (id : S → S) Height.down ∘ a₂ j)) (Fin.castAdd m₂ e.1, e.2) =
      G.height (Prod.map (id : S → S) Height.up (a₁ e.1 (endParam e.2, 0))) := fun e => by
    simp only [EndGauge.endHeight, Fin.append_left, Function.comp_apply]
  have hd : ∀ e : Fin m₂ × Bool, G.endHeight
      (Fin.append (fun j => Prod.map (id : S → S) Height.up ∘ a₁ j)
        (fun j => Prod.map (id : S → S) Height.down ∘ a₂ j)) (Fin.natAdd m₁ e.1, e.2) =
      G.height (Prod.map (id : S → S) Height.down (a₂ e.1 (endParam e.2, 0))) := fun e => by
    simp only [EndGauge.endHeight, Fin.append_right, Function.comp_apply]
  simp only [hu, hd, Fin.append_left, Fin.append_right, Function.comp_apply, Prod.map_fst, id_eq,
    hsame a₁ _ Height.strictMono_up, hsame a₂ _ Height.strictMono_down, Int.cast_prod, hpair,
    hsum, hform]

/-! ### The representation -/

/-- The operator of a weight `w` and a parity `u` on functions of a parity. -/
def parityShift (s : Finset S) (r : S → ℕ) (w : R) (u : S → ZMod 2) :
    Module.End R ((S → ZMod 2) → R) where
  toFun f v := w * paritySign R (stackForm s r u (v + u)) * f (v + u)
  map_add' f g := funext fun v => by simp [mul_add]
  map_smul' k f := funext fun v => by simp [mul_left_comm]

omit [TopologicalSpace S] [ChartedSpace H S] [T2Space S] in
/-- The product of two shifts. -/
theorem parityShift_mul (s : Finset S) (r : S → ℕ) (w w' : R) (u u' : S → ZMod 2) :
    parityShift s r w u * parityShift s r w' u' =
      parityShift s r (w * w' * paritySign R (stackForm s r u u')) (u + u') := by
  refine LinearMap.ext fun f => funext fun v => ?_
  change w * paritySign R (stackForm s r u (v + u)) *
      (w' * paritySign R (stackForm s r u' (v + u + u')) * f (v + u + u')) =
    w * w' * paritySign R (stackForm s r u u') *
      paritySign R (stackForm s r (u + u') (v + (u + u'))) * f (v + (u + u'))
  have hv : v + u = u' + (v + u + u') := by
    funext p
    simp only [Pi.add_apply]
    rw [add_comm (u' p), add_assoc (v p + u p), CharTwo.add_self_eq_zero, add_zero]
  have e1 : stackForm s r u (v + u) = stackForm s r u u' + stackForm s r u (v + u + u') := by
    conv_lhs => rw [hv]
    exact stackForm_add_right s r u u' _
  rw [e1, paritySign_add, ← add_assoc v u u', stackForm_add_left, paritySign_add]
  ring

omit [TopologicalSpace S] [ChartedSpace H S] [T2Space S] in
/-- The shift of the weight `1` and the parity `0` is the identity. -/
theorem parityShift_one_zero (s : Finset S) (r : S → ℕ) :
    parityShift s r (1 : R) 0 = 1 := by
  refine LinearMap.ext fun f => funext fun v => ?_
  simp [parityShift, stackForm, paritySign]

omit [TopologicalSpace S] [ChartedSpace H S] [T2Space S] in
/-- A shift with an invertible weight is invertible. -/
theorem isUnit_parityShift (s : Finset S) (r : S → ℕ) {w : R} (hw : IsUnit w) (u : S → ZMod 2) :
    IsUnit (parityShift s r w u) := by
  obtain ⟨w, rfl⟩ := hw
  have h2 : u + u = 0 := funext fun p => by
    simp only [Pi.add_apply, Pi.zero_apply]
    exact CharTwo.add_self_eq_zero _
  have hs : paritySign R (stackForm s r u u) * paritySign R (stackForm s r u u) = 1 := by
    unfold paritySign
    split_ifs <;> simp
  set z := parityShift s r (((w⁻¹ : Rˣ) : R) * paritySign R (stackForm s r u u)) u with hz
  refine ⟨⟨parityShift s r (w : R) u, z, ?_, ?_⟩, rfl⟩ <;>
  · rw [hz, parityShift_mul, h2, ← parityShift_one_zero s r (R := R)]
    congr 1
    linear_combination (((w⁻¹ : Rˣ) : R) * (w : R)) * hs + Units.inv_mul w

/-- **A representation in which arcs between differently labelled points are units.**  Over a
ring with `3 = 0`, at `q = -1`, the skein algebra of a surface with finitely many marked points
has, for every labelling of the points, a representation on the functions of a parity which
sends the class of an arc between two points whose labels differ by a unit to a unit. -/
theorem MullerSkein.exists_algHom_isUnit_arc [FiniteDimensional ℝ E] [IsManifold I ∞ S]
    (o : Manifold.Orientation I S) (hX : X.Finite) {q : Rˣ} (h3 : (3 : R) = 0)
    (hq : (q : R) = -1) (x : S → R) :
    ∃ Φ : MullerSkein o X R q →ₐ[R] Module.End R ((S → ZMod 2) → R),
      ∀ (T : StatedTangle I X Unit) (n : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : ℝ × ℝ → S × ℝ),
        IsTangleParam I X c (fun _ : Fin 1 => a) →
        T.1.1 = bandSystemSet c (fun _ : Fin 1 => a) →
        IsUnit (x (a (0, 0)).1 - x (a (1, 0)).1) → IsUnit (Φ (mk o X R q T)) := by
  obtain ⟨r, hr⟩ := countable_iff_exists_injOn.1 hX.countable
  set G := EndGauge.ofRank hX r hr with hG
  set s := hX.toFinset with hs
  let op : StatedTangle I X Unit → Module.End R ((S → ZMod 2) → R) := fun T =>
    parityShift s r (T.labelWeight G x) T.endParity
  have hqi : ((q⁻¹ : Rˣ) : R) = -1 := by
    have h1 := Units.inv_mul q
    rw [hq] at h1
    linear_combination -h1
  have happ : ∀ (T : StatedTangle I X Unit) (f : (S → ZMod 2) → R) (v : S → ZMod 2),
      op T f v = T.labelWeight G x * paritySign R (stackForm s r T.endParity (v + T.endParity)) *
        f (v + T.endParity) := fun T f v => rfl
  obtain ⟨F, hF⟩ := MullerSkein.exists_lift o X R q op
    (fun T T' h => by
      simp only [op]
      rw [(h.labelData_eq h3 hX G x).1, (h.labelData_eq h3 hX G x).2])
    (fun Tp T0 Ti h => by
      have ⟨_, _, _, _, _, _, _, _, he0, hei⟩ := h
      have hsum := h.labelWeight_add_add h3 G x
      refine LinearMap.ext fun f => funext fun v => ?_
      simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, happ, ← StatedTangle.endParity_congr he0,
        ← StatedTangle.endParity_congr hei, hq, hqi]
      linear_combination (paritySign R (stackForm s r Tp.endParity (v + Tp.endParity)) *
        f (v + Tp.endParity)) * hsum)
    (fun T T' h => by
      have ⟨_, _, _, _, he⟩ := h
      refine LinearMap.ext fun f => funext fun v => ?_
      simp only [LinearMap.neg_apply, LinearMap.smul_apply, Pi.neg_apply, Pi.smul_apply,
        smul_eq_mul, happ, h.labelWeight_eq h3 G x, StatedTangle.endParity_congr he, hq, hqi]
      linear_combination (T.labelWeight G x *
        paritySign R (stackForm s r T.endParity (v + T.endParity)) * f (v + T.endParity)) * h3)
    (fun T T' h => by
      refine LinearMap.ext fun f => funext fun v => ?_
      simp [happ, h.labelWeight_eq_zero h3 hX G x])
  have hone : F 1 = 1 := by
    rw [MullerSkein.one_def, hF]
    simp only [op, (StatedTangle.labelData_empty h3 G x).1,
      (StatedTangle.labelData_empty h3 G x).2, parityShift_one_zero]
  have hmul : ∀ y z, F (y * z) = F y * F z := by
    intro y z
    refine MullerSkein.induction_on o X R q (p := fun y => F (y * z) = F y * F z) y (fun T₁ => ?_)
      (by simp) (fun y y' hy hy' => by rw [add_mul, map_add, map_add, hy, hy', add_mul])
      (fun k y hy => by rw [smul_mul_assoc, map_smul, map_smul, hy, smul_mul_assoc])
    refine MullerSkein.induction_on o X R q
      (p := fun z => F (mk o X R q T₁ * z) = F (mk o X R q T₁) * F z) z (fun T₂ => ?_)
      (by simp) (fun y y' hy hy' => by rw [mul_add, map_add, map_add, hy, hy', mul_add])
      (fun k y hy => by rw [mul_smul_comm, map_smul, map_smul, hy, mul_smul_comm])
    rw [MullerSkein.mk_mul_mk, hF, hF, hF]
    simp only [op, parityShift_mul, StatedTangle.endParity_stack, hG, hs,
      StatedTangle.labelWeight_stack h3 hX r hr x]
  refine ⟨AlgHom.ofLinearMap F hone hmul, fun T n c a ha hB hunit => ?_⟩
  change IsUnit (F (mk o X R q T))
  rw [hF]
  refine isUnit_parityShift s r ?_ _
  rw [T.labelWeight_eq h3 G x ha hB, EndGauge.paramLabelWeight, EndWeight.labelWeight,
    Fin.prod_univ_one]
  refine IsUnit.mul hunit ?_
  have hv : EndWeight.vsign
      (G.endHeight (fun _ : Fin 1 => a) ∘ (EndWeight.endIdx 1).symm) = 1 ∨
    EndWeight.vsign (G.endHeight (fun _ : Fin 1 => a) ∘ (EndWeight.endIdx 1).symm) = -1 := by
    have hne : G.endHeight (fun _ : Fin 1 => a) (0, false) ≠
        G.endHeight (fun _ : Fin 1 => a) (0, true) :=
      ha.gauge_ne G (by simp) (endMid_mem _ _) (endMid_mem _ _)
    obtain ⟨h0, h1, -⟩ := EndWeight.endIdx_succ_symm 0
    rw [EndWeight.vsign]
    simp only [Function.comp_apply]
    rcases hne.lt_or_gt with hlt | hlt
    · left
      simp [show Finset.Ioi (0 : Fin 2) = {1} from rfl, show Finset.Ioi (1 : Fin 2) = ∅ from rfl,
        h0, h1, sign_pos (sub_pos.2 hlt)]
    · right
      simp [show Finset.Ioi (0 : Fin 2) = {1} from rfl, show Finset.Ioi (1 : Fin 2) = ∅ from rfl,
        h0, h1, sign_neg (sub_neg.2 hlt)]
  rcases hv with hv | hv <;> simp [hv]

end Skein
