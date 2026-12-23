/-
The core classes of the two smoothings at a crossing of two components of a link.
-/
import Canon.Lemmas.Skein.CharacterRing.Inverse
import Canon.Lemmas.Skein.Homotopy.StandardCrossing
import Canon.Lemmas.Skein.Homotopy.TraceStates

/-!
# The core classes of the smoothings of a crossing of two components

Let the cores of a framed link be in standard position at a crossing in a chart `φ`, the two
strands lying on two different cores.  Run once around each of these two cores from the middle of
its strand, and join the middle of the strand to the centre `φ 0` of the chart inside the chart:
this gives two closed paths at `φ 0`, with classes `g` and `g'`.  The cores of the two smoothings
of the crossing are the other cores of the link together with one more closed curve each, and
these two curves are represented by `g * g'` and by `g * g'⁻¹`.  This is the topological half of
the relation `[g] [g'] = [g g'] + [g g'⁻¹]` in the skein module at `A = -1`.

The multiset of elements represented by the cores of a framed link is defined only up to
conjugating and inverting its members, and the statement is proved through the one function on
the fundamental group which sees exactly this: the class of an element up to conjugation and
inversion, with values in the multiplicative monoid of multisets of such classes.

## Main definitions and results

* `ConjClasses.withInv g`: the class of a group element up to conjugation and inversion.
* `Skein.FramedLink.HasCoreClasses.of_map_withInv_eq`: the core classes of a framed link may be
  replaced by any multiset with the same classes up to conjugation and inversion.
* `Skein.Homotopy.IsCrossingCores.overTurn`, `Skein.Homotopy.IsCrossingCores.underTurn`: the
  closed paths at the centre of the chart around the two curves through the crossing.
* `Skein.Homotopy.IsCrossingCores.hasCoreClasses_smoothings`: the core classes of the two
  smoothings.
* `Skein.Homotopy.IsCrossing.isCrossingCores`: a core system which is standard at a crossing in
  a chart consists of closed curves in standard position at the crossing.
-/

open scoped Manifold ContDiff

open Set Function

/-- The class of an element of a group up to conjugation and inversion: the unordered pair of
the conjugacy classes of the element and of its inverse. -/
def ConjClasses.withInv {G : Type*} [Group G] (g : G) : Sym2 (ConjClasses G) :=
  s(ConjClasses.mk g, ConjClasses.mk g⁻¹)

namespace ConjClasses

variable {G : Type*} [Group G]

/-- Conjugate elements have the same class up to conjugation and inversion. -/
theorem withInv_conj (a g : G) : withInv (a * g * a⁻¹) = withInv g := by
  unfold withInv
  rw [ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨a⁻¹, by group⟩ : IsConj (a * g * a⁻¹) g),
    ConjClasses.mk_eq_mk_iff_isConj.2
      (isConj_iff.2 ⟨a⁻¹, by group⟩ : IsConj (a * g * a⁻¹)⁻¹ g⁻¹)]

/-- An element and its inverse have the same class up to conjugation and inversion. -/
theorem withInv_inv (g : G) : withInv g⁻¹ = withInv g := by
  unfold withInv
  rw [inv_inv, Sym2.eq_swap]

/-- Two elements have the same class up to conjugation and inversion exactly when the first is
conjugate to the second or to its inverse. -/
theorem withInv_eq_iff {g g' : G} : withInv g = withInv g' ↔ IsConj g g' ∨ IsConj g g'⁻¹ := by
  unfold withInv
  rw [Sym2.eq_iff]
  simp only [ConjClasses.mk_eq_mk_iff_isConj]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl ⟨h, isConj_iff.2 (by
        obtain ⟨c, hc⟩ := isConj_iff.1 h
        exact ⟨c, by rw [← hc]; group⟩)⟩
    · exact Or.inr ⟨h, isConj_iff.2 (by
        obtain ⟨c, hc⟩ := isConj_iff.1 h
        have hg' : g' = (c * g * c⁻¹)⁻¹ := by rw [hc, inv_inv]
        exact ⟨c, by rw [hg']; group⟩)⟩

end ConjClasses

namespace Skein

open FundamentalGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **The core classes of a framed link are defined up to conjugation and inversion.**  If the
components of a framed link represent the multiset `s` of elements of the fundamental group,
they represent every multiset `s'` with the same classes up to conjugation and inversion. -/
theorem FramedLink.HasCoreClasses.of_map_withInv_eq {L : FramedLink I M} {x : M}
    {s s' : Multiset (FundamentalGroup M x)} (h : L.HasCoreClasses x s)
    (hs : s.map ConjClasses.withInv = s'.map ConjClasses.withInv) : L.HasCoreClasses x s' := by
  classical
  obtain ⟨k, c, γ, hc, hγ, rfl⟩ := h
  have hs' : Finset.univ.val.map s'.toList.get = s' := by
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  rw [← hs', Multiset.map_map, Multiset.map_map] at hs
  obtain ⟨e, he⟩ := Fintype.exists_equiv_of_map_univ_eq _ _ hs
  have he' : ∀ i, IsConj (γ i) (s'.toList.get (e i)) ∨ IsConj (γ i) (s'.toList.get (e i))⁻¹ :=
    fun i => ConjClasses.withInv_eq_iff.1 (he i).symm
  let S : Set (Fin k) := {i | ¬ IsConj (γ i) (s'.toList.get (e i))}
  refine ⟨k, _, fun i => s'.toList.get (e i), hc.reverse S, fun i => ?_, ?_⟩
  · by_cases hi : i ∈ S
    · rw [if_pos hi]
      have h1 : RepresentsLoop (s'.toList.get (e i))⁻¹ (c i) :=
        ((hγ i).iff_isConj).2 ((he' i).resolve_left hi)
      have h2 := h1.inv (γ' := (c i).comp Circle.invMap) fun z => rfl
      rwa [inv_inv] at h2
    · rw [if_neg hi]
      exact ((hγ i).iff_isConj).2 (not_not.1 hi)
  · have h1 : Multiset.map e Finset.univ.val = Finset.univ.val := by
      simp
    calc Multiset.map (fun i => s'.toList.get (e i)) Finset.univ.val
        = Multiset.map s'.toList.get (Multiset.map e Finset.univ.val) :=
          (Multiset.map_map _ _ _).symm
      _ = s' := by rw [h1, hs']

end Skein

noncomputable section

namespace Skein.Homotopy

open KauffmanSphere (E3 smoothingArcs)
open FundamentalGroup Path.Homotopic.Quotient Skein.Fibred

namespace IsCrossingCores

variable {X : Type*} [TopologicalSpace X] {n : ℕ} {κ : Fin n → C(ℝ, X)} {φ : C(E3, X)}
  {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ}

/-- The curve through the upper strand passes through the middle of the strand at its base
parameter. -/
theorem over_zero (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) : κ i₁ t₁ = φ (overCore 0) := by
  have h0 := h.over 0 (by norm_num)
  rwa [mul_zero, add_zero] at h0

/-- The curve through the upper strand passes through the middle of the strand one period after
its base parameter. -/
theorem over_zero' (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) :
    κ i₁ (t₁ + 1) = φ (overCore 0) :=
  (h.periodic i₁ t₁).trans h.over_zero

/-- The curve through the lower strand passes through the middle of the strand at its base
parameter. -/
theorem under_zero (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) : κ i₂ t₂ = φ (underCore 0) := by
  have h0 := h.under 0 (by norm_num)
  rwa [mul_zero, add_zero] at h0

/-- The curve through the lower strand passes through the middle of the strand one period after
its base parameter. -/
theorem under_zero' (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) :
    κ i₂ (t₂ + 1) = φ (underCore 0) :=
  (h.periodic i₂ t₂).trans h.under_zero

/-- The class of the closed path at the centre `φ 0` of the chart which runs in the chart to the
middle of the upper strand, once around the curve through the upper strand, and back in the
chart. -/
def overTurn (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) : Path.Homotopic.Quotient (φ 0) (φ 0) :=
  (track φ 0 (overCore 0) rfl rfl).trans
    ((track (κ i₁) t₁ (t₁ + 1) h.over_zero h.over_zero').trans (track φ (overCore 0) 0 rfl rfl))

/-- The class of the closed path at the centre `φ 0` of the chart which runs in the chart to the
middle of the lower strand, once around the curve through the lower strand, and back in the
chart. -/
def underTurn (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) : Path.Homotopic.Quotient (φ 0) (φ 0) :=
  (track φ 0 (underCore 0) rfl rfl).trans
    ((track (κ i₂) t₂ (t₂ + 1) h.under_zero h.under_zero').trans (track φ (underCore 0) 0 rfl rfl))

/-- The east port of the upper strand, for a positive speed. -/
theorem over_east (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) (hc₁ : 0 < c₁) :
    κ i₁ (t₁ + 3 * |c₁|) = φ (overCore 3) := by
  rw [abs_of_pos hc₁, mul_comm]
  exact h.over 3 (by norm_num)

/-- The west port of the upper strand, for a positive speed. -/
theorem over_west (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) (hc₁ : 0 < c₁) :
    κ i₁ (t₁ - 3 * |c₁| + 1) = φ (overCore (-3)) := by
  rw [h.periodic, abs_of_pos hc₁]
  have h0 := h.over (-3) (by norm_num)
  rwa [show t₁ + c₁ * -3 = t₁ - 3 * c₁ by ring] at h0

/-- The north port of the lower strand, for a positive speed. -/
theorem under_north (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) (hc₂ : 0 < c₂) :
    κ i₂ (t₂ + 3 * |c₂|) = φ (underCore 3) := by
  rw [abs_of_pos hc₂, mul_comm]
  exact h.under 3 (by norm_num)

/-- The south port of the lower strand, for a positive speed. -/
theorem under_south (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) (hc₂ : 0 < c₂) :
    κ i₂ (t₂ - 3 * |c₂| + 1) = φ (underCore (-3)) := by
  rw [h.periodic, abs_of_pos hc₂]
  have h0 := h.under (-3) (by norm_num)
  rwa [show t₂ + c₂ * -3 = t₂ - 3 * c₂ by ring] at h0

/-- **One turn around the curve through the upper strand**, for a positive speed: from the
middle of the strand in the chart to the east port, along the curve outside the ball to the west
port, and in the chart back to the middle. -/
theorem track_over_turn (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) (hc₁ : 0 < c₁) :
    track (κ i₁) t₁ (t₁ + 1) h.over_zero h.over_zero' =
      (track φ (overCore 0) (overCore 3) rfl rfl).trans
        ((track (κ i₁) (t₁ + 3 * |c₁|) (t₁ - 3 * |c₁| + 1) (h.over_east hc₁)
          (h.over_west hc₁)).trans (track φ (overCore (-3)) (overCore 0) rfl rfl)) := by
  have hc : |c₁| = c₁ := abs_of_pos hc₁
  have h6 := h.six_mul_abs_lt₁
  -- the first piece of the strand
  have e1 : track (κ i₁) t₁ (t₁ + 3 * |c₁|) h.over_zero (h.over_east hc₁) =
      track φ (overCore 0) (overCore 3) rfl rfl := by
    refine track_eq_track (κ i₁) φ _ _ rfl rfl (Path.segment t₁ (t₁ + 3 * |c₁|))
      ((Path.segment t₁ (t₁ + 3 * |c₁|)).push
        (⟨fun s => overCore ((s - t₁) / c₁), by fun_prop⟩ : C(ℝ, E3)) (by simp)
        (by simp [hc, hc₁.ne'])) fun t => ?_
    have hm := segment_mem_Icc (a := t₁) (b := t₁ + 3 * |c₁|) (by linarith [abs_nonneg c₁]) t
    exact (h.over_apply ⟨by linarith [hm.1, abs_nonneg c₁], hm.2⟩).2
  -- the last piece of the strand
  have e3 : track (κ i₁) (t₁ - 3 * |c₁| + 1) (t₁ + 1) (h.over_west hc₁) h.over_zero' =
      track φ (overCore (-3)) (overCore 0) rfl rfl := by
    have e : (t₁ - 3 * |c₁| + 1 - 1 - t₁) / c₁ = -3 := by
      rw [hc]
      field_simp
      ring
    refine track_eq_track (κ i₁) φ _ _ rfl rfl (Path.segment (t₁ - 3 * |c₁| + 1) (t₁ + 1))
      ((Path.segment (t₁ - 3 * |c₁| + 1) (t₁ + 1)).push
        (⟨fun s => overCore ((s - 1 - t₁) / c₁), by fun_prop⟩ : C(ℝ, E3))
        (by simp only [ContinuousMap.coe_mk, e]) (by simp)) fun t => ?_
    have hm := segment_mem_Icc (a := t₁ - 3 * |c₁| + 1) (b := t₁ + 1)
      (by linarith [abs_nonneg c₁]) t
    have h1 := (h.over_apply (s := Path.segment (t₁ - 3 * |c₁| + 1) (t₁ + 1) t - 1)
      ⟨by linarith [hm.1], by linarith [hm.2, abs_nonneg c₁]⟩).2
    have h2 : κ i₁ (Path.segment (t₁ - 3 * |c₁| + 1) (t₁ + 1) t) =
        κ i₁ (Path.segment (t₁ - 3 * |c₁| + 1) (t₁ + 1) t - 1) := by
      rw [← h.periodic i₁ (Path.segment (t₁ - 3 * |c₁| + 1) (t₁ + 1) t - 1), sub_add_cancel]
    exact h2.trans h1
  rw [← e1, ← e3, track_trans, track_trans]

/-- **One turn around the curve through the lower strand**, for a positive speed: from the
middle of the strand in the chart to the north port, along the curve outside the ball to the
south port, and in the chart back to the middle. -/
theorem track_under_turn (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) (hc₂ : 0 < c₂) :
    track (κ i₂) t₂ (t₂ + 1) h.under_zero h.under_zero' =
      (track φ (underCore 0) (underCore 3) rfl rfl).trans
        ((track (κ i₂) (t₂ + 3 * |c₂|) (t₂ - 3 * |c₂| + 1) (h.under_north hc₂)
          (h.under_south hc₂)).trans (track φ (underCore (-3)) (underCore 0) rfl rfl)) := by
  have hc : |c₂| = c₂ := abs_of_pos hc₂
  -- the first piece of the strand
  have e1 : track (κ i₂) t₂ (t₂ + 3 * |c₂|) h.under_zero (h.under_north hc₂) =
      track φ (underCore 0) (underCore 3) rfl rfl := by
    refine track_eq_track (κ i₂) φ _ _ rfl rfl (Path.segment t₂ (t₂ + 3 * |c₂|))
      ((Path.segment t₂ (t₂ + 3 * |c₂|)).push
        (⟨fun s => underCore ((s - t₂) / c₂), by fun_prop⟩ : C(ℝ, E3)) (by simp)
        (by simp [hc, hc₂.ne'])) fun t => ?_
    have hm := segment_mem_Icc (a := t₂) (b := t₂ + 3 * |c₂|) (by linarith [abs_nonneg c₂]) t
    exact (h.under_apply ⟨by linarith [hm.1, abs_nonneg c₂], hm.2⟩).2
  -- the last piece of the strand
  have e3 : track (κ i₂) (t₂ - 3 * |c₂| + 1) (t₂ + 1) (h.under_south hc₂) h.under_zero' =
      track φ (underCore (-3)) (underCore 0) rfl rfl := by
    have e : (t₂ - 3 * |c₂| + 1 - 1 - t₂) / c₂ = -3 := by
      rw [hc]
      field_simp
      ring
    refine track_eq_track (κ i₂) φ _ _ rfl rfl (Path.segment (t₂ - 3 * |c₂| + 1) (t₂ + 1))
      ((Path.segment (t₂ - 3 * |c₂| + 1) (t₂ + 1)).push
        (⟨fun s => underCore ((s - 1 - t₂) / c₂), by fun_prop⟩ : C(ℝ, E3))
        (by simp only [ContinuousMap.coe_mk, e]) (by simp)) fun t => ?_
    have hm := segment_mem_Icc (a := t₂ - 3 * |c₂| + 1) (b := t₂ + 1)
      (by linarith [abs_nonneg c₂]) t
    have h1 := (h.under_apply (s := Path.segment (t₂ - 3 * |c₂| + 1) (t₂ + 1) t - 1)
      ⟨by linarith [hm.1], by linarith [hm.2, abs_nonneg c₂]⟩).2
    have h2 : κ i₂ (Path.segment (t₂ - 3 * |c₂| + 1) (t₂ + 1) t) =
        κ i₂ (Path.segment (t₂ - 3 * |c₂| + 1) (t₂ + 1) t - 1) := by
      rw [← h.periodic i₂ (Path.segment (t₂ - 3 * |c₂| + 1) (t₂ + 1) t - 1), sub_add_cancel]
    exact h2.trans h1
  rw [← e1, ← e3, track_trans, track_trans]

/-- The closed path around the curve through the upper strand, based at the centre of the chart,
through the two ports of the strand. -/
theorem overTurn_eq (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) (hc₁ : 0 < c₁) :
    h.overTurn = (track φ 0 (overCore 3) rfl rfl).trans
      ((track (κ i₁) (t₁ + 3 * |c₁|) (t₁ - 3 * |c₁| + 1) (h.over_east hc₁)
        (h.over_west hc₁)).trans (track φ (overCore (-3)) 0 rfl rfl)) := by
  rw [overTurn, h.track_over_turn hc₁]
  simp only [Path.Homotopic.Quotient.trans_assoc, track_trans_assoc, track_trans]

/-- The closed path around the curve through the lower strand, based at the centre of the chart,
through the two ports of the strand. -/
theorem underTurn_eq (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) (hc₂ : 0 < c₂) :
    h.underTurn = (track φ 0 (underCore 3) rfl rfl).trans
      ((track (κ i₂) (t₂ + 3 * |c₂|) (t₂ - 3 * |c₂| + 1) (h.under_north hc₂)
        (h.under_south hc₂)).trans (track φ (underCore (-3)) 0 rfl rfl)) := by
  rw [underTurn, h.track_under_turn hc₂]
  simp only [Path.Homotopic.Quotient.trans_assoc, track_trans_assoc, track_trans]

end IsCrossingCores

/-- The product of the singletons of the values of a function over a multiset, in the
multiplicative monoid of multisets, is the multiset of the values. -/
theorem _root_.Multiset.prod_map_ofAdd_singleton {α β : Type*} (w : α → β) (t : Multiset α) :
    (t.map fun u => Multiplicative.ofAdd ({w u} : Multiset β)).prod =
      Multiplicative.ofAdd (t.map w) := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.map_cons, ← ofAdd_add,
      Multiset.singleton_add]

section Classes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [PathConnectedSpace M] {n : ℕ} {κ : Fin n → C(ℝ, M)} {φ : C(E3, M)} {i₁ i₂ : Fin n}
  {t₁ c₁ t₂ c₂ : ℝ}

/-- **The core classes of the two smoothings of a crossing of two components.**  Let the closed
curves `d j` be in standard position at a crossing in the chart `φ`, the two strands lying on two
different curves run through with positive speeds, and let the curves be represented by elements
of the fundamental group which, counted with multiplicity, are `g`, `g'` and the elements of a
multiset `s`, where `g` and `g'` are the classes of the closed paths which run from the centre
of the chart to the middle of the upper, respectively of the lower strand, once around the curve
through this strand, and back.  Then a framed link whose core curves agree with the curves `d j`
outside the image of the standard ball and consist, inside, of the two branches of the standard
`0`-smoothing has the core classes `g * g'` and `s`, and one whose core curves consist, inside,
of the two branches of the standard `∞`-smoothing has the core classes `g * g'⁻¹` and `s`. -/
theorem IsCrossingCores.hasCoreClasses_smoothings (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂)
    (hne : i₁ ≠ i₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {d : Fin n → C(Circle, M)}
    (hd : ∀ j s, d j (Circle.exp (2 * Real.pi * s)) = κ j s) {x : M}
    {δ : Fin n → FundamentalGroup M x} (hδ : ∀ j, RepresentsLoop (δ j) (d j))
    (p : Path (φ 0) x) {g g' : FundamentalGroup M x} {s : Multiset (FundamentalGroup M x)}
    (hs : Finset.univ.val.map δ = g ::ₘ g' ::ₘ s)
    (hg : g = fundamentalGroupMulEquivOfPath p (fromPath h.overTurn))
    (hg' : g' = fundamentalGroupMulEquivOfPath p (fromPath h.underTurn))
    {L₀ L₁ : FramedLink I M} {m₀ m₁ : ℕ} {a : Fin m₀ → C(Circle, M)}
    {b : Fin m₁ → C(Circle, M)} (ha : L₀.HasCores a)
    (haV : ⋃ i, range (a i) =
      ((⋃ j, range (κ j)) \ φ '' standardBall) ∪ φ '' (smoothingArcs 1 ∩ standardBall))
    (hb : L₁.HasCores b)
    (hbV : ⋃ i, range (b i) =
      ((⋃ j, range (κ j)) \ φ '' standardBall) ∪ φ '' (smoothingArcs (-1) ∩ standardBall)) :
    L₀.HasCoreClasses x ((g * g') ::ₘ s) ∧ L₁.HasCoreClasses x ((g * g'⁻¹) ::ₘ s) := by
  classical
  -- the universal class function invariant under inversion
  let w : FundamentalGroup M x → Sym2 (ConjClasses (FundamentalGroup M x)) := ConjClasses.withInv
  let f : FundamentalGroup M x →
      Multiplicative (Multiset (Sym2 (ConjClasses (FundamentalGroup M x)))) :=
    fun u => Multiplicative.ofAdd {w u}
  have hconj : ∀ a g, f (a * g * a⁻¹) = f g := fun a g => by
    show Multiplicative.ofAdd {w (a * g * a⁻¹)} = Multiplicative.ofAdd {w g}
    rw [show w (a * g * a⁻¹) = w g from ConjClasses.withInv_conj a g]
  have hinv : ∀ g, f g⁻¹ = f g := fun g => by
    show Multiplicative.ofAdd {w g⁻¹} = Multiplicative.ofAdd {w g}
    rw [show w g⁻¹ = w g from ConjClasses.withInv_inv g]
  have hprod : ∀ {ι : Type} [Fintype ι] (γ : ι → FundamentalGroup M x),
      ∏ i, f (γ i) = Multiplicative.ofAdd ((Finset.univ.val.map γ).map w) := fun γ => by
    rw [Finset.prod_eq_multiset_prod, ← Multiset.prod_map_ofAdd_singleton, Multiset.map_map]
    rfl
  -- the outer arcs and the three states
  have hO := h.isOuterPair_of_ne hne (h.over_east hc₁) (h.over_west hc₁) (h.under_north hc₂)
    (h.under_south hc₂)
  have hdi : ∀ j, Injective (d j) := fun j => h.injective_of_exp hd j
  have hdd : Pairwise (Disjoint on fun j => range (d j)) := h.pairwise_disjoint_range hd
  have hdV : ⋃ j, range (d j) = ((⋃ j, range (κ j)) \ φ '' standardBall) ∪ φ '' strandSet := by
    rw [iUnion_congr fun j => range_eq_of_exp hd j]
    exact h.iUnion_range_eq_strand
  choose α hα using fun i => exists_representsLoop x (a i)
  choose β hβ using fun i => exists_representsLoop x (b i)
  have eK := h.prod_eq_of_pair (f := f) hconj hinv hd hδ hO isInnerPair_strand rfl rfl rfl rfl
    hdi hdd hdV hδ
  have e₀ := h.prod_eq_of_cycle (f := f) hconj hinv hd hδ hO isInnerPair_zero rfl rfl rfl rfl
    (fun i => ha.injective i) (fun i j hij => ha.disjoint_range hij) haV hα
  have e₁ := h.prod_eq_of_cycle (f := f) hconj hinv hd hδ hO.symm₃
    isInnerPair_infty.swap.symm.symm' rfl rfl rfl rfl
    (fun i => hb.injective i) (fun i j hij => hb.disjoint_range hij) hbV hβ
  rw [mk_push] at eK e₀ e₁
  rw [mk_push] at eK e₀
  rw [Path.Homotopic.Quotient.mk_symm, mk_push] at e₁
  -- the values of the class function on the closed paths
  have v1 : f g = loopValue f ((track (κ i₁) (t₁ + 3 * |c₁|) (t₁ - 3 * |c₁| + 1)
      (h.over_east hc₁) (h.over_west hc₁)).trans
        (track φ (overCore (-3)) (overCore 3) rfl rfl)) := by
    rw [hg, ← loopValue_eq hconj p, h.overTurn_eq hc₁, loopValue_trans_comm hconj]
    simp only [Path.Homotopic.Quotient.trans_assoc, track_trans]
  have v2 : f g' = loopValue f ((track (κ i₂) (t₂ + 3 * |c₂|) (t₂ - 3 * |c₂| + 1)
      (h.under_north hc₂) (h.under_south hc₂)).trans
        (track φ (underCore (-3)) (underCore 3) rfl rfl)) := by
    rw [hg', ← loopValue_eq hconj p, h.underTurn_eq hc₂, loopValue_trans_comm hconj]
    simp only [Path.Homotopic.Quotient.trans_assoc, track_trans]
  -- the curves away from the crossing
  have hR : ∏ j : {j : Fin n // j ≠ i₁ ∧ j ≠ i₂}, f (δ j) = Multiplicative.ofAdd (s.map w) := by
    rw [hprod δ, hs, ← v1, ← v2] at eK
    have e : Multiplicative.ofAdd ((g ::ₘ g' ::ₘ s).map w) =
        f g * f g' * Multiplicative.ofAdd (s.map w) := by
      rw [Multiset.map_cons, Multiset.map_cons, ← Multiset.singleton_add,
        ← Multiset.singleton_add, ← add_assoc]
      rfl
    exact mul_left_cancel (eK.symm.trans e)
  have hmul : ∀ u v : Path.Homotopic.Quotient (φ 0) (φ 0),
      fundamentalGroupMulEquivOfPath p (fromPath u) *
          fundamentalGroupMulEquivOfPath p (fromPath v) =
        fundamentalGroupMulEquivOfPath p (fromPath (v.trans u)) := fun u v => by
    rw [← map_mul]
    rfl
  have hinv' : ∀ u : Path.Homotopic.Quotient (φ 0) (φ 0),
      (fundamentalGroupMulEquivOfPath p (fromPath u))⁻¹ =
        fundamentalGroupMulEquivOfPath p (fromPath u.symm) := fun u => by
    rw [← map_inv]
    rfl
  have v3 : f (g * g') = loopValue f ((track (κ i₁) (t₁ + 3 * |c₁|) (t₁ - 3 * |c₁| + 1)
      (h.over_east hc₁) (h.over_west hc₁)).trans
        ((track φ (overCore (-3)) (underCore 3) rfl rfl).trans
          ((track (κ i₂) (t₂ + 3 * |c₂|) (t₂ - 3 * |c₂| + 1) (h.under_north hc₂)
            (h.under_south hc₂)).trans (track φ (underCore (-3)) (overCore 3) rfl rfl)))) := by
    rw [hg, hg', hmul, ← loopValue_eq hconj p, loopValue_trans_comm hconj, h.overTurn_eq hc₁,
      h.underTurn_eq hc₂]
    simp only [Path.Homotopic.Quotient.trans_assoc, track_trans_assoc]
    rw [loopValue_trans_comm hconj]
    simp only [Path.Homotopic.Quotient.trans_assoc, track_trans]
  have v4 : f (g * g'⁻¹) = loopValue f ((track (κ i₁) (t₁ + 3 * |c₁|) (t₁ - 3 * |c₁| + 1)
      (h.over_east hc₁) (h.over_west hc₁)).trans
        ((track φ (overCore (-3)) (underCore (-3)) rfl rfl).trans
          ((track (κ i₂) (t₂ + 3 * |c₂|) (t₂ - 3 * |c₂| + 1) (h.under_north hc₂)
            (h.under_south hc₂)).symm.trans (track φ (underCore 3) (overCore 3) rfl rfl)))) := by
    rw [hg, hg', hinv', hmul, ← loopValue_eq hconj p, loopValue_trans_comm hconj,
      h.overTurn_eq hc₁, h.underTurn_eq hc₂]
    simp only [symm_of_trans, track_symm, Path.Homotopic.Quotient.trans_assoc, track_trans_assoc]
    rw [loopValue_trans_comm hconj]
    simp only [Path.Homotopic.Quotient.trans_assoc, track_trans]
  have key : ∀ u : FundamentalGroup M x, f u * Multiplicative.ofAdd (s.map w) =
      Multiplicative.ofAdd ((u ::ₘ s).map w) := fun u => by
    rw [Multiset.map_cons, ← Multiset.singleton_add]
    rfl
  constructor
  · refine (ha.hasCoreClasses hα).of_map_withInv_eq (Multiplicative.ofAdd.injective ?_)
    rw [← hprod α, e₀, ← v3, hR, key]
  · refine (hb.hasCoreClasses hβ).of_map_withInv_eq (Multiplicative.ofAdd.injective ?_)
    rw [← hprod β, e₁, ← v4, hR, key]

end Classes

section Cores

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Cores standard at a crossing, as closed curves.**  A core system which is standard at a
crossing in an injective continuous chart consists of closed curves in standard position at the
crossing. -/
theorem IsCrossing.isCrossingCores {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c)
    {φ : E3 → M} (hφ : Continuous φ) (hφi : Injective φ) {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ}
    (hst : IsCrossing c φ i₁ i₂ t₁ c₁ t₂ c₂) :
    IsCrossingCores (fun j => (⟨c j, (hc.1 j).continuous⟩ : C(ℝ, M))) ⟨φ, hφ⟩ i₁ i₂ t₁ c₁ t₂
      c₂ := by
  refine ⟨hc.2.1, hc.2.2.2.1, hφi.injOn, hst.speed_over, hst.speed_under, fun x hx => ?_,
    fun y hy => ?_, fun j s p hp hjs => ?_⟩
  · have h := hst.strand_over x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simpa [overStrip] using h
  · have h := hst.strand_under y ⟨by linarith [hy.1], by linarith [hy.2]⟩
    simpa [underStrip] using h
  · have hp4 : ∀ k, |p k| ≤ 4 := fun k => (hp k).trans (by norm_num)
    have hp0 := abs_le.1 (hp 0)
    have hp1 := abs_le.1 (hp 1)
    rcases hst.box j s p hp4 hjs with ⟨h1, h2⟩ | ⟨h0, h2⟩
    · have hpe : p = overCore (p 0) := by
        rw [eq_vec3 p, h1, h2]
        simp [overStrip]
      have hcs : c j s = c i₁ (t₁ + c₁ * p 0) := by
        rw [hst.strand_over (p 0) ⟨by linarith [hp0.1], by linarith [hp0.2]⟩, ← h1, ← h2,
          ← eq_vec3 p]
        exact hjs
      obtain ⟨hj, k, hk⟩ := hc.2.2.2.1 _ _ _ _ hcs
      exact Or.inl ⟨hj, p 0, ⟨hp0.1, hp0.2⟩, hpe, k, hk⟩
    · have hpe : p = underCore (p 1) := by
        rw [eq_vec3 p, h0, h2]
        simp [underStrip]
      have hcs : c j s = c i₂ (t₂ + c₂ * p 1) := by
        rw [hst.strand_under (p 1) ⟨by linarith [hp1.1], by linarith [hp1.2]⟩, ← h0, ← h2,
          ← eq_vec3 p]
        exact hjs
      obtain ⟨hj, k, hk⟩ := hc.2.2.2.1 _ _ _ _ hcs
      exact Or.inr ⟨hj, p 1, ⟨hp1.1, hp1.2⟩, hpe, k, hk⟩

end Cores

end Skein.Homotopy
