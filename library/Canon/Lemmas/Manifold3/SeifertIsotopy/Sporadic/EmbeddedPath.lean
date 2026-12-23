/-
The embedded path along consecutive arcs of a cycle, cut short at the corners.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.ArcChain
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.CornerChord
import Mathlib.Data.ZMod.Basic

/-!
# The embedded pushed path

A path along `d` consecutive arcs on a side, all different, that takes at each corner between them
the chord across the sector of the corner, is simple, avoids the vertices between its ends and has
a lift to the cover from the first corner to the last one. A push of the lift into the open cover
is the pushed path of the arcs, so this is a simple representative of it.

## Main definitions

* `Manifold3.SeifertIsotopy.IsSimplePath`

## Main results

* `Manifold3.SeifertIsotopy.IsGraphSide.exists_pushedPath`
-/

open Set Function Topology Filter Metric Port Surface
open scoped unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- A path without double points, its two ends excepted. -/
def IsSimplePath {X : Type*} [TopologicalSpace X] {x y : X} (γ : Path x y) : Prop :=
  ∀ s s', γ s = γ s' → s = s' ∨ (s = 0 ∧ s' = 1) ∨ (s = 1 ∧ s' = 0)

/-- The part of a curve between two of its times. -/
def curveSegment {X : Type*} [TopologicalSpace X] (f : C(I, X)) (a b : I) : Path (f a) (f b) :=
  ⟨⟨fun s => f ⟨(1 - (s : ℝ)) * a + (s : ℝ) * b,
      (convex_Icc (0 : ℝ) 1) a.2 b.2 (by linarith [s.2.2]) s.2.1 (by ring)⟩,
    f.continuous.comp (by fun_prop)⟩, congrArg f (Subtype.ext (by simp)),
    congrArg f (Subtype.ext (by simp))⟩

theorem exists_curveSegment_eq {X : Type*} [TopologicalSpace X] (f : C(I, X)) {a b : I}
    (hab : a < b) (s : I) :
    ∃ r : I, a ≤ r ∧ r ≤ b ∧ (r : ℝ) = (1 - (s : ℝ)) * a + (s : ℝ) * b ∧
      (r = a → s = 0) ∧ (r = b → s = 1) ∧ curveSegment f a b s = f r := by
  have hab' : (a : ℝ) < b := hab
  refine ⟨⟨(1 - (s : ℝ)) * a + (s : ℝ) * b, ?_⟩, ?_, ?_, rfl, ?_, ?_, rfl⟩
  · exact (convex_Icc (0 : ℝ) 1) a.2 b.2 (by linarith [s.2.2]) s.2.1 (by ring)
  · show (a : ℝ) ≤ _
    nlinarith [s.2.1, s.2.2]
  · show _ ≤ (b : ℝ)
    nlinarith [s.2.1, s.2.2]
  · intro hr
    have := congrArg Subtype.val hr
    simp only at this
    refine Subtype.ext ?_
    show (s : ℝ) = 0
    nlinarith [mul_left_cancel₀ (sub_ne_zero.2 hab'.ne')
      (show ((b : ℝ) - a) * s = ((b : ℝ) - a) * 0 by linarith)]
  · intro hr
    have := congrArg Subtype.val hr
    simp only at this
    refine Subtype.ext ?_
    show (s : ℝ) = 1
    exact mul_left_cancel₀ (sub_ne_zero.2 hab'.ne')
      (show ((b : ℝ) - a) * s = ((b : ℝ) - a) * 1 by linarith)

section Trans

variable {X : Type*} [TopologicalSpace X] {x y z : X} {γ : Path x y} {δ : Path y z}

theorem isSimplePath_trans (hγ : Injective γ) (hδ : Injective δ)
    (h : ∀ s s', γ s = δ s' → (s = 1 ∧ s' = 0) ∨ (s = 0 ∧ s' = 1)) :
    IsSimplePath (γ.trans δ) := by
  intro s s' hs
  rw [Path.trans_apply, Path.trans_apply] at hs
  split_ifs at hs with h1 h2 h2
  · have := congrArg Subtype.val (hγ hs)
    simp only at this
    exact Or.inl (Subtype.ext (by linarith))
  · rcases h _ _ hs with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      have e1' := congrArg Subtype.val e1 <;> have e2' := congrArg Subtype.val e2 <;>
      simp only [Icc.coe_zero, Icc.coe_one] at e1' e2'
    · linarith
    · exact Or.inr (Or.inl ⟨Subtype.ext (by simp only [Icc.coe_zero]; linarith),
        Subtype.ext (by simp only [Icc.coe_one]; linarith)⟩)
  · rcases h _ _ hs.symm with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      have e1' := congrArg Subtype.val e1 <;> have e2' := congrArg Subtype.val e2 <;>
      simp only [Icc.coe_zero, Icc.coe_one] at e1' e2'
    · linarith
    · exact Or.inr (Or.inr ⟨Subtype.ext (by simp only [Icc.coe_one]; linarith),
        Subtype.ext (by simp only [Icc.coe_zero]; linarith)⟩)
  · have := congrArg Subtype.val (hδ hs)
    simp only at this
    exact Or.inl (Subtype.ext (by linarith))

theorem injective_trans (hγ : Injective γ) (hδ : Injective δ)
    (h : ∀ s s', γ s = δ s' → s = 1 ∧ s' = 0) : Injective (γ.trans δ) := by
  intro s s' hs
  rcases isSimplePath_trans hγ hδ (fun s s' he => Or.inl (h s s' he)) s s' hs with
    he | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact he
  · rw [Path.source, Path.target] at hs
    exact absurd (h 0 1 (by rw [γ.source, δ.target, hs])).1 zero_ne_one
  · rw [Path.source, Path.target] at hs
    exact absurd (h 0 1 (by rw [γ.source, δ.target, hs])).1 zero_ne_one

end Trans

variable {S : Type} [TopologicalSpace S] {M : Type*} [TopologicalSpace M]
  {n : ℕ} {j : C(S, M)} {P : Finset S} {c : ZMod n → C(I, S)} {U : Set M}
  {Φ : C(SolidTorus, M)} {b : ℤ → C(I, Cover)} {sh q t : ℤ}

/-- The arc `i` steps after `l` on a side with the shift `sh`. -/
def sideIndex (sh l : ℤ) : ℕ → ℤ
  | 0 => l
  | i + 1 => sideIndex sh l i + sh

theorem sideIndex_eq (sh l : ℤ) (i : ℕ) : sideIndex sh l i = l + i * sh := by
  induction i with
  | zero => simp [sideIndex]
  | succ i ih => rw [sideIndex, ih]; push_cast; ring

/-- The turns taken in `i` steps. -/
def sideTurns (t : ℤ) : ℕ → ℤ
  | 0 => 0
  | i + 1 => sideTurns t i + t

theorem sideTurns_eq (t : ℤ) (i : ℕ) : sideTurns t i = i * t := by
  induction i with
  | zero => simp [sideTurns]
  | succ i ih => rw [sideTurns, ih]; push_cast; ring

namespace IsGraphSide

variable [T2Space M] [T2Space S] [NeZero n] (h : IsGraphSide j P c U Φ b sh q t)
  (hP : IsArcGraph P c) (hj : IsEmbedding j) (hends : ∀ v ∈ P, ∃ l, c l 0 = v)
include h hP hj hends

omit hP hends [NeZero n] [T2Space M] [T2Space S] in
/-- An arc ends where the next one on the side begins. -/
theorem apply_one_eq (l : ℤ) : c l 1 = c (l + sh : ℤ) 0 :=
  hj.injective (by rw [← h.lift l 1, h.glue, coverMap_shift, h.lift])

/-- **The embedded pushed path.** -/
theorem exists_pushedPath (l : ℤ) {d : ℕ} (hd : 0 < d) (hdist : ∀ i < d, ∀ i' < d,
    ((l + i * sh : ℤ) : ZMod n) = ((l + i' * sh : ℤ) : ZMod n) → i = i') {K : Set Cover}
    (hK : IsOpen K) (hKs : ∀ i x, x ∈ K → shift i x ∈ K) (hbK : ∀ l s, b l s ∈ K) :
    ∃ (x : Path (c l 0) (c (l + d * sh : ℤ) 0))
      (X : Path (b l 0) (shift (d * t) (b (l + d * sh) 0))) (τ : Path (0 : ℝ) d),
      IsSimplePath x ∧ IsSideLift j Φ X x ∧ (∀ s, 0 < s → s < 1 → x s ∉ P) ∧
      ∀ (r : I) s, coverLerp r (X s) (chainArc b sh t l (τ s)) ∈ K := by
  classical
  set pos := sideIndex sh l
  set T := sideTurns t
  have hdist' : ∀ i < d, ∀ i' < d, (pos i : ZMod n) = pos i' → i = i' := fun i hi i' hi' he =>
    hdist i hi i' hi' (by rwa [← sideIndex_eq, ← sideIndex_eq])
  -- fans with disjoint planes
  obtain ⟨V, hV, hVd⟩ := P.finite_toSet.t2_separation
  have hfan : ∀ v ∈ P, ∃ (e : ℂ → S) (k : ℕ), IsFan (graph P c) e k ∧ e 0 = v ∧ range e ⊆ V v :=
    fun v hv => by
      obtain ⟨e₀, k, he₀, he₀v, -, -⟩ := hP.fan v (Or.inl hv)
      obtain ⟨e, he, hev, hesub, -⟩ := he₀.exists_subset (e := e₀) (U := V v)
        (he₀v.symm ▸ (hV v).2.mem_nhds (hV v).1)
      exact ⟨e, k, he, hev.trans he₀v, hesub⟩
  choose! E N hE hE0 hEV using hfan
  set vtx : ℕ → S := fun i => c (pos (i + 1)) 0
  have hvP : ∀ i, vtx i ∈ P := fun i => (hP.ends _).1
  choose u hu using fun i => h.exists_cornerSector hP hj hends (hE _ (hvP i)) (pos i)
    (hE0 _ (hvP i)).symm
  choose ε hε hεK using fun i => Metric.isOpen_iff.1 hK _ (hbK (pos i) 1)
  choose s₁ s₀ γ Y hs₁h hs₁ hs₀ hs₀h hγ hYγ hγin hYball hballIn hballOut using fun i =>
    h.exists_cornerChord hP hj hends (hE _ (hvP i)) (hu i) (hε i)
  have hchain : ∀ (i : ℕ) (r : I),
      chainArc b sh t l ((i : ℝ) + r) = shift (T i) (b (pos i) r) := fun i r => by
    have := chainArc_eq h.glue l i r
    push_cast at this
    rw [this, ← sideIndex_eq, ← sideTurns_eq]
  have hsegK : ∀ (i : ℕ) (a a' : I) (p : ℝ) (s : I) (r : I),
      p = (1 - (s : ℝ)) * ((i : ℝ) + a) + (s : ℝ) * ((i : ℝ) + a') →
      coverLerp r (shift (T i) (curveSegment (b (pos i)) a a' s)) (chainArc b sh t l p) ∈ K := by
    intro i a a' p s r hp
    rw [hp, show (1 - (s : ℝ)) * ((i : ℝ) + a) + (s : ℝ) * ((i : ℝ) + a') =
        (i : ℝ) + ((1 - (s : ℝ)) * a + (s : ℝ) * a') by ring,
      hchain i ⟨(1 - (s : ℝ)) * a + (s : ℝ) * a',
        (convex_Icc (0 : ℝ) 1) a.2 a'.2 (by linarith [s.2.2]) s.2.1 (by ring)⟩]
    show coverLerp r (shift (T i) (b (pos i) _)) (shift (T i) (b (pos i) _)) ∈ K
    rw [coverLerp_self]
    exact hKs _ _ (hbK _ _)
  set A : ℕ → Set S := fun i => E (vtx i) '' sector (N (vtx i)) (u i)
  have hAoff : ∀ i, ∀ p ∈ A i, p ∉ graph P c := by
    rintro i _ ⟨z, hz, rfl⟩ hG
    exact notMem_star_of_mem_sector (hE _ (hvP i)).two_le (hu i).pow_eq hz
      (((hE _ (hvP i)).mem_iff z).1 hG)
  have hAd : ∀ i < d, ∀ i' < d, ∀ p, p ∈ A i → p ∈ A i' → i = i' := by
    intro i hi i' hi' p ⟨z, hz, hzp⟩ ⟨z', hz', hzp'⟩
    have hv : vtx i = vtx i' := by_contra fun hne =>
      disjoint_left.1 (hVd (hvP i) (hvP i') hne) (hEV _ (hvP i) ⟨z, hzp⟩) (hEV _ (hvP i') ⟨z', hzp'⟩)
    have hu' := hu i'
    rw [← hv] at hzp' hz' hu'
    have hzz : z = z' := (hE _ (hvP i)).isOpenEmbedding.injective (hzp.trans hzp'.symm)
    have huu : u i = u i' := eq_of_mem_sector (hE _ (hvP i)).two_le (hu i).pow_eq hu'.pow_eq hz
      (hzz ▸ hz')
    exact hdist' i hi i' hi' (IsCornerSector.injective hP (huu ▸ hu i) hu')
  set lo : ℕ → I := fun i => i.casesOn 0 s₀
  have hlo : ∀ i, (lo i : ℝ) < 1 / 2 := fun i => by
    cases i
    · norm_num [lo]
    · exact hs₀h _
  have hint : ∀ (i : ℕ) (r : I), 0 < r → r < 1 → c (pos i) r ∉ P := fun i r =>
    hP.interior_notMem _ r
  -- the path up to an inner point of an arc
  have key : ∀ m < d, ∀ hi : I, lo m < hi → hi < 1 →
      ∃ (x : Path (c l 0) (c (pos m) hi)) (X : Path (b l 0) (shift (T m) (b (pos m) hi)))
        (τ : Path (0 : ℝ) ((m : ℝ) + hi)), Injective x ∧ IsSideLift j Φ X x ∧
        (∀ (r : I) s, coverLerp r (X s) (chainArc b sh t l (τ s)) ∈ K) ∧ ∀ s, x s = c l 0 ∨
          (∃ i ≤ m, ∃ r : I, 0 < r ∧ r < 1 ∧ (i = m → r ≤ hi) ∧ x s = c (pos i) r) ∨
          ∃ i < m, x s ∈ A i := by
    intro m
    induction m with
    | zero =>
      intro _ hi h0 h1
      replace h0 : (0 : I) < hi := h0
      refine ⟨curveSegment (c l) 0 hi, (curveSegment (b l) 0 hi).cast rfl (shift_zero _),
        (Path.segment (0 : ℝ) hi).cast rfl (by simp), ?_,
        fun s => h.lift l _, fun r s => ?_, fun s => ?_⟩
      · intro s s' hs
        replace hs : curveSegment (c l) 0 hi s = curveSegment (c l) 0 hi s' := hs
        obtain ⟨r, -, hr, hrv, hr0, -, he⟩ := exists_curveSegment_eq (c l) h0 s
        obtain ⟨r', -, hr', hrv', hr0', -, he'⟩ := exists_curveSegment_eq (c l) h0 s'
        rw [he, he'] at hs
        rcases eq_or_ne r 0 with rfl | hne
        · rcases eq_or_ne r' 0 with rfl | hne'
          · rw [hr0 rfl, hr0' rfl]
          · exact absurd (hs ▸ (hP.ends _).1) (hint 0 r' (unitInterval.pos_iff_ne_zero.2 hne')
              (hr'.trans_lt h1))
        · have hrr := (hP.interior_injective _ _ _ _ (unitInterval.pos_iff_ne_zero.2 hne)
            (hr.trans_lt h1) hs).2
          have hab : ((0 : I) : ℝ) < hi := h0
          rw [← hrr] at hrv'
          exact Subtype.ext (mul_left_cancel₀ (sub_ne_zero.2 hab.ne')
            (show ((hi : ℝ) - ((0 : I) : ℝ)) * s = ((hi : ℝ) - ((0 : I) : ℝ)) * s' by linarith))
      · have := hsegK 0 0 hi _ s r rfl
        rw [show T 0 = 0 from rfl, shift_zero] at this
        show coverLerp r (curveSegment (b (pos 0)) 0 hi s)
          (chainArc b sh t l (Path.segment (0 : ℝ) hi s)) ∈ K
        rw [show Path.segment (0 : ℝ) hi s =
          (1 - (s : ℝ)) * (((0 : ℕ) : ℝ) + ((0 : I) : ℝ)) + (s : ℝ) * (((0 : ℕ) : ℝ) + hi) by
            simp [Path.segment, AffineMap.lineMap_apply_module]]
        exact this
      · obtain ⟨r, -, hr, -, -, -, he⟩ := exists_curveSegment_eq (c l) h0 s
        rcases eq_or_ne r 0 with rfl | hne
        · exact Or.inl he
        · exact Or.inr (Or.inl ⟨0, le_rfl, r, unitInterval.pos_iff_ne_zero.2 hne,
            hr.trans_lt h1, fun _ => hr, he⟩)
    | succ m ih =>
      intro hm hi h0 h1
      have hm' : m < d := by omega
      obtain ⟨y, Yy, τ, hy, hYy, hτ, hcls⟩ := ih hm' (s₁ m)
        (show (lo m : ℝ) < s₁ m by linarith [hlo m, hs₁h m]) (hs₁ m)
      have h0' : s₀ m < hi := h0
      let seg : Path (c (pos m + sh : ℤ) (s₀ m)) (c (pos (m + 1)) hi) :=
        curveSegment (c (pos (m + 1))) (s₀ m) hi
      let Z₁ : Path (shift (T m) (b (pos m) (s₁ m))) (shift (T (m + 1)) (b (pos m + sh) (s₀ m))) :=
        ((Y m).map (shift (T m)).continuous).cast rfl (shift_shift _ _ _).symm
      let Z₂ : Path (shift (T (m + 1)) (b (pos m + sh) (s₀ m))) (shift (T (m + 1)) (b (pos (m + 1)) hi)) :=
        (curveSegment (b (pos (m + 1))) (s₀ m) hi).map (shift (T (m + 1))).continuous
      have hseg : ∀ s, ∃ r : I, 0 < r ∧ r < 1 ∧ r ≤ hi ∧ seg s = c (pos (m + 1)) r ∧
          (r = s₀ m → s = 0) := fun s => by
        obtain ⟨r, hr, hr', -, hr0, -, he⟩ := exists_curveSegment_eq (c (pos (m + 1))) h0' s
        exact ⟨r, (hs₀ m).trans_le hr, hr'.trans_lt h1, hr', he, hr0⟩
      have hsegi : Injective seg := fun s s' hs => by
        obtain ⟨r, hr, hr', hrv, -, -, he⟩ := exists_curveSegment_eq (c (pos (m + 1))) h0' s
        obtain ⟨r', -, -, hrv', -, -, he'⟩ := exists_curveSegment_eq (c (pos (m + 1))) h0' s'
        have hs' : c (pos (m + 1)) r = c (pos (m + 1)) r' := he.symm.trans (hs.trans he')
        have hrr := (hP.interior_injective _ _ _ _ ((hs₀ m).trans_le hr) (hr'.trans_lt h1) hs').2
        have hab : (s₀ m : ℝ) < hi := h0'
        rw [← hrr] at hrv'
        exact Subtype.ext (mul_left_cancel₀ (sub_ne_zero.2 hab.ne')
          (show ((hi : ℝ) - s₀ m) * s = ((hi : ℝ) - s₀ m) * s' by linarith))
      -- the chord and the next segment meet at their junction only
      have hchord : Injective ((γ m).trans seg) := injective_trans (hγ m) hsegi fun s s' he => by
        obtain ⟨r, hr0, hr1, -, her, hrz⟩ := hseg s'
        rw [her] at he
        rcases eq_or_ne s 0 with rfl | hs0
        · rw [(γ m).source] at he
          exact absurd (hdist' _ hm' _ hm
            (hP.interior_injective _ _ _ _
              (show (0 : ℝ) < s₁ m by linarith [hs₁h m]) (hs₁ m) he).1) (by omega)
        rcases eq_or_ne s 1 with rfl | hs1
        · rw [(γ m).target] at he
          exact ⟨rfl, hrz (hP.interior_injective _ _ _ _ hr0 hr1 he.symm).2⟩
        · exact absurd (he ▸ Or.inr (mem_iUnion.2 ⟨_, mem_range_self r⟩))
            (hAoff m _ (hγin m s (unitInterval.pos_iff_ne_zero.2 hs0)
              (unitInterval.lt_one_iff_ne_one.2 hs1)).1)
      have hnew : ∀ s, ((γ m).trans seg) s = c (pos m) (s₁ m) ∧ s = 0 ∨
          ((γ m).trans seg) s ∈ A m ∨
          ∃ r : I, 0 < r ∧ r < 1 ∧ r ≤ hi ∧ ((γ m).trans seg) s = c (pos (m + 1)) r := fun s => by
        rw [Path.trans_apply]
        split_ifs with hs
        · rcases eq_or_ne (⟨2 * (s : ℝ), by constructor <;> linarith [s.2.1]⟩ : I) 0 with h' | h'
          · refine Or.inl ⟨by rw [h', (γ m).source], Subtype.ext ?_⟩
            have := congrArg Subtype.val h'
            simp only [Icc.coe_zero] at this ⊢
            linarith
          rcases eq_or_ne (⟨2 * (s : ℝ), by constructor <;> linarith [s.2.1]⟩ : I) 1 with h'' | h''
          · exact Or.inr (Or.inr ⟨s₀ m, hs₀ m, show (s₀ m : ℝ) < 1 by linarith [hs₀h m], h0'.le,
              by rw [h'', (γ m).target]; rfl⟩)
          · exact Or.inr (Or.inl (hγin m _ (unitInterval.pos_iff_ne_zero.2 h')
              (unitInterval.lt_one_iff_ne_one.2 h'')).1)
        · obtain ⟨r, a, b', c', d', -⟩ := hseg _
          exact Or.inr (Or.inr ⟨r, a, b', c', d'⟩)
      let τ₁ : Path ((m : ℝ) + s₁ m) (((m + 1 : ℕ) : ℝ) + s₀ m) := Path.segment _ _
      let τ₂ : Path (((m + 1 : ℕ) : ℝ) + s₀ m) (((m + 1 : ℕ) : ℝ) + hi) := Path.segment _ _
      refine ⟨y.trans ((γ m).trans seg), Yy.trans (Z₁.trans Z₂), τ.trans (τ₁.trans τ₂),
        ?_, ?_, fun r s => ?_, ?_⟩
      · refine injective_trans hy hchord fun s s' he => ?_
        rcases hnew s' with ⟨hv, hs'⟩ | hv | ⟨r, hr0, hr1, -, hv⟩
        · rw [hv] at he
          exact ⟨hy (he.trans y.target.symm), hs'⟩
        · exfalso
          rcases hcls s with hc | ⟨i, -, r, -, -, -, hc⟩ | ⟨i, hi', hc⟩
          · refine hAoff m _ hv ?_
            rw [← he, hc]
            exact Or.inl (hP.ends _).1
          · refine hAoff m _ hv ?_
            rw [← he, hc]
            exact Or.inr (mem_iUnion.2 ⟨_, mem_range_self r⟩)
          · exact absurd (hAd i (hi'.trans hm') m hm' _ hc (he ▸ hv)) hi'.ne
        · exfalso
          rw [hv] at he
          rcases hcls s with hc | ⟨i, hi', r', -, -, -, hc⟩ | ⟨i, -, hc⟩
          · refine hint (m + 1) r hr0 hr1 ?_
            rw [← he, hc]
            exact (hP.ends _).1
          · exact absurd (hdist' (m + 1) hm i (by omega)
              (hP.interior_injective _ _ _ _ hr0 hr1 (he.symm.trans hc)).1) (by omega)
          · exact hAoff i _ hc (he ▸ Or.inr (mem_iUnion.2 ⟨_, mem_range_self r⟩))
      · refine hYy.trans (IsSideLift.trans (fun s => ?_) fun s => ?_)
        · show Φ (coverMap (shift (T m) (Y m s))) = j (γ m s)
          rw [coverMap_shift, hYγ m s]
        · show Φ (coverMap (shift (T (m + 1)) (curveSegment (b (pos (m + 1))) (s₀ m) hi s))) = _
          rw [coverMap_shift]
          exact h.lift _ _
      · rw [Path.trans_apply, Path.trans_apply]
        split_ifs with hs
        · exact hτ r _
        rw [Path.trans_apply, Path.trans_apply]
        split_ifs with hs'
        · -- beside the corner both are in the ball
          set w : I := ⟨2 * (2 * (s : ℝ) - 1),
            by constructor <;> linarith [hs, hs']⟩
          have hw : τ₁ w = (1 - (w : ℝ)) * ((m : ℝ) + s₁ m) +
              (w : ℝ) * (((m + 1 : ℕ) : ℝ) + s₀ m) := by
            simp [τ₁, Path.segment, AffineMap.lineMap_apply_module]
          have hball : ∃ z ∈ ball (b (pos m) 1) (ε m),
              chainArc b sh t l (τ₁ w) = shift (T m) z := by
            rcases le_total (τ₁ w) ((m : ℝ) + 1) with hle | hle
            · have hge : (m : ℝ) + s₁ m ≤ τ₁ w := by
                rw [hw]
                push_cast
                nlinarith [w.2.1, (s₁ m).2.2, (s₀ m).2.1]
              refine ⟨b (pos m) ⟨τ₁ w - m, by linarith [(s₁ m).2.1], by linarith⟩,
                hballIn m _ (show (s₁ m : ℝ) ≤ τ₁ w - m by linarith), ?_⟩
              rw [← hchain]
              congr 1
              simp
            · have hge : τ₁ w ≤ (m : ℝ) + 1 + s₀ m := by
                rw [hw]
                push_cast
                nlinarith [w.2.2, (s₁ m).2.2, (s₀ m).2.1]
              refine ⟨shift t (b (pos m + sh) ⟨τ₁ w - (m + 1), by linarith,
                by linarith [(s₀ m).2.2]⟩),
                hballOut m _ (show τ₁ w - ((m : ℝ) + 1) ≤ s₀ m by linarith), ?_⟩
              rw [shift_shift]
              refine Eq.trans ?_ (hchain (m + 1) _)
              congr 1
              push_cast
              ring
          obtain ⟨z, hz, hzw⟩ := hball
          show coverLerp r (shift (T m) (Y m w)) (chainArc b sh t l (τ₁ w)) ∈ K
          rw [hzw, coverLerp_shift]
          exact hKs _ _ (hεK m (coverLerp_mem_ball r (hYball m w) hz))
        · exact hsegK (m + 1) (s₀ m) hi _ _ r
            (by simp [τ₂, Path.segment, AffineMap.lineMap_apply_module])
      · intro s
        rw [Path.trans_apply]
        split_ifs with hs
        · rcases hcls ⟨2 * (s : ℝ), by constructor <;> linarith [s.2.1]⟩ with
            hc | ⟨i, hi', r, a, b', -, hc⟩ | ⟨i, hi', hc⟩
          · exact Or.inl hc
          · exact Or.inr (Or.inl ⟨i, hi'.trans m.le_succ, r, a, b', fun he => by omega, hc⟩)
          · exact Or.inr (Or.inr ⟨i, hi'.trans m.lt_succ_self, hc⟩)
        · rcases hnew ⟨2 * (s : ℝ) - 1, by constructor <;> linarith [s.2.2]⟩ with
            ⟨hv, -⟩ | hv | ⟨r, a, b', c', hv⟩
          · exact Or.inr (Or.inl ⟨m, m.le_succ, s₁ m, show (0 : ℝ) < s₁ m by linarith [hs₁h m],
              hs₁ m, fun he => by omega, hv⟩)
          · exact Or.inr (Or.inr ⟨m, m.lt_succ_self, hv⟩)
          · exact Or.inr (Or.inl ⟨m + 1, le_rfl, r, a, b', fun _ => c', hv⟩)
  -- the last arc
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  let mid : I := ⟨3 / 4, by norm_num, by norm_num⟩
  obtain ⟨y, Yy, τ, hy, hYy, hτ, hcls⟩ := key m (Nat.lt_succ_self m) mid
    (show (lo m : ℝ) < 3 / 4 by linarith [hlo m]) (show (3 / 4 : ℝ) < 1 by norm_num)
  have hend : c (l + (m + 1 : ℕ) * sh : ℤ) 0 = c (pos m) 1 := by
    rw [← sideIndex_eq, h.apply_one_eq hj]
    rfl
  have hEnd : shift ((m + 1 : ℕ) * t) (b (l + (m + 1 : ℕ) * sh) 0) = shift (T m) (b (pos m) 1) := by
    rw [← sideIndex_eq, ← sideTurns_eq, h.glue, shift_shift]
    rfl
  have hmid : mid < 1 := show (3 / 4 : ℝ) < 1 by norm_num
  have hlast : ∀ s, ∃ r : I, mid ≤ r ∧ (r < 1 ∨ (r = 1 ∧ s = 1)) ∧ (r = mid → s = 0) ∧
      curveSegment (c (pos m)) mid 1 s = c (pos m) r := fun s => by
    obtain ⟨r, hr, hr', -, hr0, hr1, he⟩ := exists_curveSegment_eq (c (pos m)) hmid s
    rcases eq_or_ne r 1 with rfl | hne
    · exact ⟨_, hr, Or.inr ⟨rfl, hr1 rfl⟩, hr0, he⟩
    · exact ⟨r, hr, Or.inl (unitInterval.lt_one_iff_ne_one.2 hne), hr0, he⟩
  have hmid0 : (0 : I) < mid := show (0 : ℝ) < 3 / 4 by norm_num
  have hlasti : Injective (curveSegment (c (pos m)) mid 1) := fun s s' hs => by
    obtain ⟨r, hr, -, hrv, -, hrs, he⟩ := exists_curveSegment_eq (c (pos m)) hmid s
    obtain ⟨r', hr', -, hrv', -, hrs', he'⟩ := exists_curveSegment_eq (c (pos m)) hmid s'
    rw [he, he'] at hs
    rcases eq_or_ne r 1 with rfl | hne <;> rcases eq_or_ne r' 1 with rfl | hne'
    · rw [hrs rfl, hrs' rfl]
    · exact absurd (hs ▸ (hP.ends _).2)
        (hint m r' (hmid0.trans_le hr') (unitInterval.lt_one_iff_ne_one.2 hne'))
    · exact absurd (hs.symm ▸ (hP.ends _).2)
        (hint m r (hmid0.trans_le hr) (unitInterval.lt_one_iff_ne_one.2 hne))
    · have hrr := (hP.interior_injective _ _ _ _ (hmid0.trans_le hr)
        (unitInterval.lt_one_iff_ne_one.2 hne) hs).2
      rw [← hrr] at hrv'
      have hab : (mid : ℝ) < ((1 : I) : ℝ) := hmid
      exact Subtype.ext (mul_left_cancel₀ (sub_ne_zero.2 hab.ne')
        (show (((1 : I) : ℝ) - mid) * s = (((1 : I) : ℝ) - mid) * s' by linarith))
  refine ⟨(y.trans (curveSegment (c (pos m)) mid 1)).cast rfl hend,
    (Yy.trans ((curveSegment (b (pos m)) mid 1).map (shift (T m)).continuous)).cast rfl hEnd,
    (τ.trans (Path.segment ((m : ℝ) + mid) ((m : ℝ) + ((1 : I) : ℝ)))).cast rfl (by push_cast; simp),
    ?_, ?_, ?_, fun r s => ?_⟩
  · refine isSimplePath_trans hy hlasti fun s s' he => ?_
    obtain ⟨r, hr, hr1, hrm, her⟩ := hlast s'
    rw [her] at he
    rcases hr1 with hr1 | ⟨rfl, hs'⟩
    · have hr0 : 0 < r := hmid0.trans_le hr
      rcases hcls s with hc | ⟨i, hi, r', hr'0, hr'1, hle, hc⟩ | ⟨i, -, hc⟩
      · refine absurd ?_ (hint m r hr0 hr1)
        rw [← he, hc]
        exact (hP.ends _).1
      · obtain ⟨hpi, hrr⟩ := hP.interior_injective _ _ _ _ hr0 hr1 (he.symm.trans hc)
        have him := hdist' m (Nat.lt_succ_self m) i (by omega) hpi
        have hrmid : r = mid := le_antisymm (hrr ▸ hle him.symm) hr
        refine Or.inl ⟨hy ?_, hrm hrmid⟩
        rw [y.target, he, hrmid]
      · exact absurd (he ▸ Or.inr (mem_iUnion.2 ⟨_, mem_range_self r⟩)) (hAoff i _ hc)
    · refine Or.inr ⟨?_, hs'⟩
      rcases hcls s with hc | ⟨i, -, r', hr'0, hr'1, -, hc⟩ | ⟨i, -, hc⟩
      · exact hy (hc.trans y.source.symm)
      · refine absurd ?_ (hint i r' hr'0 hr'1)
        rw [← hc, he]
        exact (hP.ends _).2
      · exact absurd (he ▸ Or.inl (hP.ends _).2) (hAoff i _ hc)
  · exact hYy.trans fun s => by
      show Φ (coverMap (shift (T m) (curveSegment (b (pos m)) mid 1 s))) = _
      rw [coverMap_shift]
      exact h.lift _ _
  · intro s hs0 hs1 hsP
    rw [Path.cast_coe, Path.trans_apply] at hsP
    split_ifs at hsP with hs
    · rcases hcls ⟨2 * (s : ℝ), by constructor <;> linarith [s.2.1]⟩ with
        hc | ⟨i, -, r, a, b', -, hc⟩ | ⟨i, -, hc⟩
      · have := congrArg Subtype.val (hy (hc.trans y.source.symm))
        simp only [Icc.coe_zero] at this
        exact (ne_of_gt (show (0 : ℝ) < s from hs0)) (by linarith)
      · exact hint i r a b' (hc ▸ hsP)
      · exact hAoff i _ hc (Or.inl hsP)
    · obtain ⟨r, hr, hr1, -, her⟩ := hlast ⟨2 * (s : ℝ) - 1, by constructor <;> linarith [s.2.2]⟩
      rw [her] at hsP
      rcases hr1 with hr1 | ⟨-, hs'⟩
      · exact hint m r (hmid0.trans_le hr) hr1 hsP
      · have := congrArg Subtype.val hs'
        simp only [Icc.coe_one] at this
        exact (ne_of_lt (show (s : ℝ) < 1 from hs1)) (by linarith)
  · rw [Path.cast_coe, Path.cast_coe, Path.trans_apply, Path.trans_apply]
    split_ifs with hs
    · exact hτ r _
    · exact hsegK m mid 1 _ _ r (by simp [Path.segment, AffineMap.lineMap_apply_module])

end IsGraphSide

end Manifold3.SeifertIsotopy

end
