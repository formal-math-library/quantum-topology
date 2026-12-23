/-
Gluing a cabled strand below or above all strands.
-/
import Canon.Lemmas.StrandChord.Sliding
import Canon.Lemmas.StrandChord.GlueLinear

/-!
# Pushing a cabled strand from the bottom to the top

Cable one strand onto a family of strands, one in every glued strand, and glue each of these
copies to the bottom of its strand.  The result does not change when the copies are glued to the
top instead.  The end points of the cabled strand are moved one at a time, the lowest first,
from the very bottom to the very top; such an end point passes every other end point of the
diagram, the other end of its own chord included, and this is a sum of four-term relations.

* `ChordAlgebra.sum_smul_of_ofRaw_push`: the statement for the liftings of a raw chord set, with
  weights that do not depend on the strands of the cabled end points.
* `ChordAlgebra.glue_pull_eq_of_first_of_last`,
  `CompletedChordAlgebra.glue_pull_eq_of_first_of_last`: the statement for the gluing maps.
-/

namespace StrandChord

namespace Diagram

variable {ι μ ν : Type*} [DecidableEq ι]

/-- The places used to push the end points of a cabled strand from the bottom to the top: a
point over the strand `j` goes to the strand given by `q`, to the high height
`4 * h + 2 + 4 * n` if its height `h` is below the threshold `t` and to the low height
`4 * h + 2` otherwise; every other point goes to the place given by `φ`. -/
def pushPt (f : μ → Option ι) (j : ι) (q : μ → ν) (φ : μ × ℕ → ν × ℕ) (n t : ℕ) (z : μ × ℕ) :
    ν × ℕ :=
  if f z.1 = some j then (q z.1, if z.2 < t then 4 * z.2 + 2 + 4 * n else 4 * z.2 + 2) else φ z

/-- The place of a point over the strand `j`. -/
theorem pushPt_of_eq {f : μ → Option ι} {j : ι} (q : μ → ν) (φ : μ × ℕ → ν × ℕ) (n t : ℕ)
    {z : μ × ℕ} (h : f z.1 = some j) :
    pushPt f j q φ n t z = (q z.1, if z.2 < t then 4 * z.2 + 2 + 4 * n else 4 * z.2 + 2) :=
  if_pos h

/-- The place of a point that does not lie over the strand `j`. -/
theorem pushPt_of_ne {f : μ → Option ι} {j : ι} (q : μ → ν) (φ : μ × ℕ → ν × ℕ) (n t : ℕ)
    {z : μ × ℕ} (h : f z.1 ≠ some j) : pushPt f j q φ n t z = φ z :=
  if_neg h

/-- Raising the threshold by one changes nothing at a point that is not over `(j, t)`. -/
theorem pushPt_succ (f : μ → Option ι) (j : ι) (q : μ → ν) (φ : μ × ℕ → ν × ℕ) (n t : ℕ)
    {z : μ × ℕ} (h : f z.1 = some j → z.2 ≠ t) :
    pushPt f j q φ n (t + 1) z = pushPt f j q φ n t z := by
  by_cases hz : f z.1 = some j
  · have := h hz
    rw [pushPt_of_eq q φ n (t + 1) hz, pushPt_of_eq q φ n t hz]
    congr 1
    refine if_congr ⟨fun h' => by omega, fun h' => by omega⟩ rfl rfl
  · rw [pushPt_of_ne q φ n (t + 1) hz, pushPt_of_ne q φ n t hz]

/-- The three cases for the place of a point of height below `N`: over the strand `j` and
pushed to the top, over the strand `j` and still at the bottom, or in the middle. -/
theorem pushPt_cases {f : μ → Option ι} {j : ι} (q : μ → ν) {φ : μ × ℕ → ν × ℕ} {N n : ℕ}
    (hφ : ∀ w : μ × ℕ, w.2 < N → f w.1 ≠ some j →
      (φ w).2 % 4 = 2 ∧ 4 * N < (φ w).2 ∧ (φ w).2 < 4 * n ∧ ∃ a, f a = some j ∧ q a = (φ w).1)
    (t : ℕ) {z : μ × ℕ} (hz : z.2 < N) :
    (f z.1 = some j ∧ z.2 < t ∧ (pushPt f j q φ n t z).1 = q z.1 ∧
        (pushPt f j q φ n t z).2 = 4 * z.2 + 2 + 4 * n) ∨
      (f z.1 = some j ∧ t ≤ z.2 ∧ (pushPt f j q φ n t z).1 = q z.1 ∧
        (pushPt f j q φ n t z).2 = 4 * z.2 + 2) ∨
      (f z.1 ≠ some j ∧ pushPt f j q φ n t z = φ z ∧ (pushPt f j q φ n t z).2 % 4 = 2 ∧
        4 * N < (pushPt f j q φ n t z).2 ∧ (pushPt f j q φ n t z).2 < 4 * n) := by
  by_cases h : f z.1 = some j
  · rw [pushPt_of_eq q φ n t h]
    by_cases hzt : z.2 < t
    · exact Or.inl ⟨h, hzt, rfl, if_pos hzt⟩
    · exact Or.inr (Or.inl ⟨h, not_lt.mp hzt, rfl, if_neg hzt⟩)
  · rw [pushPt_of_ne q φ n t h]
    obtain ⟨h1, h2, h3, -⟩ := hφ z hz h
    exact Or.inr (Or.inr ⟨h, rfl, h1, h2, h3⟩)

/-- Pushing is one-to-one on the points of height below `N`. -/
theorem pushPt_injective_of_lt {f : μ → Option ι} {j : ι} {q : μ → ν} {φ : μ × ℕ → ν × ℕ}
    {N n : ℕ} (hNn : N ≤ n)
    (hq : ∀ a b, f a = some j → f b = some j → q a = q b → a = b)
    (hφ : ∀ w : μ × ℕ, w.2 < N → f w.1 ≠ some j →
      (φ w).2 % 4 = 2 ∧ 4 * N < (φ w).2 ∧ (φ w).2 < 4 * n ∧ ∃ a, f a = some j ∧ q a = (φ w).1)
    (hφinj : ∀ w w' : μ × ℕ, w.2 < N → w'.2 < N → f w.1 ≠ some j → f w'.1 ≠ some j →
      φ w = φ w' → w = w')
    (t : ℕ) {z w : μ × ℕ} (hz : z.2 < N) (hw : w.2 < N)
    (h : pushPt f j q φ n t z = pushPt f j q φ n t w) : z = w := by
  have h1 : (pushPt f j q φ n t z).1 = (pushPt f j q φ n t w).1 := congrArg Prod.fst h
  have h2 : (pushPt f j q φ n t z).2 = (pushPt f j q φ n t w).2 := congrArg Prod.snd h
  rcases pushPt_cases q hφ t hz with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4, a5⟩ <;>
    rcases pushPt_cases q hφ t hw with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4, b5⟩
  · exact Prod.ext (hq _ _ a1 b1 (by rw [← a3, ← b3, h1])) (by omega)
  · omega
  · omega
  · omega
  · exact Prod.ext (hq _ _ a1 b1 (by rw [← a3, ← b3, h1])) (by omega)
  · omega
  · omega
  · omega
  · exact hφinj z w hz hw a1 b1 (by rw [← a2, ← b2, h])

end Diagram

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R] {ι μ ν : Type*} [DecidableEq ι] [DecidableEq μ] [DecidableEq ν]
  [Fintype μ]

/-- One step of pushing, for the chord of the cabled raw chord set `T₀ ∪ {s(v, (j, t))}` that
ends at `(j, t)`, the lowest end point over `j` that is still at the bottom: summed over the
strands `a` over `j`, the diagrams with this end at the very bottom and at the very top have
the same class.  Here `S₂` lies over `T₀`, the other end of the chord lies on the strand `b`
over the strand of `v`, all heights are below `N`, the strands over `j` go to different strands
under `q`, and every other point goes under `φ` to a strand in the image of `q`, at a height
`2` modulo `4` between `4 * N` and `4 * n`. -/
theorem sum_of_ofRaw_push_insert (f : μ → Option ι) (j : ι) {q : μ → ν} {φ : μ × ℕ → ν × ℕ}
    {N n : ℕ} (hNn : N ≤ n)
    (hq : ∀ a b, f a = some j → f b = some j → q a = q b → a = b)
    (hφ : ∀ w : μ × ℕ, w.2 < N → f w.1 ≠ some j →
      (φ w).2 % 4 = 2 ∧ 4 * N < (φ w).2 ∧ (φ w).2 < 4 * n ∧ ∃ a, f a = some j ∧ q a = (φ w).1)
    (hφinj : ∀ w w' : μ × ℕ, w.2 < N → w'.2 < N → f w.1 ≠ some j → f w'.1 ≠ some j →
      φ w = φ w' → w = w')
    {T₀ : Finset (Sym2 (ι × ℕ))} (hT₀ : Raw.IsValid T₀) (hN : ∀ z ∈ Raw.points T₀, z.2 < N)
    {t : ℕ} (ht : t < N) {v : ι × ℕ} (hvN : v.2 < N) (hvt : v ≠ (j, t))
    (hjt : (j, t) ∉ Raw.points T₀) (hv : v ∉ Raw.points T₀)
    {S₂ : Finset (Sym2 (μ × ℕ))} (hS₂ : S₂ ∈ rawLifts f T₀) {b : μ} (hb : f b = some v.1) :
    ∑ a ∈ Finset.univ.filter (fun a => f a = some j),
        of R ν (ofRaw ((insert s((b, v.2), (a, t)) S₂).image
          (Sym2.map (pushPt f j q φ n t)))) =
      ∑ a ∈ Finset.univ.filter (fun a => f a = some j),
        of R ν (ofRaw ((insert s((b, v.2), (a, t)) S₂).image
          (Sym2.map (pushPt f j q φ n (t + 1))))) := by
  set V := S₂.image (Sym2.map (pushPt f j q φ n t)) with hVdef
  set x := pushPt f j q φ n t (b, v.2) with hxdef
  set Fib := (Finset.univ.filter (fun a => f a = some j)).image q with hFib
  have hqmem : ∀ a, f a = some j → q a ∈ Fib := fun a ha =>
    Finset.mem_image_of_mem q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
  -- the end points of `S₂`
  have hS₂pts : ∀ w ∈ Raw.points S₂,
      w.2 < N ∧ (f w.1 = some j → w.2 ≠ t) ∧ ¬ (f w.1 = some v.1 ∧ w.2 = v.2) := by
    intro w hw
    obtain ⟨i, hi, hiw⟩ := exists_of_mem_points_rawLifts f hS₂ hw
    refine ⟨hN _ hiw, fun hj ht' => ?_, fun h => ?_⟩
    · rw [hj] at hi
      rw [← Option.some_injective _ hi, ht'] at hiw
      exact hjt hiw
    · rw [h.1] at hi
      rw [← Option.some_injective _ hi, h.2] at hiw
      exact hv hiw
  have hVpts : ∀ z ∈ Raw.points V, ∃ w ∈ Raw.points S₂, pushPt f j q φ n t w = z := by
    intro z hz
    rw [hVdef, Raw.points_image, Finset.mem_image] at hz
    exact hz
  -- the fixed end of the chord
  have hbj : f b = some j → v.1 = j ∧ v.2 ≠ t := by
    intro h
    rw [hb] at h
    have h1 : v.1 = j := Option.some_injective _ h
    exact ⟨h1, fun h2 => hvt (Prod.ext h1 h2)⟩
  have hxcases := pushPt_cases q hφ t (z := (b, v.2)) hvN
  have hxmod : x.2 % 4 = 2 := by
    rcases hxcases with ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩ | ⟨-, -, e, -, -⟩
    · rw [hxdef, e]
      omega
    · rw [hxdef, e]
      omega
    · exact e
  have hxV : x ∉ Raw.points V := by
    intro hxV
    obtain ⟨w, hw, hwx⟩ := hVpts x hxV
    obtain ⟨hw1, -, hw3⟩ := hS₂pts w hw
    have := pushPt_injective_of_lt hNn hq hφ hφinj t hw1 (w := (b, v.2)) hvN hwx
    subst this
    exact hw3 ⟨hb, rfl⟩
  have hVvalid : Raw.IsValid V :=
    (isValid_of_mem_rawLifts f hT₀ hS₂).image fun z hz w hw hzw =>
      pushPt_injective_of_lt hNn hq hφ hφinj t (hS₂pts z hz).1 (hS₂pts w hw).1 hzw
  -- every end point of `V` lies in the window
  have hVwin : ∀ z ∈ Raw.points V,
      z.1 ∈ Fib ∧ 4 * t + 1 < z.2 ∧ z.2 < 4 * t + 1 + 4 * n ∧ z.2 % 4 = 2 ∧
        z.2 ≠ 4 * t + 1 + 1 ∧ z.2 ≠ 4 * t + 1 + 4 * n + 1 := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hVpts z hz
    obtain ⟨hw1, hw2, -⟩ := hS₂pts w hw
    rcases pushPt_cases q hφ t hw1 with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4, a5⟩
    · rw [a3]
      exact ⟨hqmem _ a1, by omega, by omega, by omega, by omega, by omega⟩
    · have := hw2 a1
      rw [a3]
      exact ⟨hqmem _ a1, by omega, by omega, by omega, by omega, by omega⟩
    · obtain ⟨-, -, -, a, ha, hqa⟩ := hφ w hw1 a1
      refine ⟨?_, by omega, by omega, by omega, by omega, by omega⟩
      rw [a2, ← hqa]
      exact hqmem a ha
  have hVmod : ∀ z ∈ Raw.points V, z.2 % 4 = 2 := fun z hz => (hVwin z hz).2.2.2.1
  -- the two places of the moving end
  have hlow : ∀ k ∈ Fib, (k, 4 * t + 1 + 1) ∉ Raw.points V ∧ x ≠ (k, 4 * t + 1 + 1) := by
    intro k _
    constructor
    · intro h
      exact (hVwin _ h).2.2.2.2.1 rfl
    · intro h
      have e2 : x.2 = 4 * t + 1 + 1 := congrArg Prod.snd h
      rcases hxcases with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4, a5⟩
      · rw [hxdef, a4] at e2
        simp only at e2 a2
        omega
      · obtain ⟨-, h6⟩ := hbj a1
        rw [hxdef, a4] at e2
        simp only at e2
        omega
      · rw [hxdef] at e2
        omega
  have hhigh : ∀ k ∈ Fib,
      (k, 4 * t + 1 + 4 * n + 1) ∉ Raw.points V ∧ x ≠ (k, 4 * t + 1 + 4 * n + 1) := by
    intro k _
    constructor
    · intro h
      exact (hVwin _ h).2.2.2.2.2 rfl
    · intro h
      have e2 : x.2 = 4 * t + 1 + 4 * n + 1 := congrArg Prod.snd h
      rcases hxcases with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4, a5⟩
      · obtain ⟨-, h6⟩ := hbj a1
        rw [hxdef, a4] at e2
        simp only at e2
        omega
      · rw [hxdef, a4] at e2
        simp only at e2 a2
        omega
      · rw [hxdef] at e2
        omega
  have hwin : ∀ c ∈ V, ∀ z ∈ c, ∀ w ∈ c, z.1 ∈ Fib ∧ 4 * t + 1 < z.2 ∧ z.2 < 4 * t + 1 + 4 * n →
      w.1 ∈ Fib ∧ 4 * t + 1 < w.2 ∧ w.2 < 4 * t + 1 + 4 * n := by
    intro c hc z _ w hw _
    have := hVwin w (Raw.mem_points.mpr ⟨c, hc, hw⟩)
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  have key := sum_of_insert_eq_of_window' R hVvalid hVmod hxmod hxV Fib (lo := 4 * t + 1)
    (by omega) n hlow hhigh hwin
  -- the two sides are the two sides of the raw sliding lemma
  have hqinj : Set.InjOn q (Finset.univ.filter (fun a => f a = some j) : Set μ) := by
    intro a ha b' hb' hab
    exact hq a b' (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb').2 hab
  have eL : ∀ a ∈ Finset.univ.filter (fun a => f a = some j),
      (insert s((b, v.2), (a, t)) S₂).image (Sym2.map (pushPt f j q φ n t)) =
        insert s(x, (q a, 4 * t + 1 + 1)) V := by
    intro a ha
    have haj : f a = some j := (Finset.mem_filter.mp ha).2
    have e : pushPt f j q φ n t (a, t) = (q a, 4 * t + 1 + 1) := by
      rw [pushPt_of_eq q φ n t (z := (a, t)) haj]
      simp only [lt_irrefl, if_false]
    rw [Finset.image_insert, Sym2.map_mk, e]
  have eR : ∀ a ∈ Finset.univ.filter (fun a => f a = some j),
      (insert s((b, v.2), (a, t)) S₂).image (Sym2.map (pushPt f j q φ n (t + 1))) =
        insert s(x, (q a, 4 * t + 1 + 4 * n + 1)) V := by
    intro a ha
    have haj : f a = some j := (Finset.mem_filter.mp ha).2
    have e : pushPt f j q φ n (t + 1) (a, t) = (q a, 4 * t + 1 + 4 * n + 1) := by
      rw [pushPt_of_eq q φ n (t + 1) (z := (a, t)) haj]
      simp only [Nat.lt_succ_self, if_true]
      refine Prod.ext rfl ?_
      simp only
      omega
    have e' : pushPt f j q φ n (t + 1) (b, v.2) = x :=
      pushPt_succ f j q φ n t fun h => (hbj h).2
    have e'' : S₂.image (Sym2.map (pushPt f j q φ n (t + 1))) = V :=
      Raw.image_map_congr fun z hz => pushPt_succ f j q φ n t (hS₂pts z hz).2.1
    rw [Finset.image_insert, Sym2.map_mk, e, e', e'']
  calc ∑ a ∈ Finset.univ.filter (fun a => f a = some j),
        of R ν (ofRaw ((insert s((b, v.2), (a, t)) S₂).image
          (Sym2.map (pushPt f j q φ n t))))
      = ∑ a ∈ Finset.univ.filter (fun a => f a = some j),
          of R ν (ofRaw (insert s(x, (q a, 4 * t + 1 + 1)) V)) :=
        Finset.sum_congr rfl fun a ha => by rw [eL a ha]
    _ = ∑ k ∈ Fib, of R ν (ofRaw (insert s(x, (k, 4 * t + 1 + 1)) V)) :=
        (Finset.sum_image (f := fun k => of R ν (ofRaw (insert s(x, (k, 4 * t + 1 + 1)) V)))
          hqinj).symm
    _ = ∑ k ∈ Fib, of R ν (ofRaw (insert s(x, (k, 4 * t + 1 + 4 * n + 1)) V)) := key.symm
    _ = ∑ a ∈ Finset.univ.filter (fun a => f a = some j),
          of R ν (ofRaw (insert s(x, (q a, 4 * t + 1 + 4 * n + 1)) V)) :=
        Finset.sum_image
          (f := fun k => of R ν (ofRaw (insert s(x, (k, 4 * t + 1 + 4 * n + 1)) V))) hqinj
    _ = ∑ a ∈ Finset.univ.filter (fun a => f a = some j),
          of R ν (ofRaw ((insert s((b, v.2), (a, t)) S₂).image
            (Sym2.map (pushPt f j q φ n (t + 1))))) :=
        Finset.sum_congr rfl fun a ha => by rw [eR a ha]

/-- One step of pushing: raising the threshold by one does not change the weighted sum of the
classes of the pushed copies of the sets of chords lying over `T`, when the weights do not
depend on the strands of the end points over `j`. -/
theorem sum_smul_of_ofRaw_push_succ (f : μ → Option ι) (j : ι) {q : μ → ν} {φ : μ × ℕ → ν × ℕ}
    {N n : ℕ} (hNn : N ≤ n)
    (hq : ∀ a b, f a = some j → f b = some j → q a = q b → a = b)
    (hφ : ∀ w : μ × ℕ, w.2 < N → f w.1 ≠ some j →
      (φ w).2 % 4 = 2 ∧ 4 * N < (φ w).2 ∧ (φ w).2 < 4 * n ∧ ∃ a, f a = some j ∧ q a = (φ w).1)
    (hφinj : ∀ w w' : μ × ℕ, w.2 < N → w'.2 < N → f w.1 ≠ some j → f w'.1 ≠ some j →
      φ w = φ w' → w = w')
    {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T) (hN : ∀ z ∈ Raw.points T, z.2 < N)
    (c : Finset (Sym2 (μ × ℕ)) → ℤ)
    (hc : ∀ (S₂ : Finset (Sym2 (μ × ℕ))) (x : μ × ℕ) (a a' : μ) (t : ℕ), f a = some j →
      f a' = some j → c (insert s(x, (a, t)) S₂) = c (insert s(x, (a', t)) S₂)) (t : ℕ) :
    ∑ S ∈ rawLifts f T, c S • of R ν (ofRaw (S.image (Sym2.map (pushPt f j q φ n t)))) =
      ∑ S ∈ rawLifts f T,
        c S • of R ν (ofRaw (S.image (Sym2.map (pushPt f j q φ n (t + 1))))) := by
  by_cases hjt : (j, t) ∈ Raw.points T
  · obtain ⟨c₀, hc₀, hjc⟩ := Raw.mem_points.mp hjt
    obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp hjc
    rw [Sym2.eq_swap] at hc₀
    have hvt : v ≠ (j, t) := fun h => hT.1 _ hc₀ (Sym2.mk_isDiag_iff.mpr h)
    obtain ⟨T₀, hT₀def⟩ : ∃ T₀, T₀ = T.erase s(v, (j, t)) := ⟨_, rfl⟩
    have hsub : T₀ ⊆ T := hT₀def ▸ Finset.erase_subset _ _
    have hT₀ : Raw.IsValid T₀ := hT.subset hsub
    have hpts : ∀ z ∈ Raw.points T₀, z ∈ Raw.points T := by
      intro z hz
      obtain ⟨c', hc', hzc'⟩ := Raw.mem_points.mp hz
      exact Raw.mem_points.mpr ⟨c', hsub hc', hzc'⟩
    have hnot : ∀ z ∈ s(v, (j, t)), z ∉ Raw.points T₀ := by
      intro z hz h
      obtain ⟨c', hc', hzc'⟩ := Raw.mem_points.mp h
      rw [hT₀def] at hc'
      exact (Finset.ne_of_mem_erase hc')
        (hT.eq_of_mem (Finset.mem_of_mem_erase hc') hc₀ hzc' hz)
    have hvN : v.2 < N := hN v (Raw.mem_points.mpr ⟨_, hc₀, Sym2.mem_mk_left _ _⟩)
    have htN : t < N := hN (j, t) hjt
    have hTeq : T = {s(v, (j, t))} ∪ T₀ := by
      rw [← Finset.insert_eq, hT₀def, Finset.insert_erase hc₀]
    have hdisj : Disjoint ({s(v, (j, t))} : Finset (Sym2 (ι × ℕ))) T₀ := by
      rw [hT₀def]
      exact Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)
    have key : ∀ G : Finset (Sym2 (μ × ℕ)) → ChordAlgebra R ν,
        ∑ S ∈ rawLifts f T, G S =
          ∑ b ∈ Finset.univ.filter (fun b => f b = some v.1), ∑ S₂ ∈ rawLifts f T₀,
            ∑ a ∈ Finset.univ.filter (fun a => f a = some j),
              G (insert s((b, v.2), (a, t)) S₂) := by
      intro G
      rw [hTeq, sum_rawLifts_union f hdisj, sum_rawLifts_singleton f hvt]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S₂ _ => Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.insert_eq]
    rw [key, key]
    refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun S₂ hS₂ => ?_
    rcases (Finset.univ.filter (fun a => f a = some j)).eq_empty_or_nonempty with he | ⟨a₀, ha₀⟩
    · rw [he, Finset.sum_empty, Finset.sum_empty]
    · have hc' : ∀ a ∈ Finset.univ.filter (fun a => f a = some j),
          c (insert s((b, v.2), (a, t)) S₂) = c (insert s((b, v.2), (a₀, t)) S₂) := fun a ha =>
        hc S₂ (b, v.2) a a₀ t (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp ha₀).2
      calc ∑ a ∈ Finset.univ.filter (fun a => f a = some j),
            c (insert s((b, v.2), (a, t)) S₂) • of R ν (ofRaw
              ((insert s((b, v.2), (a, t)) S₂).image (Sym2.map (pushPt f j q φ n t))))
          = ∑ a ∈ Finset.univ.filter (fun a => f a = some j),
              c (insert s((b, v.2), (a₀, t)) S₂) • of R ν (ofRaw
                ((insert s((b, v.2), (a, t)) S₂).image (Sym2.map (pushPt f j q φ n t)))) :=
            Finset.sum_congr rfl fun a ha => by rw [hc' a ha]
        _ = c (insert s((b, v.2), (a₀, t)) S₂) •
              ∑ a ∈ Finset.univ.filter (fun a => f a = some j), of R ν (ofRaw
                ((insert s((b, v.2), (a, t)) S₂).image (Sym2.map (pushPt f j q φ n t)))) :=
            Finset.smul_sum.symm
        _ = c (insert s((b, v.2), (a₀, t)) S₂) •
              ∑ a ∈ Finset.univ.filter (fun a => f a = some j), of R ν (ofRaw
                ((insert s((b, v.2), (a, t)) S₂).image
                  (Sym2.map (pushPt f j q φ n (t + 1))))) := by
            rw [sum_of_ofRaw_push_insert R f j hNn hq hφ hφinj hT₀
              (fun z hz => hN z (hpts z hz)) htN hvN hvt (hnot _ (Sym2.mem_mk_right _ _))
              (hnot _ (Sym2.mem_mk_left _ _)) hS₂ (Finset.mem_filter.mp hb).2]
        _ = ∑ a ∈ Finset.univ.filter (fun a => f a = some j),
              c (insert s((b, v.2), (a₀, t)) S₂) • of R ν (ofRaw
                ((insert s((b, v.2), (a, t)) S₂).image
                  (Sym2.map (pushPt f j q φ n (t + 1))))) :=
            Finset.smul_sum
        _ = ∑ a ∈ Finset.univ.filter (fun a => f a = some j),
              c (insert s((b, v.2), (a, t)) S₂) • of R ν (ofRaw
                ((insert s((b, v.2), (a, t)) S₂).image
                  (Sym2.map (pushPt f j q φ n (t + 1))))) :=
            Finset.sum_congr rfl fun a ha => by rw [hc' a ha]
  · refine Finset.sum_congr rfl fun S hS => ?_
    have e : S.image (Sym2.map (pushPt f j q φ n (t + 1))) =
        S.image (Sym2.map (pushPt f j q φ n t)) := by
      refine Raw.image_map_congr fun z hz => pushPt_succ f j q φ n t fun hzj hzt => ?_
      obtain ⟨i, hi, hiz⟩ := exists_of_mem_points_rawLifts f hS hz
      rw [hzj] at hi
      rw [← Option.some_injective _ hi, hzt] at hiz
      exact hjt hiz
    rw [e]

/-- Pushing for raw chord sets: the weighted sum of the classes of the diagrams of the sets of
chords lying over `T` is the same with the end points over the strand `j` placed, in their
order, at the very bottom and at the very top of the strands given by `q`, when these strands
are different for different strands over `j`, every other end point lies, under `φ`, on one of
them, and the weights do not depend on the strands of the end points over `j`. -/
theorem sum_smul_of_ofRaw_push (f : μ → Option ι) (j : ι) {q : μ → ν} {φ : μ × ℕ → ν × ℕ}
    {N n : ℕ} (hNn : N ≤ n)
    (hq : ∀ a b, f a = some j → f b = some j → q a = q b → a = b)
    (hφ : ∀ w : μ × ℕ, w.2 < N → f w.1 ≠ some j →
      (φ w).2 % 4 = 2 ∧ 4 * N < (φ w).2 ∧ (φ w).2 < 4 * n ∧ ∃ a, f a = some j ∧ q a = (φ w).1)
    (hφinj : ∀ w w' : μ × ℕ, w.2 < N → w'.2 < N → f w.1 ≠ some j → f w'.1 ≠ some j →
      φ w = φ w' → w = w')
    {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T) (hN : ∀ z ∈ Raw.points T, z.2 < N)
    (c : Finset (Sym2 (μ × ℕ)) → ℤ)
    (hc : ∀ (S₂ : Finset (Sym2 (μ × ℕ))) (x : μ × ℕ) (a a' : μ) (t : ℕ), f a = some j →
      f a' = some j → c (insert s(x, (a, t)) S₂) = c (insert s(x, (a', t)) S₂)) (t : ℕ) :
    ∑ S ∈ rawLifts f T, c S • of R ν (ofRaw (S.image (Sym2.map (pushPt f j q φ n 0)))) =
      ∑ S ∈ rawLifts f T, c S • of R ν (ofRaw (S.image (Sym2.map (pushPt f j q φ n t)))) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [ih, sum_smul_of_ofRaw_push_succ R f j hNn hq hφ hφinj hT hN c hc t]

end ChordAlgebra

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R] {ι κ ι₀ : Type*} [DecidableEq ι] [DecidableEq κ]
  [DecidableEq ι₀] [Fintype ι]

/-- Pushing, for the class of a diagram. -/
theorem glue_pull_of_eq_of_first_of_last {p p' : ι → κ × ℕ} (hp : Function.Injective p)
    (hp' : Function.Injective p') {r : ι → Bool} {f : ι → Option ι₀} {j : ι₀}
    (hr : ∀ a, f a = some j → r a = false)
    (hinj : ∀ a b, f a = some j → f b = some j → (p a).1 = (p b).1 → a = b)
    (hcov : ∀ a, ∃ c, f c = some j ∧ (p c).1 = (p a).1)
    (hfst : ∀ a, (p' a).1 = (p a).1)
    (hlow : ∀ c a, f c = some j → a ≠ c → (p a).1 = (p c).1 → (p c).2 < (p a).2)
    (hhigh : ∀ c a, f c = some j → a ≠ c → (p a).1 = (p c).1 → (p' a).2 < (p' c).2)
    (hrest : ∀ a b, f a ≠ some j → f b ≠ some j → (p a).1 = (p b).1 →
      (p' a).2 < (p' b).2 → (p a).2 < (p b).2)
    (D : Diagram ι₀) :
    glue R p r (pull R f (of R ι₀ D)) = glue R p' r (pull R f (of R ι₀ D)) := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ z ∈ Raw.points D.chords, z.2 < N :=
    ⟨(Raw.points D.chords).sup Prod.snd + 1, fun z hz => Nat.lt_succ_of_le (snd_le_sup hz)⟩
  obtain ⟨P, hP⟩ : ∃ P, ∀ a, (p a).2 ≤ P :=
    ⟨Finset.univ.sup fun a => (p a).2, fun a => Finset.le_sup (f := fun a => (p a).2)
      (Finset.mem_univ a)⟩
  obtain ⟨n, hn⟩ : ∃ n, n = (P + 1) * (2 * N) + N + 1 := ⟨_, rfl⟩
  have hNn : N ≤ n := by omega
  obtain ⟨q, hqdef⟩ : ∃ q : ι → κ, q = fun a => (p a).1 := ⟨_, rfl⟩
  obtain ⟨φ, hφdef⟩ : ∃ φ : ι × ℕ → κ × ℕ, φ = fun z =>
      ((glueRaw p r N z).1, 4 * (glueRaw p r N z).2 + 4 * N + 2) := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : Finset (Sym2 (ι × ℕ)) → ℤ, c = fun S =>
      (-1) ^ ((Raw.points S).filter (fun z => r z.1 = true)).card := ⟨_, rfl⟩
  -- the places of the points that are not cabled
  have hφ1 : ∀ w : ι × ℕ, (φ w).1 = (p w.1).1 := fun w => by rw [hφdef]; rfl
  have hφ2 : ∀ w : ι × ℕ, (φ w).2 =
      4 * ((p w.1).2 * (2 * N) + if r w.1 then N - w.2 else w.2) + 4 * N + 2 := fun w => by
    rw [hφdef]
    rfl
  have hφ : ∀ w : ι × ℕ, w.2 < N → f w.1 ≠ some j →
      (φ w).2 % 4 = 2 ∧ 4 * N < (φ w).2 ∧ (φ w).2 < 4 * n ∧ ∃ a, f a = some j ∧ q a = (φ w).1 := by
    intro w hw _
    have h1 : (p w.1).2 * (2 * N) ≤ P * (2 * N) := Nat.mul_le_mul_right _ (hP w.1)
    have h2 : (P + 1) * (2 * N) = P * (2 * N) + 2 * N := by ring
    have h3 : (if r w.1 then N - w.2 else w.2) ≤ N := by split_ifs <;> omega
    obtain ⟨a, ha, hqa⟩ := hcov w.1
    refine ⟨by rw [hφ2]; omega, by rw [hφ2]; omega, by rw [hφ2]; omega, a, ha, ?_⟩
    rw [hφ1, hqdef]
    exact hqa
  have hφinj : ∀ w w' : ι × ℕ, w.2 < N → w'.2 < N → f w.1 ≠ some j → f w'.1 ≠ some j →
      φ w = φ w' → w = w' := by
    intro w w' hw hw' _ _ h
    have h1 : (φ w).1 = (φ w').1 := congrArg Prod.fst h
    have h2 : (φ w).2 = (φ w').2 := congrArg Prod.snd h
    rw [hφ1, hφ1] at h1
    rw [hφ2, hφ2] at h2
    refine glueRaw_inj hp r hw hw' (Prod.ext h1 ?_)
    show (p w.1).2 * (2 * N) + (if r w.1 then N - w.2 else w.2) =
      (p w'.1).2 * (2 * N) + (if r w'.1 then N - w'.2 else w'.2)
    omega
  have hq : ∀ a b, f a = some j → f b = some j → q a = q b → a = b := by
    intro a b ha hb hab
    rw [hqdef] at hab
    exact hinj a b ha hb hab
  have hc : ∀ (S₂ : Finset (Sym2 (ι × ℕ))) (x : ι × ℕ) (a a' : ι) (t : ℕ), f a = some j →
      f a' = some j → c (insert s(x, (a, t)) S₂) = c (insert s(x, (a', t)) S₂) := by
    have key : ∀ (S₂ : Finset (Sym2 (ι × ℕ))) (x : ι × ℕ) (a : ι) (t : ℕ), f a = some j →
        (Raw.points (insert s(x, (a, t)) S₂)).filter (fun z => r z.1 = true) =
          (({x} : Finset (ι × ℕ)) ∪ Raw.points S₂).filter (fun z => r z.1 = true) := by
      intro S₂ x a t ha
      have hra : ¬ r (a, t).1 = true := by
        rw [hr a ha]
        exact Bool.false_ne_true
      rw [Raw.points_insert, Sym2.toFinset_mk_eq, Finset.filter_union, Finset.filter_union,
        Finset.filter_insert, Finset.filter_singleton, if_neg hra, Finset.filter_singleton]
      split_ifs <;> simp
    intro S₂ x a a' t ha ha'
    rw [hcdef]
    simp only
    rw [key S₂ x a t ha, key S₂ x a' t ha']
  -- the liftings
  have hSv : ∀ S ∈ rawLifts f D.chords, Raw.IsValid S := fun S hS =>
    isValid_of_mem_rawLifts f D.isValid_chords hS
  have hSN : ∀ S ∈ rawLifts f D.chords, ∀ z ∈ Raw.points S, z.2 < N := by
    intro S hS z hz
    obtain ⟨i, -, hiz⟩ := exists_of_mem_points_rawLifts f hS hz
    exact hN _ hiz
  -- the order of the places of two points in the middle
  have hmid : ∀ x y : ι × ℕ, x.2 < N → y.2 < N → (p x.1).2 < (p y.1).2 → (φ x).2 < (φ y).2 := by
    intro x y hx hy hlt
    have h1 : (p x.1).2 * (2 * N) + 2 * N ≤ (p y.1).2 * (2 * N) := by
      calc (p x.1).2 * (2 * N) + 2 * N = ((p x.1).2 + 1) * (2 * N) := by ring
        _ ≤ (p y.1).2 * (2 * N) := Nat.mul_le_mul_right _ hlt
    rw [hφ2, hφ2]
    split_ifs <;> omega
  have hpiece : ∀ x y : ι × ℕ, y.2 < N → x.1 = y.1 → x.2 < y.2 →
      if r x.1 then (φ y).2 < (φ x).2 else (φ x).2 < (φ y).2 := by
    intro x y hy hxy hlt
    rw [hφ2, hφ2, ← hxy]
    split_ifs <;> omega
  -- the two gluings of a lifting
  have h0 : ∀ S ∈ rawLifts f D.chords,
      (ofRaw S).glue p r = ofRaw (S.image (Sym2.map (pushPt f j q φ n 0))) := by
    intro S hS
    refine glue_ofRaw (hSv S hS) hp r ?_ ?_ ?_
    · intro x hx
      rcases pushPt_cases q hφ 0 (hSN S hS x hx) with ⟨-, -, a3, -⟩ | ⟨-, -, a3, -⟩ | ⟨-, a2, -⟩
      · rw [a3, hqdef]
      · rw [a3, hqdef]
      · rw [a2, hφ1]
    · intro x hx y hy hs hlt
      have hx' := hSN S hS x hx
      have hy' := hSN S hS y hy
      rcases pushPt_cases q hφ 0 hx' with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ |
          ⟨a1, a2, a3, a4, a5⟩ <;>
        rcases pushPt_cases q hφ 0 hy' with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ |
          ⟨b1, b2, b3, b4, b5⟩
      · omega
      · omega
      · omega
      · omega
      · have := hinj _ _ a1 b1 hs
        rw [this] at hlt
        exact absurd hlt (lt_irrefl _)
      · omega
      · omega
      · have hne : x.1 ≠ y.1 := fun h => a1 (h ▸ b1)
        have := hlow y.1 x.1 b1 hne hs
        omega
      · rw [a2, b2]
        exact hmid x y hx' hy' hlt
    · intro x hx y hy hxy hlt
      have hx' := hSN S hS x hx
      have hy' := hSN S hS y hy
      rcases pushPt_cases q hφ 0 hx' with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ |
          ⟨a1, a2, a3, a4, a5⟩ <;>
        rcases pushPt_cases q hφ 0 hy' with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ |
          ⟨b1, b2, b3, b4, b5⟩
      · omega
      · omega
      · omega
      · omega
      · rw [if_neg (by rw [hr _ a1]; exact Bool.false_ne_true)]
        omega
      · exact absurd (hxy ▸ a1) b1
      · omega
      · exact absurd (hxy ▸ b1) a1
      · rw [a2, b2]
        exact hpiece x y hy' hxy hlt
  have h1 : ∀ S ∈ rawLifts f D.chords,
      (ofRaw S).glue p' r = ofRaw (S.image (Sym2.map (pushPt f j q φ n N))) := by
    intro S hS
    refine glue_ofRaw (hSv S hS) hp' r ?_ ?_ ?_
    · intro x hx
      rw [hfst]
      rcases pushPt_cases q hφ N (hSN S hS x hx) with ⟨-, -, a3, -⟩ | ⟨-, -, a3, -⟩ | ⟨-, a2, -⟩
      · rw [a3, hqdef]
      · rw [a3, hqdef]
      · rw [a2, hφ1]
    · intro x hx y hy hs hlt
      rw [hfst, hfst] at hs
      have hx' := hSN S hS x hx
      have hy' := hSN S hS y hy
      rcases pushPt_cases q hφ N hx' with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ |
          ⟨a1, a2, a3, a4, a5⟩ <;>
        rcases pushPt_cases q hφ N hy' with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ |
          ⟨b1, b2, b3, b4, b5⟩
      · have := hinj _ _ a1 b1 hs
        rw [this] at hlt
        exact absurd hlt (lt_irrefl _)
      · omega
      · have hne : y.1 ≠ x.1 := fun h => b1 (h ▸ a1)
        have := hhigh x.1 y.1 a1 hne hs.symm
        omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · rw [a2, b2]
        exact hmid x y hx' hy' (hrest x.1 y.1 a1 b1 hs hlt)
    · intro x hx y hy hxy hlt
      have hx' := hSN S hS x hx
      have hy' := hSN S hS y hy
      rcases pushPt_cases q hφ N hx' with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ |
          ⟨a1, a2, a3, a4, a5⟩ <;>
        rcases pushPt_cases q hφ N hy' with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ |
          ⟨b1, b2, b3, b4, b5⟩
      · rw [if_neg (by rw [hr _ a1]; exact Bool.false_ne_true)]
        omega
      · omega
      · exact absurd (hxy ▸ a1) b1
      · omega
      · omega
      · omega
      · exact absurd (hxy ▸ b1) a1
      · omega
      · rw [a2, b2]
        exact hpiece x y hy' hxy hlt
  have hsign : ∀ S ∈ rawLifts f D.chords, glueSign r (ofRaw S) = c S := by
    intro S hS
    rw [glueSign_ofRaw (hSv S hS) r, hcdef]
  rw [pull_of, sum_map_lifts, map_sum, map_sum]
  calc ∑ S ∈ rawLifts f D.chords, glue R p r (of R ι (ofRaw S))
      = ∑ S ∈ rawLifts f D.chords,
          c S • of R κ (ofRaw (S.image (Sym2.map (pushPt f j q φ n 0)))) :=
        Finset.sum_congr rfl fun S hS => by rw [glue_of R hp r, hsign S hS, h0 S hS]
    _ = ∑ S ∈ rawLifts f D.chords,
          c S • of R κ (ofRaw (S.image (Sym2.map (pushPt f j q φ n N)))) :=
        sum_smul_of_ofRaw_push R f j hNn hq hφ hφinj D.isValid_chords hN c hc N
    _ = ∑ S ∈ rawLifts f D.chords, glue R p' r (of R ι (ofRaw S)) :=
        Finset.sum_congr rfl fun S hS => by rw [glue_of R hp' r, hsign S hS, h1 S hS]

/-- Pushing a cabled strand from the bottom to the top.  Let the strands over `j` be pieces
that are not turned, exactly one in every glued strand.  If each of them is the first piece of
its strand for the gluing `p` and the last piece for the gluing `p'`, and the two gluings put
the other pieces in the same order, then they agree on every element cabled along `f`. -/
theorem glue_pull_eq_of_first_of_last {p p' : ι → κ × ℕ} (hp : Function.Injective p)
    (hp' : Function.Injective p') {r : ι → Bool} {f : ι → Option ι₀} {j : ι₀}
    (hr : ∀ a, f a = some j → r a = false)
    (hinj : ∀ a b, f a = some j → f b = some j → (p a).1 = (p b).1 → a = b)
    (hcov : ∀ a, ∃ c, f c = some j ∧ (p c).1 = (p a).1)
    (hfst : ∀ a, (p' a).1 = (p a).1)
    (hlow : ∀ c a, f c = some j → a ≠ c → (p a).1 = (p c).1 → (p c).2 < (p a).2)
    (hhigh : ∀ c a, f c = some j → a ≠ c → (p a).1 = (p c).1 → (p' a).2 < (p' c).2)
    (hrest : ∀ a b, f a ≠ some j → f b ≠ some j → (p a).1 = (p b).1 →
      (p' a).2 < (p' b).2 → (p a).2 < (p b).2)
    (y : ChordAlgebra R ι₀) : glue R p r (pull R f y) = glue R p' r (pull R f y) := by
  have hy : y ∈ Submodule.span R (Set.range (of R ι₀)) := by
    rw [span_range_of]
    exact Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D, rfl⟩ := hy
    exact glue_pull_of_eq_of_first_of_last R hp hp' hr hinj hcov hfst hlow hhigh hrest D
  | zero => simp only [map_zero]
  | add y₁ y₂ _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | smul c y _ h => simp only [map_smul, h]

end ChordAlgebra

namespace CompletedChordAlgebra

variable (R : Type*) [CommRing R] {ι κ ι₀ : Type*} [DecidableEq ι] [DecidableEq κ]
  [DecidableEq ι₀] [Fintype ι]

/-- Pushing a cabled strand from the bottom to the top, on the completed algebras.  Let the
strands over `j` be pieces that are not turned, exactly one in every glued strand.  If each of
them is the first piece of its strand for the gluing `p` and the last piece for the gluing
`p'`, and the two gluings put the other pieces in the same order, then they agree on every
element cabled along `f`. -/
theorem glue_pull_eq_of_first_of_last {p p' : ι → κ × ℕ} (hp : Function.Injective p)
    (hp' : Function.Injective p') {r : ι → Bool} {f : ι → Option ι₀} {j : ι₀}
    (hr : ∀ a, f a = some j → r a = false)
    (hinj : ∀ a b, f a = some j → f b = some j → (p a).1 = (p b).1 → a = b)
    (hcov : ∀ a, ∃ c, f c = some j ∧ (p c).1 = (p a).1)
    (hfst : ∀ a, (p' a).1 = (p a).1)
    (hlow : ∀ c a, f c = some j → a ≠ c → (p a).1 = (p c).1 → (p c).2 < (p a).2)
    (hhigh : ∀ c a, f c = some j → a ≠ c → (p a).1 = (p c).1 → (p' a).2 < (p' c).2)
    (hrest : ∀ a b, f a ≠ some j → f b ≠ some j → (p a).1 = (p b).1 →
      (p' a).2 < (p' b).2 → (p a).2 < (p b).2)
    (y : CompletedChordAlgebra R ι₀) : glue R p r (pull R f y) = glue R p' r (pull R f y) := by
  apply GradedCompletion.ext
  intro d
  rw [component_glue, component_glue, component_pull]
  exact ChordAlgebra.glue_pull_eq_of_first_of_last R hp hp' hr hinj hcov hfst hlow hhigh hrest _

end CompletedChordAlgebra

end StrandChord
