/-
The lattice of the n-triangulated triangle, its rotation, and the regions cut off by paths.
-/
import Canon.Lemmas.QuantumTrace.SLn.TransportAlgebra
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# The lattice of the triangle and the regions of transport paths

`SLnTriangle.Point n` is the set of the small vertices of the `n`-triangulated triangle, corners
included, written `(M, j)` as in `Canon.Lemmas.QuantumTrace.SLn.TriangleForm`.  Its rotation
`SLnTriangle.rotate` moves the corner `v₃` to the corner `v₁`.

The transport path with source `I` and sink `J` is determined by the set of the points on its
left, and the sets so obtained are exactly those with two closure properties and prescribed
traces on the three sides (`SLnTriangle.IsRegion`).  So the exponents that occur in an entry of
the transport matrix are known without reference to paths
(`SLnTriangle.mem_pathExponents_iff`), each occurring once.
-/

open Finset

namespace SLnTriangle

/-- The small vertices of the `n`-triangulated triangle, corners included. -/
abbrev Point (n : ℕ) : Type := {p : ℕ × ℕ // p.2 ≤ p.1 ∧ p.1 ≤ n}

/-- The restriction of a function on pairs to the small vertices. -/
def onPoints (n : ℕ) : (ℕ → ℕ → ℤ) →+ (Point n → ℤ) :=
  AddMonoidHom.mk' (fun (a : ℕ → ℕ → ℤ) (p : Point n) => a p.1.1 p.1.2) fun _ _ => rfl

/-- A function of two indices restricted to the points of the triangle. -/
theorem onPoints_apply (n : ℕ) (a : ℕ → ℕ → ℤ) (p : Point n) :
    onPoints n a p = a p.1.1 p.1.2 := rfl

/-- The extension by zero of a function on the small vertices. -/
def extend (n : ℕ) (a : Point n → ℤ) (M j : ℕ) : ℤ :=
  if h : j ≤ M ∧ M ≤ n then a ⟨(M, j), h⟩ else 0

/-- The rotation of the triangle, which moves `v₃` to `v₁`: it sends `(M, j)` to
`(n - j, M - j)`. -/
def rotate (n : ℕ) (p : Point n) : Point n :=
  ⟨(n - p.1.2, p.1.1 - p.1.2), by obtain ⟨h1, h2⟩ := p.2; omega⟩

/-- Three rotations of the triangle are the identity. -/
theorem rotate_rotate_rotate (n : ℕ) (p : Point n) : rotate n (rotate n (rotate n p)) = p := by
  obtain ⟨⟨M, j⟩, h1, h2⟩ := p
  exact Subtype.ext (Prod.ext (by simp [rotate]; omega) (by simp [rotate]; omega))

/-- The form of the triangle on functions of the small vertices. -/
def latticeForm (n : ℕ) (a b : Point n → ℤ) : ℤ := form n (extend n a) (extend n b)

/-- The form of two functions on pairs only sees their restrictions. -/
theorem latticeForm_onPoints (n : ℕ) (a b : ℕ → ℕ → ℤ) :
    latticeForm n (onPoints n a) (onPoints n b) = form n a b := by
  simp only [latticeForm, form, strip]
  refine sum_congr rfl fun m hm => sum_congr rfl fun j hj => ?_
  rw [mem_range] at hm hj
  simp only [extend, onPoints_apply, dif_pos (show j ≤ m ∧ m ≤ n by omega),
    dif_pos (show j ≤ m + 1 ∧ m + 1 ≤ n by omega),
    dif_pos (show j + 1 ≤ m + 1 ∧ m + 1 ≤ n by omega)]

/-- A sum over the small triangles pointing one way, reindexed by the rotation. -/
theorem sum_strip_reindex {A : Type*} [AddCommMonoid A] (n : ℕ) (F : ℕ → ℕ → A) :
    ∑ m ∈ range n, ∑ j ∈ range (m + 1), F m j =
      ∑ m ∈ range n, ∑ j ∈ range (m + 1), F (n - 1 - j) (m - j) := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun p => ⟨n - 1 - p.1 + p.2, n - 1 - p.1⟩)
    (fun p => ⟨n - 1 - p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_ ?_
  all_goals rintro ⟨m, j⟩ h
  all_goals simp only [mem_sigma,
    mem_range, Sigma.mk.injEq, heq_eq_eq] at h ⊢
  · omega
  · omega
  · constructor <;> omega
  · constructor <;> omega
  · congr 1 <;> omega

/-- A set of small vertices is the set of points left of a transport path from `I` to `J`: it is
closed under two of the six directions and has the traces on the three sides that `I` and `J`
prescribe. -/
structure IsRegion (n I J : ℕ) (χ : Point n → Prop) : Prop where
  /-- Closed under the steps towards the right side that keep `j`. -/
  succ_mem : ∀ M j (h : j ≤ M ∧ M ≤ n) (h' : j ≤ M + 1 ∧ M + 1 ≤ n),
    χ ⟨(M, j), h⟩ → χ ⟨(M + 1, j), h'⟩
  /-- Closed under the steps away from the right side that lower `j`. -/
  pred_mem : ∀ M j (h : j + 1 ≤ M + 1 ∧ M + 1 ≤ n) (h' : j ≤ M ∧ M ≤ n),
    χ ⟨(M + 1, j + 1), h⟩ → χ ⟨(M, j), h'⟩
  /-- The trace on the left side. -/
  left_iff : ∀ M (h : 0 ≤ M ∧ M ≤ n), χ ⟨(M, 0), h⟩ ↔ n ≤ M + I
  /-- The trace on the bottom side. -/
  bottom_iff : ∀ M (h : M ≤ M ∧ M ≤ n), χ ⟨(M, M), h⟩ ↔ M + n ≤ I
  /-- The trace on the right side. -/
  right_iff : ∀ j (h : j ≤ n ∧ n ≤ n), χ ⟨(n, j), h⟩ ↔ j ≤ J

open Classical in
/-- The exponent of a region of a path from `I`: `n` on the region, less `i`, and less `k` for
the bottom side. -/
noncomputable def regionExponent (n I : ℕ) (χ : Point n → Prop) (p : Point n) : ℤ :=
  (if χ p then (n : ℤ) else 0) - ((p.1.1 : ℤ) - p.1.2) -
    if n ≤ I then (n : ℤ) - p.1.1 else 0

/-- The exponents of the paths of one entry of the transport matrix. -/
def pathExponents (n I J : ℕ) : List (Point n → ℤ) :=
  (paths n n I J).map fun p => onPoints n (pathExponent n (pathWeight n n p))

/-- An entry of the transport matrix is the sum over its exponents. -/
theorem transport_eq_sum {B : Type*} [AddCommMonoid B] (n : ℕ) (y : (Point n → ℤ) → B)
    (I J : ℕ) :
    transport n (fun a => y (onPoints n a)) I J = ((pathExponents n I J).map y).sum := by
  rw [transport, pathExponents, List.map_map]
  rfl

/-- The position of a path of a region with source `I`, from the number `s` of the points of the
region on the line `M`. -/
def positionOf (n I M s : ℕ) : ℕ :=
  if M + I < n then I else if M + n ≤ I then I - M else n + s - (M + 1)

/-- Above the last line a path keeps the position of its source. -/
theorem eq_source_of_mem_paths (n : ℕ) : ∀ (M I c : ℕ) (p : ℕ → ℕ), p ∈ paths n M I c →
    ∀ N, M < N → p N = I
  | 0, I, c, p, hp, N, _ => by
    by_cases h : c = I
    · simp only [paths, h, if_true, List.mem_singleton] at hp
      subst hp
      rfl
    · simp [paths, h] at hp
  | M + 1, I, c, p, hp, N, hN => by
    simp only [paths, List.mem_map, List.mem_append] at hp
    obtain ⟨p₀, hp₀, rfl⟩ := hp
    rw [Function.update_of_ne (by omega)]
    rcases hp₀ with h | h <;> split_ifs at h <;>
      first | exact eq_source_of_mem_paths n M I _ p₀ h N (by omega) | simp at h

/-- Every sequence of steps is one of the paths. -/
theorem exists_mem_paths (n : ℕ) : ∀ (M : ℕ) (p : ℕ → ℕ),
    (∀ m, m < M → IsStep n m (p m) (p (m + 1))) →
      ∃ p' ∈ paths n M (p 0) (p M), ∀ N, N ≤ M → p' N = p N
  | 0, p, _ => ⟨fun _ => p 0, by simp [paths], fun N hN => by rw [Nat.le_zero.1 hN]⟩
  | M + 1, p, hp => by
    obtain ⟨p', hp', heq⟩ := exists_mem_paths n M p fun m hm => hp m (by omega)
    refine ⟨Function.update p' (M + 1) (p (M + 1)), ?_, fun N hN => ?_⟩
    · simp only [paths, List.mem_map, List.mem_append]
      refine ⟨p', ?_, rfl⟩
      have hs := hp M (by omega)
      rcases hs with ⟨h1, _⟩ | ⟨h1, h2, h3⟩
      · left
        rw [if_pos (show IsStep n M (p (M + 1)) (p (M + 1)) from Or.inl ⟨rfl, by omega⟩), h1]
        exact hp'
      · right
        rw [if_pos (show IsStep n M (p (M + 1) + 1) (p (M + 1))
            from Or.inr ⟨rfl, by omega, by omega⟩), h1]
        exact hp'
    · rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hN) with h | rfl
      · rw [Function.update_of_ne (by omega), heq N (by omega)]
      · rw [Function.update_self]

/-- The list of paths has no repetition. -/
theorem nodup_paths (n : ℕ) : ∀ M I c, (paths n M I c).Nodup
  | 0, I, c => by
    unfold paths
    split_ifs <;> simp
  | M + 1, I, c => by
    unfold paths
    refine List.Nodup.map_on (fun p hp p' hp' h => ?_) ?_
    · have hI : ∀ r, r ∈ (if IsStep n M c c then paths n M I c else []) ++
          (if IsStep n M (c + 1) c then paths n M I (c + 1) else []) → r (M + 1) = I := by
        intro r hr
        rw [List.mem_append] at hr
        rcases hr with hr | hr <;> split_ifs at hr <;>
          first | exact eq_source_of_mem_paths n M I _ r hr _ (by omega) | simp at hr
      funext N
      by_cases hN : N = M + 1
      · rw [hN, hI p hp, hI p' hp']
      · simpa [Function.update_of_ne hN] using congrFun h N
    · rw [List.nodup_append]
      refine ⟨?_, ?_, fun p hp p' hp' h => ?_⟩
      · split_ifs <;> simp [nodup_paths n M I]
      · split_ifs <;> simp [nodup_paths n M I]
      · split_ifs at hp hp' <;> try simp at hp hp'
        have h1 := (eq_and_isStep_of_mem_paths n M I c p hp).2.1
        have h2 := (eq_and_isStep_of_mem_paths n M I (c + 1) p' hp').2.1
        rw [h] at h1
        omega

/-- The position of a path is that of its prefix counts, and it tells whether the path has
entered the triangle. -/
theorem position_eq (n : ℕ) (p : ℕ → ℕ) (hsteps : ∀ m, m < n → IsStep n m (p m) (p (m + 1))) :
    ∀ M, M ≤ n → p M + M < 2 * n →
      p M = positionOf n (p 0) M (lineState n M (p M)) ∧
        (n ≤ M + p 0 ↔ n ≤ p M + M) ∧ (M + n ≤ p 0 ↔ n ≤ p M)
  | 0, _, _ => by
    unfold positionOf lineState
    refine ⟨?_, by omega, by omega⟩
    split_ifs <;> omega
  | M + 1, hM, hb' => by
    have hs := hsteps M hM
    have hb : p M + M < 2 * n := by
      unfold IsStep at hs
      omega
    obtain ⟨ih, h1, h2⟩ := position_eq n p hsteps M (by omega) hb
    unfold positionOf lineState at ih ⊢
    unfold IsStep at hs
    refine ⟨?_, ?_, ?_⟩
    · split_ifs at ih ⊢ <;> omega
    · split_ifs at ih <;> omega
    · split_ifs at ih <;> omega

/-- The exponent of a path is that of the region left of it. -/
theorem onPoints_pathExponent (n : ℕ) (p : ℕ → ℕ) :
    onPoints n (pathExponent n (pathWeight n n p)) =
      regionExponent n (p 0) fun q => q.1.2 < lineState n q.1.1 (p q.1.1) := by
  funext q
  obtain ⟨⟨M, j⟩, h1, h2⟩ := q
  rw [onPoints_apply, pathExponent_pathWeight p h2, regionExponent]
  simp only [pathVec, prefixVec]
  have h0 : (lineState n 0 (p 0) : ℤ) = if n ≤ p 0 then 1 else 0 := by
    unfold lineState
    split_ifs <;> omega
  rw [h0]
  split_ifs <;> ring

/-- The points left of a path form a region. -/
theorem isRegion_lineState (n : ℕ) (p : ℕ → ℕ) (hend : p n < n)
    (hsteps : ∀ m, m < n → IsStep n m (p m) (p (m + 1))) :
    IsRegion n (p 0) (p n) fun q => q.1.2 < lineState n q.1.1 (p q.1.1) := by
  obtain ⟨-, hstep, -, -⟩ := isPath_lineState hend hsteps
  have hlt : ∀ d M, M + d = n → p M + M < 2 * n := by
    intro d
    induction d with
    | zero => intro M hM; obtain rfl : M = n := hM; omega
    | succ d ih =>
      intro M hM
      have h1 := ih (M + 1) (by omega)
      rcases hsteps M (by omega) with h | h <;> omega
  have hpos := fun M (hM : M ≤ n) => position_eq n p hsteps M hM (hlt (n - M) M (by omega))
  refine ⟨fun M j h h' hj => ?_, fun M j h h' hj => ?_, fun M h => ?_, fun M h => ?_,
    fun j h => ?_⟩
  · have := hstep M (by omega)
    dsimp only at *
    omega
  · have := hstep M (by omega)
    dsimp only at *
    omega
  · obtain ⟨this, h1, h2⟩ := hpos M h.2
    dsimp only
    unfold positionOf lineState at *
    split_ifs at this <;> omega
  · obtain ⟨this, h1, h2⟩ := hpos M h.2
    dsimp only
    unfold positionOf lineState at *
    split_ifs at this <;> omega
  · dsimp only
    unfold lineState
    omega

/-- **The exponents of the paths of an entry are those of the regions with the same traces.** -/
theorem mem_pathExponents_iff {n I J : ℕ} (hn : 0 < n) (hI : I < 2 * n) (hJ : J < n)
    (v : Point n → ℤ) :
    v ∈ pathExponents n I J ↔ ∃ χ, IsRegion n I J χ ∧ regionExponent n I χ = v := by
  constructor
  · intro hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
    obtain ⟨h0, hn', hs⟩ := eq_and_isStep_of_mem_paths n n I J p hp
    refine ⟨fun q => q.1.2 < lineState n q.1.1 (p q.1.1), ?_, ?_⟩
    · have := isRegion_lineState n p (by omega) hs
      rwa [h0, hn'] at this
    · rw [onPoints_pathExponent, h0]
  · rintro ⟨χ, hχ, rfl⟩
    classical
    have hex : ∀ M, ∃ j, M < j ∨ ∃ h : j ≤ M ∧ M ≤ n, ¬ χ ⟨(M, j), h⟩ :=
      fun M => ⟨M + 1, Or.inl (by omega)⟩
    let s : ℕ → ℕ := fun M => Nat.find (hex M)
    have hsle : ∀ M, s M ≤ M + 1 := fun M => Nat.find_le (Or.inl (by omega))
    have hdown : ∀ M j (h : j ≤ M ∧ M ≤ n) (h' : j + 1 ≤ M ∧ M ≤ n),
        χ ⟨(M, j + 1), h'⟩ → χ ⟨(M, j), h⟩ := by
      intro M j h h' hχ'
      obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      exact hχ.succ_mem M j ⟨by omega, by omega⟩ h (hχ.pred_mem M j h' ⟨by omega, by omega⟩ hχ')
    have hs : ∀ M j (h : j ≤ M ∧ M ≤ n), χ ⟨(M, j), h⟩ ↔ j < s M := by
      intro M j h
      constructor
      · intro hj
        by_contra hlt
        rcases Nat.find_spec (hex M) with h' | ⟨h', hnot⟩
        · have : M < s M := h'
          omega
        · have key : ∀ d (hd : s M + d ≤ M ∧ M ≤ n), χ ⟨(M, s M + d), hd⟩ → False := by
            intro d
            induction d with
            | zero => exact fun _ hc => hnot hc
            | succ d ih =>
              exact fun hd hc => ih ⟨by omega, hd.2⟩ (hdown M (s M + d) ⟨by omega, hd.2⟩ hd hc)
          obtain ⟨d, rfl⟩ : ∃ d, j = s M + d := ⟨j - s M, by omega⟩
          exact key d h hj
      · intro hj
        by_contra hnot
        exact Nat.find_min (hex M) hj (Or.inr ⟨h, hnot⟩)
    let p : ℕ → ℕ := fun M => positionOf n I M (s M)
    have hleft : ∀ M, M ≤ n → (n ≤ M + I ↔ 0 < s M) := fun M hM =>
      (hχ.left_iff M ⟨by omega, hM⟩).symm.trans (hs M 0 ⟨by omega, hM⟩)
    have hbot : ∀ M, M ≤ n → (M + n ≤ I ↔ M < s M) := fun M hM =>
      (hχ.bottom_iff M ⟨le_rfl, hM⟩).symm.trans (hs M M ⟨le_rfl, hM⟩)
    have hstate : ∀ M, M ≤ n → lineState n M (p M) = s M := by
      intro M hM
      have := hsle M
      have := hleft M hM
      have := hbot M hM
      simp only [p, positionOf, lineState]
      split_ifs <;> omega
    have hmono : ∀ M, M < n → s M ≤ s (M + 1) ∧ s (M + 1) ≤ s M + 1 := by
      intro M hM
      constructor
      · by_contra hlt
        have h1 : s (M + 1) < s M := by omega
        have h2 := hsle M
        have h3 := (hs M (s (M + 1)) ⟨by omega, by omega⟩).2 h1
        have h4 := hχ.succ_mem M _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h3
        exact lt_irrefl _ ((hs (M + 1) (s (M + 1)) ⟨by omega, by omega⟩).1 h4)
      · by_contra hlt
        have h1 : s M + 1 < s (M + 1) := by omega
        have h2 := hsle (M + 1)
        have h3 := (hs (M + 1) (s M + 1) ⟨by omega, by omega⟩).2 h1
        have h4 := hχ.pred_mem M (s M) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h3
        exact lt_irrefl _ ((hs M (s M) ⟨by omega, by omega⟩).1 h4)
    have hsteps : ∀ M, M < n → IsStep n M (p M) (p (M + 1)) := by
      intro M hM
      have := hmono M hM
      have := hsle M
      have := hsle (M + 1)
      have := hleft M (by omega)
      have := hleft (M + 1) (by omega)
      have := hbot M (by omega)
      have := hbot (M + 1) (by omega)
      simp only [p, positionOf, IsStep]
      split_ifs <;> omega
    have hp0 : p 0 = I := by
      have := hsle 0
      have := hleft 0 (by omega)
      simp only [p, positionOf]
      split_ifs <;> omega
    have hpn : p n = J := by
      have h1 := (hχ.right_iff J ⟨by omega, le_rfl⟩).symm.trans (hs n J ⟨by omega, le_rfl⟩)
      have h2 := (hχ.right_iff (J + 1) ⟨by omega, le_rfl⟩).symm.trans
        (hs n (J + 1) ⟨by omega, le_rfl⟩)
      have h3 := hsle n
      simp only [p, positionOf]
      split_ifs <;> omega
    obtain ⟨p', hp', heq⟩ := exists_mem_paths n n p hsteps
    rw [hp0, hpn] at hp'
    refine List.mem_map.2 ⟨p', hp', ?_⟩
    rw [onPoints_pathExponent, heq 0 (by omega), hp0]
    congr 1
    funext q
    obtain ⟨⟨M, j⟩, h⟩ := q
    simp only [heq M h.2, hstate M h.2, hs M j h]

/-- The exponents of the paths of an entry are pairwise different. -/
theorem nodup_pathExponents {n I J : ℕ} (hn : 0 < n) (hI : I < 2 * n) (hJ : J < n) :
    (pathExponents n I J).Nodup := by
  refine List.Nodup.map_on (fun p hp p' hp' h => ?_) (nodup_paths n n I J)
  obtain ⟨h0, hn1, hs⟩ := eq_and_isStep_of_mem_paths n n I J p hp
  obtain ⟨h0', hn1', hs'⟩ := eq_and_isStep_of_mem_paths n n I J p' hp'
  have hlt : ∀ r : ℕ → ℕ, (∀ m, m < n → IsStep n m (r m) (r (m + 1))) → r n = J → ∀ d M, M + d = n →
      r M + M < 2 * n := by
    intro r hr hrn d
    induction d with
    | zero => intro M hM; obtain rfl : M = n := hM; omega
    | succ d ih =>
      intro M hM
      have h1 := ih (M + 1) (by omega)
      rcases hr M (by omega) with h | h <;> omega
  funext N
  by_cases hN : N ≤ n
  · suffices hst : lineState n N (p N) = lineState n N (p' N) by
      have e1 := (position_eq n p hs N hN (hlt p hs hn1 (n - N) N (by omega))).1
      have e2 := (position_eq n p' hs' N hN (hlt p' hs' hn1' (n - N) N (by omega))).1
      rw [h0] at e1
      rw [h0', ← hst] at e2
      exact e1.trans e2.symm
    rw [onPoints_pathExponent, onPoints_pathExponent, h0, h0'] at h
    have hl : ∀ c, lineState n N c ≤ N + 1 := fun c => Nat.min_le_left _ _
    have := hl (p N)
    have := hl (p' N)
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt' | hlt'
    · have := congrFun h ⟨(N, lineState n N (p N)), by omega, hN⟩
      simp [regionExponent, hlt'] at this
      omega
    · have := congrFun h ⟨(N, lineState n N (p' N)), by omega, hN⟩
      simp [regionExponent, hlt'] at this
      omega
  · rw [eq_source_of_mem_paths n n I J p hp N (by omega),
      eq_source_of_mem_paths n n I J p' hp' N (by omega)]

end SLnTriangle
