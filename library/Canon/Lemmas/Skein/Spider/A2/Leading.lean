/-
The leading states of grown A2 webs.
-/
import Canon.Lemmas.Skein.Spider.A2.Growth
import Canon.Lemmas.Skein.Spider.A2.Model

/-!
# Leading states

A path lies below another one if all differences of partial weights lie in the positive root cone.
Every state in the state sum of a grown web lies below the path of the web, and the path itself
has an invertible coefficient.

## Main definitions

* `Skein.A2Layers.InCone`, `Skein.A2Layers.Below`: the dominance order on paths.

## Main results

* `Skein.A2Layers.Grow.below_path`: the states of a grown web lie below its path.
* `Skein.A2Layers.Grow.isUnit_coeff`: the coefficient of the path is a unit.
* `Skein.A2Layers.Grow.path_unique`: isotopic grown webs have one path.
-/

noncomputable section

namespace Skein.A2Layers

open Finsupp

/-- The cone spanned by the positive roots, in fundamental weights. -/
def InCone (d : ℤ × ℤ) : Prop :=
  0 ≤ 2 * d.1 + d.2 ∧ 0 ≤ d.1 + 2 * d.2

/-- The origin lies in the cone. -/
theorem inCone_zero : InCone 0 := by
  simp [InCone]

/-- The cone is pointed. -/
theorem InCone.eq_zero {d : ℤ × ℤ} (h : InCone d) (h' : InCone (-d)) : d = 0 := by
  obtain ⟨a, b⟩ := d
  simp [InCone, Prod.ext_iff] at h h' ⊢
  omega

/-- From the difference `d` on, the second path stays below the first. -/
def Below : ℤ × ℤ → List End → List End → Prop
  | d, [], [] => InCone d
  | d, e :: π, f :: τ => InCone d ∧ Below (d + weight e - weight f) π τ
  | _, _, _ => False

/-- A path below starts below. -/
theorem Below.inCone {d : ℤ × ℤ} {π τ : List End} (h : Below d π τ) : InCone d := by
  cases π <;> cases τ <;> first | exact h | exact h.1 | exact h.elim

/-- A path below has the same length. -/
theorem Below.length_eq {d : ℤ × ℤ} {π τ : List End} (h : Below d π τ) :
    π.length = τ.length := by
  induction π generalizing d τ with
  | nil => cases τ <;> first | rfl | exact h.elim
  | cons e π ih => cases τ <;> first | exact h.elim | exact congrArg (· + 1) (ih h.2)

/-- The order on paths is read in two stages. -/
theorem below_append {d : ℤ × ℤ} {a a' : List End} (b b' : List End)
    (hl : a.length = a'.length) :
    Below d (a ++ b) (a' ++ b') ↔ Below d a a' ∧ Below (d + wsum a - wsum a') b b' := by
  induction a generalizing d a' with
  | nil =>
    obtain rfl : a' = [] := List.eq_nil_of_length_eq_zero hl.symm
    simpa [wsum, Below] using fun h : Below d b b' => h.inCone
  | cons e a ih =>
    obtain _ | ⟨f, a'⟩ := a'
    · simp at hl
    · have hl' : a.length = a'.length := by simpa using hl
      have hd : d + weight e - weight f + wsum a - wsum a' =
          d + wsum (e :: a) - wsum (f :: a') := by
        simp only [wsum, List.map_cons, List.sum_cons]
        abel
      simp [Below, ih hl', and_assoc, hd]

/-- The order on paths with equal letters is antisymmetric. -/
theorem Below.antisymm {π τ : List End} (hl : letters π = letters τ) {d : ℤ × ℤ}
    (h : Below d π τ) (h' : Below (-d) τ π) : π = τ := by
  induction π generalizing d τ with
  | nil => simpa using (List.map_eq_nil_iff.1 hl.symm).symm
  | cons e π ih =>
    obtain _ | ⟨f, τ⟩ := τ
    · simp at hl
    · obtain ⟨h₁, h₂⟩ := h
      obtain ⟨h₁', h₂'⟩ := h'
      have hd := h₁.eq_zero h₁'
      have hn : (-d + weight f - weight e) = -(d + weight e - weight f) := by abel
      rw [hn] at h₂'
      have hw := h₂.inCone.eq_zero h₂'.inCone
      simp only [List.map_cons, List.cons.injEq] at hl
      obtain rfl := ih hl.2 h₂ h₂'
      obtain ⟨x, a⟩ := e
      obtain ⟨y, b⟩ := f
      obtain rfl : x = y := hl.1
      rw [hd, zero_add, sub_eq_zero] at hw
      cases x <;> fin_cases a <;> fin_cases b <;> first | rfl | simp [weight] at hw

variable {R : Type*} [CommSemiring R] (W : Weights R)

/-- A vertex weight in a state sum belongs to three different states. -/
theorem Weights.distinct {x : Bool} {a b c : Fin 3} (h : W.vert x a b c ≠ 0) :
    a ≠ b ∧ b ≠ c ∧ a ≠ c :=
  ⟨fun e => h (W.vert_eq_zero x a b c (.inl e)), fun e => h (W.vert_eq_zero x a b c (.inr (.inl e))),
    fun e => h (W.vert_eq_zero x a b c (.inr (.inr e)))⟩

/-- The state sum of a fork. -/
theorem amp_fork (x : Bool) (c : Fin 3) :
    amp W (fork 0 x) (single [(!x, c)] 1) =
      ∑ a : Fin 3, ∑ b : Fin 3,
        single [(x, a), (x, b)] (W.vert x a b c.rev * W.cap x c.rev) := by
  cases x <;> fin_cases c <;>
    simp [fork, amp_cons_single, stepAt, loc, Fin.sum_univ_three, Kind.dom, map_add,
      mapDomain_add, mapDomain_single, smul_single]

/-- The state sum of a join. -/
theorem amp_join (x : Bool) (r d : Fin 3) :
    amp W (join 0 x) (single [(x, r), (x, d)] 1) =
      ∑ b : Fin 3, single [(!x, b)]
        (W.vert (!x) r.rev b d.rev * (W.cap (!x) d.rev * W.cap x r)) := by
  cases x <;> fin_cases r <;> fin_cases d <;>
    simp [join, amp_cons_single, stepAt, loc, Fin.sum_univ_three, Kind.dom, map_add,
      mapDomain_add, mapDomain_single, smul_single]

/-- The state sum of an H-shaped piece. -/
theorem amp_hPiece (x : Bool) (c d : Fin 3) :
    amp W (hPiece 0 x) (single [(!x, c), (x, d)] 1) =
      ∑ a : Fin 3, ∑ r : Fin 3, ∑ b : Fin 3, single [(x, a), (!x, b)]
        (W.vert x a r c.rev * W.cap x c.rev *
          (W.vert (!x) r.rev b d.rev * (W.cap (!x) d.rev * W.cap x r))) := by
  have h₁ := amp_shift W (σ := [(!x, c)]) (l := fork 0 x) (t := [x, x])
    (by cases x <;> rfl) [] [(x, d)]
  simp only [List.nil_append, List.length_nil, shift_zero, List.singleton_append] at h₁
  rw [hPiece, amp_append, h₁, amp_fork]
  simp only [mapDomain_finsetSum, mapDomain_single, map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => ?_
  have h₂ := amp_shift W (σ := [(x, r), (x, d)]) (l := join 0 x) (t := [!x])
    (by cases x <;> rfl) [(x, a)] []
  rw [shift_join, amp_join] at h₂
  simp only [List.singleton_append, List.append_nil, List.length_singleton, mapDomain_finsetSum,
    mapDomain_single] at h₂
  rw [← mul_one (W.vert x a r c.rev * W.cap x c.rev), ← smul_eq_mul, ← smul_single, map_smul]
  simp only [List.cons_append, List.nil_append] at h₂ ⊢
  rw [show (1 : ℕ) + 0 = 1 from rfl] at h₂
  rw [h₂, Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ => by simp [smul_single, mul_assoc]

/-- A state of a finite sum of single states is one of them, with a nonzero weight. -/
theorem exists_of_mem_support_sum {ι : Type*} [Fintype ι] {f : ι → List End →₀ R} {τ : List End}
    (h : τ ∈ (∑ i, f i).support) : ∃ i, τ ∈ (f i).support := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h)
  exact ⟨i, hi⟩

/-- The states of a fork. -/
theorem of_mem_support_fork {x : Bool} {c : Fin 3} {τ : List End}
    (h : τ ∈ (amp W (fork 0 x) (single [(!x, c)] 1)).support) :
    ∃ a b : Fin 3, τ = [(x, a), (x, b)] ∧ a ≠ b ∧ (c : ℕ) + 1 = a + b := by
  classical
  rw [amp_fork] at h
  obtain ⟨a, h⟩ := exists_of_mem_support_sum h
  obtain ⟨b, h⟩ := exists_of_mem_support_sum h
  obtain ⟨rfl, hne⟩ := (Finsupp.mem_support_single _ _ _).1 h
  obtain ⟨h₁, h₂, h₃⟩ := W.distinct (left_ne_zero_of_mul hne)
  refine ⟨a, b, rfl, h₁, ?_⟩
  simp only [Fin.ne_iff_vne, Fin.val_rev] at h₁ h₂ h₃
  omega

/-- The states of an H-shaped piece. -/
theorem of_mem_support_hPiece {x : Bool} {c d : Fin 3} {τ : List End}
    (h : τ ∈ (amp W (hPiece 0 x) (single [(!x, c), (x, d)] 1)).support) :
    ∃ a r b : Fin 3, τ = [(x, a), (!x, b)] ∧ a ≠ r ∧ (c : ℕ) + 1 = a + r ∧ r ≠ d ∧
      (b : ℕ) + 1 = r + d := by
  classical
  rw [amp_hPiece] at h
  obtain ⟨a, h⟩ := exists_of_mem_support_sum h
  obtain ⟨r, h⟩ := exists_of_mem_support_sum h
  obtain ⟨b, h⟩ := exists_of_mem_support_sum h
  obtain ⟨rfl, hne⟩ := (Finsupp.mem_support_single _ _ _).1 h
  obtain ⟨h₁, h₂, h₃⟩ := W.distinct (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
  obtain ⟨k₁, k₂, k₃⟩ := W.distinct (left_ne_zero_of_mul (right_ne_zero_of_mul hne))
  simp only [Fin.ne_iff_vne, Fin.val_rev] at h₁ h₂ h₃ k₁ k₂ k₃
  exact ⟨a, r, b, rfl, (Fin.ne_iff_vne _ _).2 h₁, by omega, (Fin.ne_iff_vne _ _).2 (by omega), by omega⟩

/-- The weights of the two sides of a reduction agree. -/
theorem Rule.wsum_eq {pre out : List End} {p : List Layer} (h : Rule pre out p) :
    wsum pre = wsum out := by
  cases h with
  | fork x a b c hab hc =>
    cases x <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp_all [wsum, weight]
  | cup x => cases x <;> rfl
  | hPiece x a b a' b' hab ha hb =>
    cases x <;> fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
      simp_all [wsum, weight]

/-- Within one letter the cone orders the states by their number. -/
theorem inCone_weight_sub {x : Bool} {i j : Fin 3} :
    InCone (weight (x, i) - weight (x, j)) ↔ i ≤ j := by
  cases x <;> fin_cases i <;> fin_cases j <;> simp [InCone, weight]

/-- The cone is closed under sums. -/
theorem InCone.add {d e : ℤ × ℤ} (h : InCone d) (h' : InCone e) : InCone (d + e) := by
  obtain ⟨h₁, h₂⟩ := h
  obtain ⟨h₃, h₄⟩ := h'
  simp only [InCone, Prod.fst_add, Prod.snd_add]
  omega

/-- The point between the two ends of a reduced pair. -/
theorem inCone_middle (x : Bool) {d : ℤ × ℤ} {a c a₀ c₀ : Fin 3} (hd : InCone d)
    (hc : InCone (d + weight (!x, c) - weight (!x, c₀))) (h : (a : ℕ) ≤ 1)
    (h' : (a : ℕ) = 1 → (c : ℕ) = 2) (h₀ : (c₀ : ℕ) ≤ (a₀ : ℕ) + 1) :
    InCone (d + weight (x, a) - weight (x, a₀)) := by
  by_cases hle : a ≤ a₀
  · simpa [add_sub_assoc] using hd.add (inCone_weight_sub.2 hle)
  · rw [Fin.le_def] at hle
    obtain rfl : a = 1 := Fin.ext (by simp only [Fin.val_one]; omega)
    obtain rfl : a₀ = 0 := Fin.ext (by simp only [Fin.val_zero, Fin.val_one] at hle ⊢; omega)
    obtain rfl : c = 2 := Fin.ext (h' rfl)
    obtain ⟨d₁, d₂⟩ := d
    cases x <;> fin_cases c₀ <;> simp_all [InCone, weight] <;> omega

/-- A reduction keeps the order on paths, and meets its own path only from its own source. -/
theorem Rule.below {pre out : List End} {p : List Layer} (h : Rule pre out p) {mid τ : List End}
    (hl : letters mid = letters pre) (hτ : τ ∈ (amp W p (single mid 1)).support) {d : ℤ × ℤ}
    (hd : Below d pre mid) :
    Below d out τ ∧ (d = 0 → τ = out → mid = pre) := by
  have he := wsum_of_mem_support W hτ
  have hw := h.wsum_eq
  have hend : InCone (d + wsum out - wsum τ) := by
    rw [he, ← hw]
    simpa [Below] using ((below_append (b := []) (b' := []) hd.length_eq).1 (by simpa using hd)).2
  cases h with
  | fork x a b c hab hc =>
    obtain ⟨⟨y, c₀⟩, rfl⟩ : ∃ e, mid = [e] :=
      List.length_eq_one_iff.1 (by simpa using congrArg List.length hl)
    obtain rfl : y = !x := by simpa using hl
    obtain ⟨a₀, b₀, rfl, hne, hc₀⟩ := of_mem_support_fork W hτ
    refine ⟨⟨hd.inCone, ?_, hend_of hend⟩, fun _ h => ?_⟩
    · rw [Fin.lt_def] at hab
      exact inCone_middle x hd.inCone hd.2.inCone (by omega) (by omega) (by omega)
    · obtain ⟨rfl, rfl⟩ : a₀ = a ∧ b₀ = b := by simpa using h
      obtain rfl : c₀ = c := Fin.ext (by omega)
      rfl
  | cup x =>
    obtain rfl : mid = [] := by simpa using hl
    obtain ⟨j, rfl⟩ : ∃ j : Fin 3, τ = [(x, j), (!x, j.rev)] := by
      classical
      simp only [amp_cons_single, one_smul, amp_nil, stepAt, List.length_nil, le_refl, if_true]
        at hτ
      obtain ⟨τ₀, h₀, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
      obtain ⟨j, h₀⟩ := exists_of_mem_support_sum (f := fun j : Fin 3 =>
        single [(x, j), (!x, j.rev)] (W.cup x j)) h₀
      exact ⟨j, by simp [Finset.mem_singleton.1 (support_single_subset h₀)]⟩
    refine ⟨⟨hd.inCone, ?_, hend_of hend⟩, fun _ _ => rfl⟩
    simpa [add_sub_assoc] using hd.inCone.add ((inCone_weight_sub (x := x)).2 (Fin.zero_le j))
  | hPiece x a b a' b' hab ha hb =>
    obtain ⟨⟨y, c₀⟩, ⟨z, d₀⟩, rfl⟩ : ∃ e f, mid = [e, f] :=
      List.length_eq_two.1 (by simpa using congrArg List.length hl)
    obtain ⟨rfl, rfl⟩ : y = (!x) ∧ z = x := by simpa using hl
    obtain ⟨a₀, r, b₀, rfl, har, hc₀, hrd, hb₀⟩ := of_mem_support_hPiece W hτ
    refine ⟨⟨hd.inCone, ?_, hend_of hend⟩, fun h0 h => ?_⟩
    · have ha₁ : (a : ℕ) ≤ 1 := by omega
      exact inCone_middle z hd.inCone hd.2.inCone ha₁ (by omega) (by omega)
    · obtain ⟨rfl, rfl⟩ : a₀ = a ∧ b₀ = b := by simpa using h
      have h₃ := hd.2.inCone
      rw [h0, zero_add, inCone_weight_sub, Fin.le_def] at h₃
      rw [Fin.ne_iff_vne] at har hrd
      obtain rfl : c₀ = a' := Fin.ext (by omega)
      obtain rfl : d₀ = b' := Fin.ext (by omega)
      rfl
where
  /-- The condition at the end of two steps. -/
  hend_of {d : ℤ × ℤ} {e f g k : End} (h : InCone (d + wsum [e, f] - wsum [g, k])) :
      InCone (d + weight e - weight g + weight f - weight k) := by
    convert h using 1
    simp only [wsum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    abel

/-- The coefficient of a reduction at its path is a unit. -/
theorem Rule.isUnit_coeff {pre out : List End} {p : List Layer} (h : Rule pre out p) :
    IsUnit (amp W p (single pre 1) out) := by
  cases h with
  | fork x a b c hab hc =>
    rw [amp_fork]
    have : ∀ a' b', (single [(x, a'), (x, b')] (W.vert x a' b' c.rev * W.cap x c.rev))
        [(x, a), (x, b)] =
        if a' = a ∧ b' = b then W.vert x a' b' c.rev * W.cap x c.rev else 0 := fun a' b' => by
      rw [single_apply]; simp
    simp only [Finsupp.finsetSum_apply, this, ite_and, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    refine IsUnit.mul (W.vert_isUnit _ _ _ _ hab.ne ?_ ?_) (W.cap_isUnit _ _) <;>
      simp only [Fin.ne_iff_vne, Fin.val_rev, Fin.lt_def] at hab ⊢ <;> omega
  | cup x =>
    have : amp W [(0, .cup x)] (single [] 1) =
        ∑ j : Fin 3, single [(x, j), (!x, j.rev)] (W.cup x j) := by
      simp [amp_cons_single, stepAt, loc, Kind.dom]
      exact mapDomain_id
    rw [this]
    cases x <;> simpa [Fin.sum_univ_three, single_apply] using W.cup_isUnit _ 0
  | hPiece x a b a' b' hab ha hb =>
    rw [amp_hPiece]
    have hu : ∀ r : Fin 3, a ≠ r → (a' : ℕ) + 1 = a + r → r ≠ b' → (b : ℕ) + 1 = r + b' →
        IsUnit (W.vert x a r a'.rev * W.cap x a'.rev *
          (W.vert (!x) r.rev b b'.rev * (W.cap (!x) b'.rev * W.cap x r))) := fun r h₁ h₂ h₃ h₄ => by
      refine IsUnit.mul (IsUnit.mul (W.vert_isUnit _ _ _ _ h₁ ?_ ?_) (W.cap_isUnit _ _))
        (IsUnit.mul (W.vert_isUnit _ _ _ _ ?_ ?_ ?_)
          (IsUnit.mul (W.cap_isUnit _ _) (W.cap_isUnit _ _))) <;>
        simp only [Fin.ne_iff_vne, Fin.val_rev] at h₁ h₃ ⊢ <;> omega
    cases x <;> fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
      simp at hab ha hb <;>
      simp [Fin.sum_univ_three, W.vert_eq_zero] <;>
      simpa using hu 2 (by decide) rfl (by decide) rfl

/-- States that are put into a context stay apart. -/
theorem ctx_injective (u v : List End) : Function.Injective fun τ : List End => u ++ τ ++ v :=
  fun a b h => by simpa using h

/-- A step keeps the order on paths, and meets its own path only from its own source. -/
theorem Step.below {ρ π : List End} {q : List Layer} (h : Step ρ π q) {τ' τ : List End}
    (hl : letters τ' = letters ρ) (hτ : τ ∈ (amp W q (single τ' 1)).support)
    (hd : Below 0 ρ τ') : Below 0 π τ ∧ (τ = π → τ' = ρ) := by
  classical
  cases h with
  | @mk u v pre out p hr =>
    obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := exists_of_letters_eq (σ := τ') (u := letters u)
      (m := letters pre) (v := letters v) (by rw [hl]; simp [letters])
    have hau : u.length = a.length := by
      simpa using (congrArg List.length ha).symm
    have hbp : pre.length = b.length := by
      simpa using (congrArg List.length hb).symm
    rw [hau, amp_shift W (t := letters out) (by rw [hb, hr.exec_eq]) a c] at hτ
    obtain ⟨mo, hmo, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
    rw [List.append_assoc, List.append_assoc, below_append _ _ hau, below_append _ _ hbp] at hd
    obtain ⟨hua, hpb, hvc⟩ := hd
    obtain ⟨hom, huniq⟩ := hr.below W hb hmo hpb
    have hol : out.length = mo.length := hom.length_eq
    refine ⟨?_, fun he => ?_⟩
    · rw [List.append_assoc, List.append_assoc, below_append _ _ hau, below_append _ _ hol]
      refine ⟨hua, hom, ?_⟩
      rwa [← hr.wsum_eq, wsum_of_mem_support W hmo]
    · simp only [List.append_assoc] at he
      obtain ⟨h₁, h₂⟩ := List.append_inj he hau.symm
      obtain ⟨h₃, h₄⟩ := List.append_inj h₂ hol.symm
      subst h₁
      rw [huniq (by simp) h₃, h₄]

/-- The states of a grown web lie below its path. -/
theorem Grow.below_path {π : List End} {l : List Layer} (h : Grow π l) {τ : List End}
    (hτ : τ ∈ (amp W l (single [] 1)).support) : Below 0 π τ := by
  induction h generalizing τ with
  | nil =>
    obtain rfl := Finset.mem_singleton.1 (support_single_subset hτ)
    exact inCone_zero
  | step g hs hf ih =>
    rw [amp_append] at hτ
    obtain ⟨τ', hτ', hτ⟩ := exists_of_mem_support_amp W hτ
    have hl : some (letters τ') = some _ :=
      (letters_of_mem_support W hτ').symm.trans g.exec_eq
    exact (hs.below W (Option.some.inj hl) hτ (ih hτ')).1

/-- The coefficient of a grown web at its path is a unit. -/
theorem Grow.isUnit_coeff {π : List End} {l : List Layer} (h : Grow π l) :
    IsUnit (amp W l (single [] 1) π) := by
  classical
  induction h with
  | nil => simp
  | @step ρ σ l q g hs hf ih =>
    rw [amp_append, amp_eq_sum, Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single ρ]
    · cases hs with
      | @mk u v pre out p hr =>
        refine ih.mul ?_
        rw [amp_shift W hr.exec_eq u v, mapDomain_apply (ctx_injective u v)]
        exact hr.isUnit_coeff W
    · intro τ' hτ' hne
      have hl : some (letters τ') = some _ :=
        (letters_of_mem_support W hτ').symm.trans g.exec_eq
      by_contra h0
      have hσ : σ ∈ (amp W q (single τ' 1)).support :=
        mem_support_iff.2 fun e => h0 (by simp [e])
      exact hne ((hs.below W (Option.some.inj hl) hσ (g.below_path W hτ')).2 rfl)
    · intro hn
      simp [notMem_support_iff.1 hn]

/-- The path of a grown web is one of its states. -/
theorem Grow.mem_support [Nontrivial R] {π : List End} {l : List Layer} (h : Grow π l) :
    π ∈ (amp W l (single [] 1)).support :=
  mem_support_iff.2 (h.isUnit_coeff W).ne_zero

/-- All weights equal to one on arcs and on vertices with three different states. -/
def unitWeights : Weights ℕ where
  cup _ _ := 1
  cap _ _ := 1
  vert _ a b c := if a ≠ b ∧ b ≠ c ∧ a ≠ c then 1 else 0
  zig _ _ := rfl
  turn x a b c := by
    simp only [one_mul, mul_one]
    exact if_congr ⟨fun h => ⟨h.2.1, h.2.2.symm, h.1.symm⟩,
      fun h => ⟨h.2.2.symm, h.1, h.2.1.symm⟩⟩ rfl rfl
  vert_eq_zero x a b c h := if_neg (by tauto)
  vert_isUnit x a b c h₁ h₂ h₃ := by simp [h₁, h₂, h₃]

/-- Isotopic grown webs have one path. -/
theorem Grow.path_unique {π π' : List End} {l l' : List Layer} (h : Grow π l) (h' : Grow π' l')
    (hi : Iso [] l l') : π = π' := by
  have e := hi.amp_eq unitWeights (σ := []) rfl
  have hl : some (letters π) = some (letters π') := by
    rw [← h.exec_eq, ← h'.exec_eq, hi.exec_eq]
  exact (h.below_path unitWeights (e ▸ h'.mem_support unitWeights)).antisymm (Option.some.inj hl)
    (by simpa using h'.below_path unitWeights (e ▸ h.mem_support unitWeights))

end Skein.A2Layers
