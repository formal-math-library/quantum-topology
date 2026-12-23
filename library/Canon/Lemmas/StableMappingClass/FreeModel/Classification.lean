/-
The stabiliser of the relator is transitive on loop systems with one order of ends.
-/
import Canon.Lemmas.StableMappingClass.FreeModel.Diagonal
import Canon.Lemmas.StableMappingClass.FreeModel.FullSystem
import Canon.Lemmas.GroupTheory.SurfaceWordAutomorphisms
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Classification of loop systems

The ends of a full system, in their order at the base point, determine the walk round its polygon,
and the walk ends at the relator; so two full systems with one order differ by an element of the
stabiliser of the relator. A system can be completed with any order of ends that has an invertible
intersection matrix: the next loop is a diagonal of the polygon, or a chord across one side, in
the prescribed corners, and for dimension reasons one of these has its class outside the span.

## Main results

* `IsLoopSystem.comp`: subfamilies.
* `exists_full_system_of_order`: completion with a prescribed order of ends.
* `exists_mem_wordStabilizer_map_eq`: systems with the same order of ends differ by an element of
  the stabiliser of the relator.
-/

namespace StableMappingClass.FreeModel

open Surface Surface.Johnson Chord

noncomputable section

variable {g : ℕ}

attribute [local instance] ribbonLinearOrder

/-- A subfamily of a loop system is a loop system. -/
theorem IsLoopSystem.comp {ι ι' : Type*} {x : ι → (FreeGroup (Fin g ⊕ Fin g))} (hx : IsLoopSystem x)
    {f : ι' → ι}
    (hf : Function.Injective f) : IsLoopSystem (x ∘ f) where
  ne_one i := hx.ne_one _
  germ_injective := fun ⟨i, a⟩ ⟨j, b⟩ h => by
    have := hx.germ_injective (a₁ := (f i, a)) (a₂ := (f j, b)) h
    simp only [Prod.mk.injEq] at this
    rw [hf this.1, this.2]
  not_linked i j := hx.not_linked _ _

/-- The intersection with the identity vanishes. -/
theorem intersection_one_right (x : FreeGroup (Fin g ⊕ Fin g)) : intersection x 1 = 0 := by
  simp [intersection]

/-- The intersection with an inverse. -/
theorem intersection_inv_right (x u : FreeGroup (Fin g ⊕ Fin g)) : intersection x u⁻¹ =
    -intersection x u := by
  have := intersection_mul_right x u⁻¹ u
  rw [inv_mul_cancel, intersection_one_right] at this
  linarith

/-- The intersection number is linear in the class of the second loop. -/
theorem intersection_eq_sum_of_homClass {ι : Type*} [Fintype ι]
    {x : ι → (FreeGroup (Fin g ⊕ Fin g))} {μ : ι → ℚ} {u : FreeGroup (Fin g ⊕ Fin g)}
    (h : homClass u = ∑ i, μ i • homClass (x i)) (v : FreeGroup (Fin g ⊕ Fin g)) :
    intersection v u = ∑ i, μ i * intersection v (x i) := by
  simp only [intersection_eq_sum_homClass v, h, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm_cycle]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => by ring

section Walk

variable {ι : Type*} {S : ι → FreeGroup (Fin g ⊕ Fin g)} {m : ℕ} {D : ℕ → ι × Bool}
variable (hS : IsLoopSystem S) (hD : IsFaceWalk (germ S) m D)

/-- The count at the first end vanishes. -/
theorem IsFaceWalk.loCount_first {α : Type*} [LinearOrder α] {κ : ι × Bool → α}
    (hw : IsFaceWalk κ m D) (r : ι) : loCount κ r (D 0) = 0 := by
  simp [loCount, not_lt.2 (hw.first _)]

include hS hD

/-- The intersection with the path to a corner is the count at the corner. -/
theorem intersection_walkPoint_succ (r : ι) {c : ℕ} (hc : c + 1 ≤ m) :
    intersection (S r) (walkPoint S D (c + 1)) = hiCount (germ S) r (flipEnd (D c)) := by
  have hgerm : ∀ d, intersection (S r) (germ S d) =
      hiCount (germ S) r (flipEnd d) - loCount (germ S) r d := by
    rintro ⟨j, b⟩
    rw [← Int.cast_sub, hiCount_sub_loCount hS.germ_injective]
    cases b <;> simp [intersection_inv_right, intersection_eq_gram hS]
  induction c with
  | zero => simp [walkPoint_succ, hgerm, hD.loCount_first]
  | succ c ih =>
    rw [walkPoint_succ, intersection_mul_right, ih (by omega), hgerm,
      (hD.step c (by omega)).loCount_eq]
    ring

/-- The intersection with the path to the start of a departure. -/
theorem intersection_walkPoint (r : ι) {i : ℕ} (hi : i < m) :
    intersection (S r) (walkPoint S D i) = loCount (germ S) r (D i) := by
  rcases i with _ | i
  · simp [intersection_one_right, hD.loCount_first]
  · rw [intersection_walkPoint_succ hS hD r hi.le, (hD.step i hi).loCount_eq]

/-- The intersection with the shift across a side. -/
theorem intersection_sideShift (r : ι) {i l : ℕ} (hi : i < m) (hl : l < m)
    (hil : D l = flipEnd (D i)) :
    intersection (S r) (sideShift S D i l) =
      loCount (germ S) r (D i) - hiCount (germ S) r (D i) := by
  rw [sideShift, intersection_mul_right, intersection_inv_right, intersection_walkPoint hS hD r hi,
    intersection_walkPoint_succ hS hD r hl, hil, flipEnd_flipEnd]
  ring

/-- The shift across a side crosses exactly the loop of that side. -/
theorem intersection_sideShift_eq_zero_iff (r : ι) {i l : ℕ} (hi : i < m) (hl : l < m)
    (hil : D l = flipEnd (D i)) :
    intersection (S r) (sideShift S D i l) = 0 ↔ r ≠ (D i).1 := by
  rw [intersection_sideShift hS hD r hi hl hil, sub_eq_zero, Int.cast_inj]
  obtain ⟨s, b⟩ := D i
  have e₁ : germ S (r, true) = germ S (s, b) ↔ r = s ∧ b = true := by
    rw [hS.germ_injective.eq_iff, Prod.mk.injEq, @eq_comm _ true b]
  have e₂ : germ S (r, false) = germ S (s, b) ↔ r = s ∧ b = false := by
    rw [hS.germ_injective.eq_iff, Prod.mk.injEq, @eq_comm _ false b]
  simp only [loCount, hiCount]
  generalize germ S (r, true) = A, germ S (r, false) = B, germ S (s, b) = C at e₁ e₂ ⊢
  grind

end Walk

/-- At the corner `a` the ends in `E` with `B` are below and the others above. -/
private structure IsCorner {ι : Type*} (S : ι → (FreeGroup (Fin g ⊕ Fin g))) (m : ℕ) (D : ℕ → ι ×
    Bool)
    (E B : ι × Bool → Prop) (a : ℕ) : Prop where
  le : a ≤ m
  below : ∀ d, E d → B d → ∃ c, a = c + 1 ∧ germ S d ≤ germ S (flipEnd (D c))
  above : ∀ d, E d → ¬B d → a < m ∧ germ S (D a) ≤ germ S d

/-- A corner exists for every division of ends into lower and upper ones. -/
private theorem exists_isCorner {ι : Type*} [Finite ι] {S : ι → (FreeGroup (Fin g ⊕ Fin g))}
    {m : ℕ} {D : ℕ → ι × Bool}
    (hD : IsFaceWalk (germ S) m D) (hcover : ∀ f, ∃ j < m, D j = f) {E B : ι × Bool → Prop}
    (hEB : ∀ d e, E d → E e → B d → ¬B e → germ S d < germ S e) :
    ∃ a, IsCorner S m D E B a := by
  classical
  have := Fintype.ofFinite ι
  rcases (Finset.univ.filter fun d => E d ∧ B d).eq_empty_or_nonempty with h | h
  · refine ⟨0, Nat.zero_le _, fun d hE hB => ?_, fun d _ _ => ⟨hD.pos, hD.first d⟩⟩
    have : d ∈ Finset.univ.filter fun d => E d ∧ B d := by simp [hE, hB]
    simp [h] at this
  · obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_max_image _ (germ S) h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd₀ hmax
    obtain ⟨j, hj, hDj⟩ := hcover (flipEnd d₀)
    have hfl : flipEnd (D j) = d₀ := by rw [hDj, flipEnd_flipEnd]
    refine ⟨j + 1, hj, fun d hE hB => ⟨j, rfl, hfl ▸ hmax d ⟨hE, hB⟩⟩, fun d hE hB => ?_⟩
    have hlt : germ S (flipEnd (D j)) < germ S d := hfl ▸ hEB d₀ d hd₀.1 hE hd₀.2 hB
    rcases Nat.lt_or_ge (j + 1) m with hj' | hj'
    · exact ⟨hj', (hD.step j hj').2 d hlt⟩
    · refine absurd (hD.last d) (not_le.2 ?_)
      rwa [show m - 1 = j by omega]

/-- One of the two orientations of a side is not interlaced by a chord. -/
private theorem not_linked_or_not_linked {a b i l : ℕ} :
    ¬Linked (2 * a) (2 * i + 1) (2 * l + 1) (2 * b) ∨
      ¬Linked (2 * a) (2 * l + 1) (2 * i + 1) (2 * b) := by
  simp only [Linked, Between]
  omega

section Position

variable {ι : Type*} {S : ι → FreeGroup (Fin g ⊕ Fin g)} {m : ℕ} {D : ℕ → ι × Bool}
variable (hS : IsLoopSystem S) (hD : IsFaceWalk (germ S) m D)
variable {E B : ι × Bool → Prop} {a b : ℕ} (ha : IsCorner S m D E B a) (hb : b ≤ m)

include hS hD ha hb

/-- A diagonal leaves in its corner. -/
private theorem lt_diagonal_iff (hy : (walkPoint S D a)⁻¹ * walkPoint S D b ≠ 1)
    (hne : ∀ d, E d → (walkPoint S D a)⁻¹ * walkPoint S D b ≠ germ S d) {d : ι × Bool}
    (hd : E d) : germ S d < (walkPoint S D a)⁻¹ * walkPoint S D b ↔ B d := by
  have hq : walkPoint S D b ≠ walkPoint S D a := fun h => hy (by rw [h, inv_mul_cancel])
  have hout : ∀ c, c < m →
      walkPoint S D b ≤ walkPoint S D (c + 1) ∨ walkPoint S D c ≤ walkPoint S D b := fun c hc => by
    rcases Nat.lt_or_ge c b with k | k
    exacts [Or.inl (walkPoint_le hS hD k hb), Or.inr (walkPoint_le hS hD k hc.le)]
  by_cases hB : B d
  · obtain ⟨c, hca, hdc⟩ := ha.below d hd hB
    subst hca
    refine iff_of_true (lt_of_le_of_ne (hdc.trans ?_) (hne d hd).symm) hB
    exact flip_le_of_outside hS hD ha.le hq (hout c ha.le)
  · obtain ⟨ham, hdc⟩ := ha.above d hd hB
    exact iff_of_false (not_lt.2 ((le_of_outside hS hD ham hq (hout a ham)).trans hdc)) hB

variable (hlast : walkPoint S D m = surfaceRelator g)
variable (hinj : ∀ i j, i < m → j < m → D i = D j → i = j)
variable {i l : ℕ} (hi : i < m) (hl : l < m) (hil : D l = flipEnd (D i))

include hlast hinj hi hl hil

/-- A chord across a side leaves in its corner. -/
private theorem lt_crossChord_iff (hE : ∀ d, E d → d.1 ≠ (D i).1)
    (hy : (walkPoint S D a)⁻¹ * (sideShift S D i l * walkPoint S D b) ≠ 1)
    (hne : ∀ d, E d → (walkPoint S D a)⁻¹ * (sideShift S D i l * walkPoint S D b) ≠ germ S d)
    {d : ι × Bool} (hd : E d) :
    germ S d < (walkPoint S D a)⁻¹ * (sideShift S D i l * walkPoint S D b) ↔ B d := by
  by_cases hB : B d
  · obtain ⟨c, hca, hdc⟩ := ha.below d hd hB
    subst hca
    exact iff_of_true (lt_crossChord_of_le hS hD hlast hinj hi hl hil ha.le hb (hE d hd) hdc hy
      (hne d hd)) hB
  · obtain ⟨ham, hdc⟩ := ha.above d hd hB
    exact iff_of_false (crossChord_lt_of_ge hS hD hlast hinj hi hl hil ham hb (hE d hd) hdc hy
      (hne d hd)).not_gt hB

end Position

/-- The ends of the first `k` loops come in the order `κ`. -/
private def SameOrderBelow {α : Type*} [LinearOrder α] (k : ℕ) (κ : Fin (2 * g) × Bool → α)
    (S : Fin (2 * g) → (FreeGroup (Fin g ⊕ Fin g))) : Prop :=
  ∀ d e, d.1.1 < k → e.1.1 < k → (germ S d < germ S e ↔ κ d < κ e)

section Step

variable {α : Type*} [LinearOrder α] {κ : Fin (2 * g) × Bool → α} (hκ : Function.Injective κ)
  (hdet : (Matrix.of fun i j => (gram κ i j : ℚ)).det ≠ 0)
  {k : ℕ} (hk : k < 2 * g) {S : Fin (2 * g) → FreeGroup (Fin g ⊕ Fin g)} (hS : IsLoopSystem S)
  (hpat : SameOrderBelow k κ S)

include hdet hS hpat

/-- Not all of the candidates for the next loop have class in the span of the first loops. -/
private theorem exists_notMem_span {y : FreeGroup (Fin g ⊕ Fin g)}
    (hy : ∀ r : Fin (2 * g), r.1 < k → intersection (S r) y = gram κ r ⟨k, hk⟩)
    (hys : homClass y ∈
      Submodule.span ℚ (Set.range fun i : Fin k => homClass (S (Fin.castLE hk.le i))))
    {u : Fin (2 * g) → (FreeGroup (Fin g ⊕ Fin g))}
    (hu : ∀ s : Fin (2 * g), k ≤ s.1 → ∀ r, intersection (S r) (u s) = 0 ↔ r ≠ s) :
    ∃ s : Fin (2 * g), k ≤ s.1 ∧ homClass (u s) ∉
      Submodule.span ℚ (Set.range fun i : Fin k => homClass (S (Fin.castLE hk.le i))) := by
  classical
  by_contra hc
  push Not at hc
  choose μ hμ using fun s : {s : Fin (2 * g) // k ≤ s.1} =>
    Submodule.mem_span_range_iff_exists_fun ℚ |>.1 (hc s.1 s.2)
  obtain ⟨lam, hlam⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hys
  set A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℚ := Matrix.of fun i j => (gram κ i j : ℚ) with hA
  let pad : (Fin k → ℚ) → Fin (2 * g) → ℚ := fun v =>
    ∑ i, v i • Pi.single (Fin.castLE hk.le i) 1
  have hpad : ∀ (v : Fin k → ℚ) j, pad v (Fin.castLE hk.le j) = v j := fun v j => by
    simp [pad, Finset.sum_apply, Pi.single_apply, Fin.castLE_inj]
  have hpad' : ∀ (v : Fin k → ℚ), pad v ⟨k, hk⟩ = 0 := fun v => by
    have : ∀ i : Fin k, (⟨k, hk⟩ : Fin (2 * g)) ≠ Fin.castLE hk.le i := fun i h => by
      have := congrArg Fin.val h
      simp at this
      omega
    simp [pad, Finset.sum_apply, this]
  -- below `k` the matrix computes intersections
  have hgram : ∀ (r : Fin (2 * g)) i, r.1 < k →
      gram κ r (Fin.castLE hk.le i) = gram (germ S) r (Fin.castLE hk.le i) := fun r i hr => by
    have := gram_congr (κ := fun d : Fin k × Bool => κ (Fin.castLE hk.le d.1, d.2))
      (κ' := fun d : Fin k × Bool => germ S (Fin.castLE hk.le d.1, d.2))
      (fun d e => (hpat _ _ d.1.2 e.1.2).symm) ⟨r, hr⟩ i
    exact this
  have hmul : ∀ (v : Fin k → ℚ) (w : FreeGroup (Fin g ⊕ Fin g)) (r : Fin (2 * g)), r.1 < k →
      ∑ i, v i • homClass (S (Fin.castLE hk.le i)) = homClass w →
      A.mulVec (pad v) r = intersection (S r) w := fun v w r hr hw => by
    rw [intersection_eq_sum_of_homClass hw.symm]
    simp [pad, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, hA, Matrix.col,
      intersection_eq_gram hS, hgram r _ hr]
  let W : Option {s : Fin (2 * g) // k ≤ s.1} → Fin (2 * g) → ℚ := fun o =>
    o.elim (Pi.single ⟨k, hk⟩ 1 - pad lam) fun s => pad (μ s)
  have hkill : ∀ o (r : Fin (2 * g)), r.1 < k → A.mulVec (W o) r = 0 := by
    rintro (_ | s) r hr
    · simp only [W, Option.elim_none, Matrix.mulVec_sub, Pi.sub_apply, sub_eq_zero,
        hmul lam y r hr hlam, hy r hr]
      simp [hA, Matrix.col]
    · simp only [W, Option.elim_some, hmul (μ s) (u s.1) r hr (hμ s)]
      exact (hu s.1 s.2 r).2 fun h => by have := s.2; subst h; omega
  have hW : LinearIndependent ℚ W := by
    rw [Fintype.linearIndependent_iff]
    intro c hc0
    rw [Fintype.sum_option] at hc0
    have h0 : c none = 0 := by
      have := congrFun hc0 ⟨k, hk⟩
      simpa [W, Finset.sum_apply, hpad'] using this
    have hcoef : ∀ i, ∑ s, c (some s) * μ s i = 0 := fun i => by
      have := congrFun hc0 (Fin.castLE hk.le i)
      simpa [W, h0, Finset.sum_apply, hpad] using this
    rintro (_ | r)
    · exact h0
    · have h1 : ∑ s, c (some s) * intersection (S r.1) (u s.1) = 0 := by
        simp only [fun s => intersection_eq_sum_of_homClass (hμ s).symm (S r.1), Finset.mul_sum]
        rw [Finset.sum_comm]
        simp [← mul_assoc, ← Finset.sum_mul, hcoef]
      rw [Finset.sum_eq_single r (fun s _ hs => by
        rw [(hu s.1 s.2 r.1).2 fun h => hs (Subtype.ext h).symm, mul_zero]) (by simp)] at h1
      exact (mul_eq_zero.1 h1).resolve_right fun h => (hu r.1 r.2 r.1).1 h rfl
  have hV : LinearIndependent ℚ fun o (r : {r : Fin (2 * g) // k ≤ r.1}) =>
      A.mulVec (W o) r.1 := by
    rw [Fintype.linearIndependent_iff] at hW ⊢
    intro c hc0
    refine hW c (Matrix.eq_zero_of_mulVec_eq_zero hdet (funext fun r => ?_))
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply]
    rcases Nat.lt_or_ge r.1 k with hr | hr
    · simp [hkill _ r hr]
    · simpa [Finset.sum_apply] using congrFun hc0 ⟨r, hr⟩
  have := hV.fintype_card_le_finrank
  simp at this

include hκ

/-- The next loop of the prescribed order. -/
private theorem exists_next (hli : LinearIndependent ℚ fun i => homClass (S i)) :
    ∃ z : FreeGroup (Fin g ⊕ Fin g), (∀ h, ¬Linked 1 z h (h * z)) ∧
      (∀ (i : Fin k) h, ¬Linked 1 z h (h * S (Fin.castLE hk.le i))) ∧
      homClass z ∉
        Submodule.span ℚ (Set.range fun i : Fin k => homClass (S (Fin.castLE hk.le i))) ∧
      (∀ d : Fin (2 * g) × Bool, d.1.1 < k → (germ S d < z ↔ κ d < κ (⟨k, hk⟩, true))) ∧
      (∀ d : Fin (2 * g) × Bool, d.1.1 < k → (germ S d < z⁻¹ ↔ κ d < κ (⟨k, hk⟩, false))) ∧
      (z < z⁻¹ ↔ κ (⟨k, hk⟩, true) < κ (⟨k, hk⟩, false)) := by
  classical
  set kk : Fin (2 * g) := ⟨k, hk⟩ with hkk
  set X := Submodule.span ℚ (Set.range fun i : Fin k => homClass (S (Fin.castLE hk.le i)))
  have : Nonempty (Fin (2 * g)) := ⟨kk⟩
  let e : Fin (2 * g) ≃ Fin g ⊕ Fin g := (finCongr (two_mul g)).trans finSumFinEquiv.symm
  have hdS := det_gram_ne_zero e hS hli
  obtain ⟨m, D, hD, hcover, hinj⟩ := exists_isFaceWalk hS.germ_injective hdS
  have hlast := walkPoint_last e hS hdS hD
  let E : Fin (2 * g) × Bool → Prop := fun d => d.1.1 < k
  have hne : ∀ d, E d → ∀ t, κ d ≠ κ (kk, t) := fun d hd t h => by
    have := congrArg (fun p => (Prod.fst p).1) (hκ h)
    simp [hkk] at this
    simp [E, this] at hd
  have hcorner : ∀ t, ∃ a, IsCorner S m D E (fun d => κ d < κ (kk, t)) a := fun t =>
    exists_isCorner hD hcover fun d e hd he hB hB' =>
      (hpat d e hd he).2 (lt_of_lt_of_le hB (not_lt.1 hB'))
  obtain ⟨a, ha⟩ := hcorner true
  obtain ⟨b, hb⟩ := hcorner false
  have hcount : ∀ {t c}, IsCorner S m D E (fun d => κ d < κ (kk, t)) c → ∀ r : Fin (2 * g),
      r.1 < k → intersection (S r) (walkPoint S D c) = loCount κ r (kk, t) := by
    intro t c hc r hr
    rcases c with _ | c
    · have : ∀ s, ¬κ (r, s) < κ (kk, t) := fun s h => by
        obtain ⟨c, hc', -⟩ := hc.below (r, s) hr h
        omega
      simp [intersection_one_right, loCount, this]
    · rw [intersection_walkPoint_succ hS hD r hc.le]
      have : ∀ s, germ S (r, s) ≤ germ S (flipEnd (D c)) ↔ κ (r, s) < κ (kk, t) := fun s => by
        refine ⟨fun h => by_contra fun hn => ?_, fun h => ?_⟩
        · obtain ⟨hcm, hle⟩ := hc.above (r, s) hr hn
          exact absurd (hle.trans h) (not_le.2 (hD.step c hcm).1)
        · obtain ⟨c', hc', hle⟩ := hc.below (r, s) hr h
          obtain rfl : c = c' := by omega
          exact hle
      simp only [hiCount, loCount, this]
  set y₀ := (walkPoint S D a)⁻¹ * walkPoint S D b with hy₀
  have hy : ∀ r : Fin (2 * g), r.1 < k → intersection (S r) y₀ = gram κ r kk := fun r hr => by
    rw [hy₀, intersection_mul_right, intersection_inv_right, hcount ha r hr, hcount hb r hr]
    have e₁ := hne (r, true) hr false
    have e₂ := hne (r, false) hr false
    have e₃ := hne (r, false) hr true
    simp only [gram, loCount, le_iff_lt_or_eq, e₁, e₂, e₃, or_false]
    push_cast
    ring
  have hside : ∀ s : Fin (2 * g), ∃ i l, i < m ∧ l < m ∧ D l = flipEnd (D i) ∧ (D i).1 = s ∧
      ¬Linked (2 * a) (2 * i + 1) (2 * l + 1) (2 * b) := fun s => by
    obtain ⟨i, hi, hDi⟩ := hcover (s, true)
    obtain ⟨l, hl, hDl⟩ := hcover (s, false)
    rcases not_linked_or_not_linked (a := a) (b := b) (i := i) (l := l) with h | h
    · exact ⟨i, l, hi, hl, by simp [hDi, hDl], by rw [hDi], h⟩
    · exact ⟨l, i, hl, hi, by simp [hDi, hDl], by rw [hDl], h⟩
  choose iS lS hiS hlS hilS hfst hpl using hside
  have hnotMem : ∀ {z : FreeGroup (Fin g ⊕ Fin g)}, homClass z ∉ X → z ≠ 1 ∧ z⁻¹ ≠ 1 ∧
      (∀ d, E d → z ≠ germ S d) ∧ ∀ d, E d → z⁻¹ ≠ germ S d := by
    intro z hz
    have hz1 : z ≠ 1 := fun h => hz (by rw [h, homClass_one]; exact zero_mem _)
    have hmem : ∀ d, E d → homClass (germ S d) ∈ X := by
      rintro ⟨j, t⟩ hd
      have : homClass (S j) ∈ X := Submodule.subset_span ⟨⟨j, hd⟩, rfl⟩
      cases t
      · simpa using this
      · exact this
    exact ⟨hz1, inv_ne_one.2 hz1, fun d hd h => hz (h ▸ hmem d hd), fun d hd h =>
      hz (by simpa [← h] using hmem d hd)⟩
  -- a candidate outside the span, with both ends in their corners
  obtain ⟨z, hz, hxz, hspan, hout, hinn⟩ : ∃ z : FreeGroup (Fin g ⊕ Fin g), (∀ h, ¬Linked 1 z h
      (h * z)) ∧
      (∀ (i : Fin k) h, ¬Linked 1 z h (h * S (Fin.castLE hk.le i))) ∧ homClass z ∉ X ∧
      (∀ d, E d → (germ S d < z ↔ κ d < κ (kk, true))) ∧
      (∀ d, E d → (germ S d < z⁻¹ ↔ κ d < κ (kk, false))) := by
    by_cases h0 : homClass y₀ ∈ X
    · obtain ⟨s, hs, hus⟩ := exists_notMem_span hdet hk hS hpat hy h0
        (u := fun s => sideShift S D (iS s) (lS s)) fun s _ r => by
          rw [intersection_sideShift_eq_zero_iff hS hD r (hiS s) (hlS s) (hilS s), hfst]
      set u := sideShift S D (iS s) (lS s) with hu
      set z := (walkPoint S D a)⁻¹ * (u * walkPoint S D b) with hz
      have hspan : homClass z ∉ X := fun h => hus (by
        have := sub_mem h h0
        simpa [hz, hy₀] using this)
      have hzinv : z⁻¹ = (walkPoint S D b)⁻¹ *
          (sideShift S D (lS s) (iS s) * walkPoint S D a) := by
        rw [hz, ← sideShift_inv (hilS s), hu]; group
      obtain ⟨hz1, hz1', hzne, hzne'⟩ := hnotMem hspan
      have hE : ∀ d, E d → d.1 ≠ (D (iS s)).1 := fun d hd h => by
        rw [hfst] at h
        subst h
        exact absurd hd (not_lt.2 hs)
      refine ⟨z, fun h => not_linked_crossChord hS hD hlast hinj (hiS s) (hlS s) (hilS s) ha.le
        hb.le (hpl s) h, fun i h => not_linked_crossChord_germ hS hD hlast hinj (hiS s) (hlS s)
        (hilS s) ha.le hb.le (hE (Fin.castLE hk.le i, true) i.2) h, hspan, fun d hd => ?_,
        fun d hd => ?_⟩
      · exact lt_crossChord_iff hS hD ha hb.le hlast hinj (hiS s) (hlS s) (hilS s) hE hz1 hzne hd
      · rw [hzinv] at hz1' hzne' ⊢
        refine lt_crossChord_iff hS hD hb ha.le hlast hinj (hlS s) (hiS s)
          (by rw [hilS, flipEnd_flipEnd]) (fun d hd => ?_) hz1' hzne' hd
        rw [hilS]
        exact hE d hd
    · have hzinv : y₀⁻¹ = (walkPoint S D b)⁻¹ * walkPoint S D a := by rw [hy₀]; group
      obtain ⟨hz1, hz1', hzne, hzne'⟩ := hnotMem h0
      refine ⟨y₀, fun h => not_linked_diagonal hS hD hlast hinj ha.le hb.le h,
        fun i h => not_linked_diagonal_germ hS hD hlast ha.le hb.le _ h, h0,
        fun d hd => lt_diagonal_iff hS hD ha hb.le hz1 hzne hd, fun d hd => ?_⟩
      rw [hzinv] at hz1' hzne' ⊢
      exact lt_diagonal_iff hS hD hb ha.le hz1' hzne' hd
  by_cases hord : z < z⁻¹ ↔ κ (kk, true) < κ (kk, false)
  · exact ⟨z, hz, hxz, hspan, hout, hinn, hord⟩
  -- otherwise both ends are in one gap and the loop can be reversed
  have hzz : z ≠ z⁻¹ := fun h => hspan (by
    have h' : homClass z = -homClass z := (congrArg homClass h).trans (homClass_inv z)
    rw [self_eq_neg.1 h']
    exact zero_mem _)
  have hTT : κ (kk, true) ≠ κ (kk, false) := fun h => by simpa using hκ h
  have hgap : ∀ d, E d → (κ d < κ (kk, true) ↔ κ d < κ (kk, false)) := fun d hd => by
    rcases lt_or_gt_of_ne hTT with h | h
    · have hzlt : z⁻¹ < z := lt_of_le_of_ne (not_lt.1 fun h' => hord (iff_of_true h' h)) hzz.symm
      exact ⟨fun h' => h'.trans h, fun h' => (hout d hd).1 (((hinn d hd).2 h').trans hzlt)⟩
    · have hzlt : z < z⁻¹ := not_not.1 fun h' => hord (iff_of_false h' h.not_gt)
      exact ⟨fun h' => (hinn d hd).1 (((hout d hd).2 h').trans hzlt), fun h' => h'.trans h⟩
  refine ⟨z⁻¹, fun h hl => hz (z * h * z⁻¹) ?_, fun i h hl => hxz i (z * h) ?_,
    fun h => hspan (by simpa using neg_mem h), fun d hd => (hinn d hd).trans (hgap d hd).symm,
    fun d hd => by rw [inv_inv]; exact (hout d hd).trans (hgap d hd), ?_⟩
  · rw [← linked_mul_left z, mul_one, mul_inv_cancel, ← mul_assoc] at hl
    rw [inv_mul_cancel_right]
    exact linked_swap_left.1 (linked_swap_right.1 hl)
  · rw [← linked_mul_left z, mul_one, mul_inv_cancel, ← mul_assoc] at hl
    exact linked_swap_left.1 hl
  · rw [inv_inv]
    rcases lt_or_gt_of_ne hzz with h | h
    · exact iff_of_false h.not_gt fun h' => hord (iff_of_true h h')
    · exact iff_of_true h (not_not.1 fun h' => hord (iff_of_false h.not_gt h'))

end Step

/-- **Completion with a prescribed order.** A loop system with independent classes is part of a
full one whose ends come in a prescribed order extending its own, if the intersection matrix of
the order is invertible. -/
theorem exists_full_system_of_order {α : Type*} [LinearOrder α] {κ : Fin (2 * g) × Bool → α}
    (hκ : Function.Injective κ) (hdet : (Matrix.of fun i j => (gram κ i j : ℚ)).det ≠ 0) {k : ℕ}
    {x : Fin k → (FreeGroup (Fin g ⊕ Fin g))} (hk : k ≤ 2 * g) (hx : IsLoopSystem x)
    (hli : LinearIndependent ℚ fun i => homClass (x i))
    (hord : ∀ d e, germ x d < germ x e ↔
      κ (Fin.castLE hk d.1, d.2) < κ (Fin.castLE hk e.1, e.2)) :
    ∃ y : Fin (2 * g) → (FreeGroup (Fin g ⊕ Fin g)), IsLoopSystem y ∧ LinearIndependent ℚ
        (fun i => homClass (y i)) ∧
      (∀ i, y (Fin.castLE hk i) = x i) ∧ ∀ d e, germ y d < germ y e ↔ κ d < κ e := by
  suffices key : ∀ n j, j + n = 2 * g → ∀ S : Fin (2 * g) → (FreeGroup (Fin g ⊕ Fin g)),
      IsLoopSystem S →
      LinearIndependent ℚ (fun i => homClass (S i)) → SameOrderBelow j κ S →
      ∃ y : Fin (2 * g) → (FreeGroup (Fin g ⊕ Fin g)), IsLoopSystem y ∧ LinearIndependent ℚ
          (fun i => homClass (y i)) ∧
        (∀ i : Fin (2 * g), i.1 < j → y i = S i) ∧ ∀ d e, germ y d < germ y e ↔ κ d < κ e by
    obtain ⟨_, S, hS, hSli, hSx⟩ := hx.exists_extension hli
    obtain ⟨y, h₁, h₂, h₃, h₄⟩ := key (2 * g - k) k (by omega) S hS hSli fun d e hd he => by
      have hg' : ∀ d : Fin (2 * g) × Bool, ∀ hd : d.1.1 < k,
          germ S d = germ x (⟨d.1, hd⟩, d.2) := by
        rintro ⟨i, t⟩ hi
        have := hSx ⟨i, hi⟩
        cases t <;> simp only [germ_true, germ_false] <;> exact by rw [← this]; rfl
      rw [hg' d hd, hg' e he, hord]
      rfl
    exact ⟨y, h₁, h₂, fun i => (h₃ _ i.2).trans (hSx i), h₄⟩
  intro n
  induction n with
  | zero =>
    intro j hj S hS hSli hpat
    exact ⟨S, hS, hSli, fun i _ => rfl, fun d e => hpat d e (by omega) (by omega)⟩
  | succ n ih =>
    intro j hj S hS hSli hpat
    have hj' : j < 2 * g := by omega
    obtain ⟨z, hz, hxz, hspan, hout, hinn, hord⟩ := exists_next hκ hdet hj' hS hpat hSli
    have hx' : IsLoopSystem (Fin.snoc (S ∘ Fin.castLE hj'.le) z) :=
      (hS.comp (Fin.castLE_injective _)).snoc hz hxz hspan
    have hli' : LinearIndependent ℚ fun i =>
        homClass ((Fin.snoc (S ∘ Fin.castLE hj'.le) z : Fin (j + 1) → (FreeGroup (Fin g ⊕ Fin g)))
            i) := by
      have : (fun i => homClass ((Fin.snoc (S ∘ Fin.castLE hj'.le) z : Fin (j + 1) →
          (FreeGroup (Fin g ⊕ Fin g))) i)) =
          Fin.snoc (fun i => homClass (S (Fin.castLE hj'.le i))) (homClass z) := by
        funext i
        induction i using Fin.lastCases <;> simp
      rw [this]
      exact linearIndependent_finSnoc.2 ⟨hSli.comp _ (Fin.castLE_injective _), hspan⟩
    obtain ⟨hj1, S', hS', hS'li, hS'x⟩ := hx'.exists_extension hli'
    have hold : ∀ i : Fin (2 * g), i.1 < j → S' i = S i := fun i hi => by
      have := hS'x (Fin.castSucc ⟨i.1, hi⟩)
      rw [Fin.snoc_castSucc] at this
      exact this
    have hnew : S' ⟨j, hj'⟩ = z := by
      have := hS'x (Fin.last j)
      rw [Fin.snoc_last] at this
      exact this
    have hcases : ∀ d : Fin (2 * g) × Bool, d.1.1 < j + 1 →
        (d.1.1 < j ∧ germ S' d = germ S d) ∨ d.1 = ⟨j, hj'⟩ := by
      rintro ⟨i, t⟩ hi
      rcases (Nat.le_of_lt_succ hi).lt_or_eq with h | h
      · refine Or.inl ⟨h, ?_⟩
        cases t <;> simp [hold i h]
      · exact Or.inr (Fin.ext h)
    have hpat' : SameOrderBelow (j + 1) κ S' := by
      have hmix : ∀ (d : Fin (2 * g) × Bool) (t : Bool), d.1.1 < j → germ S' d = germ S d →
          (germ S' d < germ S' (⟨j, hj'⟩, t) ↔ κ d < κ (⟨j, hj'⟩, t)) := by
        intro d t hd he
        rw [he]
        cases t
        · simpa [hnew] using hinn d hd
        · simpa [hnew] using hout d hd
      have hflip : ∀ d e : Fin (2 * g) × Bool, d ≠ e →
          (germ S' d < germ S' e ↔ κ d < κ e) → (germ S' e < germ S' d ↔ κ e < κ d) :=
        fun d e hne h => by
          have h₁ := hS'.germ_injective.ne hne
          have h₂ := hκ.ne hne
          rw [← not_iff_not, not_lt, not_lt, h₁.le_iff_lt, h₂.le_iff_lt]
          exact h
      intro d e hd he
      rcases hcases d hd with ⟨hd', hde⟩ | hd' <;> rcases hcases e he with ⟨he', hee⟩ | he'
      · rw [hde, hee]; exact hpat d e hd' he'
      · obtain ⟨i, t⟩ := e
        subst he'
        exact hmix d t hd' hde
      · obtain ⟨i, t⟩ := d
        subst hd'
        exact hflip e _ (fun h => by simp [h] at he') (hmix e t he' hee)
      · obtain ⟨i, t⟩ := d
        obtain ⟨i', t'⟩ := e
        subst hd' he'
        cases t <;> cases t'
        · simp
        · exact hflip (_, true) (_, false) (by simp) (by simpa [hnew] using hord)
        · simpa [hnew] using hord
        · simp
    obtain ⟨y, h₁, h₂, h₃, h₄⟩ := ih (j + 1) (by omega) S' hS' hS'li hpat'
    exact ⟨y, h₁, h₂, fun i hi => (h₃ i (by omega)).trans (hold i hi), h₄⟩

/-- **Classification.** Two loop systems with independent classes and the same order of ends
differ by an element of the stabiliser of the relator. -/
theorem exists_mem_wordStabilizer_map_eq {ι : Type*} [Finite ι]
    {x x' : ι → (FreeGroup (Fin g ⊕ Fin g))}
    (hx : IsLoopSystem x) (hli : LinearIndependent ℚ fun i => homClass (x i))
    (hx' : IsLoopSystem x') (hli' : LinearIndependent ℚ fun i => homClass (x' i))
    (hord : ∀ d e, germ x d < germ x e ↔ germ x' d < germ x' e) :
    ∃ φ ∈ wordStabilizer g, ∀ i, φ (x i) = x' i := by
  classical
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨1, one_mem _, fun i => Subsingleton.elim _ _⟩
  obtain ⟨k, ⟨f⟩⟩ := Finite.exists_equiv_fin ι
  have : Nonempty (Fin (2 * g)) := ⟨⟨0, by omega⟩⟩
  let e : Fin (2 * g) ≃ Fin g ⊕ Fin g := (finCongr (two_mul g)).trans finSumFinEquiv.symm
  obtain ⟨hk, S, hS, hSli, hSx⟩ :=
    (hx.comp f.symm.injective).exists_extension (hli.comp _ f.symm.injective)
  have hdS := det_gram_ne_zero e hS hSli
  obtain ⟨y, hy, hyli, hyx, hyord⟩ := exists_full_system_of_order hS.germ_injective hdS hk
    (hx'.comp f.symm.injective) (hli'.comp _ f.symm.injective) fun d e => by
      have key : ∀ d : Fin k × Bool,
          germ S (Fin.castLE hk d.1, d.2) = germ x (f.symm d.1, d.2) := by
        rintro ⟨i, t⟩
        cases t <;> simp [hSx]
      rw [key, key, hord]
      rfl
  have hdy := det_gram_ne_zero e hy hyli
  obtain ⟨m, D, hD, -, -⟩ := exists_isFaceWalk hS.germ_injective hdS
  let eS := MulEquiv.ofBijective _ (bijective_lift_of_gram e hS hdS)
  let ey := MulEquiv.ofBijective _ (bijective_lift_of_gram e hy hdy)
  let φ : MulAut (FreeGroup (Fin g ⊕ Fin g)) := eS.symm.trans ey
  have hφ : ∀ i, φ (S i) = y i := fun i => by
    have h1 : eS (FreeGroup.of i) = S i := by simp [eS]
    change ey (eS.symm (S i)) = y i
    rw [← h1, MulEquiv.symm_apply_apply]
    simp [ey]
  refine ⟨φ, ?_, fun i => ?_⟩
  · rw [MulAction.mem_stabilizer_iff, MulAut.smul_def]
    conv_lhs => rw [← walkPoint_last e hS hdS hD]
    rw [map_walkPoint, funext hφ]
    exact walkPoint_last e hy hdy (hD.congr fun d e => (hyord d e).symm)
  · have h₁ := hSx (f i)
    have h₂ := hyx (f i)
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at h₁ h₂
    rw [← h₁, hφ, h₂]

end

end StableMappingClass.FreeModel
