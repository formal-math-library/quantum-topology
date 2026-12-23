import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.WeightsExact
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Lifts of a stabilising element that are adapted to a point

Let a Lie–Rinehart ring `L` over `A` be given with a maximal ideal `m`, and let `ξ₀` in `L` carry
`A` to `m`.  Its roots on the elements of `L` that stabilise the point, and on the conormal vectors
that `L` kills, are known.  Modulo `m L` there is one further choice of `ξ` with the same roots and
the root zero on all of `L / m L` and on the whole conormal module.

## Main results

* `SatakeTheory.CoarseFunctor.Point.exists_dualSystems`
* `SatakeTheory.CoarseFunctor.Point.exists_adapted`
-/

namespace SatakeTheory.CoarseFunctor.Point

/-- **Dual systems** for a pairing with values in a residue field. -/
theorem exists_dualSystems {A M N : Type*} [CommRing A] {m : Ideal A} [m.IsMaximal]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [Module.Finite A M]
    (B : M →ₗ[A] N →ₗ[A] A ⧸ m) :
    ∃ (n : ℕ) (e : Fin n → M) (f : Fin n → N),
      (∀ i j, B (e i) (f j) = if i = j then 1 else 0) ∧
      ∀ x, ∃ c : Fin n → A, ∀ y, B (x - ∑ i, c i • e i) y = 0 := by
  classical
  let _ := Ideal.Quotient.field m
  obtain ⟨r, g, hg⟩ := Module.Finite.exists_fin (R := A) (M := M)
  let s : Set (N → A ⧸ m) := Set.range fun i y => B (g i) y
  have : FiniteDimensional (A ⧸ m) (Submodule.span (A ⧸ m) s) :=
    FiniteDimensional.span_of_finite _ (Set.finite_range _)
  obtain ⟨w, hws, hspan, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq (A ⧸ m) s
  choose i hi using hws
  have hs : ∀ x, (fun y => B x y) ∈ Submodule.span (A ⧸ m) (Set.range w) := fun x => by
    rw [hspan]
    have hx : x ∈ Submodule.span A (Set.range g) := hg ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero =>
      convert Submodule.zero_mem (Submodule.span (A ⧸ m) s)
      simp
    | add x x' _ _ h h' =>
      convert Submodule.add_mem _ h h' using 1
      ext y
      simp
    | smul a x _ h =>
      convert Submodule.smul_mem _ (Ideal.Quotient.mk m a) h using 1
      ext y
      simp [Algebra.smul_def]
  have hc : ∀ x, ∃ c : _ → A, ∀ y, B x y = ∑ i, c i • w i y := fun x => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hs x)
    choose b hb using fun i => Ideal.Quotient.mk_surjective (c i)
    refine ⟨b, fun y => (congrFun hc y).symm.trans ?_⟩
    simp [Finset.sum_apply, Algebra.smul_def, ← hb]
  have hf : ∀ v : _ → A ⧸ m, ∃ y, ∀ i, w i y = v i := fun v => by
    have hv : v ∈ Submodule.span (A ⧸ m) (Set.range (flip w)) :=
      (span_flip_eq_top_iff_linearIndependent.2 hli) ▸ Submodule.mem_top
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨y, rfl⟩ := hv
      exact ⟨y, fun _ => rfl⟩
    | zero => exact ⟨0, fun i => by simp [← hi]⟩
    | add v v' _ _ h h' =>
      obtain ⟨y, hy⟩ := h
      obtain ⟨y', hy'⟩ := h'
      exact ⟨y + y', fun i => by simp [← hi, ← hy, ← hy']⟩
    | smul a v _ h =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨y, hy⟩ := h
      exact ⟨a • y, fun i => by simp [← hi, ← hy, Algebra.smul_def]⟩
  choose f hf using fun j => hf fun i => if i = j then 1 else 0
  refine ⟨_, fun j => g (i j), f, fun i' j => by rw [← hf, ← hi], fun x => ?_⟩
  obtain ⟨c, hc⟩ := hc x
  exact ⟨c, fun y => by simp [hc, ← hi]⟩

/-- Operators that agree modulo a subgroup have the same roots there. -/
theorem applyRoots_sub_mem {M : Type*} [AddCommGroup M] {K W : AddSubgroup M} {T U : M →+ M}
    (hT : ∀ x ∈ W, T x ∈ W) (hU : ∀ x ∈ K, U x ∈ K) (h : ∀ x ∈ K, T x - U x ∈ W) (l : List ℤ)
    {x y : M} (hy : y ∈ K) (hxy : x - y ∈ W) : applyRoots T l x - applyRoots U l y ∈ W := by
  induction l generalizing x y with
  | nil => exact hxy
  | cons a l ih =>
    refine ih (K.sub_mem (hU y hy) (K.zsmul_mem hy a)) ?_
    have : T x - a • x - (U y - a • y) = T (x - y) + (T y - U y) - a • (x - y) := by
      rw [map_sub, smul_sub]
      abel
    rw [this]
    exact W.sub_mem (W.add_mem (hT _ hxy) (h y hy)) (W.zsmul_mem hxy a)

variable {A : Type*} [CommRing A] {L : Type*} [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] {m : Ideal A} {ξ₀ : L}

/-- The pairing of a Lie–Rinehart ring with an ideal, with values in the residue ring. -/
def conormalPairing (m : Ideal A) (L : Type*) [LieRing L] [Module A L] [LieRingModule L A]
    [LieRinehartRing A L] : L →ₗ[A] m →ₗ[A] A ⧸ m :=
  LinearMap.mk₂ A (fun x r => Ideal.Quotient.mk m ⁅x, (r : A)⁆)
    (fun x y r => by rw [add_lie, map_add])
    (fun a x r => by rw [LieRinehartRing.lie_smul_eq_mul, map_mul]; rfl)
    (fun x r s => by rw [Submodule.coe_add, lie_add, map_add])
    fun a x r => by
      rw [Submodule.coe_smul, smul_eq_mul, LieRinehartRing.leibniz_mul_right, map_add,
        (Ideal.Quotient.eq_zero_iff_mem (a := ⁅x, a⁆ * (r : A))).2 (m.mul_mem_left _ r.2), add_zero]
      rfl

theorem conormalPairing_eq_zero {x : L} {r : m} :
    conormalPairing m L x r = 0 ↔ ⁅x, (r : A)⁆ ∈ m :=
  Ideal.Quotient.eq_zero_iff_mem

/-- **Adapted lifts**: an element that carries `A` to a maximal ideal `m` can be changed modulo
`m L` so that its roots on the stabiliser and on the conormal vectors that `L` kills, together
with zero, are its roots on `L / m L` and on the conormal module. -/
theorem exists_adapted [m.IsMaximal] [Module.Finite A L] (hξ₀ : ∀ a : A, ⁅ξ₀, a⁆ ∈ m)
    {l₁ l₂ : List ℤ}
    (h₁ : ∀ x : L, (∀ a : A, ⁅x, a⁆ ∈ m) →
      applyRoots (lieHom L ξ₀) l₁ x ∈ m • (⊤ : Submodule A L))
    (h₂ : ∀ r ∈ m, (∀ x : L, ⁅x, r⁆ ∈ m) → applyRoots (lieHom A ξ₀) l₂ r ∈ m ^ 2) :
    ∃ ξ : L, ξ - ξ₀ ∈ m • (⊤ : Submodule A L) ∧
      (∀ x : L, applyRoots (lieHom L ξ) (0 :: l₁) x ∈ m • (⊤ : Submodule A L)) ∧
      ∀ r ∈ m, applyRoots (lieHom A ξ) (0 :: l₂) r ∈ m ^ 2 := by
  classical
  obtain ⟨n, e, f, hef, he⟩ := exists_dualSystems (conormalPairing m L)
  set W : Submodule A L := m • ⊤
  have hW : ∀ {a : A} (x : L), a ∈ m → a • x ∈ W := fun x ha =>
    Submodule.smul_mem_smul ha Submodule.mem_top
  let ξ := ξ₀ + ∑ l, (f l : A) • ⁅ξ₀, e l⁆
  have hξW : ξ - ξ₀ ∈ W := by
    rw [add_sub_cancel_left]
    exact sum_mem fun l _ => hW _ (f l).2
  have hlieA : ∀ x ∈ W, ∀ a : A, ⁅x, a⁆ ∈ m := fun x hx a => by
    refine Submodule.smul_induction_on hx (fun b hb y _ => ?_) fun y z hy hz => ?_
    · rw [LieRinehartRing.lie_smul_eq_mul]
      exact m.mul_mem_right _ hb
    · rw [add_lie]
      exact add_mem hy hz
  have hξ : ∀ a : A, ⁅ξ, a⁆ ∈ m := fun a => by
    have := add_mem (hlieA _ hξW a) (hξ₀ a)
    rwa [← add_lie, sub_add_cancel] at this
  have hξL : ∀ x ∈ W, ⁅ξ, x⁆ ∈ W := fun x hx => by
    refine Submodule.smul_induction_on hx (fun a ha y _ => ?_) fun y z hy hz => ?_
    · rw [LieRinehartRing.leibniz_smul_right]
      exact add_mem (hW _ ha) (hW _ (hξ a))
    · rw [lie_add]
      exact add_mem hy hz
  -- the bracket with `ξ`, modulo `m L`
  have hbr : ∀ x : L, ⁅ξ, x⁆ - (⁅ξ₀, x⁆ - ∑ l, ⁅x, (f l : A)⁆ • ⁅ξ₀, e l⁆) ∈ W := fun x => by
    have : ⁅ξ, x⁆ - (⁅ξ₀, x⁆ - ∑ l, ⁅x, (f l : A)⁆ • ⁅ξ₀, e l⁆) =
        -∑ l, (f l : A) • ⁅x, ⁅ξ₀, e l⁆⁆ := by
      rw [← lie_skew ξ x, lie_add, lie_sum, ← lie_skew ξ₀ x]
      simp only [LieRinehartRing.leibniz_smul_right, Finset.sum_add_distrib]
      abel
    rw [this]
    exact neg_mem (sum_mem fun l _ => hW _ (f l).2)
  have hstab : ∀ x : L, (∀ r ∈ m, ⁅x, r⁆ ∈ m) → ⁅ξ, x⁆ - ⁅ξ₀, x⁆ ∈ W := fun x hx => by
    have := sub_mem (hbr x) (sum_mem fun l (_ : l ∈ Finset.univ) => hW ⁅ξ₀, e l⁆ (hx _ (f l).2))
    rwa [sub_sub, sub_add_cancel] at this
  have hbasis : ∀ j, ⁅ξ, e j⁆ ∈ W := fun j => by
    have h : ∑ l, (⁅e j, (f l : A)⁆ - if j = l then 1 else 0) • ⁅ξ₀, e l⁆ ∈ W :=
      sum_mem fun l _ => hW _ (Ideal.Quotient.eq.1 ((hef j l).trans (by split <;> simp)))
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] at h
    have := sub_mem (hbr (e j)) h
    rwa [sub_sub, sub_add_sub_cancel, sub_self, sub_zero] at this
  have hx : ∀ x : L, ∃ y : L, (∀ r ∈ m, ⁅y, r⁆ ∈ m) ∧ ⁅ξ, x⁆ - ⁅ξ₀, y⁆ ∈ W := fun x => by
    obtain ⟨c, hc⟩ := he x
    have hy : ∀ r ∈ m, ⁅x - ∑ i, c i • e i, r⁆ ∈ m := fun r hr =>
      conormalPairing_eq_zero.1 (hc ⟨r, hr⟩)
    refine ⟨_, hy, ?_⟩
    have h : ⁅ξ, ∑ i, c i • e i⁆ ∈ W := by
      simp only [lie_sum, LieRinehartRing.leibniz_smul_right]
      exact sum_mem fun i _ => add_mem (W.smul_mem _ (hbasis i)) (hW _ (hξ _))
    have := add_mem (hstab _ hy) h
    rwa [lie_sub ξ, sub_right_comm, sub_add_cancel] at this
  have hbrA : ∀ x : L, ∀ a : A, ⁅⁅ξ, x⁆, a⁆ ∈ m := fun x a => by
    obtain ⟨y, hy, h⟩ := hx x
    have := add_mem (hlieA _ h a) (sub_mem (hξ₀ ⁅y, a⁆) (hy _ (hξ₀ a)))
    rwa [← lie_lie, ← add_lie, sub_add_cancel] at this
  refine ⟨ξ, hξW, fun x => ?_, fun r hr => ?_⟩
  · let K : AddSubgroup L :=
      { carrier := {z | ∀ a : A, ⁅z, a⁆ ∈ m}
        zero_mem' := fun a => by simp
        add_mem' := fun h h' a => by
          rw [add_lie]
          exact add_mem (h a) (h' a)
        neg_mem' := fun h a => by
          rw [neg_lie]
          exact neg_mem (h a) }
    have := applyRoots_sub_mem (K := K) (W := W.toAddSubgroup) (T := lieHom L ξ)
      (U := lieHom L ξ₀) hξL (fun z hz a => by
        rw [lieHom_apply, lie_lie]
        exact sub_mem (hξ₀ _) (hz _)) (fun z hz => hstab z fun r _ => hz r) l₁
      (x := ⁅ξ, x⁆) (hbrA x) (by simp)
    simpa [applyRoots] using add_mem this (h₁ _ (hbrA x))
  · let K : AddSubgroup A :=
      { carrier := {s | s ∈ m ∧ ∀ x : L, ⁅x, s⁆ ∈ m}
        zero_mem' := by simp
        add_mem' := fun h h' => ⟨add_mem h.1 h'.1, fun x => by
          rw [lie_add]
          exact add_mem (h.2 x) (h'.2 x)⟩
        neg_mem' := fun h => ⟨neg_mem h.1, fun x => by
          rw [lie_neg]
          exact neg_mem (h.2 x)⟩ }
    have hr' : ⁅ξ, r⁆ ∈ K := ⟨hξ r, fun x => by
      have := sub_mem (hξ ⁅x, r⁆) (hbrA x r)
      rwa [lie_lie, sub_sub_cancel] at this⟩
    have := applyRoots_sub_mem (K := K) (W := (m ^ 2).toAddSubgroup) (T := lieHom A ξ)
      (U := lieHom A ξ₀) (fun s hs => lie_mem_pow hξ 2 hs) (fun s hs => ⟨hξ₀ s, fun x => by
        have := sub_mem (hξ₀ ⁅x, s⁆) (hs.2 ⁅ξ₀, x⁆)
        rwa [lie_lie, sub_sub_cancel] at this⟩) (fun s hs => by
        rw [lieHom_apply, lieHom_apply, ← sub_lie]
        refine Submodule.smul_induction_on hξW (fun a ha y _ => ?_) fun y z hy hz => ?_
        · rw [LieRinehartRing.lie_smul_eq_mul, pow_two]
          exact Ideal.mul_mem_mul ha (hs.2 y)
        · rw [add_lie]
          exact add_mem hy hz) l₂ (x := ⁅ξ, r⁆) hr' (by simp)
    simpa [applyRoots] using add_mem this (h₂ _ hr'.1 hr'.2)

end SatakeTheory.CoarseFunctor.Point
