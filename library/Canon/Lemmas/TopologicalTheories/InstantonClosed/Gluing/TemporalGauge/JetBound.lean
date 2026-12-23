/-
Bounds on all derivatives of a family in time.
-/
import Canon.InstantonFloer.Closed.Complex
import Canon.Lemmas.TopologicalTheories.InstantonFloer.TimeFamily
import Canon.Lemmas.InstantonFloer.Closed.GaugeCalculus
import Canon.Lemmas.InstantonFloer.PerturbationSeries

/-!
# Bounds on the derivatives of a family

A family of functions on a manifold with a frame is bounded to the order `n` by a profile `φ` in
time if it and its derivatives in time and along the frame up to this order are at most constant
multiples of `φ`.  Such bounds pass to products, derivatives and the exponential smallness of
paths of pairs.

* `FarTopology.InstantonClosed.IsFamilyBounded`: the bound.
* `FarTopology.InstantonClosed.IsFamilyBounded.mul`: products.
* `FarTopology.InstantonClosed.forall_isFamilyBounded_iff`: the bound for every order, word by word.
* `FarTopology.InstantonClosed.isExpSmall_iff_isFamilyBounded`: exponential smallness.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The derivative in time of a family of functions. -/
def familyTimeDeriv (F : ℝ → M → ℍ[ℝ]) : ℝ → M → ℍ[ℝ] := fun t x => deriv (fun s => F s x) t

variable (e) in
/-- The derivative along a field of the frame of a family of functions. -/
def familyFrameDeriv (a : Fin 3) (F : ℝ → M → ℍ[ℝ]) : ℝ → M → ℍ[ℝ] := fun t => e.deriv a (F t)

/-- The derivatives in time of a smooth family are smooth. -/
theorem isSmoothFamily_familyTimeDeriv {F : ℝ → M → ℍ[ℝ]} (hF : IsSmoothFamily F) :
    IsSmoothFamily (familyTimeDeriv F) :=
  contMDiff_timeDeriv hF

/-- The derivatives along the frame of a smooth family are smooth. -/
theorem isSmoothFamily_familyFrameDeriv {F : ℝ → M → ℍ[ℝ]} (hF : IsSmoothFamily F) (a : Fin 3) :
    IsSmoothFamily (familyFrameDeriv e a F) :=
  contMDiff_deriv_family e hF a

omit [IsManifold (𝓡 3) ∞ M] in
/-- A product of smooth families is smooth. -/
theorem isSmoothFamily_mul {F G : ℝ → M → ℍ[ℝ]} (hF : IsSmoothFamily F) (hG : IsSmoothFamily G) :
    IsSmoothFamily fun t x => F t x * G t x :=
  contDiff_mul.comp_contMDiff (hF.prodMk_space hG)

omit [IsManifold (𝓡 3) ∞ M] in
/-- Conjugates of a smooth family are smooth. -/
theorem isSmoothFamily_star {F : ℝ → M → ℍ[ℝ]} (hF : IsSmoothFamily F) :
    IsSmoothFamily fun t x => star (F t x) := by
  obtain ⟨L, hL⟩ := exists_clm_eq_star
  simpa only [IsSmoothFamily, Function.comp_def, hL] using L.contMDiff.comp hF

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative in time of a smooth family at a point. -/
theorem hasDerivAt_familyTimeDeriv {F : ℝ → M → ℍ[ℝ]} (hF : IsSmoothFamily F) (t : ℝ) (x : M) :
    HasDerivAt (fun s => F s x) (familyTimeDeriv F t x) t :=
  ((contDiff_time hF x).differentiable (by simp) t).hasDerivAt

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative in time of a product. -/
theorem familyTimeDeriv_mul {F G : ℝ → M → ℍ[ℝ]} (hF : IsSmoothFamily F) (hG : IsSmoothFamily G) :
    familyTimeDeriv (fun t x => F t x * G t x) =
      fun t x => familyTimeDeriv F t x * G t x + F t x * familyTimeDeriv G t x :=
  funext fun t => funext fun x =>
    ((hasDerivAt_familyTimeDeriv hF t x).mul (hasDerivAt_familyTimeDeriv hG t x)).deriv

/-- The derivative along the frame of a product. -/
theorem familyFrameDeriv_mul {F G : ℝ → M → ℍ[ℝ]} (hF : IsSmoothFamily F) (hG : IsSmoothFamily G)
    (a : Fin 3) :
    familyFrameDeriv e a (fun t x => F t x * G t x) =
      fun t x => familyFrameDeriv e a F t x * G t x + F t x * familyFrameDeriv e a G t x :=
  funext fun t => funext fun x => by
    show e.deriv a (fun y => F t y * G t y) x = _
    rw [e.deriv_fun_mul a ((contMDiff_slice hF t x).mdifferentiableAt (by simp))
      ((contMDiff_slice hG t x).mdifferentiableAt (by simp))]
    exact add_comm _ _

variable (e) in
/-- The family and its derivatives up to the order `n` are at most multiples of `φ` on `S`. -/
def IsFamilyBounded (S : Set ℝ) (φ : ℝ → ℝ) : ℕ → (ℝ → M → ℍ[ℝ]) → Prop
  | 0, F => ∃ C, 0 ≤ C ∧ ∀ t ∈ S, ∀ x, ‖F t x‖ ≤ C * φ t
  | n + 1, F => IsFamilyBounded S φ n F ∧ IsFamilyBounded S φ n (familyTimeDeriv F) ∧
      ∀ a, IsFamilyBounded S φ n (familyFrameDeriv e a F)

namespace IsFamilyBounded

variable {S : Set ℝ} {φ ψ : ℝ → ℝ} {n : ℕ} {F G : ℝ → M → ℍ[ℝ]}

/-- A bound to one order more is a bound. -/
theorem of_succ (h : IsFamilyBounded e S φ (n + 1) F) : IsFamilyBounded e S φ n F := h.1

/-- A smaller set and a larger profile keep a bound. -/
theorem mono {T : Set ℝ} (hT : T ⊆ S) (hφ : ∀ t ∈ T, φ t ≤ ψ t)
    (h : IsFamilyBounded e S φ n F) : IsFamilyBounded e T ψ n F := by
  induction n generalizing F with
  | zero =>
    obtain ⟨C, hC, hF⟩ := h
    exact ⟨C, hC, fun t ht x => (hF t (hT ht) x).trans (mul_le_mul_of_nonneg_left (hφ t ht) hC)⟩
  | succ n ih => exact ⟨ih h.1, ih h.2.1, fun a => ih (h.2.2 a)⟩

/-- Equal families have equal bounds. -/
theorem congr (hF : IsFamilyBounded e S φ n F) (h : ∀ t x, F t x = G t x) :
    IsFamilyBounded e S φ n G :=
  (funext fun t => funext (h t) : F = G) ▸ hF

/-- The bound of the sum of two smooth families. -/
theorem add (hFs : IsSmoothFamily F) (hGs : IsSmoothFamily G)
    (hF : IsFamilyBounded e S φ n F) (hG : IsFamilyBounded e S φ n G) :
    IsFamilyBounded e S φ n fun t x => F t x + G t x := by
  induction n generalizing F G with
  | zero =>
    obtain ⟨C, hC, hF⟩ := hF
    obtain ⟨D, hD, hG⟩ := hG
    exact ⟨C + D, add_nonneg hC hD, fun t ht x =>
      (norm_add_le _ _).trans (((add_le_add (hF t ht x) (hG t ht x))).trans_eq (by ring))⟩
  | succ n ih =>
    refine ⟨ih hFs hGs hF.1 hG.1, ?_, fun a => ?_⟩
    · rw [show familyTimeDeriv (fun t x => F t x + G t x) =
        fun t x => familyTimeDeriv F t x + familyTimeDeriv G t x from
          funext fun t => funext fun x =>
          ((hasDerivAt_familyTimeDeriv hFs t x).add (hasDerivAt_familyTimeDeriv hGs t x)).deriv]
      exact ih (isSmoothFamily_familyTimeDeriv hFs) (isSmoothFamily_familyTimeDeriv hGs)
        hF.2.1 hG.2.1
    · rw [show familyFrameDeriv e a (fun t x => F t x + G t x) =
        fun t x => familyFrameDeriv e a F t x + familyFrameDeriv e a G t x from
          funext fun t => funext fun x => e.deriv_fun_add a
            ((contMDiff_slice hFs t x).mdifferentiableAt (by simp))
            ((contMDiff_slice hGs t x).mdifferentiableAt (by simp))]
      exact ih (isSmoothFamily_familyFrameDeriv hFs a) (isSmoothFamily_familyFrameDeriv hGs a)
        (hF.2.2 a) (hG.2.2 a)

/-- **The bound of a product.** -/
theorem mul (hφ : ∀ t, 0 ≤ φ t) (hFs : IsSmoothFamily F)
    (hGs : IsSmoothFamily G) (hF : IsFamilyBounded e S φ n F) (hG : IsFamilyBounded e S ψ n G) :
    IsFamilyBounded e S (fun t => φ t * ψ t) n fun t x => F t x * G t x := by
  induction n generalizing F G with
  | zero =>
    obtain ⟨C, hC, hF⟩ := hF
    obtain ⟨D, hD, hG⟩ := hG
    refine ⟨C * D, mul_nonneg hC hD, fun t ht x => ?_⟩
    rw [norm_mul]
    exact (mul_le_mul (hF t ht x) (hG t ht x) (norm_nonneg _)
      (mul_nonneg hC (hφ t))).trans_eq (by ring)
  | succ n ih =>
    refine ⟨ih hFs hGs hF.1 hG.1, ?_, fun a => ?_⟩
    · rw [familyTimeDeriv_mul hFs hGs]
      exact add (isSmoothFamily_mul (isSmoothFamily_familyTimeDeriv hFs) hGs)
        (isSmoothFamily_mul hFs (isSmoothFamily_familyTimeDeriv hGs))
        (ih (isSmoothFamily_familyTimeDeriv hFs) hGs hF.2.1 hG.1)
        (ih hFs (isSmoothFamily_familyTimeDeriv hGs) hF.1 hG.2.1)
    · rw [familyFrameDeriv_mul hFs hGs]
      exact add (isSmoothFamily_mul (isSmoothFamily_familyFrameDeriv hFs a) hGs)
        (isSmoothFamily_mul hFs (isSmoothFamily_familyFrameDeriv hGs a))
        (ih (isSmoothFamily_familyFrameDeriv hFs a) hGs (hF.2.2 a) hG.1)
        (ih hFs (isSmoothFamily_familyFrameDeriv hGs a) hF.1 (hG.2.2 a))

/-- The derivative along the frame commutes with a real linear map. -/
theorem _root_.FarTopology.InstantonClosed.deriv_clm_comp (L : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a : Fin 3)
    {f : M → ℍ[ℝ]} {x : M} (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) f x) :
    e.deriv a (fun y => L (f y)) x = L (e.deriv a f x) :=
  Manifold.frameDeriv_clm_apply e.toFun a L hf

/-- A real linear map keeps a bound. -/
theorem map (L : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (hFs : IsSmoothFamily F) (hF : IsFamilyBounded e S φ n F) :
    IsFamilyBounded e S φ n fun t x => L (F t x) := by
  induction n generalizing F with
  | zero =>
    obtain ⟨C, hC, hF⟩ := hF
    exact ⟨‖L‖ * C, mul_nonneg (norm_nonneg L) hC, fun t ht x => (L.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (hF t ht x) (norm_nonneg L)).trans_eq (mul_assoc _ _ _).symm)⟩
  | succ n ih =>
    refine ⟨ih hFs hF.1, ?_, fun a => ?_⟩
    · rw [show familyTimeDeriv (fun t x => L (F t x)) = fun t x => L (familyTimeDeriv F t x) from
        funext fun t => funext fun x =>
          (L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_familyTimeDeriv hFs t x)).deriv]
      exact ih (isSmoothFamily_familyTimeDeriv hFs) hF.2.1
    · rw [show familyFrameDeriv e a (fun t x => L (F t x)) =
          fun t x => L (familyFrameDeriv e a F t x) from funext fun t => funext fun x =>
            deriv_clm_comp L a ((contMDiff_slice hFs t x).mdifferentiableAt (by simp))]
      exact ih (isSmoothFamily_familyFrameDeriv hFs a) (hF.2.2 a)

/-- Conjugation keeps a bound. -/
theorem star (hFs : IsSmoothFamily F) (hF : IsFamilyBounded e S φ n F) :
    IsFamilyBounded e S φ n fun t x => Star.star (F t x) := by
  obtain ⟨L, hL⟩ := exists_clm_eq_star
  simpa only [hL] using map L hFs hF

/-- A change of sign keeps a bound. -/
theorem neg (hFs : IsSmoothFamily F) (hF : IsFamilyBounded e S φ n F) :
    IsFamilyBounded e S φ n fun t x => -F t x :=
  map (-ContinuousLinearMap.id ℝ ℍ[ℝ]) hFs hF

end IsFamilyBounded

/-- The derivatives in time of a smooth family commute with those along the frame. -/
theorem familyTimeDeriv_foldr {F : ℝ → M → ℍ[ℝ]} (hF : IsSmoothFamily F) (w : List (Fin 3)) :
    IsSmoothFamily (fun t => e.iteratedDeriv w (F t)) ∧
      familyTimeDeriv (fun t => e.iteratedDeriv w (F t)) =
        fun t => e.iteratedDeriv w (familyTimeDeriv F t) := by
  induction w with
  | nil => exact ⟨hF, rfl⟩
  | cons a w ih =>
    refine ⟨contMDiff_deriv_family e ih.1 a, funext fun t => funext fun x => ?_⟩
    refine (hasDerivAt_deriv_family (e := e) ih.1 a t x).deriv.trans ?_
    rw [show (fun y => deriv (fun s => e.iteratedDeriv w (F s) y) t) = _ from congrFun ih.2 t]
    rfl

/-- The iterated derivatives in time of a smooth family are smooth. -/
theorem isSmoothFamily_iterate_familyTimeDeriv {F : ℝ → M → ℍ[ℝ]} (hF : IsSmoothFamily F) (j : ℕ) :
    IsSmoothFamily (familyTimeDeriv^[j] F) := by
  induction j with
  | zero => exact hF
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact isSmoothFamily_familyTimeDeriv ih

/-- **A family is bounded to every order exactly when all its derivatives, word by word, are.** -/
theorem forall_isFamilyBounded_iff {S : Set ℝ} {φ : ℝ → ℝ} (hφ : ∀ t, 0 ≤ φ t)
    {F : ℝ → M → ℍ[ℝ]} (hF : IsSmoothFamily F) :
    (∀ n, IsFamilyBounded e S φ n F) ↔ ∀ (j : ℕ) (w : List (Fin 3)), ∃ C, ∀ t ∈ S, ∀ x,
      ‖e.iteratedDeriv w (familyTimeDeriv^[j] F t) x‖ ≤ C * φ t := by
  constructor
  · intro h j w
    have hj : ∀ n, IsFamilyBounded e S φ n (familyTimeDeriv^[j] F) := by
      induction j with
      | zero => exact h
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact fun n => (ih (n + 1)).2.1
    have hw : ∀ n, IsFamilyBounded e S φ n fun t =>
        e.iteratedDeriv w (familyTimeDeriv^[j] F t) := by
      induction w with
      | nil => exact hj
      | cons a w ih => exact fun n => (ih (n + 1)).2.2 a
    obtain ⟨C, -, hC⟩ := hw 0
    exact ⟨C, hC⟩
  · intro h n
    suffices ∀ j w, IsFamilyBounded e S φ n fun t =>
        e.iteratedDeriv w (familyTimeDeriv^[j] F t) from
      this 0 []
    induction n with
    | zero =>
      intro j w
      obtain ⟨C, hC⟩ := h j w
      exact ⟨|C|, abs_nonneg C, fun t ht x =>
        (hC t ht x).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (hφ t))⟩
    | succ n ih =>
      intro j w
      refine ⟨ih j w, ?_, fun a => ih j (a :: w)⟩
      rw [(familyTimeDeriv_foldr (isSmoothFamily_iterate_familyTimeDeriv hF j) w).2,
        ← Function.iterate_succ_apply' familyTimeDeriv j F]
      exact ih (j + 1) w

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- The derivatives in time of a path of pairs, component by component. -/
theorem iterate_timeDeriv_eq (u : PairPath M) (j : ℕ) (t : ℝ) :
    timeDeriv^[j] u t = (familyTimeDeriv^[j] (fun s => (u s).1) t,
      fun a => familyTimeDeriv^[j] (fun s => (u s).2 a) t) := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    rw [funext ih]
    rfl

/-- **Exponential smallness of a smooth path of pairs is a bound of its components to every
order, with one rate.** -/
theorem isExpSmall_iff_isFamilyBounded {S : Set ℝ} {u : PairPath M}
    (hu : IsSmoothFamily fun t => (u t).1) (hu' : ∀ a, IsSmoothFamily fun t => (u t).2 a) :
    IsExpSmall e S u ↔ ∃ δ > 0, ∀ n,
      IsFamilyBounded e S (fun t => Real.exp (-δ * |t|)) n (fun t => (u t).1) ∧
        ∀ a, IsFamilyBounded e S (fun t => Real.exp (-δ * |t|)) n fun t => (u t).2 a := by
  have hφ : ∀ (δ t : ℝ), 0 ≤ Real.exp (-δ * |t|) := fun δ t => (Real.exp_pos _).le
  refine exists_congr fun δ => and_congr_right fun _ => ?_
  rw [forall_and, forall_isFamilyBounded_iff (hφ δ) hu,
    forall_comm (p := fun n a => IsFamilyBounded e S (fun t => Real.exp (-δ * |t|)) n
      fun t => (u t).2 a)]
  simp only [forall_isFamilyBounded_iff (hφ δ) (hu' _), iterate_timeDeriv_eq]
  refine ⟨fun h => ⟨fun j w => ?_, fun a j w => ?_⟩, fun h j w => ?_⟩
  · obtain ⟨C, hC⟩ := h j w
    exact ⟨C, fun t ht x => (hC t ht x).1⟩
  · obtain ⟨C, hC⟩ := h j w
    exact ⟨C, fun t ht x => (hC t ht x).2 a⟩
  · obtain ⟨C, hC⟩ := h.1 j w
    choose D hD using fun a => h.2 a j w
    refine ⟨|C| + ∑ a, |D a|, fun t ht x => ⟨(hC t ht x).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_add_of_nonneg_right
        (Finset.sum_nonneg fun _ _ => abs_nonneg _))) (hφ δ t)), fun a => (hD a t ht x).trans
      (mul_le_mul_of_nonneg_right (((le_abs_self _).trans (Finset.single_le_sum
        (f := fun a => |D a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a))).trans
        (le_add_of_nonneg_left (abs_nonneg C))) (hφ δ t))⟩⟩

end FarTopology.InstantonClosed

end
