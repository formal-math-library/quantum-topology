/-
Descent of centred families along an extension by central classes of positive degree.
-/
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Family

/-!
# Descent of centred families

Let a graded algebra `F` contain a graded algebra `E`, bounded below, so that every element of
`F` is an element of `E` plus multiples of elements of `E` by central classes of positive degree.
Then the idempotents of degree `0` of the two algebras agree up to a nil ideal, and a centred
family of `F` comes from one of `E`.

## Main results

* `QuantumGroup.PositivityRoute.IsPositiveExtension.exists_isCentredFamily`
-/

open Finset

namespace QuantumGroup.PositivityRoute

variable {K E F : Type*} [Field K] [Ring E] [Algebra K E] [Ring F] [Algebra K F]

/-- The map `f` is graded and injective up to degree `D`, and up to that degree every homogeneous
element of `F` is the image of one of `E` plus combinations of such images with the central
classes `c` of positive degrees `k`; the grading of `E` is bounded below. -/
structure IsPositiveExtension (ℰ : ℤ → Submodule K E) (ℱ : ℤ → Submodule K F) (f : E →ₐ[K] F)
    {T : Type*} [Fintype T] (c : T → F) (k : T → ℤ) (D : ℤ) : Prop where
  nonneg : 0 ≤ D
  injective : ∀ δ ≤ D, ∀ x ∈ ℰ δ, f x = 0 → x = 0
  map_mem : ∀ δ, ∀ x ∈ ℰ δ, f x ∈ ℱ δ
  pos : ∀ t, 0 < k t
  mem : ∀ t, c t ∈ ℱ (k t)
  commute : ∀ t y, Commute (c t) y
  decomp : ∀ δ ≤ D, ∀ y ∈ ℱ δ, ∃ y₀ ∈ ℰ δ, ∃ x : T → E,
    (∀ t, x t ∈ ℰ (δ - k t)) ∧ y = f y₀ + ∑ t, c t * f (x t)
  bounded_below : ∃ g : ℤ, ∀ δ < g, ℰ δ = ⊥

namespace IsPositiveExtension

variable {ℰ : ℤ → Submodule K E} {ℱ : ℤ → Submodule K F} {f : E →ₐ[K] F} {T : Type*} [Fintype T]
  {c : T → F} {k : T → ℤ} {D : ℤ}

/-- The combinations of degree `δ` of images of `E` with central classes of degree at least
`m`. -/
def centralPart (ℰ : ℤ → Submodule K E) (ℱ : ℤ → Submodule K F) (f : E →ₐ[K] F) (m δ : ℤ) :
    Submodule K F :=
  Submodule.span K {y | ∃ (j : ℤ) (C : F) (x : E), m ≤ j ∧ (∀ w, Commute C w) ∧ C ∈ ℱ j ∧
    x ∈ ℰ (δ - j) ∧ C * f x = y}

variable [SetLike.GradedMonoid ℰ] [SetLike.GradedMonoid ℱ]

theorem mul_mem_centralPart {m m' δ δ' : ℤ} {y y' : F} (hy : y ∈ centralPart ℰ ℱ f m δ)
    (hy' : y' ∈ centralPart ℰ ℱ f m' δ') :
    y * y' ∈ centralPart ℰ ℱ f (m + m') (δ + δ') := by
  induction hy using Submodule.span_induction with
  | zero => rw [zero_mul]; exact zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha
  | mem a ha =>
    induction hy' using Submodule.span_induction with
    | zero => rw [mul_zero]; exact zero_mem _
    | add b b' _ _ hb hb' => rw [mul_add]; exact add_mem hb hb'
    | smul r b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hb
    | mem b hb =>
      obtain ⟨j, C, x, hj, hC, hCm, hx, rfl⟩ := ha
      obtain ⟨j', C', x', hj', hC', hCm', hx', rfl⟩ := hb
      refine Submodule.subset_span ⟨j + j', C * C', x * x', by omega,
        fun w => (hC w).mul_left (hC' w), SetLike.mul_mem_graded hCm hCm', ?_, ?_⟩
      · rw [show δ + δ' - (j + j') = δ - j + (δ' - j') by ring]
        exact SetLike.mul_mem_graded hx hx'
      · rw [map_mul]
        simp only [mul_assoc]
        rw [← mul_assoc C' (f x), (hC' (f x)).eq, mul_assoc]

variable (h : IsPositiveExtension ℰ ℱ f c k D)
include h

omit [SetLike.GradedMonoid ℰ] in
theorem mem_centralPart_zero {y : F} (hy : y ∈ ℱ 0) : y ∈ centralPart ℰ ℱ f 0 0 := by
  obtain ⟨y₀, hy₀, x, hx, rfl⟩ := h.decomp 0 h.nonneg y hy
  refine add_mem (Submodule.subset_span ⟨0, 1, y₀, le_rfl, fun w => Commute.one_left w,
    SetLike.one_mem_graded ℱ, by simpa using hy₀, one_mul _⟩) (sum_mem fun t _ => ?_)
  exact Submodule.subset_span ⟨k t, c t, x t, (h.pos t).le, h.commute t, h.mem t, hx t, rfl⟩

/-- The ideal of degree `0` spanned by the central classes of positive degree. -/
def centralIdeal (h : IsPositiveExtension ℰ ℱ f c k D) : Ideal (ℱ 0) where
  carrier := {y | (y : F) ∈ centralPart ℰ ℱ f 1 0}
  add_mem' ha hb := Submodule.add_mem (centralPart ℰ ℱ f 1 0) ha hb
  zero_mem' := Submodule.zero_mem (centralPart ℰ ℱ f 1 0)
  smul_mem' a y hy := by
    simpa using mul_mem_centralPart (h.mem_centralPart_zero a.2) hy

theorem mem_centralIdeal {y : ℱ 0} :
    y ∈ centralIdeal h ↔ (y : F) ∈ centralPart ℰ ℱ f 1 0 :=
  Iff.rfl

instance : (centralIdeal h).IsTwoSided where
  mul_mem_of_left b hy := by
    rw [mem_centralIdeal] at hy ⊢
    simpa using mul_mem_centralPart hy (h.mem_centralPart_zero b.2)

theorem isNilpotent_of_mem_centralIdeal {y : ℱ 0} (hy : y ∈ h.centralIdeal) : IsNilpotent y := by
  rw [mem_centralIdeal] at hy
  have hpow : ∀ n : ℕ, (y : F) ^ (n + 1) ∈ centralPart ℰ ℱ f (n + 1 : ℕ) 0 := fun n => by
    induction n with
    | zero => simpa using hy
    | succ n ih => simpa [pow_succ] using mul_mem_centralPart ih hy
  obtain ⟨g, hg⟩ := h.bounded_below
  refine ⟨(-g).toNat + 1, Subtype.ext ?_⟩
  have hbot : centralPart ℰ ℱ f ((-g).toNat + 1 : ℕ) 0 = ⊥ := by
    rw [eq_bot_iff, centralPart, Submodule.span_le]
    rintro _ ⟨j, C, x, hj, -, -, hx, rfl⟩
    rw [hg _ (by omega), Submodule.mem_bot] at hx
    simp [hx]
  have := hpow (-g).toNat
  rw [hbot, Submodule.mem_bot] at this
  simpa using this

/-- A centred family of `F`, refining idempotents of degree `0` of `E`, comes from one of
`E`. -/
theorem exists_isCentredFamily {ι W : Type*} [Fintype ι] [Fintype W] [DecidableEq W] {e : ι → F}
    {z : ι → ℤ} (he : IsCentredFamily ℱ e z) (hc : CompleteOrthogonalIdempotents e) {ω : W → E}
    (hω : ∀ w, ω w ∈ ℰ 0) (hωc : CompleteOrthogonalIdempotents ω) (p : ι → W)
    (hp : ∀ w, ∑ a with p a = w, e a = f (ω w)) (hz : ∀ a b, z a - z b ≤ D) :
    ∃ ε : ι → E, IsCentredFamily ℰ ε z ∧ CompleteOrthogonalIdempotents ε ∧
      (∀ w, ∑ a with p a = w, ε a = ω w) ∧ ∀ a b, Linked ℰ ε z a b ↔ Linked ℱ e z a b := by
  have hback : ∀ (u : Fˣ) (e' : ι → F), (∀ a, e' a = ↑u * e a * ↑u⁻¹) →
      (u : F) ∈ ℱ 0 → (↑u⁻¹ : F) ∈ ℱ 0 → ∀ a b, Linked ℱ e z a b ↔ Linked ℱ e' z a b := by
    intro u e' he' hu hu' a b
    obtain rfl : e' = fun a => ↑u * e a * ↑u⁻¹ := funext he'
    refine ⟨fun hl => hl.conj u hu hu', fun hl => ?_⟩
    have := hl.conj u⁻¹ hu' (by rwa [inv_inv])
    convert this using 2 with c
    simp [mul_assoc]
  let f₀ : ℰ 0 →+* ℱ 0 :=
    { toFun := fun x => ⟨f x, h.map_mem 0 _ x.2⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun _ _ => Subtype.ext (map_mul f _ _)
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun _ _ => Subtype.ext (map_add f _ _) }
  let π := Ideal.Quotient.mk h.centralIdeal
  let ψ := π.comp f₀
  have hnilπ : ∀ y ∈ RingHom.ker π, IsNilpotent y := fun y hy =>
    h.isNilpotent_of_mem_centralIdeal (Ideal.Quotient.eq_zero_iff_mem.1 hy)
  have hnilψ : ∀ x ∈ RingHom.ker ψ, IsNilpotent x := fun x hx => by
    obtain ⟨n, hn⟩ := hnilπ (f₀ x) hx
    refine ⟨n, Subtype.ext (h.injective 0 h.nonneg _ (x ^ n).2 ?_)⟩
    simpa [f₀] using congrArg Subtype.val hn
  have hψ : Function.Surjective ψ := fun b => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨y₀, hy₀, x, hx, hy⟩ := h.decomp 0 h.nonneg _ y.2
    refine ⟨⟨y₀, hy₀⟩, Ideal.Quotient.eq.2 ((mem_centralIdeal h).2 ?_)⟩
    change f y₀ - (y : F) ∈ centralPart ℰ ℱ f 1 0
    rw [hy, sub_add_cancel_left, neg_mem_iff]
    refine sum_mem fun t _ => Submodule.subset_span
      ⟨k t, c t, x t, h.pos t, h.commute t, h.mem t, hx t, rfl⟩
  let e₀ : ι → ℱ 0 := fun a => ⟨e a, he.mem_zero a⟩
  have he₀ : CompleteOrthogonalIdempotents e₀ :=
    ⟨⟨fun a => Subtype.ext (hc.idem a), fun a b hab => Subtype.ext (hc.ortho hab)⟩,
      Subtype.ext (by simpa [e₀] using hc.complete)⟩
  obtain ⟨ε₀, hε₀, hψε⟩ := CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker ψ hnilψ
    (he₀.map π) fun a => hψ _
  let ω₀ : W → ℰ 0 := fun w => ⟨ω w, hω w⟩
  have hω₀ : CompleteOrthogonalIdempotents ω₀ :=
    ⟨⟨fun a => Subtype.ext (hωc.idem a), fun a b hab => Subtype.ext (hωc.ortho hab)⟩,
      Subtype.ext (by simpa [ω₀] using hωc.complete)⟩
  let η : W → ℰ 0 := fun w => ∑ a with p a = w, ε₀ a
  have hη : CompleteOrthogonalIdempotents η := by
    refine ⟨⟨fun w => hε₀.toOrthogonalIdempotents.isIdempotentElem_sum, fun v w hvw => ?_⟩, ?_⟩
    · simp only [η, mul_sum, sum_mul]
      refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => hε₀.ortho ?_
      rw [mem_filter] at ha hb
      exact fun hba => hvw (by rw [← ha.2, ← hb.2, hba] )
    · exact (sum_fiberwise univ p ε₀).trans hε₀.complete
  have hηω : ∀ w, ψ (η w) = ψ (ω₀ w) := fun w => by
    rw [map_sum]
    refine (sum_congr rfl fun a _ => congrFun hψε a).trans ?_
    simp only [Function.comp_apply, ← map_sum]
    refine congrArg π (Subtype.ext ?_)
    simpa [e₀, f₀, ω₀] using hp w
  obtain ⟨v, hv, hconj⟩ := exists_unit_conj_of_map_eq hη hω₀ ψ hnilψ hηω
  let ε₁ : ι → ℰ 0 := fun a => ↑v * ε₀ a * ↑v⁻¹
  have hv' : ψ (↑v⁻¹ : ℰ 0) = 1 := by
    simpa [hv] using (map_mul ψ (v : ℰ 0) ↑v⁻¹).symm.trans (by rw [Units.mul_inv, map_one])
  have hε₁ : CompleteOrthogonalIdempotents ε₁ := by
    refine ⟨⟨fun a => ?_, fun a b hab => ?_⟩, ?_⟩
    · simp only [ε₁, IsIdempotentElem, mul_assoc, Units.inv_mul_cancel_left]
      rw [← mul_assoc (ε₀ a) (ε₀ a), (hε₀.idem a).eq]
    · simp only [ε₁, mul_assoc, Units.inv_mul_cancel_left]
      rw [← mul_assoc (ε₀ a) (ε₀ b), hε₀.ortho hab, zero_mul, mul_zero]
    · simp only [ε₁, ← sum_mul, ← mul_sum, hε₀.complete, mul_one, Units.mul_inv]
  have hsum : ∀ w, ∑ a with p a = w, (ε₁ a : E) = ω w := fun w => by
    rw [← AddSubmonoidClass.coe_finsetSum]
    simp only [ε₁, ← sum_mul, ← mul_sum]
    exact (congrArg Subtype.val (hconj w)).symm
  have hπ : ∀ a, π (e₀ a) = π (f₀ (ε₁ a)) := fun a => by
    change _ = ψ (ε₁ a)
    simp only [ε₁, map_mul, hv, hv', one_mul, mul_one]
    exact (congrFun hψε a).symm
  obtain ⟨u, -, hu⟩ := exists_unit_conj_of_map_eq he₀ (hε₁.map f₀) π hnilπ hπ
  have hfam : IsCentredFamily ℱ (fun a => f (ε₁ a : E)) z := by
    have h' := he.conj (Units.map (SetLike.GradeZero.subalgebra ℱ).val.toMonoidHom u)
      (u : ℱ 0).2 (↑u⁻¹ : ℱ 0).2
    convert h' using 2 with a
    exact congrArg Subtype.val (hu a)
  refine ⟨fun a => (ε₁ a : E), ⟨fun a => (ε₁ a).2,
    fun a => congrArg Subtype.val (hε₁.idem a).eq,
    fun i j δ hδ x hx => h.injective δ (by have := hz i j; omega) _
      (mem_sandwich (ε₁ i).2 (ε₁ j).2 hx) ?_,
    fun i j x hx hfix hx0 => ?_⟩, ⟨⟨fun a => congrArg Subtype.val (hε₁.idem a).eq,
      fun a b hab => congrArg Subtype.val (hε₁.ortho hab)⟩,
      by simpa using congrArg Subtype.val hε₁.complete⟩, hsum, ?_⟩
  pick_goal 3
  · intro a b
    rw [hback (Units.map (SetLike.GradeZero.subalgebra ℱ).val.toMonoidHom u)
      (fun a => f (ε₁ a : E)) (fun a => congrArg Subtype.val (hu a)) (u : ℱ 0).2 (↑u⁻¹ : ℱ 0).2]
    refine ⟨fun ⟨x, hx, hfix, hx0⟩ => ⟨f x, h.map_mem _ x hx, by rw [← map_mul, ← map_mul, hfix],
      fun h0 => hx0 (h.injective _ (hz a b) x hx h0)⟩, fun ⟨y, hy, hfix, hy0⟩ => ?_⟩
    obtain ⟨y₀, hy₀, x', hx', rfl⟩ := h.decomp _ (hz a b) y hy
    have hzero : ∀ t, f (ε₁ a) * (c t * f (x' t)) * f (ε₁ b) = 0 := fun t => by
      rw [← mul_assoc, ← ((h.commute t) _).eq, mul_assoc (c t), mul_assoc (c t),
        hfam.eq_zero a b _ (by have := h.pos t; omega) _ (h.map_mem _ _ (hx' t)), mul_zero]
    have hs : f ((ε₁ a : E) * y₀ * ε₁ b) = f y₀ + ∑ t, c t * f (x' t) := by
      conv_rhs => rw [← hfix]
      simp only [mul_add, add_mul, mul_sum, sum_mul, hzero, sum_const_zero, add_zero, map_mul]
    refine ⟨(ε₁ a : E) * y₀ * ε₁ b, mem_sandwich (ε₁ a).2 (ε₁ b).2 hy₀, ?_,
      fun h0 => hy0 (by rw [← hs, h0, map_zero])⟩
    simp only [← mul_assoc]
    rw [show (ε₁ a : E) * ε₁ a = ε₁ a from congrArg Subtype.val (hε₁.idem a).eq]
    simp only [mul_assoc]
    rw [show (ε₁ b : E) * ε₁ b = ε₁ b from congrArg Subtype.val (hε₁.idem b).eq]
  · simpa using hfam.eq_zero i j δ hδ _ (h.map_mem δ x hx)
  obtain ⟨y, hy, hjyi, hxy, hyx⟩ := hfam.exists_inverse i j (f x) (h.map_mem _ x hx)
    (by rw [← map_mul, ← map_mul, hfix]) fun h0 => hx0 (h.injective _ (hz i j) x hx h0)
  obtain ⟨y₀, hy₀, x', hx', rfl⟩ := h.decomp _ (hz j i) y hy
  set s := (ε₁ j : E) * y₀ * ε₁ i
  have hzero : ∀ t, f (ε₁ j) * (c t * f (x' t)) * f (ε₁ i) = 0 := fun t => by
    rw [← mul_assoc, ← ((h.commute t) _).eq, mul_assoc (c t), mul_assoc (c t),
      hfam.eq_zero j i _ (by have := h.pos t; omega) _ (h.map_mem _ _ (hx' t)), mul_zero]
  have hs : f s = f y₀ + ∑ t, c t * f (x' t) := by
    conv_rhs => rw [← hjyi]
    simp only [mul_add, add_mul, mul_sum, sum_mul, hzero, sum_const_zero, add_zero, s, map_mul]
  have hsm : s ∈ ℰ (z j - z i) := mem_sandwich (ε₁ j).2 (ε₁ i).2 hy₀
  have hcancel : ∀ a b : E, a ∈ ℰ 0 → b ∈ ℰ 0 → f a = f b → a = b := fun a b ha hb hab =>
    sub_eq_zero.1 (h.injective 0 h.nonneg _ (sub_mem ha hb) (by rw [map_sub, hab, sub_self]))
  refine ⟨s, hsm, ?_, hcancel _ _ ?_ (ε₁ i).2 ?_, hcancel _ _ ?_ (ε₁ j).2 ?_⟩
  · simp only [s, ← mul_assoc]
    rw [show (ε₁ j : E) * ε₁ j = ε₁ j from congrArg Subtype.val (hε₁.idem j).eq]
    simp only [mul_assoc]
    rw [show (ε₁ i : E) * ε₁ i = ε₁ i from congrArg Subtype.val (hε₁.idem i).eq]
  · simpa using SetLike.mul_mem_graded hx hsm
  · rw [map_mul, hs, hxy]
  · simpa using SetLike.mul_mem_graded hsm hx
  · rw [map_mul, hs, hyx]

end IsPositiveExtension

end QuantumGroup.PositivityRoute
