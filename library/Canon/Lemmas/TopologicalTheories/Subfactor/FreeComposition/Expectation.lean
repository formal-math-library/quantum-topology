/-
The two expectations of the planar algebra of a tower on the projections of an intermediate
sequence.
-/
import Canon.Lemmas.PlanarAlgebra.RelabelOperations
import Canon.Lemmas.Subfactor.Intermediate.Sequence
import Canon.Lemmas.Subfactor.Intermediate.Tower
import Canon.Lemmas.Subfactor.TowerPresentationProperties
import Canon.Lemmas.Subfactor.TowerPresentationUnique
import Canon.Lemmas.Subfactor.TowerWords
import Canon.Lemmas.Subfactor.TraceExpectationChoice
import Canon.Subfactor.TowerPlanarAlgebra

/-!
# Expectations on the projections of an intermediate sequence

The lemmas of `Canon.Lemmas.Subfactor.Intermediate.LeftExpectation` and
`Canon.Lemmas.Subfactor.Intermediate.ExpectationValues`, proved from
`Canon.Lemmas.Subfactor.TraceExpectationChoice`: those two files declare lemmas with names of the
latter and so cannot be imported together with the witnesses of standard invariants.

* `FarTopology.Subfactor.FreeComposition.rightExpectation_gen`, `leftExpectation_gen`.
-/

open PlanarAlgebraB

namespace FarTopology.Subfactor.FreeComposition

open _root_.Subfactor _root_.Subfactor.Tower _root_.Subfactor.Intermediate

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {Q : ℕ → StarSubalgebra ℂ B}
  {f : ℕ → B} {ρ : ℕ → ℂ}

section Expectation

variable {S R : StarSubalgebra ℂ B} {E : B → B}

/-- An expectation is linear for multiplication by the smaller algebra from the left. -/
theorem apply_mul_left (hE : IsTraceExpectation tr S R E) {c x : B} (hc : c ∈ S) (hx : x ∈ R) :
    E (c * x) = c * E x :=
  hE.apply_eq_of_forall_tr_mul (mul_mem (hE.le hc) hx) (mul_mem hc (hE.apply_mem x hx).1)
    fun z hz => by rw [← mul_assoc, ← mul_assoc, (hE.apply_mem x hx).2 _ (mul_mem hz hc)]

/-- An expectation is linear for multiplication by the smaller algebra from the right. -/
theorem apply_mul_right (hE : IsTraceExpectation tr S R E) {c x : B} (hc : c ∈ S) (hx : x ∈ R) :
    E (x * c) = E x * c := by
  obtain ⟨hEx, htr⟩ := hE.apply_mem x hx
  refine hE.apply_eq_of_forall_tr_mul (mul_mem hx (hE.le hc)) (mul_mem hEx hc) fun z hz => ?_
  rw [← mul_assoc, ← mul_assoc, hE.tr_mul_comm _ (mul_mem (hE.le hz) (hE.le hEx)) _ (hE.le hc),
    hE.tr_mul_comm _ (mul_mem (hE.le hz) hx) _ (hE.le hc), ← mul_assoc, ← mul_assoc,
    htr _ (mul_mem hc hz)]

/-- An expectation fixes the unit. -/
theorem apply_one (hE : IsTraceExpectation tr S R E) : E 1 = 1 :=
  hE.apply_eq_of_forall_tr_mul (one_mem R) (one_mem S) fun _ _ => rfl

end Expectation

/-- Below its projection an element of the next intermediate algebra is one of the level. -/
theorem exists_mem_f_mul_eq (h : IsAlgebraicJonesTower T e tr) (hs : IsSequence T e tr Q f ρ)
    {k : ℕ} {z : B} (hz : z ∈ Q (k + 1)) :
    ∃ v ∈ T (k + 1), f (k + 1) * z = f (k + 1) * v := by
  obtain ⟨n, a, b, hb, -⟩ := (hs.intermediate k).exists_basis
  rw [hs.alg_succ k] at hz
  have hspan : z ∈ Submodule.span ℂ
      {z : B | ∃ x ∈ T (k + 1), ∃ y ∈ T (k + 1), z = x * f (k + 1) * y} := by
    rw [(hs.intermediate k).span_eq_next h (hs.projection k)]
    exact hz
  clear hz
  induction hspan using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    refine ⟨expect tr (Q k) x * y, mul_mem (hb.le_right (expect_mem tr _ x)) hy, ?_⟩
    rw [← mul_assoc, ← mul_assoc, (hs.projection k).mul_mul_eq h hb hx,
      ← (hs.projection k).commute h hb (expect_mem tr _ x), mul_assoc]
  | zero => exact ⟨0, zero_mem _, rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨v, hv, hxv⟩ := hx
    obtain ⟨w, hw, hyw⟩ := hy
    exact ⟨v + w, add_mem hv hw, by rw [mul_add, mul_add, hxv, hyw]⟩
  | smul c x _ hx =>
    obtain ⟨v, hv, hxv⟩ := hx
    exact ⟨c • v, (T (k + 1)).smul_mem hv c, by rw [mul_smul_comm, mul_smul_comm, hxv]⟩

/-- The trace against the first projection, on `(T 1)' ∩ T 2`. -/
theorem tr_f_one_mul (h : IsAlgebraicJonesTower T e tr) (hs : IsSequence T e tr Q f ρ)
    (he : ∀ z ∈ relativeCommutant (T 1) (T 2), tr (e 1 * z) = tr (e 1) * tr z) {z : B}
    (hz : z ∈ relativeCommutant (T 1) (T 2)) : tr (f 1 * z) = ρ 0 * tr z := by
  obtain ⟨hz2, hzc⟩ := mem_relativeCommutant_iff.1 hz
  obtain ⟨n, a, b, hb, -⟩ := (hs.intermediate 1).exists_basis
  obtain ⟨m, a', b', hb', -⟩ := (hs.intermediate 0).exists_basis
  have hfQ : f 1 ∈ Q 1 := by
    rw [show Q 1 = nextAlg T 0 (f 1) from hs.alg_succ 0]
    exact mem_nextAlg T 0 _
  have hEQ : expect tr (Q 1) z ∈ Q 1 := expect_mem tr (Q 1) z
  have hE2 : expect tr (Q 1) z ∈ T 2 := hb.le_right hEQ
  have hEz : expect tr (Q 1) z ∈ relativeCommutant (T 1) (T 2) :=
    mem_relativeCommutant_iff.2 ⟨hE2, fun s hs' => by
      rw [← hb.expect_mul_left h (hb.le_left hs') hz2,
        ← hb.expect_mul_right h (hb.le_left hs') hz2, hzc s hs']⟩
  have htr : tr (expect tr (Q 1) z) = tr z := by
    simpa using hb.tr_expect_mul h hz2 (one_mem (Q 1))
  have hf : tr (f 1 * expect tr (Q 1) z) = tr (f 1 * z) := by
    rw [h.tr_mul_comm 2 _ (hb.le_right hfQ) _ hE2, hb.tr_expect_mul h hz2 hfQ,
      h.tr_mul_comm 2 _ hz2 _ (hb.le_right hfQ)]
  obtain ⟨v, hv, hfv⟩ := exists_mem_f_mul_eq h hs (k := 0) hEQ
  have hv2 : v ∈ T 2 := h.mono 1 hv
  have h1 : tr (e 1) * tr (expect tr (Q 1) z) = tr (e 1) * tr v := by
    have hev : e 1 * expect tr (Q 1) z = e 1 * v := by
      rw [← (hs.projection 0).e_mul h hb', mul_assoc, hfv, ← mul_assoc]
    rw [← he _ hEz, hev, h.tr_mul_comm 2 _ (h.e_mem 0) _ hv2, h.markov 0 v hv]
  have h2 := mul_left_cancel₀ h.tau_ne_zero h1
  rw [← hf, hfv, h.tr_mul_comm 2 _ (hb.le_right hfQ) _ hv2, hs.tr_mul h 0 hv, ← h2, htr]

/-- The expectation of `(T 0)' ∩ T 2` onto `(T 1)' ∩ T 2` takes the first projection to its
constant, when it takes `e 1` to `τ`. -/
theorem leftExpectation_f_one (h : IsAlgebraicJonesTower T e tr)
    (hs : IsSequence T e tr Q f ρ) {E' : B → B}
    (hE' : IsTraceExpectation tr (relativeCommutant (T 1) (T 2)) (relativeCommutant (T 0) (T 2))
      E')
    (hf : f 1 ∈ relativeCommutant (T 0) (T 2)) (he : e 1 ∈ relativeCommutant (T 0) (T 2))
    (hEe : E' (e 1) = tr (e 1) • (1 : B)) : E' (f 1) = ρ 0 • (1 : B) := by
  have he' : ∀ z ∈ relativeCommutant (T 1) (T 2), tr (e 1 * z) = tr (e 1) * tr z := fun z hz => by
    rw [hE'.tr_mul_comm _ he _ (hE'.le hz), ← (hE'.apply_mem _ he).2 z hz, hEe, mul_smul_comm,
      mul_one, map_smul, smul_eq_mul]
  refine hE'.apply_eq_of_forall_tr_mul hf ((relativeCommutant (T 1) (T 2)).smul_mem
      (one_mem _) _) fun z hz => ?_
  rw [mul_smul_comm, mul_one, map_smul, smul_eq_mul, ← tr_f_one_mul h hs he' hz,
    hE'.tr_mul_comm _ hf _ (hE'.le hz)]

/-- The expectation of a level onto the one below on its last projections. -/
theorem rightExpectation_gen (h : IsAlgebraicJonesTower T e tr) (hs : IsSequence T e tr Q f ρ)
    {m : ℕ} {E : B → B} (hE : IsTraceExpectation tr (T (m + 1)) (T (m + 2)) E) :
    E (e (m + 1)) = tr (e 1) • (1 : B) ∧ E (f (m + 1)) = ρ m • (1 : B) :=
  ⟨hE.apply_eq_of_forall_tr_mul (h.e_mem m) ((T (m + 1)).smul_mem (one_mem _) _) fun z hz => by
      rw [mul_smul_comm, mul_one, map_smul, smul_eq_mul, h.markov m z hz],
    hE.apply_eq_of_forall_tr_mul (hs.f_mem h le_rfl) ((T (m + 1)).smul_mem
        (one_mem _) _) fun z hz => by
      rw [mul_smul_comm, mul_one, map_smul, smul_eq_mul, hs.tr_mul h m hz]⟩

variable {incl : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1))}
  (Φ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
    (fun k => relativeCommutant (T 0) (T k)) incl) {δ : ℂ} {E' : ℕ → B → B}

/-- The left expectations of two neighbouring levels agree on the smaller one. -/
theorem leftExpectation_succ
    (hbox : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
      Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x)
    (hincl : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)), (incl k x : B) = x) (hδ : δ ≠ 0)
    (hcap : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
      (Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ (TangleB.capLeft (TangleB.box x))) : B) =
        δ • E' (k + 1) x)
    {k : ℕ} (x : relativeCommutant (T 0) (T (k + 1))) : E' (k + 2) x = E' (k + 1) x := by
  refine smul_right_injective B hδ (Eq.trans ?_ (hcap k x))
  have h1 := IsAlgebraicJonesTower.toFun_capLeft Φ hbox hcap (k := k + 1)
    (TangleB.box x).addStrand
  rw [Φ.map_addStrand, hbox, hincl, TangleB.capLeft_addStrand, Φ.map_addStrand, hincl] at h1
  exact h1.symm

/-- The left expectations on the first projections. -/
theorem leftExpectation_gen (h : IsAlgebraicJonesTower T e tr) (hs : IsSequence T e tr Q f ρ)
    (hbox : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
      Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x)
    (hincl : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)), (incl k x : B) = x) (hδ : δ ≠ 0)
    (hτ : tr (e 1) = (δ ^ 2)⁻¹)
    (hjones : ∀ k i : ℕ, 1 ≤ i → i + 1 ≤ k →
      (Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.jonesE k i)) : B) = δ • e i)
    (hE' : ∀ k, IsTraceExpectation tr (relativeCommutant (T 1) (T k))
      (relativeCommutant (T 0) (T k)) (E' k))
    (hcap : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
      (Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ (TangleB.capLeft (TangleB.box x))) : B) =
        δ • E' (k + 1) x) (n : ℕ) :
    E' (n + 2) (e 1) = tr (e 1) • (1 : B) ∧ E' (n + 2) (f 1) = ρ 0 • (1 : B) := by
  obtain ⟨he1, hf1⟩ := e_f_mem_relativeCommutant h hs (le_refl 1)
  have hle : ∀ m, relativeCommutant (T 0) (T 2) ≤ relativeCommutant (T 0) (T (m + 2)) :=
    fun m x hx => ⟨hx.1, h.mono_le (by omega) hx.2⟩
  have he : ∀ m, E' (m + 2) (e 1) = tr (e 1) • (1 : B) := fun m => by
    have h1 := IsAlgebraicJonesTower.toFun_capLeft Φ hbox hcap (k := m + 1)
      (TangleB.jonesE (m + 2) 1)
    rw [TangleB.capLeft_jonesE, Φ.toFun_of_one, hjones _ _ le_rfl (by omega),
      (hE' _).apply_smul _ (hle m he1), smul_smul, ← sq] at h1
    rw [hτ, eq_inv_smul_iff₀ (pow_ne_zero _ hδ)]
    exact h1.symm
  refine ⟨he n, ?_⟩
  induction n with
  | zero => exact leftExpectation_f_one h hs (hE' 2) hf1 he1 (he 0)
  | succ n ih =>
    rw [← ih]
    exact leftExpectation_succ Φ hbox hincl hδ hcap ⟨f 1, hle n hf1⟩

end FarTopology.Subfactor.FreeComposition
