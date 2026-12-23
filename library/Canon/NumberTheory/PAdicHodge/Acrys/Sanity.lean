import Canon.NumberTheory.PAdicHodge.Acrys
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.DividedPowers.RatAlgebra
import Mathlib.Data.ZMod.QuotientRing

universe u v w

open Ideal WittVector CategoryTheory AlgebraicGeometry
open scoped TensorProduct

noncomputable section

/-- In `Γ_B(I)`, `γ₁(x)ⁿ = n! γ_n(x)`. -/
theorem DividedPowerAlgebra.dp_one_pow {B : Type u} [CommRing B] {I : Ideal B} (x : I) (n : ℕ) :
    DividedPowerAlgebra.dp B 1 x ^ n =
      (n.factorial : DividedPowerAlgebra B I) * DividedPowerAlgebra.dp B n x := by
  induction n with
  | zero => rw [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, DividedPowerAlgebra.dp_zero]
  | succ n ih =>
    rw [pow_succ, ih, mul_assoc, DividedPowerAlgebra.dp_mul, Nat.choose_succ_self_right,
      nsmul_eq_mul, Nat.factorial_succ]
    push_cast
    ring

/-- In the compatible envelope, `xⁿ = n! γ_n(x)` for `x ∈ I`. -/
theorem CompatibleDividedPowerEnvelope.algebraMap_pow {B : Type u} [CommRing B] {I : Ideal B}
    {p : ℕ} {hpI : (p : B) ∈ I} (x : B) (hx : x ∈ I) (n : ℕ) :
    algebraMap B (CompatibleDividedPowerEnvelope I p hpI) x ^ n =
      (n.factorial : CompatibleDividedPowerEnvelope I p hpI) *
        CompatibleDividedPowerEnvelope.dpow n ⟨x, hx⟩ := by
  have hmem : DividedPowerAlgebra.dp B 1 ⟨x, hx⟩ - algebraMap B (DividedPowerAlgebra B I) x ∈
      Ideal.span (Set.range fun y : I =>
        DividedPowerAlgebra.dp B 1 y - algebraMap B (DividedPowerAlgebra B I) (y : B)) :=
    Ideal.subset_span ⟨⟨x, hx⟩, rfl⟩
  have h0 : (Ideal.Quotient.mk _ (algebraMap B (DividedPowerAlgebra B I) x -
      DividedPowerAlgebra.dp B 1 ⟨x, hx⟩) : DividedPowerEnvelope I) = 0 := by
    rw [← neg_sub, map_neg, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, neg_zero]
  have h1 : algebraMap B (CompatibleDividedPowerEnvelope I p hpI) x =
      CompatibleDividedPowerEnvelope.dpow 1 ⟨x, hx⟩ := by
    show Ideal.Quotient.mk _ (algebraMap B (DividedPowerAlgebra B I) x) =
      Ideal.Quotient.mk _ (DividedPowerAlgebra.dp B 1 ⟨x, hx⟩)
    rw [Ideal.Quotient.eq, Ideal.mem_comap, h0]
    exact zero_mem _
  rw [h1]
  simp only [CompatibleDividedPowerEnvelope.dpow]
  rw [← map_pow, DividedPowerAlgebra.dp_one_pow, map_mul, map_natCast]

/-- In the completed compatible envelope, `xⁿ = n! γ_n(x)` for `x ∈ I`. -/
theorem CompatibleDividedPowerEnvelope.Completion.algebraMap_pow {B : Type u} [CommRing B]
    {I : Ideal B} {p : ℕ} {hpI : (p : B) ∈ I} (x : B) (hx : x ∈ I) (n : ℕ) :
    algebraMap B (CompatibleDividedPowerEnvelope.Completion I p hpI) x ^ n =
      (n.factorial : CompatibleDividedPowerEnvelope.Completion I p hpI) *
        CompatibleDividedPowerEnvelope.Completion.dpow n ⟨x, hx⟩ := by
  have e : algebraMap B (CompatibleDividedPowerEnvelope.Completion I p hpI) x =
      algebraMap (CompatibleDividedPowerEnvelope I p hpI) _ (algebraMap B _ x) := by
    rfl
  rw [CompatibleDividedPowerEnvelope.Completion.dpow, e, ← map_pow,
    CompatibleDividedPowerEnvelope.algebraMap_pow x hx n, map_mul, map_natCast]

/-- The `J`-adic completion of a ring vanishes when `J = ⊤`. -/
theorem AdicCompletion.subsingleton_of_ideal_eq_top {E : Type u} [CommRing E] {J : Ideal E}
    (hJ : J = ⊤) : Subsingleton (AdicCompletion J E) := by
  subst hJ
  refine ⟨fun a b => AdicCompletion.ext fun n => ?_⟩
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (a.val n)
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (b.val n)
  rw [← hx, ← hy, Submodule.Quotient.eq, Ideal.top_pow, Submodule.top_smul]
  exact Submodule.mem_top

/-- The adic completion of a zero module vanishes. -/
theorem AdicCompletion.subsingleton_of_subsingleton_module {R : Type u} {M : Type v} [CommRing R]
    [AddCommGroup M] [Module R M] (I : Ideal R) [Subsingleton M] :
    Subsingleton (AdicCompletion I M) := by
  refine ⟨fun a b => AdicCompletion.ext fun n => ?_⟩
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (a.val n)
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (b.val n)
  rw [← hx, ← hy, Subsingleton.elim x y]

/-- `M ⊗_R N = 0` when `M = 0`. -/
theorem TensorProduct.subsingleton_of_left_subsingleton {R : Type u} {M : Type v} {N : Type w}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Subsingleton M] :
    Subsingleton (M ⊗[R] N) := by
  have h : ∀ z : M ⊗[R] N, z = 0 := fun z => z.induction_on rfl
    (fun a c => by rw [Subsingleton.elim a 0, TensorProduct.zero_tmul])
    (fun a b ha hb => by rw [ha, hb, add_zero])
  exact ⟨fun x y => by rw [h x, h y]⟩

/-- If `p` is a unit of `A`, the `p`-adic completion of `A ⊗_R B` vanishes. -/
theorem AdicCompletion.subsingleton_tensor_of_isUnit {R : Type u} {A : Type v} {B : Type w}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (p : ℕ)
    (h : IsUnit (p : A)) :
    Subsingleton (AdicCompletion (span {(p : A ⊗[R] B)}) (A ⊗[R] B)) := by
  have hT : IsUnit (p : A ⊗[R] B) := by
    have := h.map (Algebra.TensorProduct.includeLeftRingHom (R := R) (B := B))
    rwa [map_natCast] at this
  exact AdicCompletion.subsingleton_of_ideal_eq_top (Ideal.span_singleton_eq_top.mpr hT)

/-- If `1 ∈ I`, then `p` is a unit of the compatible envelope, so its `p`-adic
completion vanishes. -/
theorem CompatibleDividedPowerEnvelope.Completion.subsingleton_of_one_mem {B : Type u}
    [CommRing B] {I : Ideal B} {p : ℕ} [Fact p.Prime] {hpI : (p : B) ∈ I} (h1 : (1 : B) ∈ I) :
    Subsingleton (CompatibleDividedPowerEnvelope.Completion I p hpI) := by
  have h := CompatibleDividedPowerEnvelope.algebraMap_pow (hpI := hpI) 1 h1 p
  rw [map_one, one_pow, ← Nat.mul_factorial_pred (Fact.out : p.Prime).ne_zero, Nat.cast_mul,
    mul_assoc] at h
  exact AdicCompletion.subsingleton_of_ideal_eq_top
    (Ideal.span_singleton_eq_top.mpr (isUnit_iff_exists_inv.mpr ⟨_, h.symm⟩))

/-- Completed compatible envelopes of equal ideals are equal. -/
theorem CompatibleDividedPowerEnvelope.Completion.congr_ideal {B : Type u} [CommRing B]
    {I J : Ideal B} (h : I = J) (p : ℕ) (hI : (p : B) ∈ I) (hJ : (p : B) ∈ J) :
    CompatibleDividedPowerEnvelope.Completion I p hI =
      CompatibleDividedPowerEnvelope.Completion J p hJ := by
  subst h; rfl

/-- A ring isomorphic to the `p`-adic completion of a ring is `p`-adically complete. -/
theorem IsAdicComplete.of_ringEquiv_adicCompletion {T : Type u} {B : Type v} [CommRing T]
    [CommRing B] (p : ℕ) (e : AdicCompletion (span {(p : T)}) T ≃+* B) :
    IsAdicComplete (span {(p : B)}) B := by
  have := (IsAdicComplete.congr_ringEquiv
    (span {(p : AdicCompletion (span {(p : T)}) T)}) e).mpr inferInstance
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at this

/-- `B → D^∧` factors through the envelope `D`. -/
theorem CompatibleDividedPowerEnvelope.Completion.algebraMap_apply_envelope {B : Type u}
    [CommRing B] {I : Ideal B} {p : ℕ} {hpI : (p : B) ∈ I} (b : B) :
    algebraMap B (CompatibleDividedPowerEnvelope.Completion I p hpI) b =
      algebraMap (CompatibleDividedPowerEnvelope I p hpI) _ (algebraMap B _ b) :=
  rfl

/-- The completion map is `AdicCompletion.of`. -/
theorem CompatibleDividedPowerEnvelope.Completion.algebraMap_apply_eq_of {B : Type u}
    [CommRing B] {I : Ideal B} {p : ℕ} {hpI : (p : B) ∈ I}
    (y : CompatibleDividedPowerEnvelope I p hpI) :
    algebraMap (CompatibleDividedPowerEnvelope I p hpI)
      (CompatibleDividedPowerEnvelope.Completion I p hpI) y = AdicCompletion.of _ _ y := by
  rw [← Algebra.algebraMap_self_apply (R := CompatibleDividedPowerEnvelope I p hpI) y]
  exact AdicCompletion.algebraMap_apply _ _

/-- `lift S f` extends `f` along `D → D^∧`. -/
theorem CompatibleDividedPowerEnvelope.Completion.lift_algebraMap_apply {B : Type u}
    [CommRing B] {I : Ideal B} {p : ℕ} {hpI : (p : B) ∈ I} (S : Type v) [CommRing S]
    [IsAdicComplete (span {(p : S)}) S] (f : CompatibleDividedPowerEnvelope I p hpI →+* S)
    (y : CompatibleDividedPowerEnvelope I p hpI) :
    CompatibleDividedPowerEnvelope.Completion.lift S f
      (algebraMap _ (CompatibleDividedPowerEnvelope.Completion I p hpI) y) = f y := by
  rw [← sub_eq_zero]
  refine IsHausdorff.haus' (I := span {(p : S)}) _ fun n => ?_
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq_zero_iff_mem,
    map_sub, sub_eq_zero, CompatibleDividedPowerEnvelope.Completion.algebraMap_apply_eq_of,
    CompatibleDividedPowerEnvelope.Completion.lift, IsAdicComplete.mk_liftRingHom]
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    AdicCompletion.evalₐ_of, Ideal.quotientMap_mk]

/-- Envelope functoriality commutes with the structure maps, `A → D_A(I) → D_B(J)` is
`A → B → D_B(J)`. -/
theorem CompatibleDividedPowerEnvelope.baseChangeHom_algebraMap {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] [Algebra A B] {I : Ideal A} {J : Ideal B} {p : ℕ}
    {hpI : (p : A) ∈ I} {hpJ : (p : B) ∈ J} (h : ∀ x ∈ I, algebraMap A B x ∈ J) (a : A) :
    CompatibleDividedPowerEnvelope.baseChangeHom (hpI := hpI) (hpJ := hpJ) h
      (algebraMap A _ a) = algebraMap B _ (algebraMap A B a) := by
  show CompatibleDividedPowerEnvelope.baseChangeHom h
    (Ideal.Quotient.mk _ (algebraMap A (DividedPowerAlgebra A I) a)) = _
  unfold CompatibleDividedPowerEnvelope.baseChangeHom
  simp only [Ideal.Quotient.lift_mk, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, AlgHom.commutes]
  rw [IsScalarTower.algebraMap_apply A B (DividedPowerAlgebra B J)]
  rfl

section BaseChange
variable (O : Type u) [CommRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O] (A : Type v) [CommRing A]
  [Algebra (WittVector p (PreTilt O p)) A]

local notation "𝕋" => A ⊗[WittVector p (PreTilt O p)] RelativeACris.Witt O p

/-- Degenerate case: `A_crys(0) = 0` (the zero ring has no `p`-adically complete base change).
Catalogue: nt-con-the-acrys-algebra-acrys-r. -/
theorem RelativeACris.Witt.BaseChange.subsingleton [Subsingleton A] :
    Subsingleton (RelativeACris.Witt.BaseChange O p A) := by
  have : Subsingleton 𝕋 := TensorProduct.subsingleton_of_left_subsingleton
  unfold RelativeACris.Witt.BaseChange
  exact AdicCompletion.subsingleton_of_subsingleton_module _

/-- Degenerate case: if `p` is a unit of `A(R)`, then `A_crys(R) = 0` (the `p`-adic completion
kills it).
Catalogue: nt-con-the-acrys-algebra-acrys-r. -/
theorem RelativeACris.Witt.BaseChange.subsingleton_of_isUnit (h : IsUnit (p : A)) :
    Subsingleton (RelativeACris.Witt.BaseChange O p A) := by
  unfold RelativeACris.Witt.BaseChange
  exact AdicCompletion.subsingleton_tensor_of_isUnit p h

/-- The two structure maps `A(R) → A_crys(R) ← A_crys` agree on `A_inf`.
Catalogue: nt-con-the-acrys-algebra-acrys-r. -/
theorem RelativeACris.Witt.BaseChange.algebraMap_algebraMap_eq (r : WittVector p (PreTilt O p)) :
    algebraMap A (RelativeACris.Witt.BaseChange O p A) (algebraMap _ A r) =
      algebraMap (RelativeACris.Witt O p) (RelativeACris.Witt.BaseChange O p A)
        (algebraMap (WittVector p (PreTilt O p)) (RelativeACris.Witt O p) r) := by
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

/-- `A_crys(R)` is `p`-adically complete.
Catalogue: nt-con-the-acrys-algebra-acrys-r. -/
theorem RelativeACris.Witt.BaseChange.isAdicComplete :
    IsAdicComplete (span {(p : RelativeACris.Witt.BaseChange O p A)})
      (RelativeACris.Witt.BaseChange O p A) :=
  IsAdicComplete.of_ringEquiv_adicCompletion (T := 𝕋) p (RingEquiv.refl _)

end BaseChange

section OfModP
variable (S : Type v) [CommRing S] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : S)]
  [IsAdicComplete (span {(p : S)}) S]

/-- In `A_crys(S/p)` every `x ∈ ker θ` has divided powers: `x^p = p! γ_p(x)`, so
`x^p ∈ p A_crys(S/p)` (the thickening is of `S/p`, not of `S♭ = W(S♭)/p`).
Catalogue: nt-con-the-universal-pd-thickening-acrys-r-p. -/
theorem ACrys.OfModP.pow_eq_factorial_mul_dpow (x : WittVector p (PreTilt S p))
    (hx : fontaineTheta S p x = 0) :
    algebraMap (WittVector p (PreTilt S p)) (ACrys.OfModP S p) x ^ p =
      (p.factorial : ACrys.OfModP S p) * CompatibleDividedPowerEnvelope.Completion.dpow
        (I := RingHom.ker ((Ideal.Quotient.mk (span {(p : S)})).comp (fontaineTheta S p))) p
        ⟨x, RingHom.mem_ker.mpr (by rw [RingHom.comp_apply, hx, map_zero])⟩ :=
  CompatibleDividedPowerEnvelope.Completion.algebraMap_pow _ _ p

/-- When `θ : W(S♭) → S` is onto (`S` perfectoid), `A_crys(S/p)` is the library's `A_cris(S)`, the
completed compatible envelope of `ker θ + (p)`.
Catalogue: nt-con-the-universal-pd-thickening-acrys-r-p. -/
theorem ACrys.OfModP.eq_witt (hθ : Function.Surjective (fontaineTheta S p)) :
    ACrys.OfModP S p = RelativeACris.Witt S p := by
  refine CompatibleDividedPowerEnvelope.Completion.congr_ideal (le_antisymm (fun x hx => ?_)
    (sup_le (fun x hx => ?_) ((span_singleton_le_iff_mem _).2 ?_))) p _ _
  · rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
      mem_span_singleton'] at hx
    obtain ⟨v, hv⟩ := hx
    obtain ⟨w, rfl⟩ := hθ v
    rw [← sub_add_cancel x (w * p)]
    exact add_mem (mem_sup_left (RingHom.mem_ker.2 (by
      rw [map_sub, map_mul, map_natCast, hv, sub_self])))
      (mem_sup_right (mul_mem_left _ _ (mem_span_singleton_self _)))
  · rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.1 hx, map_zero]
  · rw [RingHom.mem_ker, RingHom.comp_apply, map_natCast]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self _)

end OfModP

section AdicCompletionRange
variable {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B] (q : ℕ)

/-- A subalgebra lies in the image of its completion (constant sequences). -/
theorem Subalgebra.le_adicCompletionRange (T : Subalgebra R B) : T ≤ T.adicCompletionRange q :=
  fun a ha => ⟨fun _ => a, fun _ => ha, fun _ => ⟨0, zero_mem _, by rw [sub_self, mul_zero]⟩,
    fun _ => by rw [sub_self]; exact zero_mem _⟩

/-- The image of the completion is monotone in the subalgebra. -/
theorem Subalgebra.adicCompletionRange_mono {T T' : Subalgebra R B} (h : T ≤ T') :
    T.adicCompletionRange q ≤ T'.adicCompletionRange q := by
  rintro a ⟨t, htm, ht, hat⟩
  refine ⟨t, fun n => h (htm n), fun n => ?_, hat⟩
  obtain ⟨c, hc, e⟩ := ht n
  exact ⟨c, h hc, e⟩

/-- Membership in the image of the completion through the full Cauchy condition
`t n - t k ∈ q^k T` for `k ≤ n`. -/
theorem Subalgebra.mem_adicCompletionRange_iff (T : Subalgebra R B) (a : B) :
    a ∈ T.adicCompletionRange q ↔ ∃ t : ℕ → B, (∀ n, t n ∈ T) ∧
      (∀ k n, k ≤ n → ∃ c ∈ T, t n - t k = (q : B) ^ k * c) ∧
        ∀ n, a - t n ∈ span {(q : B) ^ n} := by
  constructor
  · rintro ⟨t, htm, ht, hat⟩
    refine ⟨t, htm, fun k n hkn => ?_, hat⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkn
    induction j with
    | zero => exact ⟨0, zero_mem _, by rw [add_zero, sub_self, mul_zero]⟩
    | succ j ih =>
      obtain ⟨c, hc, e⟩ := ih (Nat.le_add_right k j)
      obtain ⟨d, hd, e'⟩ := ht (k + j)
      refine ⟨(q : B) ^ j * d + c, add_mem (mul_mem (pow_mem (T.natCast_mem q) j) hd) hc, ?_⟩
      rw [← add_assoc]
      linear_combination e + e'
  · rintro ⟨t, htm, ht, hat⟩
    exact ⟨t, htm, fun n => ht n (n + 1) (Nat.le_succ n), hat⟩

end AdicCompletionRange

section DpSubalgebra
variable (O : Type u) [CommRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O] (ξ : RingHom.ker (fontaineTheta O p))

/-- The top generator `γ_m(ξ) = ξ^m/m!` lies in `A_crys^(m)`.
Catalogue: nt-def-the-subalgebras-acrys-m. -/
theorem RelativeACris.Witt.dpow_mem_dpSubalgebra (m : ℕ) :
    CompatibleDividedPowerEnvelope.Completion.dpow (I := RelativeACris.Witt.pdIdeal O p) (p := p)
      (hpI := RelativeACris.Witt.natCast_mem_pdIdeal O p) m ⟨ξ, mem_sup_left ξ.2⟩ ∈
      RelativeACris.Witt.dpSubalgebra O p ξ m :=
  Subalgebra.le_adicCompletionRange _ _
    (Algebra.subset_adjoin ⟨⟨m, Nat.lt_succ_self m⟩, rfl⟩)

/-- `A_crys^(m) ⊆ A_crys^(m')` for `m ≤ m'`.
Catalogue: nt-def-the-subalgebras-acrys-m. -/
theorem RelativeACris.Witt.dpSubalgebra_mono : Monotone (RelativeACris.Witt.dpSubalgebra O p ξ) :=
  fun m m' h => Subalgebra.adicCompletionRange_mono _ (Algebra.adjoin_mono (by
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨j.1, by have := j.2; omega⟩, rfl⟩))

/-- `A_crys^(m)` is the image of the `p`-adic completion of `B_m = A_inf[γ_j(ξ) : j ≤ m]`: `a` lies
in it iff it is the `A_crys`-limit of a sequence in `B_m` that is Cauchy for the `p`-adic topology
of `B_m` (`t n - t k ∈ p^k B_m` for `k ≤ n`). False for `B_m` itself (not complete) and for the
`p`-adic closure of `B_m` in `A_crys` (larger when `p ≤ m < p²`).
Catalogue: nt-def-the-subalgebras-acrys-m. -/
theorem RelativeACris.Witt.mem_dpSubalgebra_iff (m : ℕ) (a : RelativeACris.Witt O p) :
    a ∈ RelativeACris.Witt.dpSubalgebra O p ξ m ↔ ∃ t : ℕ → RelativeACris.Witt O p,
      (∀ n, t n ∈ RelativeACris.Witt.dpAdjoin O p ξ m) ∧
      (∀ k n, k ≤ n → ∃ c ∈ RelativeACris.Witt.dpAdjoin O p ξ m,
        t n - t k = (p : RelativeACris.Witt O p) ^ k * c) ∧
      ∀ n, a - t n ∈ span {(p : RelativeACris.Witt O p) ^ n} :=
  Subalgebra.mem_adicCompletionRange_iff _ _ a

/-- Degenerate case `m = 0`: `B_0 = A_inf[γ_0(ξ)] = A_inf[1]` is the image of `A_inf`
(`γ_0(ξ) = 1`), so `A_crys^(0)` is the image of the completion of `A_inf`.
Catalogue: nt-def-the-subalgebras-acrys-m. -/
theorem RelativeACris.Witt.dpAdjoin_zero : RelativeACris.Witt.dpAdjoin O p ξ 0 = ⊥ := by
  refine le_antisymm (Algebra.adjoin_le ?_) bot_le
  rintro _ ⟨j, rfl⟩
  have hj : j.val = 0 := by have := j.2; omega
  simp only [hj, CompatibleDividedPowerEnvelope.Completion.dpow,
    CompatibleDividedPowerEnvelope.dpow, DividedPowerAlgebra.dp_zero, map_one]
  exact one_mem _

end DpSubalgebra

section PDEnvelope
variable (O : Type u) [CommRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O] (σ : Type v) {S : Type w} [CommRing S] [Algebra O S]
  (f : TorusAlgebra (WittVector p (PreTilt O p)) σ →+* S) (hS : (p : S) = 0)
  (hf : f.comp (algebraMap (WittVector p (PreTilt O p)) _) =
    (algebraMap O S).comp (fontaineTheta O p))

/-- In `D_Σ` every `x ∈ ker(S_Σ → R/p)` has divided powers: `x^p = p! γ_p(x)`.
Catalogue: nt-con-the-pd-envelope-d. -/
theorem TorusAlgebra.PDEnvelope.pow_eq_factorial_mul_dpow
    (x : TorusAlgebra (WittVector p (PreTilt O p)) σ) (hx : f x = 0) :
    algebraMap (TorusAlgebra (WittVector p (PreTilt O p)) σ)
        (TorusAlgebra.PDEnvelope O p σ f hS hf) x ^ p =
      (p.factorial : TorusAlgebra.PDEnvelope O p σ f hS hf) *
        CompatibleDividedPowerEnvelope.Completion.dpow (I := RingHom.ker f) p
          ⟨x, RingHom.mem_ker.mpr hx⟩ :=
  CompatibleDividedPowerEnvelope.Completion.algebraMap_pow _ _ p

/-- If `R/p = 0` (so `Spec(R/p) = ∅`), then `D_Σ = 0`: the envelope of the unit ideal inverts
`p` and its `p`-adic completion vanishes.
Catalogue: nt-con-the-pd-envelope-d. -/
theorem TorusAlgebra.PDEnvelope.subsingleton [Subsingleton S] :
    Subsingleton (TorusAlgebra.PDEnvelope O p σ f hS hf) :=
  CompatibleDividedPowerEnvelope.Completion.subsingleton_of_one_mem
    (RingHom.mem_ker.mpr (Subsingleton.elim _ _))

/-- The `A_crys`-algebra structure of `D_Σ` is compatible with `A_inf → A_inf[ℤ^Σ] → D_Σ`:
`A_inf → A_crys → D_Σ` and `A_inf → A_inf[ℤ^Σ] → D_Σ` agree.
Catalogue: nt-con-the-pd-envelope-d. -/
theorem TorusAlgebra.PDEnvelope.algebraMap_algebraMap_eq (r : WittVector p (PreTilt O p)) :
    algebraMap (RelativeACris.Witt O p) (TorusAlgebra.PDEnvelope O p σ f hS hf)
        (algebraMap (WittVector p (PreTilt O p)) (RelativeACris.Witt O p) r) =
      algebraMap (TorusAlgebra (WittVector p (PreTilt O p)) σ)
        (TorusAlgebra.PDEnvelope O p σ f hS hf)
        (algebraMap (WittVector p (PreTilt O p)) _ r) := by
  have h1 : algebraMap (RelativeACris.Witt O p) (TorusAlgebra.PDEnvelope O p σ f hS hf)
        (algebraMap (WittVector p (PreTilt O p)) (RelativeACris.Witt O p) r) =
      TorusAlgebra.PDEnvelope.fromWitt O p σ f hS hf
        (algebraMap (CompatibleDividedPowerEnvelope (RelativeACris.Witt.pdIdeal O p) p
          (RelativeACris.Witt.natCast_mem_pdIdeal O p)) (RelativeACris.Witt O p)
          (algebraMap (WittVector p (PreTilt O p)) _ r)) := rfl
  refine h1.trans ?_
  conv_lhs =>
    unfold TorusAlgebra.PDEnvelope.fromWitt
    rw [CompatibleDividedPowerEnvelope.Completion.lift_algebraMap_apply, RingHom.comp_apply]
  refine (congrArg (algebraMap _ (TorusAlgebra.PDEnvelope O p σ f hS hf))
    (CompatibleDividedPowerEnvelope.baseChangeHom_algebraMap _ r)).trans ?_
  exact (CompatibleDividedPowerEnvelope.Completion.algebraMap_apply_envelope _).symm

end PDEnvelope

section ModPFibre
variable (O : Type u) [CommRing O] (p : ℕ) (R : Type u) [CommRing R] [Algebra O R]

/-- `p = 0` in `O/p ⊗_O R`. -/
theorem modPFibre_tensor_natCast_eq_zero :
    ((p : ℕ) : (O ⧸ span {(p : O)}) ⊗[O] R) = 0 := by
  rw [← map_natCast (algebraMap (O ⧸ span {(p : O)}) ((O ⧸ span {(p : O)}) ⊗[O] R)),
    ← map_natCast (Ideal.Quotient.mk (span {(p : O)})),
    Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self _), map_zero]

/-- `p = 0` on the mod-`p` fibre: `p` vanishes in `Γ(Y, O_Y)`.
Catalogue: nt-def-the-mod-p-fibre-y-of-a-smooth-p-adic-formal-scheme. -/
theorem AlgebraicGeometry.modPFibre.natCast_eq_zero :
    ((p : ℕ) : Γ(modPFibre O p R, ⊤)) = 0 := by
  simpa using congrArg (Scheme.ΓSpecIso (CommRingCat.of ((O ⧸ span {(p : O)}) ⊗[O] R))).inv.hom
    (modPFibre_tensor_natCast_eq_zero O p R)

/-- If `p` is a unit on `X = Spf R` (e.g. `R` a `ℚ`-algebra), the mod-`p` fibre is empty.
Catalogue: nt-def-the-mod-p-fibre-y-of-a-smooth-p-adic-formal-scheme. -/
theorem AlgebraicGeometry.modPFibre.isEmpty_of_isUnit (hp : IsUnit (p : R)) :
    IsEmpty (modPFibre O p R) := by
  have hu : IsUnit ((p : ℕ) : (O ⧸ span {(p : O)}) ⊗[O] R) := by
    rw [← map_natCast (Algebra.TensorProduct.includeRight : R →ₐ[O] (O ⧸ span {(p : O)}) ⊗[O] R)]
    exact hp.map _
  rw [modPFibre_tensor_natCast_eq_zero, isUnit_zero_iff] at hu
  have : Subsingleton ((O ⧸ span {(p : O)}) ⊗[O] R) := subsingleton_of_zero_eq_one hu
  exact inferInstanceAs <| IsEmpty (PrimeSpectrum ((O ⧸ span {(p : O)}) ⊗[O] R))

/-- Over every affine open `U` of the mod-`p` fibre `Y` the trivial thickening `(U, Γ(Y, U), 0)` is
an object of `(Y/ℤ_p)_crys`, and `u` sends it to `U`.
Catalogue: nt-con-canonical-map-from-the-crystalline-site-to-the-zariski-site. -/
theorem AlgebraicGeometry.Scheme.CrystallineSite.exists_toZariski_obj_eq [Fact p.Prime]
    (U : (modPFibre O p R).Opens) (hU : IsAffineOpen U) :
    ∃ X : (modPFibre O p R).CrystallineSite p, (CrystallineSite.toZariski _ p).obj X = U := by
  have hker : RingHom.ker (RingHom.id Γ(modPFibre O p R, U)) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id
  have hp : ((p : ℕ) : Γ(modPFibre O p R, U)) = 0 := by
    simpa using congrArg ((modPFibre O p R).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
      (AlgebraicGeometry.modPFibre.natCast_eq_zero O p R)
  refine ⟨⟨U, hU, Γ(modPFibre O p R, U), RingHom.id _, Function.surjective_id,
    cast (congrArg (fun K => DividedPowers K) hker.symm) (dividedPowersBot _),
    ⟨1, by rw [pow_one, hp]⟩, fun n a ha => ?_⟩, rfl⟩
  have ha0 : a * p = 0 := RingHom.mem_ker.mp ha
  rw [ha0]
  rcases n with _ | n
  · rw [DividedPowers.dpow_zero _ (zero_mem _)]
    simp
  · rw [DividedPowers.dpow_eval_zero _ (by omega : n + 1 ≠ 0), mul_zero]
    obtain ⟨k, hk⟩ : ∃ k, n + 1 - padicValNat p (n + 1).factorial = k + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt
        (padicValNat_factorial_lt_of_ne_zero (p := p) (by omega)))).symm⟩
    rw [hk, pow_succ, pow_succ, mul_mul_mul_comm, ha0, mul_zero]

end ModPFibre

/-- The crystalline site over `ℤ_p` only sees opens on which `p` is nilpotent: for every object
`X`, `p` is nilpotent on `Γ(Y, u(X))`.
Catalogue: nt-con-canonical-map-from-the-crystalline-site-to-the-zariski-site. -/
theorem AlgebraicGeometry.Scheme.CrystallineSite.isNilpotent_natCast_toZariski (Y : Scheme.{u})
    (p : ℕ) (X : Y.CrystallineSite p) :
    IsNilpotent ((p : ℕ) : Γ(Y, (CrystallineSite.toZariski Y p).obj X)) := by
  show IsNilpotent ((p : ℕ) : Γ(Y, X.U))
  obtain ⟨k, hk⟩ := X.isNilpotent
  exact ⟨k, by rw [← map_natCast X.θ, ← map_pow, hk, map_zero]⟩

namespace CrystallineSitePrep

/-- The mod-`3` fibre `Y = Spec(𝔽_3 ⊗_{ℤ_3} ℤ_3)` of `X = Spf ℤ_3`. -/
abbrev fibreY : Scheme := modPFibre ℤ_[3] 3 ℤ_[3]

/-- `𝔽_3 ≃ Γ(Y, Y)` for the mod-`3` fibre of `Spf ℤ_3`. -/
def residueEquiv : ZMod 3 ≃+* Γ(fibreY, ⊤) :=
  let Q := ℤ_[3] ⧸ span {((3 : ℕ) : ℤ_[3])}
  let e₀ : Q ≃+* ZMod 3 := (Ideal.quotEquivOfEq (by
      rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p])).trans
    (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective PadicInt.toZMod))
  let e₁ : Q ≃+* Q ⊗[ℤ_[3]] ℤ_[3] :=
    (Algebra.TensorProduct.rid ℤ_[3] ℤ_[3] Q).symm.toRingEquiv
  let e₂ : Q ⊗[ℤ_[3]] ℤ_[3] ≃+* Γ(fibreY, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (Q ⊗[ℤ_[3]] ℤ_[3]))).symm.commRingCatIsoToRingEquiv
  (e₀.symm.trans e₁).trans e₂

/-- The thickening map `θ : ℤ/9 ↠ 𝔽_3 = Γ(Y, Y)`. -/
def thetaNine : ZMod 9 →+* Γ(fibreY, ⊤) :=
  (residueEquiv : ZMod 3 →+* Γ(fibreY, ⊤)).comp (ZMod.castHom (by norm_num) (ZMod 3))

theorem thetaNine_surjective : Function.Surjective thetaNine :=
  residueEquiv.surjective.comp (ZMod.ringHom_surjective _)

theorem ker_thetaNine : RingHom.ker thetaNine = RingHom.ker (ZMod.castHom (by norm_num) (ZMod 3) :
    ZMod 9 →+* ZMod 3) :=
  RingHom.ker_comp_of_injective _ residueEquiv.injective

/-- `(ker θ)² = (3)² = 0` in `ℤ/9`. -/
theorem ker_thetaNine_sq : RingHom.ker thetaNine ^ 2 = 0 := by
  rw [Ideal.zero_eq_bot, eq_bot_iff, pow_two, Ideal.mul_le, ker_thetaNine]
  intro r hr s hs
  rw [RingHom.mem_ker] at hr hs
  rw [Ideal.mem_bot]
  revert r s
  decide

/-- `3² = 0` in `ℤ/9`. -/
theorem natCast_three_sq_eq_zero : ((3 : ℕ) : ZMod 9) ^ 2 = 0 := by
  decide

/-- Membership in `ker θ`, decided classically. -/
instance instDecidablePredMemKerThetaNine : DecidablePred (· ∈ RingHom.ker thetaNine) :=
  Classical.decPred _

/-- The canonical divided powers on `(3) ⊆ ℤ/9`: `γ_n = 0` for `n ≥ 2`. -/
def dpowThetaNine : DividedPowers (RingHom.ker thetaNine) :=
  DividedPowers.OfSquareZero.dividedPowers ker_thetaNine_sq

theorem dpowThetaNine_of_two_le {n : ℕ} (hn : 2 ≤ n) (a : ZMod 9) : dpowThetaNine n a = 0 := by
  unfold dpowThetaNine
  exact DividedPowers.OfSquareZero.dpow_of_two_le ker_thetaNine_sq hn a

/-- The PD thickening `Spec 𝔽_3 ↪ Spec ℤ/9`, with the canonical divided powers of `(3)`, as an
object of the crystalline site `(Y/ℤ_3)_crys` of the mod-`3` fibre `Y` of `Spf ℤ_3`: a genuine
(non-split, `θ` not injective) thickening, not the trivial object `(U, Γ(Y, U), 0)`.
Catalogue: nt-con-canonical-map-from-the-crystalline-site-to-the-zariski-site. -/
def crysObj_prepWitness : fibreY.CrystallineSite 3 where
  U := ⊤
  isAffineOpen := isAffineOpen_top _
  carrier := ZMod 9
  θ := thetaNine
  surjective := thetaNine_surjective
  dpow := dpowThetaNine
  isNilpotent := ⟨2, natCast_three_sq_eq_zero⟩
  dpow_natCast_mul n a ha := by
    rcases n with _ | _ | n
    · rw [DividedPowers.dpow_zero _ ha]
      simp
    · rw [DividedPowers.dpow_one _ ha]
      simp
    · rw [dpowThetaNine_of_two_le (by omega), mul_zero]
      have h := sub_one_mul_padicValNat_factorial_lt_of_ne_zero 3 (n := n + 2) (by omega)
      obtain ⟨k, hk⟩ : ∃ k, n + 2 - padicValNat 3 (n + 2).factorial = k + 2 :=
        ⟨n + 2 - padicValNat 3 (n + 2).factorial - 2, by omega⟩
      have h9 : ((3 : ℕ) : ZMod 9) ^ (k + 2) = 0 := by
        rw [pow_add, natCast_three_sq_eq_zero, mul_zero]
      rw [hk, h9, mul_zero]

/-- The thickening `ℤ/9 ↠ 𝔽_3` is not the trivial one: its kernel is nonzero (`3 ∈ ker θ`). -/
theorem crysObj_prepWitness_ker_ne_bot :
    RingHom.ker crysObj_prepWitness.θ ≠ ⊥ := by
  intro h
  have h' : RingHom.ker thetaNine = ⊥ := h
  have h3 : ((3 : ℕ) : ZMod 9) ∈ RingHom.ker thetaNine := by
    rw [ker_thetaNine, RingHom.mem_ker, map_natCast]
    exact ZMod.natCast_self 3
  rw [h'] at h3
  exact absurd (Ideal.mem_bot.mp h3) (by decide)

end CrystallineSitePrep

