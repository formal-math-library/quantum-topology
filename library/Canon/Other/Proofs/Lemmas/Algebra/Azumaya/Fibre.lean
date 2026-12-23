import Mathlib.Algebra.Azumaya.Matrix
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TensorProduct.Free

/-!
# The Azumaya property and the fibre over the closed point

For a finite algebra `T` over a local ring `S` with residue field `k`: if `T` is free, it is
Azumaya as soon as its fibre `k ⊗[S] T` has all endomorphisms of the form `x ↦ ∑ aᵢ x bᵢ`;
conversely the fibre of an Azumaya algebra is then a matrix algebra when `k` is algebraically
closed. Over a local domain, a fibre of the generic dimension makes the module free.
-/

open scoped TensorProduct
open Module MulOpposite

namespace Canon

variable {S : Type*} [CommRing S] [IsLocalRing S] {k : Type*} [Field k] [Algebra S k]
  {T : Type*} [Ring T] [Algebra S T]

/-- An element vanishes in the fibre exactly when it lies in `m T`. -/
theorem one_tmul_eq_zero_iff (hk : Function.Surjective (algebraMap S k)) {x : T} :
    (1 : k) ⊗ₜ[S] x = 0 ↔ x ∈ IsLocalRing.maximalIdeal S • (⊤ : Submodule S T) := by
  have hker : LinearMap.ker (Algebra.linearMap S k) = IsLocalRing.maximalIdeal S := by
    rw [← IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective (algebraMap S k) hk)]
    rfl
  let e : (S ⧸ IsLocalRing.maximalIdeal S) ≃ₗ[S] k :=
    Submodule.quotEquivOfEq _ _ hker.symm ≪≫ₗ
      (Algebra.linearMap S k).quotKerEquivOfSurjective hk
  have h1 : e (Submodule.Quotient.mk 1) = 1 := by
    rw [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
    exact (LinearMap.quotKerEquivOfSurjective_apply_mk _ _ 1).trans (map_one (algebraMap S k))
  have : (1 : k) ⊗ₜ[S] x = TensorProduct.congr e (LinearEquiv.refl S T)
      (Submodule.Quotient.mk 1 ⊗ₜ x) := by
    rw [TensorProduct.congr_tmul, h1, LinearEquiv.refl_apply]
  rw [this, LinearEquiv.map_eq_zero_iff,
    ← (TensorProduct.quotTensorEquivQuotSMul T (IsLocalRing.maximalIdeal S)).map_eq_zero_iff,
    ← Submodule.Quotient.mk_eq_zero]
  refine Eq.congr_left ?_
  exact (TensorProduct.quotTensorEquivQuotSMul_mk_tmul _ 1 x).trans (by rw [one_smul])

omit [IsLocalRing S] in
/-- Every element of the fibre comes from the algebra. -/
theorem exists_one_tmul (hk : Function.Surjective (algebraMap S k)) (y : k ⊗[S] T) :
    ∃ x : T, (1 : k) ⊗ₜ[S] x = y := by
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, TensorProduct.tmul_zero _ _⟩
  | tmul c x =>
    obtain ⟨d, rfl⟩ := hk c
    exact ⟨d • x, by rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]⟩
  | add a b ha hb =>
    obtain ⟨x, rfl⟩ := ha; obtain ⟨y, rfl⟩ := hb
    exact ⟨x + y, TensorProduct.tmul_add _ _ _⟩

omit [IsLocalRing S] in
/-- An inner endomorphism of the fibre lifts to one of the algebra. -/
theorem exists_mulLeftRight_lift (hk : Function.Surjective (algebraMap S k))
    (w : (k ⊗[S] T) ⊗[k] (k ⊗[S] T)ᵐᵒᵖ) : ∃ t : T ⊗[S] Tᵐᵒᵖ, ∀ x : T,
      AlgHom.mulLeftRight k (k ⊗[S] T) w (1 ⊗ₜ x) =
        1 ⊗ₜ AlgHom.mulLeftRight S T t x := by
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, fun x ↦ by simp⟩
  | tmul a b =>
    obtain ⟨p, rfl⟩ := exists_one_tmul hk a
    obtain ⟨q, hq⟩ := exists_one_tmul hk b.unop
    refine ⟨p ⊗ₜ op q, fun x ↦ ?_⟩
    simp [AlgHom.mulLeftRight_apply, ← hq, Algebra.TensorProduct.tmul_mul_tmul]
  | add a b ha hb =>
    obtain ⟨s, hs⟩ := ha; obtain ⟨t, ht⟩ := hb
    exact ⟨s + t, fun x ↦ by simp [hs, ht, TensorProduct.tmul_add]⟩

/-- A free algebra of positive rank over a local ring is Azumaya if all endomorphisms of its
fibre are inner combinations. -/
theorem isAzumaya_of_surjective_fibre [Module.Finite S T] [Module.Free S T] [Nontrivial T]
    (hk : Function.Surjective (algebraMap S k))
    (h : Function.Surjective (AlgHom.mulLeftRight k (k ⊗[S] T))) : IsAzumaya S T := by
  let b := Free.chooseBasis S T
  let L : T ⊗[S] Tᵐᵒᵖ →ₗ[S] Module.End S T := (AlgHom.mulLeftRight S T).toLinearMap
  let m := IsLocalRing.maximalIdeal S
  have hsup : (⊤ : Submodule S (Module.End S T)) ≤ LinearMap.range L ⊔ m • ⊤ := by
    intro f _
    obtain ⟨w, hw⟩ := h (f.baseChange k)
    obtain ⟨t, ht⟩ := exists_mulLeftRight_lift hk w
    have hmem (x : T) : (f - L t) x ∈ m • (⊤ : Submodule S T) := by
      rw [← one_tmul_eq_zero_iff hk, LinearMap.sub_apply, TensorProduct.tmul_sub, sub_eq_zero]
      simp only [L, AlgHom.toLinearMap_apply]
      rw [← ht, hw, LinearMap.baseChange_tmul]
    refine Submodule.mem_sup.2 ⟨L t, ⟨t, rfl⟩, f - L t, ?_, add_sub_cancel _ _⟩
    have : f - L t = ∑ i, LinearMap.smulRightₗ (b.coord i) ((f - L t) (b i)) := by
      refine b.ext fun j ↦ ?_
      simp [Finsupp.single_apply, Finset.sum_ite_eq, ite_smul]
    rw [this]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    exact (Submodule.map_le_iff_le_comap.1 ((Submodule.map_smul'' m ⊤ _).trans_le
      (Submodule.smul_mono le_rfl le_top))) (hmem (b i))
  have hsurj : Function.Surjective L := LinearMap.range_eq_top.1 <| top_le_iff.1 <|
    Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
      (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal S) bot_ne_top).ge hsup
  have : Module.Free S Tᵐᵒᵖ := Module.Free.of_equiv (MulOpposite.opLinearEquiv S)
  have : Module.Finite S Tᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv S)
  let e : Module.End S T ≃ₗ[S] T ⊗[S] Tᵐᵒᵖ :=
    LinearEquiv.ofFinrankEq _ _ (by
      rw [Module.finrank_linearMap, Module.finrank_tensorProduct,
        ← (MulOpposite.opLinearEquiv S : T ≃ₗ[S] Tᵐᵒᵖ).finrank_eq])
  have hinj : Function.Injective L := fun a c hac ↦
    OrzechProperty.injective_of_surjective_endomorphism ((e : _ →ₗ[S] _).comp L)
      (e.surjective.comp hsurj) (congrArg e hac)
  have : FaithfulSMul S T := by
    refine ⟨fun {r s} hrs ↦ ?_⟩
    obtain ⟨i⟩ := b.index_nonempty
    simpa using congrArg (fun y ↦ b.repr y i) (hrs (b i))
  exact ⟨hinj, hsurj⟩

omit [IsLocalRing S] in
/-- An inner endomorphism of the algebra passes to the fibre. -/
theorem exists_mulLeftRight_push (t : T ⊗[S] Tᵐᵒᵖ) : ∃ w : (k ⊗[S] T) ⊗[k] (k ⊗[S] T)ᵐᵒᵖ,
    ∀ x : T, AlgHom.mulLeftRight k (k ⊗[S] T) w (1 ⊗ₜ x) =
      1 ⊗ₜ AlgHom.mulLeftRight S T t x := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, fun x ↦ by simp⟩
  | tmul p q =>
    exact ⟨(1 ⊗ₜ p) ⊗ₜ op (1 ⊗ₜ q.unop), fun x ↦ by
      simp [AlgHom.mulLeftRight_apply, Algebra.TensorProduct.tmul_mul_tmul]⟩
  | add a b ha hb =>
    obtain ⟨v, hv⟩ := ha; obtain ⟨w, hw⟩ := hb
    exact ⟨v + w, fun x ↦ by simp [hv, hw, TensorProduct.tmul_add]⟩

omit [IsLocalRing S] in
/-- In the fibre of a free Azumaya algebra every endomorphism is an inner combination. -/
theorem surjective_fibre_of_isAzumaya (hk : Function.Surjective (algebraMap S k))
    [Module.Free S T] [IsAzumaya S T] :
    Function.Surjective (AlgHom.mulLeftRight k (k ⊗[S] T)) := fun g ↦ by
  let b := Free.chooseBasis S T
  choose y hy using fun i ↦ exists_one_tmul hk (g (1 ⊗ₜ b i))
  obtain ⟨t, ht⟩ := (IsAzumaya.bij (R := S) (A := T)).2 (b.constr S y)
  obtain ⟨w, hw⟩ := exists_mulLeftRight_push (k := k) t
  refine ⟨w, (Algebra.TensorProduct.basis k b).ext fun i ↦ ?_⟩
  rw [Algebra.TensorProduct.basis_apply, hw, ht, b.constr_basis, hy]

/-- A finite-dimensional algebra over an algebraically closed field all of whose endomorphisms
are inner combinations is a matrix algebra. -/
theorem exists_algEquiv_matrix_of_surjective {F D : Type*} [Field F] [IsAlgClosed F] [Ring D]
    [Nontrivial D] [Algebra F D] [FiniteDimensional F D]
    (h : Function.Surjective (AlgHom.mulLeftRight F D)) :
    ∃ n : ℕ, Nonempty (D ≃ₐ[F] Matrix (Fin n) (Fin n) F) := by
  have : IsSimpleRing D := by
    refine isSimpleRing_iff_isTwoSided_imp.2 ⟨inferInstance, fun I _ ↦ ?_⟩
    refine or_iff_not_imp_left.2 fun hI ↦ ?_
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hI
    obtain ⟨f, hf⟩ : ∃ f : Module.Dual F D, f v ≠ 0 := by
      by_contra! hall; exact hv0 ((Module.forall_dual_apply_eq_zero_iff F v).1 hall)
    obtain ⟨w, hw⟩ := h ((f v)⁻¹ • LinearMap.smulRight f 1)
    have hmem (w : D ⊗[F] Dᵐᵒᵖ) : AlgHom.mulLeftRight F D w v ∈ I := by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        rw [AlgHom.mulLeftRight_apply]
        exact I.mul_mem_right _ (I.mul_mem_left _ hv)
      | add a b ha hb => simpa using I.add_mem ha hb
    refine I.eq_top_iff_one.2 ?_
    simpa [hw, smul_smul, inv_mul_cancel₀ hf] using hmem w
  obtain ⟨n, -, e⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed F D
  exact ⟨n, e⟩

/-- Over a local domain a finite module whose fibre has the generic dimension is free. -/
theorem free_of_finrank_fibre_eq [IsDomain S] [Module.Finite S T] (K : Type*) [Field K]
    [Algebra S K] [IsFractionRing S K] (hk : Function.Surjective (algebraMap S k))
    (h : Module.finrank k (k ⊗[S] T) = Module.finrank K (K ⊗[S] T)) : Module.Free S T := by
  let b := Module.finBasis k (k ⊗[S] T)
  choose v hv using fun i ↦ exists_one_tmul hk (b i)
  have hspan : Submodule.span S (Set.range v) = ⊤ := by
    refine top_le_iff.1 (Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
      (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal S) bot_ne_top).ge fun x _ ↦ ?_)
    choose d hd using fun i ↦ hk (b.repr (1 ⊗ₜ x) i)
    refine Submodule.mem_sup.2 ⟨∑ i, d i • v i, Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), x - ∑ i, d i • v i, ?_,
      add_sub_cancel _ _⟩
    rw [← one_tmul_eq_zero_iff hk, TensorProduct.tmul_sub, TensorProduct.tmul_sum, sub_eq_zero]
    conv_lhs => rw [← b.sum_repr (1 ⊗ₜ x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hv i, ← hd i, ← TensorProduct.smul_tmul, algebraMap_smul, TensorProduct.smul_tmul']
  have hKspan : ⊤ ≤ Submodule.span K (Set.range fun i ↦ (1 : K) ⊗ₜ[S] v i) := by
    rintro z -
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul c x =>
      have hx : x ∈ Submodule.span S (Set.range v) := hspan ▸ Submodule.mem_top
      induction hx using Submodule.span_induction generalizing c with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        rw [show c ⊗ₜ[S] v i = c • ((1 : K) ⊗ₜ[S] v i) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      | zero => simp
      | add y z _ _ hy hz => rw [TensorProduct.tmul_add]; exact add_mem (hy c) (hz c)
      | smul r y _ hy => rw [← TensorProduct.smul_tmul]; exact hy _
    | add a b ha hb => exact add_mem ha hb
  have hli : LinearIndependent K fun i ↦ (1 : K) ⊗ₜ[S] v i :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hKspan (by simp [h])
  refine Module.Free.of_basis (Basis.mk (v := v) (Fintype.linearIndependent_iff.2 fun c hc i ↦ ?_)
    hspan.ge)
  have h0 : ∑ j, algebraMap S K (c j) • ((1 : K) ⊗ₜ[S] v j) = 0 := by
    simpa [algebraMap_smul, ← TensorProduct.tmul_smul, ← TensorProduct.tmul_sum] using
      congrArg ((1 : K) ⊗ₜ[S] ·) hc
  exact IsFractionRing.injective S K (by
    simpa using Fintype.linearIndependent_iff.1 hli _ h0 i)

end Canon
