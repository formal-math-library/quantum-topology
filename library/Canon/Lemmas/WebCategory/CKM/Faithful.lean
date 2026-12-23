/-
Webs of SL_n that act by zero on the exterior algebra model are zero.
-/
import Canon.Lemmas.Hecke.TensorKernelIdeal
import Canon.Lemmas.WebCategory.CKM.Generated
import Canon.Lemmas.WebCategory.CKM.ModelAction

/-!
# Faithfulness of the exterior algebra model

Between powers of `1⁺` every web is made from images of the Hecke algebra and determinants, so it
is enough to know faithfulness on the images of the Hecke algebra. There it holds since the split
after the merge of `n + 1` strands is zero and generates the kernel of the action on words. A web
between any two words is recovered from the one between powers of `1⁺` to which it is carried.

* `Skein.CKM.eq_zero_of_strandsOp_eq_zero`: faithfulness between powers of `1⁺`.
* `Skein.CKM.eq_zero_of_modelHom_eq_zero`: faithfulness.
-/

universe u

open PresentedBicategory QuantumGroup Skein Skein.PlanarWebSignature Skein.PlanarWebCategory
open HeckeAlgebraB (incl)

namespace Skein.CKM

variable {n : ℕ} {K : Type u} [Field K] (v : Kˣ) (hn : 1 < n) (hv : ∀ i : ℤ, v ^ i = 1 → i = 0)

include hv in
/-- The square of a parameter that is not a root of unity is admissible. -/
theorem admissible_sq : HeckeAlgebraB.ContentRep.Admissible (v ^ 2) := by
  intro k
  refine isUnit_iff_ne_zero.2 fun h => ?_
  have e := HeckeAlgebraB.ContentRep.sub_one_mul_qnum (v ^ 2) ((k : ℤ) + 1)
  rw [h, mul_zero, eq_comm, sub_eq_zero] at e
  have e' : (v ^ 2) ^ ((k : ℤ) + 1) = 1 := Units.ext (by simpa [HeckeAlgebraB.ContentRep.zp] using e)
  have := pow_zpow_eq_one v hv two_ne_zero _ e'
  omega

include hv in
/-- The quantum integers are regular. -/
theorem isSMulRegular_qInt : ∀ j : ℕ, IsSMulRegular K (qInt v ((j : ℤ) + 1)) := fun j =>
  (isUnit_iff_ne_zero.2 (qInt_ne_zero v hv (by omega))).isSMulRegular K

variable (hq : ∀ j : ℕ, IsSMulRegular K (qInt v ((j : ℤ) + 1)))

include hv in
/-- Faithfulness on the images of the Hecke algebra. -/
theorem action_eq_zero_of_rep_eq_zero {k : ℕ}
    (x : HeckeAlgebraB K ((v : K) ^ 2 - 1) ((v : K) ^ 2) k)
    (hx : HeckeAlgebraB.TensorRep.rep (I := Fin n) ((v : K) ^ 2) (v : K) (fun _ => (v : K) ^ 2)
      (pow_two _).symm (fun _ => Or.inl rfl) k x = 0) :
    (crossing v hn).action k x = 0 := by
  obtain ⟨a, ha, hχ⟩ := exists_action_eq v hn hv n le_rfl
  let χ : HeckeAlgebraB K ((v : K) ^ 2 - 1) ((v : K) ^ 2) (n + 1) →ₐ[K] K :=
    HeckeAlgebraB.lift _ _ (fun _ => -1) (fun _ => by simp) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have hχT : ∀ i, χ (HeckeAlgebraB.T _ _ i) = -1 := fun i =>
    HeckeAlgebraB.lift_T _ _ _ _ _ _ i
  have h0 : (crossing v hn).action (n + 1) a = 0 := by
    rw [ha]
    refine Hom₂.mk_congr (hm' := zero_mem _) ?_
    simp [mergeSplitOnes, mergeOnes, mergeWeb_of_lt (K := K) (show n < n + 1 by omega)]
  refine HeckeAlgebraB.ContentRep.algHom_eq_zero_of_rep_eq_zero (n := n) (t := v ^ 2)
    (admissible_sq v hv) (v : K) (pow_two _).symm ((crossing v hn).action k) χ hχT a
    (by rw [hχ χ hχT]; exact qFactorial_ne_zero v hv _) (fun h => ?_) x hx
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ((crossing v hn).action_incl a).trans (by rw [h0, map_zero])

include hv in
/-- Faithfulness between powers of `1⁺`. -/
theorem eq_zero_of_strandsOp_eq_zero {a b : ℕ} (f : (strands v hn).Hom a b)
    (h : strandsOp v hn hq a b f = 0) : f = 0 := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
  refine (detData v hn hv).eq_zero_of_map_eq_zero
    (M := fun a _ => ((Fin a → Fin n) →₀ K) →ₗ[K] (List (Finset (Fin n)) →₀ K))
    (strandsOp v hn hq)
    (fun g f hf => strandsOp_tens_eq_zero g f hf) ?_ (gen_webMor (hv := hv) hm) h
  rintro k _ ⟨x, rfl⟩ hx
  refine action_eq_zero_of_rep_eq_zero v hn hv x (LinearMap.ext fun w => wordStates_injective ?_)
  have e := LinearMap.congr_fun (strandsOp_action (hn := hn) (hq := hq) x) w
  rw [LinearMap.comp_apply] at e
  erw [← e]; rw [LinearMap.zero_apply, map_zero]
  exact LinearMap.congr_fun hx w

include hn hv in
/-- A combination of diagrams that kills all states gives zero. -/
theorem diagEq_zero_of_modelOp {x y : List (signature n).Colour} {m : (signature n).Diagram K}
    (hm : m ∈ webSpan K x y)
    (h : ∀ s ∈ (model n v).states x, modelOp v m (Finsupp.single s 1) = 0) :
    DiagEq (relations n v) x y m 0 := by
  have hc := conjugate_mem hn hm
  have h0 : webMor v hn (conjugate hn x y m) hc = 0 := by
    refine eq_zero_of_strandsOp_eq_zero v hn hv (isSMulRegular_qInt v hv) _
      ((strandsOp_eq_zero_iff hc).2 fun s hs => ?_)
    have hk : modelOp v m (modelOp v (fromWord K hn x) (Finsupp.single s 1)) = 0 :=
      map_eq_zero_of_forall_single _ h
        ((model n v).stateOp_mem (fromWord_mem hn x) (Finsupp.single_mem_supported K 1 hs))
    rw [conjugate, modelOp_mul, modelOp_mul, hk, map_zero]
  have e0 : DiagEq (relations n v) (ones hn (wordCount x)) (ones hn (wordCount y))
      (conjugate hn x y m) 0 := ⟨hc, zero_mem _, Hom₂.mk_eq_mk_iff.1
        (show webMor v hn (conjugate hn x y m) hc = webMor v hn 0 (zero_mem _) from h0)⟩
  obtain ⟨r, hr, hx⟩ := exists_toWord_fromWord v hn hv x
  obtain ⟨r', hr', hy⟩ := exists_toWord_fromWord v hn hv y
  have e1 := ((DiagEq.refl (toWord_mem hn x)).mul e0).mul (DiagEq.refl (fromWord_mem hn y))
  have e2 := (hx.mul (DiagEq.refl (rel := relations n v) hm)).mul hy
  have e3 := ((e2.symm.trans ((DiagEq.of_eq e2.mem_left ?_).trans e1)).smul (r' * r)⁻¹)
  · refine (DiagEq.of_eq hm ?_).trans (e3.trans (DiagEq.of_eq e3.mem_right ?_))
    · simp only [smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul]
      rw [show (r' * r)⁻¹ * (r' * r) = 1 from inv_mul_cancel₀ (mul_ne_zero hr' hr), one_smul]
    · simp
  · simp [conjugate, mul_assoc]

include hn hv in
/-- A morphism of the spider whose operator on states is zero is zero. -/
theorem eq_zero_of_modelHom_eq_zero {X Y : Spider n v} (f : X ⟶ Y)
    (h : modelHom v hq f = 0) : f = 0 := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
  refine (diagEq_zero_of_modelOp v hn hv hm fun s hs => ?_).mk_eq
  exact LinearMap.congr_fun h ⟨_, Finsupp.single_mem_supported K 1 hs⟩

end Skein.CKM
