/-
The Hecke algebra acts on words of strands labelled one by the tensor-space representation.
-/
import Canon.Lemmas.WebCategory.CKM.ModelWords

/-!
# The Hecke action in the model

The action of the Hecke algebra on `k` strands `1⁺` is sent by the exterior algebra model to the
representation of `Canon.Lemmas.Hecke.TensorRep` on the words of length `k` in `n` letters, with
parameter `v²`.

* `Skein.CKM.strandsOp_comp`: the operator of a composite.
* `Skein.CKM.strandsOp_action`: the operator of the action of an element.
-/

universe u

open PresentedBicategory QuantumGroup Skein Skein.PlanarWebSignature Skein.PlanarWebCategory
open HeckeAlgebraB

namespace Skein.CKM

variable {n : ℕ} {K : Type u} [Field K] {v : Kˣ} {hn : 1 < n}

/-- The same combination of diagrams between equal numbers of strands. -/
theorem webMor_heq {a b a' b' : ℕ} {m : (signature n).Diagram K} (ha : a = a') (hb : b = b')
    (h : m ∈ webSpan K (ones hn a) (ones hn b)) (h' : m ∈ webSpan K (ones hn a') (ones hn b')) :
    HEq (webMor v hn m h) (webMor v hn m h') := by
  subst ha hb
  rfl

/-- A crossing on two adjacent strands among `k`. -/
theorem pad_crossing_u (k p : ℕ) (h : p + 2 ≤ k)
    (hm : whisk K (ones hn p) (ones hn (k - (p + 2))) (mergeSplit n K) ∈
      webSpan K (ones hn k) (ones hn k)) :
    (strands v hn).pad k p h (crossing v hn).u =
      webMor v hn (whisk K (ones hn p) (ones hn (k - (p + 2))) (mergeSplit n K)) hm := by
  refine eq_of_heq (((strands v hn).pad_heq _ _ _ _).trans ?_)
  have e : whisk K [] (ones hn (k - (p + 2))) (whisk K (ones hn p) [] (mergeSplit n K)) =
      whisk K (ones hn p) (ones hn (k - (p + 2))) (mergeSplit n K) := by
    rw [whisk_whisk, List.nil_append, List.nil_append]
  have h1 : (strands v hn).tens ((strands v hn).tens ((strands v hn).one p) (crossing v hn).u)
      ((strands v hn).one (k - (p + 2))) =
      webMor v hn (whisk K (ones hn p) (ones hn (k - (p + 2))) (mergeSplit n K))
        (e ▸ whisk_mem _ _ (whisk_mem _ _ (mergeSplit_mem hn) (by rw [List.append_nil, ← ones_add])
          (by rw [List.append_nil, ← ones_add])) (by simp [ones_add]) (by simp [ones_add])) := by
    change (strands v hn).tens ((strands v hn).tens ((strands v hn).one p)
      (webMor v hn (mergeSplit n K) (mergeSplit_mem hn))) _ = _
    rw [one_tens_webMor, tens_one_webMor]
    exact Hom₂.mk_congr e
  rw [h1]
  exact webMor_heq (Nat.add_sub_cancel' h) (Nat.add_sub_cancel' h) _ _

variable {hq : ∀ j : ℕ, IsSMulRegular K (qInt v ((j : ℤ) + 1))}

/-- The operator of the identity is the embedding of words. -/
theorem strandsOp_one (a : ℕ) :
    strandsOp v hn hq a a ((strands v hn).one a) = wordStates K := by
  refine LinearMap.ext fun w => ?_
  rw [one_eq_webMor, strandsOp_webMor, modelOp, stateOp_one, LinearMap.id_apply]

/-- The operator of a composite, when the first morphism sends words to words. -/
theorem strandsOp_comp {a b c : ℕ} (g : (strands v hn).Hom b c) (f : (strands v hn).Hom a b)
    {F : ((Fin a → Fin n) →₀ K) →ₗ[K] ((Fin b → Fin n) →₀ K)}
    (hF : strandsOp v hn hq a b f = wordStates K ∘ₗ F) :
    strandsOp v hn hq a c ((strands v hn).comp g f) = strandsOp v hn hq b c g ∘ₗ F := by
  obtain ⟨mf, hf, rfl⟩ := Hom₂.exists_mk f
  obtain ⟨mg, hg, rfl⟩ := Hom₂.exists_mk g
  refine LinearMap.ext fun w => ?_
  have h := LinearMap.congr_fun hF w
  change strandsOp v hn hq a b (webMor v hn mf hf) w = _ at h
  change strandsOp v hn hq a c ((strands v hn).comp (webMor v hn mg hg) (webMor v hn mf hf)) w =
    strandsOp v hn hq b c (webMor v hn mg hg) (F w)
  rw [strandsOp_webMor, LinearMap.comp_apply] at h
  rw [comp_webMor, strandsOp_webMor, strandsOp_webMor, modelOp_mul, h]

/-- The parameter of the tensor representation is the square of its square root. -/
theorem self_mul_self_eq_sq : (v : K) * v = (v : K) ^ 2 := (sq _).symm

/-- The operator of the action of a generator. -/
theorem strandsOp_gen {k : ℕ} (i : Fin (k - 1)) :
    strandsOp v hn hq k k ((crossing v hn).gen k i) =
      wordStates K ∘ₗ TensorRep.op ((v : K) ^ 2) (v : K) (fun _ => (v : K) ^ 2)
        (TensorRep.posL i) (TensorRep.posR i) := by
  have hi : (i : ℕ) + 2 ≤ k := by omega
  have hm : whisk K (ones hn i) (ones hn (k - (i + 2))) (mergeSplit n K) ∈
      webSpan K (ones hn k) (ones hn k) := by
    have hlen : (i : ℕ) + 2 + (k - (i + 2)) = k := by omega
    exact whisk_mem _ _ (mergeSplit_mem hn) (by rw [← ones_add, ← ones_add, hlen])
      (by rw [← ones_add, ← ones_add, hlen])
  rw [LinearStrandCat.Crossing.gen, LinearStrandCat.Crossing.T, map_sub, map_smul, map_smul, map_one,
    pad_crossing_u k i hi hm, LinearStrandCat.End.one_def]
  refine LinearMap.ext fun w => ?_
  erw [map_sub, map_smul, map_smul]
  rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, strandsOp_one]
  erw [strandsOp_webMor]
  rw [modelOp_mergeSplit_at, map_sub, map_smul, map_smul, smul_sub, smul_smul, smul_smul,
    Units.mul_inv, one_smul, ← pow_two, sub_sub_cancel, LinearMap.comp_apply]

/-- The action of the Hecke algebra on strands labelled one is the tensor representation. -/
theorem strandsOp_action {k : ℕ} (x : HeckeAlgebraB K ((v : K) ^ 2 - 1) ((v : K) ^ 2) k) :
    strandsOp v hn hq k k ((crossing v hn).action k x) =
      wordStates K ∘ₗ TensorRep.rep (I := Fin n) ((v : K) ^ 2) (v : K) (fun _ => (v : K) ^ 2)
        self_mul_self_eq_sq (fun _ => Or.inl rfl) k x := by
  induction x using HeckeAlgebraB.induction_on with
  | scalar r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, LinearStrandCat.End.one_def]
    erw [map_smul]
    rw [strandsOp_one, LinearMap.comp_smul]
    rfl
  | gen i => rw [LinearStrandCat.Crossing.action_T, TensorRep.rep_T, strandsOp_gen]
  | add x y hx hy =>
    rw [map_add ((crossing v hn).action k)]
    erw [map_add (strandsOp v hn hq k k)]
    rw [hx, hy, map_add, LinearMap.comp_add]
  | mul x y hx hy =>
    rw [map_mul ((crossing v hn).action k), LinearStrandCat.End.mul_def, strandsOp_comp _ _ hy, hx,
      map_mul]
    rfl

end Skein.CKM
