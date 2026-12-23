import Canon.Lemmas.Soergel.Cartan.GraphComplex
import Canon.Lemmas.Soergel.Cartan.Tensor

/-!
# Tools for tensoring graph complexes with the Rouquier complex of a simple reflection

* `Soergel.BimoduleComplex.htpyEquiv_of_contractible_quotient`: a subcomplex, split as a
  bimodule, with contractible quotient is homotopy equivalent to the complex.
* `Soergel.GraphBimodule.Shape.singleEval`, `assemble`: generators of the families and maps out
  of them.
* `Soergel.GraphBimodule.evenTensor`, `oddTensor`: the decomposition
  `R ⊗ R = (R^s ⊗ R) + α (R^s ⊗ R)` of a simple reflection.
-/

open TensorProduct MvPolynomial

noncomputable section

namespace Soergel

namespace BimoduleComplex

/-- A subcomplex, split as a bimodule, whose quotient is contractible is homotopy equivalent to
the complex. -/
theorem htpyEquiv_of_contractible_quotient {k : Type} [CommRing k] {n : ℕ}
    {C Z M : BimoduleComplex k n} {ι : C.carrier →ₗ[k] M.carrier}
    {j : Z.carrier →ₗ[k] M.carrier} (hι : IsBimodHom C M 0 0 ι) (hj : IsBimodHom Z M 0 0 j)
    (hbij : Function.Bijective (ι.coprod j)) (ι_d : ∀ c, ι (C.d c) = M.d (ι c))
    (j_d : ∀ z, ∃ c, M.d (j z) = j (Z.d z) + ι c) {h : Z.carrier →ₗ[k] Z.carrier}
    (hh : IsBimodHom Z Z 0 (-1) h) (hcontr : ∀ z, Z.d (h z) + h (Z.d z) = z) :
    HtpyEquiv C M := by
  let e := LinearEquiv.ofBijective (ι.coprod j) hbij
  have he : ∀ c z, e.symm (ι c + j z) = (c, z) := fun c z =>
    e.symm_apply_eq.mpr (LinearMap.coprod_apply ι j (c, z)).symm
  let p : M.carrier →ₗ[k] C.carrier := LinearMap.fst k _ _ ∘ₗ e.symm.toLinearMap
  let q : M.carrier →ₗ[k] Z.carrier := LinearMap.snd k _ _ ∘ₗ e.symm.toLinearMap
  have hpq : ∀ m, ι (p m) + j (q m) = m := fun m => by
    conv_rhs => rw [← e.apply_symm_apply m]
    exact (LinearMap.coprod_apply ι j (e.symm m)).symm
  have pι : ∀ c z, p (ι c + j z) = c := fun c z => congrArg Prod.fst (he c z)
  have qι : ∀ c z, q (ι c + j z) = z := fun c z => congrArg Prod.snd (he c z)
  have hmem := fun a b m hm => symm_mem_of_equiv
    (fun r : ℤ × ℤ => (C.piece r.1 r.2).prod (Z.piece r.1 r.2))
    (fun r : ℤ × ℤ => M.piece r.1 r.2)
    (Internal.isInternal_prod _ _ C.isInternal Z.isInternal) M.isInternal e
    (fun r u hu => by
      have h₁ := add_mem (hι.mem r.1 r.2 u.1 hu.1) (hj.mem r.1 r.2 u.2 hu.2)
      rw [add_zero, add_zero] at h₁
      exact h₁) (a, b) m hm
  have hp : IsBimodHom M C 0 0 p :=
    { xl := fun i m => by
        conv_lhs => rw [← hpq m, map_add, ← hι.xl, ← hj.xl, pι]
      xr := fun i m => by
        conv_lhs => rw [← hpq m, map_add, ← hι.xr, ← hj.xr, pι]
      mem := fun a b m hm => by rw [add_zero, add_zero]; exact (hmem a b m hm).1 }
  have hq : IsBimodHom M Z 0 0 q :=
    { xl := fun i m => by
        conv_lhs => rw [← hpq m, map_add, ← hι.xl, ← hj.xl, qι]
      xr := fun i m => by
        conv_lhs => rw [← hpq m, map_add, ← hι.xr, ← hj.xr, qι]
      mem := fun a b m hm => by rw [add_zero, add_zero]; exact (hmem a b m hm).2 }
  have qd : ∀ m, q (M.d m) = Z.d (q m) := fun m => by
    obtain ⟨c, hc⟩ := j_d (q m)
    conv_lhs => rw [← hpq m, map_add, ← ι_d, hc, add_left_comm, add_comm, ← map_add, qι]
  let H : M.carrier →ₗ[k] M.carrier := j ∘ₗ h ∘ₗ q
  have hH : IsBimodHom M M 0 (-1) H :=
    (hj.comp (hh.comp hq)).congr_deg (by norm_num) (by norm_num)
  let r : M.carrier →ₗ[k] M.carrier := LinearMap.id - (M.d ∘ₗ H + H ∘ₗ M.d)
  have hr : IsBimodHom M M 0 0 r :=
    (IsBimodHom.id M).sub ((((IsBimodHom.d M).comp hH).congr_deg (by norm_num) (by norm_num)).add
      ((hH.comp (IsBimodHom.d M)).congr_deg (by norm_num) (by norm_num)))
  let g : M.carrier →ₗ[k] C.carrier := p ∘ₗ r
  have qr : ∀ m, q (r m) = 0 := fun m => by
    have h₁ := qι 0 (h (q (M.d m)))
    rw [map_zero, zero_add] at h₁
    have h₂ := qι 0 (h (q m))
    rw [map_zero, zero_add] at h₂
    simp only [r, H, LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.add_apply,
      LinearMap.coe_comp, Function.comp_apply, map_sub, map_add, h₁]
    rw [qd, h₂, qd, hcontr, sub_self]
  have ιg : ∀ m, ι (g m) = r m := fun m => by
    have h₁ := hpq (r m)
    rwa [qr, map_zero, add_zero] at h₁
  have rd : ∀ m, r (M.d m) = M.d (r m) := fun m => by
    simp [r, M.d_d_apply]
  have ι_inj : Function.Injective ι := fun c c' hc => by
    rw [← pι c 0, hc, pι]
  have qι₀ : ∀ c, q (ι c) = 0 := fun c => by
    have h₁ := qι c 0
    rwa [map_zero, add_zero] at h₁
  refine ⟨⟨ι, g, 0, -H, hι, (hp.comp hr).congr_deg (by norm_num) (by norm_num),
    IsBimodHom.zero _ _ _ _, hH.neg, ι_d, fun m => ι_inj ?_, fun c => ?_, fun m => ?_⟩⟩
  · rw [ιg, ι_d, ιg, rd]
  · refine (sub_eq_zero.mpr (ι_inj ?_)).trans (by simp)
    rw [ιg]
    simp only [r, H, LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.add_apply,
      LinearMap.coe_comp, Function.comp_apply, ← ι_d, qι₀, map_zero, add_zero, sub_zero]
  · rw [ιg]
    simp only [r, LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.add_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.neg_apply, map_neg]
    abel

end BimoduleComplex

namespace GraphBimodule

namespace Shape

variable {k : Type} [CommRing k] {n : ℕ} (S : Shape k n)

/-- The family with the values of an element of `R ⊗ R` at `v` and zero elsewhere. -/
def singleEval (v : S.V) :
    MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k →ₗ[k] S.families :=
  S.single v ∘ₗ (graphEval (S.set v)).rangeRestrict

theorem singleEval_apply_same {v : S.V} {w : degreeEnd k n} (hw : w ∈ S.set v)
    (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    (S.singleEval v t).1 v w = evalAt w t :=
  (congrFun (S.single_apply_same v _) w).trans (graphEval_of_mem hw t)

theorem singleEval_apply_of_ne {u v : S.V} (h : u ≠ v)
    (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) (w : degreeEnd k n) :
    (S.singleEval v t).1 u w = 0 :=
  congrFun (S.single_apply_of_ne h _) w

theorem mulEval_singleEval (v : S.V) (s t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    S.mulEval s (S.singleEval v t) = S.singleEval v (s * t) := by
  refine families_ext fun u w hw => ?_
  rw [mulEval_apply]
  by_cases hu : u = v
  · subst hu
    rw [singleEval_apply_same S hw, singleEval_apply_same S hw, map_mul]
  · rw [singleEval_apply_of_ne S hu, singleEval_apply_of_ne S hu, mul_zero]

/-- A property of families that holds for the single ones and is additive holds for all. -/
theorem families_induction {motive : S.families → Prop}
    (single : ∀ v t, motive (S.singleEval v t))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (zero : motive 0) (x : S.families) :
    motive x := by
  rw [S.eq_sum_single x]
  refine Finset.sum_induction _ motive add zero fun v _ => ?_
  obtain ⟨t, ht⟩ := apply_mem x v
  have h : S.single v ⟨x.1 v, apply_mem x v⟩ = S.singleEval v t := by
    change _ = S.single v _
    exact congrArg _ (Subtype.ext ht.symm)
  exact h ▸ single v t

/-- A submodule containing the single homogeneous families of a bidegree contains that piece. -/
theorem piece_le {a b : ℤ} {N : Submodule k S.families}
    (h : ∀ v, S.deg v = b → ∀ t ∈ Internal.tensorPiece (polyPiece k n) (polyPiece k n)
      (a + S.shift), S.singleEval v t ∈ N) : S.piece a b ≤ N := by
  intro x hx
  rw [S.eq_sum_single x]
  refine Submodule.sum_mem _ fun v _ => ?_
  by_cases hv : S.deg v = b
  · obtain ⟨t, ht, htx⟩ := exists_homogeneous (apply_mem x v) ((mem_piece.mp hx v).1 hv)
    have e : S.single v ⟨x.1 v, apply_mem x v⟩ = S.singleEval v t := by
      change _ = S.single v _
      exact congrArg _ (Subtype.ext htx.symm)
    exact e ▸ h v hv t ht
  · have e : (⟨x.1 v, apply_mem x v⟩ : graphSpan (S.set v)) = 0 :=
      Subtype.ext ((mem_piece.mp hx v).2 hv)
    rw [e, map_zero]
    exact zero_mem _

/-- The linear map with given restrictions to the components. -/
def assemble {M : Type*} [AddCommGroup M] [Module k M]
    (F : ∀ v, graphSpan (S.set v) →ₗ[k] M) : S.families →ₗ[k] M :=
  ∑ v ∈ S.support, F v ∘ₗ LinearMap.codRestrict (graphSpan (S.set v))
    (LinearMap.proj v ∘ₗ S.families.subtype) fun x => apply_mem x v

theorem assemble_singleEval {M : Type*} [AddCommGroup M] [Module k M]
    (F : ∀ v, graphSpan (S.set v) →ₗ[k] M) (v : S.V)
    (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    S.assemble F (S.singleEval v t) = F v ⟨graphEval (S.set v) t, ⟨t, rfl⟩⟩ := by
  rw [assemble, LinearMap.sum_apply, Finset.sum_eq_single v]
  · exact congrArg (F v) (Subtype.ext (S.single_apply_same v _))
  · intro u _ hu
    rw [LinearMap.comp_apply]
    convert map_zero (F u)
    exact Subtype.ext (S.single_apply_of_ne hu _)
  · intro hv
    rw [LinearMap.comp_apply]
    convert map_zero (F v)
    exact Subtype.ext (eq_zero_of_empty (by
      rw [← S.set_eq_empty v hv]
      exact apply_mem (S.singleEval v t) v))

end Shape

variable {k : Type} [Field k] [CharZero k] {n : ℕ} (C : QuantumGroup.CartanDatum (Fin n))
  (i : Fin n)

variable (k) in
/-- The simple reflection as an element of `degreeEnd`. -/
def simpleEnd : degreeEnd k n :=
  ⟨rootReflection k (C.rootRealization k) i, isDegreePreserving_rootReflection k
      (C.rootRealization k) i⟩

theorem isReflection_simpleEnd : IsReflection (simpleEnd k C i) (X i) where
  mul_self := Subtype.ext (AlgHom.ext fun f => rootReflection_rootReflection k C i f)
  map_root := rootReflection_X_self k C i
  root_ne_zero := X_ne_zero i
  root_mem := X_mem_polyPiece k n i
  exists_decomp f := ⟨_, _, evenPart_mem k C i f, oddPart_mem k C i f,
    (evenPart_add_X_mul_oddPart k C i f).symm⟩

/-- The fixed part of the left factor of an element of `R ⊗ R`. -/
def evenTensor : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k →ₗ[k]
    MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k :=
  (evenPart k C i).rTensor _

/-- The coefficient of the root in the left factor of an element of `R ⊗ R`. -/
def oddTensor : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k →ₗ[k]
    MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k :=
  (oddPart k C i).rTensor _

omit [CharZero k] in
@[simp]
theorem evenTensor_tmul (f g : MvPolynomial (Fin n) k) :
    evenTensor C i (f ⊗ₜ[k] g) = evenPart k C i f ⊗ₜ[k] g :=
  rfl

omit [CharZero k] in
@[simp]
theorem oddTensor_tmul (f g : MvPolynomial (Fin n) k) :
    oddTensor C i (f ⊗ₜ[k] g) = oddPart k C i f ⊗ₜ[k] g :=
  rfl

omit [CharZero k] in
theorem evenTensor_mem (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    evenTensor C i t ∈ fixedTensors (simpleEnd k C i) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul f g => exact tmul_mem_fixedTensors (σ := simpleEnd k C i)
                  (mem_fixedPoly.mp (evenPart_mem k C i f)) g
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

theorem oddTensor_mem (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    oddTensor C i t ∈ fixedTensors (simpleEnd k C i) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul f g => exact tmul_mem_fixedTensors (σ := simpleEnd k C i)
                  (mem_fixedPoly.mp (oddPart_mem k C i f)) g
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

theorem evenTensor_add_root_mul (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    evenTensor C i t + (X i ⊗ₜ[k] 1) * oddTensor C i t = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f g =>
    rw [evenTensor_tmul, oddTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← add_tmul,
      evenPart_add_X_mul_oddPart]
  | add x y hx hy =>
    conv_rhs => rw [← hx, ← hy]
    simp only [map_add, mul_add]
    abel

theorem evenTensor_root_mul (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    evenTensor C i ((X i ⊗ₜ[k] 1) * t) = ((X i * X i) ⊗ₜ[k] 1) * oddTensor C i t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f g => simp [evenPart_X_mul_self]
  | add x y hx hy => simp [mul_add, hx, hy]

theorem oddTensor_root_mul (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    oddTensor C i ((X i ⊗ₜ[k] 1) * t) = evenTensor C i t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f g => simp [oddPart_X_mul_self]
  | add x y hx hy => simp [mul_add, hx, hy]

theorem evenTensor_fixed_mul {s : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k}
    (hs : s ∈ fixedTensors (simpleEnd k C i))
    (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    evenTensor C i (s * t) = s * evenTensor C i t := by
  refine fixedTensors_induction
    (motive := fun s => evenTensor C i (s * t) = s * evenTensor C i t)
    (by simp) (fun u g hu => ?_) (fun x y hx hy => by simp [add_mul, hx, hy]) hs
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f g => simp [evenPart_fixed_mul k C (mem_fixedPoly.mpr hu)]
  | add x y hx hy => simp [mul_add, hx, hy]

theorem oddTensor_fixed_mul {s : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k}
    (hs : s ∈ fixedTensors (simpleEnd k C i))
    (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    oddTensor C i (s * t) = s * oddTensor C i t := by
  refine fixedTensors_induction
    (motive := fun s => oddTensor C i (s * t) = s * oddTensor C i t)
    (by simp) (fun u g hu => ?_) (fun x y hx hy => by simp [add_mul, hx, hy]) hs
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f g => simp [oddPart_fixed_mul k C (mem_fixedPoly.mpr hu)]
  | add x y hx hy => simp [mul_add, hx, hy]

theorem evenTensor_of_mem {s : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k}
    (hs : s ∈ fixedTensors (simpleEnd k C i)) : evenTensor C i s = s := by
  have h := evenTensor_fixed_mul C i hs 1
  rw [mul_one, Algebra.TensorProduct.one_def, evenTensor_tmul, evenPart_one,
    ← Algebra.TensorProduct.one_def, mul_one] at h
  exact h

theorem oddTensor_of_mem {s : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k}
    (hs : s ∈ fixedTensors (simpleEnd k C i)) : oddTensor C i s = 0 := by
  have h := oddTensor_fixed_mul C i hs 1
  rw [mul_one, Algebra.TensorProduct.one_def, oddTensor_tmul, oddPart_one, zero_tmul,
    mul_zero] at h
  exact h

omit [CharZero k] in
theorem evenTensor_mem_tensorPiece {a : ℤ}
    {t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k}
    (ht : t ∈ Internal.tensorPiece (polyPiece k n) (polyPiece k n) a) :
    evenTensor C i t ∈ Internal.tensorPiece (polyPiece k n) (polyPiece k n) a := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨p, f, g, hf, hg, rfl⟩ := ht
    exact Submodule.subset_span ⟨p, _, g, evenPart_mem_polyPiece k C i hf, hg, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

omit [CharZero k] in
theorem oddTensor_mem_tensorPiece {a : ℤ}
    {t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k}
    (ht : t ∈ Internal.tensorPiece (polyPiece k n) (polyPiece k n) a) :
    oddTensor C i t ∈ Internal.tensorPiece (polyPiece k n) (polyPiece k n) (a - 2) := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨p, f, g, hf, hg, rfl⟩ := ht
    refine Submodule.subset_span ⟨p - 2, _, g, oddPart_mem_polyPiece k C i hf, ?_, rfl⟩
    rwa [show a - 2 - (p - 2) = a - p by ring]
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

theorem evenTensor_X_mul (j : Fin n) (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    evenTensor C i ((X j ⊗ₜ[k] 1) * t) =
      ((X j - halfCartan k C i j • X i) ⊗ₜ[k] 1) * evenTensor C i t +
        halfCartan k C i j • (((X i * X i) ⊗ₜ[k] 1) * oddTensor C i t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f g => simp [evenPart_X_mul, add_tmul, smul_tmul']
  | add x y hx hy => simp only [map_add, mul_add, hx, hy, smul_add]; abel

theorem oddTensor_X_mul (j : Fin n) (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    oddTensor C i ((X j ⊗ₜ[k] 1) * t) =
      ((X j - halfCartan k C i j • X i) ⊗ₜ[k] 1) * oddTensor C i t +
        halfCartan k C i j • evenTensor C i t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f g => simp [oddPart_X_mul, add_tmul, smul_tmul']
  | add x y hx hy => simp only [map_add, mul_add, hx, hy, smul_add]; abel

end GraphBimodule

end Soergel
