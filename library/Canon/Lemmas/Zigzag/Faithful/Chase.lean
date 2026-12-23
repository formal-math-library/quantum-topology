/-
Diagram chases in the homology sequence of a twist of the zigzag algebra.
-/
import Canon.Lemmas.Zigzag.Faithful.Elements

/-!
# Chases in the sequence of a twist

In a sequence `P_i ⊗ e_i M → M → T → P_i ⊗ e_i N → N` that is exact on elements and has the
multiplications at both ends, the non-zero homogeneous elements of `e_v T` are compared with those
of `e_v M`, `e_i M` and `e_i N`.

## Main results

* `ZigzagAlgebra.exists_loop_of_sequence`, `ZigzagAlgebra.exists_of_loop_sequence`: the case
  `v = i`.
* `ZigzagAlgebra.exists_of_sequence_of_ne`, `ZigzagAlgebra.exists_arrow_of_apply_eq_zero`: the case
  `v ≠ i`.
* `ZigzagAlgebra.eq_zero_of_sequence_sequence`: two twists at neighbours.
-/

universe u

open CategoryTheory TensorProduct

noncomputable section

namespace ZigzagAlgebra

variable {k : Type u} [Field k] {m : ℕ}

attribute [local instance] scalarModule

local instance (M : GradedModuleCatB (grading k m)) :
    IsScalarTower k (ZigzagAlgebra k m) M :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

local instance (M : GradedModuleCatB (grading k m)) :
    SMulCommClass (ZigzagAlgebra k m) k M :=
  SMulCommClass.symm k (ZigzagAlgebra k m) M

variable {v i : Fin m} {M N T : ModuleCat k m} {r : M ⟶ T} {δ : T ⟶ (projectiveTensor i).obj N}
  {a : ℤ}

/-- An element of `e_i M` is a product of `e_i` with itself, so it dies in the cokernel of the
multiplication. -/
theorem apply_eq_zero_of_idem
    (h1 : ∀ y, r.hom.1 y = 0 ↔ ∃ z, ((evaluation i).app M).hom.1 z = y) {y : M.obj}
    (hy : (e i : ZigzagAlgebra k m) • y = y) : r.hom.1 y = 0 :=
  (h1 y).2 ⟨idemVec i ⊗ₜ[k] (⟨y, hy⟩ : idemPart i M.obj), hy⟩

/-- A non-zero element of `e_i T` gives one of `e_i N`, two degrees lower. -/
theorem exists_loop_of_sequence
    (h1 : ∀ y, r.hom.1 y = 0 ↔ ∃ z, ((evaluation i).app M).hom.1 z = y)
    (h2 : ∀ w, δ.hom.1 w = 0 ↔ ∃ y, r.hom.1 y = w)
    (h3 : ∀ w, ((evaluation i).app N).hom.1 (δ.hom.1 w) = 0)
    {x : T.obj} (hx : x ∈ T.obj.deg a) (hv : (e i : ZigzagAlgebra k m) • x = x) (h0 : x ≠ 0) :
    ∃ q : N.obj, q ∈ N.obj.deg (a - 2) ∧ (e i : ZigzagAlgebra k m) • q = q ∧ q ≠ 0 := by
  have hz0 : δ.hom.1 x ≠ 0 := fun h => by
    obtain ⟨y, hy⟩ := (h2 x).1 h
    obtain ⟨y', -, hy'v, hy'⟩ := exists_preimage_mem r.hom hy hx hv
    exact h0 (hy'.symm.trans (apply_eq_zero_of_idem h1 hy'v))
  have hzv : (e i : ZigzagAlgebra k m) • δ.hom.1 x = δ.hom.1 x := by rw [← map_smul, hv]
  have hzd := δ.hom.2 a x hx
  have hμ := h3 x
  generalize δ.hom.1 x = z at hz0 hzv hzd hμ
  have hqd := tensorCoord_mem (φ := loopCoord i) (loopCoord_eq_zero i) hzd
  have hz := eq_idem_add_loop z hzv
  generalize tensorCoord (idemCoord i) z = p at hz
  generalize tensorCoord (loopCoord i) z = q at hz hqd
  subst hz
  have hμ' := (evaluationMap_idem_add_loop p q).symm.trans hμ
  refine ⟨(q : N.obj), hqd, q.2, fun hq0 => hz0 ?_⟩
  rw [hq0, smul_zero, add_zero] at hμ'
  rw [show p = 0 from Subtype.ext hμ', show q = 0 from Subtype.ext hq0, tmul_zero, tmul_zero,
    add_zero]
  rfl

/-- A non-zero element of `e_i N` gives one of `e_i T`, two degrees higher. -/
theorem exists_of_loop_sequence
    (h3 : ∀ z, ((evaluation i).app N).hom.1 z = 0 → ∃ w, δ.hom.1 w = z)
    {y : N.obj} (hy : y ∈ N.obj.deg a) (hv : (e i : ZigzagAlgebra k m) • y = y) (h0 : y ≠ 0) :
    ∃ x : T.obj, x ∈ T.obj.deg (a + 2) ∧ (e i : ZigzagAlgebra k m) • x = x ∧ x ≠ 0 := by
  obtain ⟨z, hzd, hzv, hμ, hzy⟩ :=
    exists_kernel_loopCoord (⟨y, hv⟩ : idemPart i N.obj) hy
  obtain ⟨w, hw⟩ := h3 z hμ
  obtain ⟨w', hwd, hwv, hw'⟩ := exists_preimage_mem δ.hom hw hzd hzv
  refine ⟨w', hwd, hwv, fun h => h0 ?_⟩
  have hz : z = 0 := hw'.symm.trans ((congrArg δ.hom.1 h).trans (map_zero _))
  exact congrArg Subtype.val (hzy.symm.trans
    ((congrArg (tensorCoord (loopCoord i)) hz).trans (map_zero _)))

/-- For `v ≠ i` a non-zero element of `e_v T` comes from one of `e_v M` or gives one of `e_i N`,
one degree lower. -/
theorem exists_of_sequence_of_ne (hne : v ≠ i)
    (h2 : ∀ w, δ.hom.1 w = 0 ↔ ∃ y, r.hom.1 y = w)
    {x : T.obj} (hx : x ∈ T.obj.deg a) (hv : (e v : ZigzagAlgebra k m) • x = x) (h0 : x ≠ 0) :
    (∃ y : M.obj, y ∈ M.obj.deg a ∧ (e v : ZigzagAlgebra k m) • y = y ∧ y ≠ 0) ∨
      ∃ q : N.obj, q ∈ N.obj.deg (a - 1) ∧ (e i : ZigzagAlgebra k m) • q = q ∧ q ≠ 0 := by
  by_cases hd : δ.hom.1 x = 0
  · obtain ⟨y, hy⟩ := (h2 x).1 hd
    obtain ⟨y', hyd, hyv, hy'⟩ := exists_preimage_mem r.hom hy hx hv
    exact Or.inl ⟨y', hyd, hyv, fun h => h0 (by rw [← hy', h, map_zero])⟩
  · have hzv : (e v : ZigzagAlgebra k m) • δ.hom.1 x = δ.hom.1 x := by rw [← map_smul, hv]
    have hzd := δ.hom.2 a x hx
    generalize δ.hom.1 x = z at hd hzv hzd
    have hqd := tensorCoord_mem (φ := arrowCoord v i) (arrowCoord_eq_zero v i) hzd
    have hz := eq_arrow_tmul hne z hzv
    generalize tensorCoord (arrowCoord v i) z = q at hz hqd
    refine Or.inr ⟨(q : N.obj), hqd, q.2, fun h => hd ?_⟩
    rw [hz, show q = 0 from Subtype.ext h, tmul_zero]
    rfl

/-- For `v ≠ i` a non-zero element of `e_v M` that dies in `T` gives one of `e_i M`, one degree
lower. -/
theorem exists_arrow_of_apply_eq_zero (hne : v ≠ i)
    (h1 : ∀ y, r.hom.1 y = 0 ↔ ∃ z, ((evaluation i).app M).hom.1 z = y)
    {x : M.obj} (hx : x ∈ M.obj.deg a) (hv : (e v : ZigzagAlgebra k m) • x = x) (h0 : x ≠ 0)
    (hr : r.hom.1 x = 0) :
    ∃ q : M.obj, q ∈ M.obj.deg (a - 1) ∧ (e i : ZigzagAlgebra k m) • q = q ∧ q ≠ 0 := by
  obtain ⟨z, hz⟩ := (h1 x).1 hr
  obtain ⟨z', hzd, hzv, hz'⟩ := exists_preimage_mem ((evaluation i).app M).hom hz hx hv
  have hqd := tensorCoord_mem (φ := arrowCoord v i) (arrowCoord_eq_zero v i) hzd
  have hzq := eq_arrow_tmul hne z' hzv
  generalize tensorCoord (arrowCoord v i) z' = q at hzq hqd
  refine ⟨(q : M.obj), hqd, q.2, fun h => h0 ?_⟩
  rw [← hz', hzq, show q = 0 from Subtype.ext h, tmul_zero]
  exact map_zero _

/-- Two twists at neighbours: if `e_i` of the original object vanishes in degree `a - 1`, then
`e_v` of the result vanishes in degree `a`. -/
theorem eq_zero_of_sequence_sequence (hne : i ≠ v)
    (hadj : (v : ℕ) + 1 = i ∨ (i : ℕ) + 1 = v) {A B C : ModuleCat k m}
    {r' : A ⟶ M} {δ' : M ⟶ (projectiveTensor v).obj B}
    {r'' : B ⟶ N} {δ'' : N ⟶ (projectiveTensor v).obj C}
    (h1 : ∀ y, r.hom.1 y = 0 ↔ ∃ z, ((evaluation i).app M).hom.1 z = y)
    (h2 : ∀ w, δ.hom.1 w = 0 ↔ ∃ y, r.hom.1 y = w)
    (h3 : ∀ w, ((evaluation i).app N).hom.1 (δ.hom.1 w) = 0)
    (h1' : ∀ y, r'.hom.1 y = 0 ↔ ∃ z, ((evaluation v).app A).hom.1 z = y)
    (h2' : ∀ w, δ'.hom.1 w = 0 ↔ ∃ y, r'.hom.1 y = w)
    (h3' : ∀ z, ((evaluation v).app B).hom.1 z = 0 ↔ ∃ w, δ'.hom.1 w = z)
    (h2'' : ∀ w, δ''.hom.1 w = 0 ↔ ∃ y, r''.hom.1 y = w)
    (hno : ∀ t : B.obj, t ∈ B.obj.deg (a - 1) → (e i : ZigzagAlgebra k m) • t = t → t = 0)
    {x : T.obj} (hx : x ∈ T.obj.deg a) (hv : (e v : ZigzagAlgebra k m) • x = x) : x = 0 := by
  have hd : δ.hom.1 x = 0 := by
    have hzv : (e v : ZigzagAlgebra k m) • δ.hom.1 x = δ.hom.1 x := by rw [← map_smul, hv]
    have hzd := δ.hom.2 a x hx
    have hμ := h3 x
    generalize δ.hom.1 x = z at hzv hzd hμ ⊢
    have hyd := tensorCoord_mem (φ := arrowCoord v i) (arrowCoord_eq_zero v i) hzd
    have hz := eq_arrow_tmul hne.symm z hzv
    generalize tensorCoord (arrowCoord v i) z = y at hz hyd
    subst hz
    have hy := (evaluationMap_arrow v y).symm.trans hμ
    suffices y = 0 by
      rw [this, tmul_zero]
      rfl
    obtain ⟨y, hyv⟩ := y
    refine Subtype.ext (show y = 0 from ?_)
    change (e i : ZigzagAlgebra k m) • y = y at hyv
    have hdy : δ''.hom.1 y = 0 := by
      have hev : (e i : ZigzagAlgebra k m) • δ''.hom.1 y = δ''.hom.1 y := by
        rw [← map_smul, hyv]
      have h6 : (arrowVec v i : ZigzagAlgebra k m) • δ''.hom.1 y = 0 := by
        rw [← map_smul]
        exact (congrArg δ''.hom.1 hy).trans (map_zero _)
      generalize δ''.hom.1 y = z at hev h6
      have ht := eq_arrow_tmul hne z hev
      generalize tensorCoord (arrowCoord i v) z = t at ht
      subst ht
      have h5 := congrArg (tensorCoord (loopCoord v)) ((arrowVec_smul_tmul hadj t).symm.trans h6)
      rw [tensorCoord_tmul, show loopCoord v (loopVec (k := k) v) = 1 from Pi.single_eq_same v 1,
        one_smul] at h5
      rw [h5.trans (map_zero _), tmul_zero]
      rfl
    obtain ⟨t, ht⟩ := (h2'' y).1 hdy
    obtain ⟨t', htd, htv, ht'⟩ := exists_preimage_mem r''.hom ht hyd hyv
    rw [← ht', hno t' htd htv, map_zero]
  obtain ⟨y, hy⟩ := (h2 x).1 hd
  obtain ⟨y', hyd, hyv, hy'⟩ := exists_preimage_mem r.hom hy hx hv
  have hev : (e v : ZigzagAlgebra k m) • δ'.hom.1 y' = δ'.hom.1 y' := by rw [← map_smul, hyv]
  have hzd := δ'.hom.2 a y' hyd
  have hμ := (h3' (δ'.hom.1 y')).2 ⟨y', rfl⟩
  have htd := tensorCoord_mem (φ := loopCoord v) (loopCoord_eq_zero v) hzd
  have hz := eq_idem_add_loop (δ'.hom.1 y') hev
  generalize tensorCoord (idemCoord v) (δ'.hom.1 y') = p at hz
  generalize tensorCoord (loopCoord v) (δ'.hom.1 y') = t at hz htd
  have hu : (arrowVec i v : ZigzagAlgebra k m) • (t : B.obj) = 0 := by
    refine hno _ ?_ (by rw [smul_smul, e_mul_arrowVec])
    have := B.obj.smul_mem (arrowVec_mem_grading (k := k) i v) htd
    rwa [show 1 + (a - 2) = a - 1 by omega] at this
  rw [hz] at hμ
  have hμ' := (evaluationMap_idem_add_loop p t).symm.trans hμ
  have hp : p = 0 := Subtype.ext (by
    rw [← arrowVec_mul_arrowVec hadj, mul_smul, hu, smul_zero, add_zero] at hμ'
    exact hμ')
  obtain ⟨w, hw⟩ := (h3' (arrowIdealVec i v ⊗ₜ[k] t)).1 hu
  have hzd' : arrowIdealVec i v ⊗ₜ[k] t ∈
      HomogeneousModuleCat.tensorPart (projectiveDeg v) (idemDeg v B.obj) (a - 1) := by
    rw [show a - 1 = 1 + (a - 2) by omega]
    exact HomogeneousModuleCat.tmul_mem_tensorPart (P := projectiveDeg v)
      (arrowVec_mem_grading i v) htd
  obtain ⟨w', hwd, hwv, hw'⟩ :=
    exists_preimage_mem δ'.hom hw hzd' (e_smul_arrow_tmul i t)
  have hdiff : δ'.hom.1 (y' - (arrowVec v i : ZigzagAlgebra k m) • w') = 0 := by
    rw [map_sub, map_smul, hw', sub_eq_zero, hz, hp, tmul_zero, zero_add]
    exact (arrowVec_smul_tmul hadj t).symm
  obtain ⟨c, hc⟩ := (h2' _).1 hdiff
  have hdd : y' - (arrowVec v i : ZigzagAlgebra k m) • w' ∈ M.obj.deg a := sub_mem hyd (by
    have := M.obj.smul_mem (arrowVec_mem_grading (k := k) v i) hwd
    rwa [add_sub_cancel] at this)
  obtain ⟨c', -, hcv, hc'⟩ := exists_preimage_mem r'.hom hc hdd (by
    rw [smul_sub, hyv, smul_smul, e_mul_arrowVec])
  have hy'' : y' = (arrowVec v i : ZigzagAlgebra k m) • w' :=
    sub_eq_zero.1 (hc'.symm.trans (apply_eq_zero_of_idem h1' hcv))
  rw [← hy']
  exact (h1 y').2 ⟨arrowIdealVec v i ⊗ₜ[k] (⟨w', hwv⟩ : idemPart i M.obj), hy''.symm⟩

end ZigzagAlgebra
