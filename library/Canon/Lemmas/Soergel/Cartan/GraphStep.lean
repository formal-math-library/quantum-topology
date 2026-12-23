import Canon.Lemmas.Soergel.Cartan.GraphSplit

/-!
# Tensoring a complex of graph bimodules with the Rouquier complex of a simple reflection

For a diagram of sets of graphs and a simple reflection `s`, suppose that every set `I` splits
into `J = I ∪ s I` and a stable part `I'` of `I`, compatibly with the differential. Then
`F_s ⊗` the complex is an extension of the complex on the `I'` by the complex on the `J` and the
`I`. When the former is contractible the latter is homotopy equivalent to `F_s ⊗` the complex.

* `Soergel.GraphBimodule.StepData`: the splittings; `upper`, `lower`: the two diagrams.
* `Soergel.GraphBimodule.StepData.htpyEquiv_tensor`: the homotopy equivalence.
-/

open TensorProduct MvPolynomial

noncomputable section

namespace Soergel.GraphBimodule

section

variable {k : Type} [CommRing k] {n : ℕ}

theorem lsum_map {V V' M : Type*} [AddCommGroup M] [Module k M] (e : V → V') (c : k)
    (l : List (k × V)) (x : V' → M) :
    lsum (l.map fun p => (c * p.1, e p.2)) x = c • lsum l fun u => x (e u) := by
  induction l with
  | nil => simp
  | cons p l ih => simp [ih, mul_smul]

theorem lsum_sub {V M : Type*} [AddCommGroup M] [Module k M] (l : List (k × V)) (x y : V → M) :
    lsum l (fun u => x u - y u) = lsum l x - lsum l y := by
  induction l with
  | nil => simp
  | cons p l ih => simp [ih, smul_sub]; abel

theorem mul_mem_tensorPiece {a b : ℤ}
    {s t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k}
    (hs : s ∈ Internal.tensorPiece (polyPiece k n) (polyPiece k n) a)
    (ht : t ∈ Internal.tensorPiece (polyPiece k n) (polyPiece k n) b) :
    s * t ∈ Internal.tensorPiece (polyPiece k n) (polyPiece k n) (a + b) := by
  induction hs using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨p, f, g, hf, hg, rfl⟩ := hs
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨q, f', g', hf', hg', rfl⟩ := ht
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      refine Submodule.subset_span ⟨p + q, _, _, mul_mem_polyPiece k n p q f f' hf hf', ?_, rfl⟩
      rw [show a + b - (p + q) = a - p + (b - q) by ring]
      exact mul_mem_polyPiece k n _ _ g g' hg hg'
    | zero => rw [mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

namespace Shape

variable (S : Shape k n)

theorem singleEval_eq_zero {v : S.V} {t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k}
    (h : graphEval (S.set v) t = 0) : S.singleEval v t = 0 := by
  have e : (graphEval (S.set v)).rangeRestrict t = 0 := Subtype.ext h
  exact (congrArg (S.single v) e).trans (map_zero _)

theorem singleEval_of_notMem_support {v : S.V} (hv : v ∉ S.support)
    (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) : S.singleEval v t = 0 :=
  S.singleEval_eq_zero (graphEval_eq_zero_iff.mpr fun w hw => by
    rw [S.set_eq_empty v hv] at hw
    exact absurd hw (Set.notMem_empty w))

theorem singleEval_mem_piece {v : S.V} {a : ℤ}
    {t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k}
    (ht : t ∈ Internal.tensorPiece (polyPiece k n) (polyPiece k n) (a + S.shift)) :
    S.singleEval v t ∈ S.piece a (S.deg v) :=
  S.single_mem_piece v (graphEval_mem_homPiece _ ht)

end Shape

namespace Diagram

variable (D : Diagram k n)

/-- The element of the complex with the values of an element of `R ⊗ R` at `v`. -/
def gen (v : D.V) :
    MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k →ₗ[k] D.complex.carrier :=
  D.singleEval v

/-- The values of an element of the complex. -/
def values : D.complex.carrier →ₗ[k] (D.V → degreeEnd k n → MvPolynomial (Fin n) k) :=
  D.families.subtype

theorem values_gen_same {v : D.V} {w : degreeEnd k n} (hw : w ∈ D.set v)
    (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    D.values (D.gen v t) v w = evalAt w t :=
  D.singleEval_apply_same hw t

theorem values_gen_of_ne {u v : D.V} (h : u ≠ v)
    (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) (w : degreeEnd k n) :
    D.values (D.gen v t) u w = 0 :=
  D.singleEval_apply_of_ne h t w

theorem values_eq_zero {v : D.V} {w : degreeEnd k n} (hw : w ∉ D.set v) (x : D.complex.carrier) :
    D.values x v w = 0 :=
  Shape.apply_eq_zero_of_notMem _ hw

theorem complex_ext {x y : D.complex.carrier}
    (h : ∀ v, ∀ w ∈ D.set v, D.values x v w = D.values y v w) : x = y :=
  Shape.families_ext h

theorem complex_induction {motive : D.complex.carrier → Prop}
    (gen : ∀ v t, motive (D.gen v t)) (add : ∀ x y, motive x → motive y → motive (x + y))
    (zero : motive 0) (x : D.complex.carrier) : motive x :=
  D.families_induction gen add zero x

theorem complex_piece_le {a b : ℤ} {N : Submodule k D.complex.carrier}
    (h : ∀ v, D.deg v = b → ∀ t ∈ Internal.tensorPiece (polyPiece k n) (polyPiece k n)
      (a + D.shift), D.gen v t ∈ N) : D.complex.piece a b ≤ N :=
  Shape.piece_le D.toShape h

theorem gen_mem_piece {v : D.V} {a : ℤ} {t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k}
    (ht : t ∈ Internal.tensorPiece (polyPiece k n) (polyPiece k n) (a + D.shift)) :
    D.gen v t ∈ D.complex.piece a (D.deg v) :=
  D.singleEval_mem_piece ht

theorem gen_eq_zero {v : D.V} {t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k}
    (h : graphEval (D.set v) t = 0) : D.gen v t = 0 :=
  D.singleEval_eq_zero h

theorem complex_xl_gen (p : Fin n) (v : D.V)
    (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    D.complex.xl p (D.gen v t) = D.gen v ((X p ⊗ₜ[k] 1) * t) :=
  D.mulEval_singleEval v _ t

theorem complex_xr_gen (p : Fin n) (v : D.V)
    (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    D.complex.xr p (D.gen v t) = D.gen v ((1 ⊗ₜ[k] X p) * t) :=
  D.mulEval_singleEval v _ t

end Diagram

open Classical in
/-- The coefficient of `v` in a list of pairs `(c, u)`. -/
def listCoeff {V : Type*} (l : List (k × V)) (v : V) : k :=
  lsum l fun u => if u = v then 1 else 0

theorem listCoeff_map {V V' : Type*} {e : V → V'} (he : Function.Injective e) (c : k)
    (l : List (k × V)) (v : V) :
    listCoeff (l.map fun p => (c * p.1, e p.2)) (e v) = c * listCoeff l v := by
  classical
  rw [listCoeff, lsum_map, smul_eq_mul, listCoeff]
  congr 1
  exact lsum_congr fun p _ => by simp [he.eq_iff]

theorem listCoeff_map_of_notMem {V V' : Type*} {e : V → V'} {v : V'} (hv : ∀ u, e u ≠ v) (c : k)
    (l : List (k × V)) : listCoeff (l.map fun p => (c * p.1, e p.2)) v = 0 := by
  classical
  rw [listCoeff, lsum_map]
  simp only [hv, if_false]
  induction l with
  | nil => simp
  | cons p l ih => simpa using ih

open Classical in
theorem listCoeff_cons {V : Type*} (p : k × V) (l : List (k × V)) (v : V) :
    listCoeff (p :: l) v = (if p.2 = v then p.1 else 0) + listCoeff l v := by
  simp [listCoeff]

/-- The differential on the generators. -/
theorem Diagram.d_gen (D : Diagram k n) (v : D.V)
    (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    D.complex.d (D.gen v t) = ∑ u ∈ D.support, listCoeff (D.src u) v • D.gen u t := by
  change Shape.listMap D.toShape D.toShape D.src D.isSource.subset (D.singleEval v t) =
    ((∑ u ∈ D.support, listCoeff (D.src u) v • D.singleEval u t) : D.families)
  classical
  refine Shape.families_ext fun u w hw => ?_
  have hu : u ∈ D.support := by
    by_contra hu
    rw [D.set_eq_empty u hu] at hw
    exact hw
  have hR : (∑ x ∈ D.support, listCoeff (D.src x) v • D.singleEval x t).1 u w =
      listCoeff (D.src u) v • evalAt w t := by
    rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single u
      (fun x _ hx => by simp [D.singleEval_apply_of_ne (Ne.symm hx)])
      (fun h => absurd hu h)]
    simp [D.singleEval_apply_same hw]
  refine (Shape.listMap_apply D.isSource.subset _ hw).trans (Eq.trans ?_ hR.symm)
  rw [listCoeff, ← lsum_smul_const]
  refine lsum_congr fun p hp => ?_
  by_cases h : p.2 = v
  · subst h
    rw [if_pos rfl, one_smul]
    exact D.singleEval_apply_same (D.isSource.subset u p hp hw) t
  · rw [if_neg h, zero_smul]
    exact D.singleEval_apply_of_ne h t w

end

open BimoduleComplex

variable {k : Type} [Field k] [CharZero k] {n : ℕ} (C : QuantumGroup.CartanDatum (Fin n))
  (i : Fin n)

/-- Splittings of the sets of a diagram for a simple reflection, the stable parts compatible with
the differential. -/
structure StepData (D : Diagram k n) where
  /-- The union of a set with its reflection. -/
  union : D.V → Set (degreeEnd k n)
  /-- The stable part of a set. -/
  inter : D.V → Set (degreeEnd k n)
  isSplit : ∀ v, IsSplit (simpleEnd k C i) (X i) (D.set v) (union v) (inter v)
  inter_mono : ∀ v, ∀ p ∈ D.src v, inter v ⊆ inter p.2

namespace StepData

variable {C i} {D : Diagram k n} (S : StepData C i D)

/-- The element `τ` of a splitting. -/
def twist (v : D.V) : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k :=
  (S.isSplit v).exists_twist.choose

omit [CharZero k] in
theorem twist_mem (v : D.V) : S.twist v ∈ fixedTensors (simpleEnd k C i) :=
  (S.isSplit v).exists_twist.choose_spec.1

omit [CharZero k] in
theorem twist_mem_piece (v : D.V) :
    S.twist v ∈ Internal.tensorPiece (polyPiece k n) (polyPiece k n) 2 :=
  (S.isSplit v).exists_twist.choose_spec.2.1

/-- The element `α ⊗ 1 + τ`, vanishing on a set outside its stable part. -/
def phi (v : D.V) : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k :=
  X i ⊗ₜ[k] 1 + S.twist v

omit [CharZero k] in
theorem evalAt_phi (v : D.V) (w : degreeEnd k n) :
    evalAt w (S.phi v) = X i + evalAt w (S.twist v) := by
  simp [phi]

omit [CharZero k] in
theorem evalAt_phi_eq_zero {v : D.V} {w : degreeEnd k n} (hw : w ∈ D.set v)
    (hw' : w ∉ S.inter v) : evalAt w (S.phi v) = 0 := by
  rw [evalAt_phi]
  exact (S.isSplit v).exists_twist.choose_spec.2.2 w hw hw'

omit [CharZero k] in
theorem phi_mem_piece (v : D.V) :
    S.phi v ∈ Internal.tensorPiece (polyPiece k n) (polyPiece k n) 2 :=
  add_mem (Submodule.subset_span ⟨2, X i, 1, X_mem_polyPiece k n i, by
    rw [sub_self]; exact one_mem_polyPiece k n, rfl⟩) (S.twist_mem_piece v)

omit [CharZero k] in
theorem rootReflection_evalAt_phi (v : D.V) (w : degreeEnd k n) :
    rootReflection k (C.rootRealization k) i (evalAt w (S.phi v)) =
      evalAt (simpleEnd k C i * w) (S.phi v) - 2 * X i := by
  rw [evalAt_phi, evalAt_phi, map_add, rootReflection_X_self,
    evalAt_mul_of_mem_fixedTensors _ _ (S.twist_mem v)]
  change -X i + rootReflection k (C.rootRealization k) i _ = X i + rootReflection k
      (C.rootRealization k) i _ - 2 * X i
  ring

omit [CharZero k] in
theorem nonempty_of_union {v : D.V} (h : (S.union v).Nonempty) : (D.set v).Nonempty := by
  obtain ⟨w, hw⟩ := h
  exact ((S.isSplit v).union_cover w hw).elim (fun h => ⟨w, h⟩) fun h => ⟨_, h⟩

theorem union_mono {v : D.V} {p : k × D.V} (hp : p ∈ D.src v) :
    S.union v ⊆ S.union p.2 := by
  intro w hw
  rcases (S.isSplit v).union_cover w hw with h | h
  · exact (S.isSplit p.2).subset_union (D.isSource.subset v p hp h)
  · have h' := (S.isSplit p.2).union_stable _
      ((S.isSplit p.2).subset_union (D.isSource.subset v p hp h))
    rwa [(isReflection_simpleEnd C i).mul_mul_self] at h'

/-- The diagram of the unions and the original sets. -/
def upper : Diagram k n where
  V := D.V ⊕ D.V
  support := D.support.disjSum D.support
  set := Sum.elim S.union D.set
  set_eq_empty v hv := by
    rcases v with v | v
    · refine Set.not_nonempty_iff_eq_empty.mp fun h => ?_
      rw [Finset.inl_mem_disjSum] at hv
      exact (S.nonempty_of_union h).ne_empty (D.set_eq_empty v hv)
    · rw [Finset.inr_mem_disjSum] at hv
      exact D.set_eq_empty v hv
  deg := Sum.elim D.deg fun v => D.deg v + 1
  shift := D.shift + 1
  src := Sum.elim (fun v => (D.src v).map fun p => (1 * p.1, Sum.inl p.2))
    fun v => (1, Sum.inl v) :: (D.src v).map fun p => (-1 * p.1, Sum.inr p.2)
  isSource :=
    { shift_eq := rfl
      subset := fun v => by
        rcases v with v | v
        · intro p hp
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          exact S.union_mono hq
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact (S.isSplit v).subset_union
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
            exact D.isSource.subset v q hq
      deg_eq := fun v => by
        rcases v with v | v
        · intro p hp h
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          exact D.isSource.deg_eq v q hq (S.nonempty_of_union h)
        · intro p hp h
          rcases List.mem_cons.mp hp with rfl | hp
          · rfl
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
            exact congrArg (· + 1) (D.isSource.deg_eq v q hq h) }
  src_sq v hv y := by
    rcases v with v | v
    · simp only [Sum.elim_inl, lsum_map, one_smul]
      exact D.src_sq v (S.nonempty_of_union hv) _
    · simp only [Sum.elim_inr, Sum.elim_inl, lsum_cons, lsum_map, one_smul, neg_one_smul,
        ← sub_eq_add_neg, lsum_sub]
      rw [D.src_sq v hv, sub_zero, sub_self]

/-- The diagram of the stable parts. -/
def lower : Diagram k n where
  V := D.V
  support := D.support
  set := S.inter
  set_eq_empty v hv :=
    Set.subset_eq_empty (S.isSplit v).inter_subset (D.set_eq_empty v hv)
  deg := D.deg
  shift := D.shift - 1
  src := D.src
  isSource :=
    { shift_eq := rfl
      subset := S.inter_mono
      deg_eq := fun v p hp h => D.isSource.deg_eq v p hp (h.mono (S.isSplit v).inter_subset) }
  src_sq v hv := D.src_sq v (hv.mono (S.isSplit v).inter_subset)

variable (C i) in
/-- `(1 ⊗ 1) ⊗ φ t₀ + (α ⊗ 1) ⊗ φ t₁` at `v`, for `t = t₀ + α t₁`. -/
def toPair (φ : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) (v : D.V) :
    MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k →ₗ[k] (CFp C i D.complex).carrier :=
  CFp.lift C i (D.gen v ∘ₗ LinearMap.mulLeft k φ ∘ₗ evenTensor C i)
    (D.gen v ∘ₗ LinearMap.mulLeft k φ ∘ₗ oddTensor C i) 0

variable (C i) in
/-- The last component at `v`. -/
def toLast (v : D.V) :
    MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k →ₗ[k] (CFp C i D.complex).carrier :=
  CFp.lift C i 0 0 (D.gen v)

omit [CharZero k] in
@[simp]
theorem p0_toPair (φ : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) (v : D.V) (t) :
    CFp.p0 C i (toPair C i φ v t) = D.gen v (φ * evenTensor C i t) :=
  rfl

omit [CharZero k] in
@[simp]
theorem p1_toPair (φ : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) (v : D.V) (t) :
    CFp.p1 C i (toPair C i φ v t) = D.gen v (φ * oddTensor C i t) :=
  rfl

omit [CharZero k] in
@[simp]
theorem p2_toPair (φ : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) (v : D.V) (t) :
    CFp.p2 C i (toPair C i φ v t) = (0 : D.complex.carrier) :=
  rfl

omit [CharZero k] in
@[simp]
theorem p0_toLast (v : D.V) (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    CFp.p0 C i (toLast C i v t) = (0 : D.complex.carrier) :=
  rfl

omit [CharZero k] in
@[simp]
theorem p1_toLast (v : D.V) (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    CFp.p1 C i (toLast C i v t) = (0 : D.complex.carrier) :=
  rfl

omit [CharZero k] in
@[simp]
theorem p2_toLast (v : D.V) (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    CFp.p2 C i (toLast C i v t) = D.gen v t :=
  rfl

theorem toPair_xl (φ : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) (v : D.V) (p : Fin n)
    (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    toPair C i φ v ((X p ⊗ₜ[k] 1) * t) = (CFp C i D.complex).xl p (toPair C i φ v t) := by
  refine CFp.ext C i ?_ ?_ ?_
  · simp only [CFp.p0_xl, p0_toPair, p1_toPair, Diagram.complex_xl_gen, evenTensor_X_mul,
      ← map_neg, ← map_add, ← map_smul]
    refine congrArg (D.gen v) ?_
    rw [show (X i * X i : MvPolynomial (Fin n) k) ⊗ₜ[k] (1 : MvPolynomial (Fin n) k) =
      (X i ⊗ₜ[k] 1) * (X i ⊗ₜ[k] 1) by simp, TensorProduct.sub_tmul, ← TensorProduct.smul_tmul']
    simp only [mul_add, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_neg,
      mul_left_comm φ, mul_assoc]
    abel
  · simp only [CFp.p1_xl, p0_toPair, p1_toPair, Diagram.complex_xl_gen, oddTensor_X_mul,
      ← map_sub, ← map_add, ← map_smul (D.gen v)]
    refine congrArg (D.gen v) ?_
    rw [TensorProduct.sub_tmul, ← TensorProduct.smul_tmul']
    simp only [mul_add, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub,
      mul_left_comm φ]
    abel
  · simp [CFp.p2_xl]

theorem toPair_xr (φ : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) (v : D.V) (p : Fin n)
    (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    toPair C i φ v ((1 ⊗ₜ[k] X p) * t) = (CFp C i D.complex).xr p (toPair C i φ v t) := by
  have h : (1 : MvPolynomial (Fin n) k) ⊗ₜ[k] X p ∈ fixedTensors (simpleEnd k C i) :=
    tmul_mem_fixedTensors (map_one _) _
  refine CFp.ext C i ?_ ?_ ?_
  · rw [CFp.p0_xr, p0_toPair, p0_toPair, Diagram.complex_xr_gen, evenTensor_fixed_mul C i h,
      mul_left_comm]
  · rw [CFp.p1_xr, p1_toPair, p1_toPair, Diagram.complex_xr_gen, oddTensor_fixed_mul C i h,
      mul_left_comm]
  · simp [CFp.p2_xr]

omit [CharZero k] in
theorem toLast_xl (v : D.V) (p : Fin n)
    (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    toLast C i v ((X p ⊗ₜ[k] 1) * t) = (CFp C i D.complex).xl p (toLast C i v t) := by
  refine CFp.ext C i ?_ ?_ ?_
  · simp [CFp.p0_xl]
  · simp [CFp.p1_xl]
  · rw [CFp.p2_xl, p2_toLast, p2_toLast, Diagram.complex_xl_gen]

omit [CharZero k] in
theorem toLast_xr (v : D.V) (p : Fin n)
    (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    toLast C i v ((1 ⊗ₜ[k] X p) * t) = (CFp C i D.complex).xr p (toLast C i v t) := by
  refine CFp.ext C i ?_ ?_ ?_
  · simp [CFp.p0_xr]
  · simp [CFp.p1_xr]
  · rw [CFp.p2_xr, p2_toLast, p2_toLast, Diagram.complex_xr_gen]

/-- The inclusion of the complex on the unions and the original sets. -/
def incl : S.upper.complex.carrier →ₗ[k] (CFp C i D.complex).carrier :=
  S.upper.assemble fun v => match v with
    | Sum.inl v => graphLift (S.union v) (toPair C i 1 v) fun t ht => by
        have h := (isReflection_simpleEnd C i).eq_zero_of_stable (S.isSplit v).union_stable
          (evenTensor_mem C i t) (oddTensor_mem C i t)
          (by rwa [evenTensor_add_root_mul])
        have h' : ∀ s, graphEval (S.union v) s = 0 → D.gen v (1 * s) = 0 := fun s hs => by
          rw [one_mul]
          exact D.gen_eq_zero (graphEval_eq_zero_iff.mpr fun w hw =>
            graphEval_eq_zero_iff.mp hs w ((S.isSplit v).subset_union hw))
        exact CFp.ext C i (h' _ h.1) (h' _ h.2) rfl
    | Sum.inr v => graphLift (D.set v) (toLast C i v) fun t ht =>
        CFp.ext C i rfl rfl (D.gen_eq_zero ht)

/-- The lift of the complex on the stable parts. -/
def sect : S.lower.complex.carrier →ₗ[k] (CFp C i D.complex).carrier :=
  S.lower.assemble fun v => graphLift (S.inter v) (toPair C i (S.phi v) v) fun t ht => by
    have h := (isReflection_simpleEnd C i).eq_zero_of_stable (S.isSplit v).inter_stable
      (evenTensor_mem C i t) (oddTensor_mem C i t) (by rwa [evenTensor_add_root_mul])
    have h' : ∀ s, graphEval (S.inter v) s = 0 → D.gen v (S.phi v * s) = 0 := fun s hs =>
      D.gen_eq_zero (graphEval_eq_zero_iff.mpr fun w hw => by
        rw [map_mul]
        by_cases hw' : w ∈ S.inter v
        · rw [graphEval_eq_zero_iff.mp hs w hw', mul_zero]
        · rw [S.evalAt_phi_eq_zero hw hw', zero_mul])
    exact CFp.ext C i (h' _ h.1) (h' _ h.2) rfl

@[simp]
theorem incl_inl (v : D.V) (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    S.incl (S.upper.gen (Sum.inl v) t) = toPair C i 1 v t :=
  (S.upper.assemble_singleEval _ _ t).trans (graphLift_apply _ _ _ t)

@[simp]
theorem incl_inr (v : D.V) (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    S.incl (S.upper.gen (Sum.inr v) t) = toLast C i v t :=
  (S.upper.assemble_singleEval _ _ t).trans (graphLift_apply _ _ _ t)

@[simp]
theorem sect_singleEval (v : D.V) (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    S.sect (S.lower.gen v t) = toPair C i (S.phi v) v t :=
  (S.lower.assemble_singleEval _ _ t).trans (graphLift_apply _ _ _ t)

theorem isBimodHom_incl : IsBimodHom S.upper.complex (CFp C i D.complex) 0 0 S.incl where
  xl p x := by
    refine S.upper.complex_induction (motive := fun x =>
      S.incl (S.upper.complex.xl p x) = (CFp C i D.complex).xl p (S.incl x))
          (fun (v : D.V ⊕ D.V) t => ?_)
      (fun x y hx hy => by rw [map_add, map_add, hx, hy, map_add, map_add]) (by simp) x
    refine (congrArg S.incl (S.upper.complex_xl_gen p v t)).trans ?_
    rcases v with v | v
    · rw [incl_inl, incl_inl, toPair_xl]
    · rw [incl_inr, incl_inr, toLast_xl]
  xr p x := by
    refine S.upper.complex_induction (motive := fun x =>
      S.incl (S.upper.complex.xr p x) = (CFp C i D.complex).xr p (S.incl x))
          (fun (v : D.V ⊕ D.V) t => ?_)
      (fun x y hx hy => by rw [map_add, map_add, hx, hy, map_add, map_add]) (by simp) x
    refine (congrArg S.incl (S.upper.complex_xr_gen p v t)).trans ?_
    rcases v with v | v
    · rw [incl_inl, incl_inl, toPair_xr]
    · rw [incl_inr, incl_inr, toLast_xr]
  mem a b x hx := by
    rw [add_zero, add_zero]
    refine Diagram.complex_piece_le S.upper (N := ((CFp C i D.complex).piece a b).comap S.incl)
      (fun (v : D.V ⊕ D.V) hv t ht => ?_) hx
    rw [Submodule.mem_comap]
    change t ∈ Internal.tensorPiece (polyPiece k n) (polyPiece k n) (a + (D.shift + 1)) at ht
    rcases v with v | v
    · change D.deg v = b at hv
      subst hv
      rw [incl_inl, CFp.mem_piece_iff, p0_toPair, p1_toPair, p2_toPair, one_mul, one_mul]
      refine ⟨D.gen_mem_piece ?_, D.gen_mem_piece ?_, zero_mem _⟩
      · rw [add_right_comm, add_assoc a]
        exact evenTensor_mem_tensorPiece C i ht
      · rw [show a - 1 + D.shift = a + (D.shift + 1) - 2 by ring]
        exact oddTensor_mem_tensorPiece C i ht
    · change D.deg v + 1 = b at hv
      subst hv
      rw [incl_inr, CFp.mem_piece_iff, p0_toLast, p1_toLast, p2_toLast, add_sub_cancel_right]
      refine ⟨zero_mem _, zero_mem _, D.gen_mem_piece ?_⟩
      rwa [show a - -1 + D.shift = a + (D.shift + 1) by ring]

theorem isBimodHom_sect : IsBimodHom S.lower.complex (CFp C i D.complex) 0 0 S.sect where
  xl p x := by
    refine S.lower.complex_induction (motive := fun x =>
      S.sect (S.lower.complex.xl p x) = (CFp C i D.complex).xl p (S.sect x)) (fun (v : D.V) t => ?_)
      (fun x y hx hy => by rw [map_add, map_add, hx, hy, map_add, map_add]) (by simp) x
    refine (congrArg S.sect (S.lower.complex_xl_gen p v t)).trans ?_
    rw [sect_singleEval, sect_singleEval, toPair_xl]
  xr p x := by
    refine S.lower.complex_induction (motive := fun x =>
      S.sect (S.lower.complex.xr p x) = (CFp C i D.complex).xr p (S.sect x)) (fun (v : D.V) t => ?_)
      (fun x y hx hy => by rw [map_add, map_add, hx, hy, map_add, map_add]) (by simp) x
    refine (congrArg S.sect (S.lower.complex_xr_gen p v t)).trans ?_
    rw [sect_singleEval, sect_singleEval, toPair_xr]
  mem a b x hx := by
    rw [add_zero, add_zero]
    refine Diagram.complex_piece_le S.lower (N := ((CFp C i D.complex).piece a b).comap S.sect)
      (fun (v : D.V) hv t ht => ?_) hx
    change D.deg v = b at hv
    change t ∈ Internal.tensorPiece (polyPiece k n) (polyPiece k n) (a + (D.shift - 1)) at ht
    subst hv
    rw [Submodule.mem_comap, sect_singleEval, CFp.mem_piece_iff, p0_toPair, p1_toPair, p2_toPair]
    refine ⟨D.gen_mem_piece ?_, D.gen_mem_piece ?_, zero_mem _⟩
    · rw [show a + 1 + D.shift = 2 + (a + (D.shift - 1)) by ring]
      exact mul_mem_tensorPiece (S.phi_mem_piece v) (evenTensor_mem_tensorPiece C i ht)
    · rw [show a - 1 + D.shift = 2 + (a + (D.shift - 1) - 2) by ring]
      exact mul_mem_tensorPiece (S.phi_mem_piece v) (oddTensor_mem_tensorPiece C i ht)

theorem upper_d_inl (v : D.V) (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    S.upper.complex.d (S.upper.gen (Sum.inl v) t) =
      (∑ u ∈ D.support, listCoeff (D.src u) v • S.upper.gen (Sum.inl u) t) +
        S.upper.gen (Sum.inr v) t := by
  classical
  refine (S.upper.d_gen _ t).trans ?_
  change ∑ u ∈ D.support.disjSum D.support, _ = _
  rw [Finset.sum_disjSum]
  congr 1
  · refine Finset.sum_congr rfl fun u _ => congrArg (· • _) ?_
    exact (listCoeff_map Sum.inl_injective 1 (D.src u) v).trans (one_mul _)
  · have h : ∀ u, listCoeff (S.upper.src (Sum.inr u)) (Sum.inl v) =
        if u = v then (1 : k) else 0 := fun u => by
      change listCoeff ((1, Sum.inl u) :: (D.src u).map fun p => (-1 * p.1, Sum.inr p.2))
        (Sum.inl v) = _
      rw [listCoeff_cons, listCoeff_map_of_notMem (e := Sum.inr) (fun _ => Sum.inr_ne_inl),
          add_zero]
      simp
    by_cases hv : v ∈ D.support
    · rw [Finset.sum_eq_single_of_mem v hv fun u _ hu => by rw [h, if_neg hu, zero_smul]]
      rw [h, if_pos rfl, one_smul]
    · have hv' : Sum.inr v ∉ D.support.disjSum D.support := by rwa [Finset.inr_mem_disjSum]
      have e : S.upper.gen (Sum.inr v) t = 0 := S.upper.singleEval_of_notMem_support hv' t
      refine Eq.trans ?_ e.symm
      refine Finset.sum_eq_zero fun u hu => ?_
      have huv : u ≠ v := fun e' => hv (e' ▸ hu)
      rw [h, if_neg huv, zero_smul]

theorem upper_d_inr (v : D.V) (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    S.upper.complex.d (S.upper.gen (Sum.inr v) t) =
      -∑ u ∈ D.support, listCoeff (D.src u) v • S.upper.gen (Sum.inr u) t := by
  classical
  refine (S.upper.d_gen _ t).trans ?_
  change ∑ u ∈ D.support.disjSum D.support, _ = _
  rw [Finset.sum_disjSum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_eq_zero (s := D.support), zero_add]
  · refine Finset.sum_congr rfl fun u _ => ?_
    change listCoeff ((1, Sum.inl u) :: (D.src u).map fun p => (-1 * p.1, Sum.inr p.2))
      (Sum.inr v) • _ = _
    rw [listCoeff_cons, listCoeff_map Sum.inr_injective, if_neg Sum.inl_ne_inr, zero_add,
      neg_one_mul, neg_smul]
  · intro u _
    change listCoeff ((D.src u).map fun p => (1 * p.1, Sum.inl p.2)) (Sum.inr v) • _ = _
    rw [listCoeff_map_of_notMem (e := Sum.inl) (fun _ => Sum.inl_ne_inr), zero_smul]

theorem incl_d (x : S.upper.complex.carrier) :
    S.incl (S.upper.complex.d x) = (CFp C i D.complex).d (S.incl x) := by
  refine S.upper.complex_induction (motive := fun x =>
    S.incl (S.upper.complex.d x) = (CFp C i D.complex).d (S.incl x)) (fun (v : D.V ⊕ D.V) t => ?_)
    (fun x y hx hy => by rw [map_add, map_add, hx, hy, map_add, map_add]) (by simp) x
  rcases v with v | v
  · rw [upper_d_inl, map_add, map_sum, incl_inl, incl_inr]
    simp only [map_smul, incl_inl]
    refine CFp.ext C i ?_ ?_ ?_
    · simp [CFp.p0_d, D.d_gen, map_sum]
    · simp [CFp.p1_d, D.d_gen, map_sum]
    · simp only [CFp.p2_d, map_add, map_sum, map_smul, p0_toPair, p1_toPair, p2_toPair,
        p2_toLast, one_mul, Diagram.complex_xl_gen, map_zero, smul_zero, Finset.sum_const_zero,
        zero_add, sub_zero]
      rw [← map_add, evenTensor_add_root_mul]
  · rw [upper_d_inr, map_neg, map_sum, incl_inr]
    simp only [map_smul, incl_inr]
    refine CFp.ext C i ?_ ?_ ?_
    · simp [CFp.p0_d, map_sum]
    · simp [CFp.p1_d, map_sum]
    · simp [CFp.p2_d, D.d_gen, map_sum]

theorem sect_d (z : S.lower.complex.carrier) : ∃ c, (CFp C i D.complex).d (S.sect z) =
    S.sect (S.lower.complex.d z) + S.incl c := by
  refine S.lower.complex_induction (motive := fun z => ∃ c, (CFp C i D.complex).d (S.sect z) =
    S.sect (S.lower.complex.d z) + S.incl c) (fun (v : D.V) t => ?_) ?_ ⟨0, by simp⟩ z
  · have hd : S.lower.complex.d (S.lower.gen v t) =
        ∑ u ∈ D.support, listCoeff (D.src u) v • S.lower.gen u t :=
      Diagram.d_gen S.lower v t
    refine ⟨S.upper.gen (Sum.inr v) (S.phi v * t) + ∑ u ∈ D.support,
      listCoeff (D.src u) v • S.upper.gen (Sum.inl u)
        ((S.twist v - S.twist u) * t), ?_⟩
    rw [hd, map_sum, map_add, map_sum, incl_inr, sect_singleEval]
    simp only [map_smul, sect_singleEval, incl_inl]
    have hτ : ∀ u, S.twist v - S.twist u ∈ fixedTensors (simpleEnd k C i) := fun u =>
      sub_mem (S.twist_mem v) (S.twist_mem u)
    refine CFp.ext C i ?_ ?_ ?_
    · simp only [CFp.p0_d, map_add, map_sum, map_smul, p0_toPair, p0_toLast, zero_add, one_mul,
        D.d_gen, evenTensor_fixed_mul C i (hτ _), ← Finset.sum_add_distrib, ← smul_add]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← map_add, phi, phi]
      congr 2
      ring
    · simp only [CFp.p1_d, map_add, map_sum, map_smul, p1_toPair, p1_toLast, zero_add, one_mul,
        D.d_gen, oddTensor_fixed_mul C i (hτ _), ← Finset.sum_add_distrib, ← smul_add]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← map_add, phi, phi]
      congr 2
      ring
    · simp only [CFp.p2_d, map_add, map_sum, map_smul, p0_toPair, p1_toPair, p2_toPair,
        p2_toLast, Diagram.complex_xl_gen, map_zero, smul_zero, Finset.sum_const_zero,
        zero_add, add_zero, sub_zero]
      rw [← map_add, mul_left_comm, ← mul_add, evenTensor_add_root_mul]
  · rintro x y ⟨c, hc⟩ ⟨c', hc'⟩
    exact ⟨c + c', by rw [map_add, map_add, hc, hc', map_add, map_add, map_add]; abel⟩

/-- The first coordinate on the graphs. -/
theorem coord_incl (x : S.upper.complex.carrier) {v : D.V} {w : degreeEnd k n} (hw : w ∈ D.set v) :
    D.values (CFp.p0 C i (S.incl x)) v w +
        X i * D.values (CFp.p1 C i (S.incl x)) v w = S.upper.values x (Sum.inl v) w ∧
      rootReflection k (C.rootRealization k) i (D.values (CFp.p0 C i (S.incl x)) v w) +
        X i * rootReflection k (C.rootRealization k) i (D.values (CFp.p1 C i (S.incl x)) v w) =
          S.upper.values x (Sum.inl v) (simpleEnd k C i * w) ∧
      D.values (CFp.p2 C i (S.incl x)) v w = S.upper.values x (Sum.inr v) w := by
  have hJ := (S.isSplit v).subset_union hw
  refine S.upper.complex_induction (motive := fun x =>
    D.values (CFp.p0 C i (S.incl x)) v w +
        X i * D.values (CFp.p1 C i (S.incl x)) v w = S.upper.values x (Sum.inl v) w ∧
      rootReflection k (C.rootRealization k) i (D.values (CFp.p0 C i (S.incl x)) v w) +
        X i * rootReflection k (C.rootRealization k) i (D.values (CFp.p1 C i (S.incl x)) v w) =
          S.upper.values x (Sum.inl v) (simpleEnd k C i * w) ∧
      D.values (CFp.p2 C i (S.incl x)) v w = S.upper.values x (Sum.inr v) w)
    (fun (u : D.V ⊕ D.V) t => ?_) ?_ ?_ x
  · rcases u with u | u
    · simp only [incl_inl, p0_toPair, p1_toPair, p2_toPair, one_mul,
        S.upper.values_gen_of_ne (u := Sum.inr v) (v := Sum.inl u) Sum.inr_ne_inl]
      by_cases huv : v = u
      · subst huv
        rw [D.values_gen_same hw, D.values_gen_same hw,
          S.upper.values_gen_same (v := Sum.inl v) hJ,
          S.upper.values_gen_same (v := Sum.inl v) ((S.isSplit v).union_stable w hJ)]
        refine ⟨?_, ?_, rfl⟩
        · conv_rhs => rw [← evenTensor_add_root_mul C i t]
          simp
        · conv_rhs => rw [← evenTensor_add_root_mul C i t]
          rw [map_add, map_mul, evalAt_mul_of_mem_fixedTensors _ _ (evenTensor_mem C i t),
            evalAt_mul_of_mem_fixedTensors _ _ (oddTensor_mem C i t), evalAt_tmul, map_one,
            mul_one]
          rfl
      · simp [D.values_gen_of_ne huv,
          S.upper.values_gen_of_ne (u := Sum.inl v) (v := Sum.inl u)
            (fun h => huv (Sum.inl.inj h))]
    · simp only [incl_inr, p0_toLast, p1_toLast, p2_toLast,
        S.upper.values_gen_of_ne (u := Sum.inl v) (v := Sum.inr u) Sum.inl_ne_inr]
      refine ⟨by simp, by simp, ?_⟩
      by_cases huv : v = u
      · subst huv
        rw [D.values_gen_same hw, S.upper.values_gen_same (v := Sum.inr v) hw]
      · rw [D.values_gen_of_ne huv, S.upper.values_gen_of_ne
          (u := Sum.inr v) (v := Sum.inr u) (fun h => huv (Sum.inr.inj h))]
  · rintro x y ⟨ha, hb, hc⟩ ⟨ha', hb', hc'⟩
    simp only [map_add, Pi.add_apply, mul_add]
    refine ⟨?_, ?_, ?_⟩
    · change _ = S.upper.values x (Sum.inl v) w + S.upper.values y (Sum.inl v) w
      rw [← ha, ← ha']; abel
    · change _ = S.upper.values x (Sum.inl v) (simpleEnd k C i * w) +
        S.upper.values y (Sum.inl v) (simpleEnd k C i * w)
      rw [← hb, ← hb']; abel
    · change _ = S.upper.values x (Sum.inr v) w + S.upper.values y (Sum.inr v) w
      rw [hc, hc']
  · simp only [map_zero, Pi.zero_apply, mul_zero, add_zero]
    exact ⟨rfl, rfl, rfl⟩

theorem coord_sect (z : S.lower.complex.carrier) {v : D.V} {w : degreeEnd k n} (hw : w ∈ D.set v) :
    D.values (CFp.p0 C i (S.sect z)) v w +
        X i * D.values (CFp.p1 C i (S.sect z)) v w = evalAt w (S.phi v) * S.lower.values z v w ∧
      rootReflection k (C.rootRealization k) i (D.values (CFp.p0 C i (S.sect z)) v w) +
        X i * rootReflection k (C.rootRealization k) i (D.values (CFp.p1 C i (S.sect z)) v w) =
          rootReflection k (C.rootRealization k) i (evalAt w (S.phi v)) * S.lower.values z v
              (simpleEnd k C i * w) ∧
      D.values (CFp.p2 C i (S.sect z)) v w = 0 := by
  refine S.lower.complex_induction (motive := fun z =>
    D.values (CFp.p0 C i (S.sect z)) v w +
        X i * D.values (CFp.p1 C i (S.sect z)) v w = evalAt w (S.phi v) * S.lower.values z v w ∧
      rootReflection k (C.rootRealization k) i (D.values (CFp.p0 C i (S.sect z)) v w) +
        X i * rootReflection k (C.rootRealization k) i (D.values (CFp.p1 C i (S.sect z)) v w) =
          rootReflection k (C.rootRealization k) i (evalAt w (S.phi v)) * S.lower.values z v
              (simpleEnd k C i * w) ∧
      D.values (CFp.p2 C i (S.sect z)) v w = 0) (fun (u : D.V) t => ?_) ?_ ?_ z
  · simp only [sect_singleEval, p0_toPair, p1_toPair, p2_toPair]
    by_cases huv : v = u
    · subst huv
      rw [D.values_gen_same hw, D.values_gen_same hw]
      by_cases hw' : w ∈ S.inter v
      · rw [S.lower.values_gen_same (v := v) hw',
          S.lower.values_gen_same (v := v) ((S.isSplit v).inter_stable w hw')]
        refine ⟨?_, ?_, rfl⟩
        · conv_rhs => rw [← evenTensor_add_root_mul C i t]
          simp [mul_add, mul_left_comm]
        · conv_rhs => rw [← evenTensor_add_root_mul C i t]
          simp only [map_add, map_mul, evalAt_mul_of_mem_fixedTensors _ _ (evenTensor_mem C i t),
            evalAt_mul_of_mem_fixedTensors _ _ (oddTensor_mem C i t)]
          simp [mul_add, mul_left_comm, simpleEnd]
      · simp [S.evalAt_phi_eq_zero hw hw']
    · simp [D.values_gen_of_ne huv, S.lower.values_gen_of_ne (u := v) (v := u) huv]
  · rintro x y ⟨ha, hb, hc⟩ ⟨ha', hb', hc'⟩
    simp only [map_add, Pi.add_apply, mul_add]
    refine ⟨?_, ?_, by rw [hc, hc', add_zero]⟩
    · change _ = evalAt w (S.phi v) * (S.lower.values x v w + S.lower.values y v w)
      rw [mul_add, ← ha, ← ha']; abel
    · change _ = rootReflection k (C.rootRealization k) i (evalAt w (S.phi v)) *
        (S.lower.values x v (simpleEnd k C i * w) + S.lower.values y v (simpleEnd k C i * w))
      rw [mul_add, ← hb, ← hb']; abel
  · simp only [map_zero, Pi.zero_apply, mul_zero, add_zero, and_true]
    exact ⟨(mul_zero _).symm, (mul_zero _).symm⟩

theorem coprod_injective : Function.Injective (S.incl.coprod S.sect) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, z⟩ h
  rw [LinearMap.coprod_apply] at h
  have h0 := congrArg (CFp.p0 C i) h
  have h1 := congrArg (CFp.p1 C i) h
  have h2 := congrArg (CFp.p2 C i) h
  rw [map_add, map_zero] at h0 h1 h2
  have hA : ∀ {v w}, w ∈ D.set v → S.upper.values x (Sum.inl v) w + evalAt w (S.phi v) *
      S.lower.values z v w = 0 := by
    intro v w hw
    rw [← (S.coord_incl x hw).1, ← (S.coord_sect z hw).1, add_add_add_comm, ← mul_add]
    have e0 : D.values (CFp.p0 C i (S.incl x)) v w +
        D.values (CFp.p0 C i (S.sect z)) v w = 0 :=
      congrArg (fun y => D.values y v w) h0
    have e1 : D.values (CFp.p1 C i (S.incl x)) v w +
        D.values (CFp.p1 C i (S.sect z)) v w = 0 :=
      congrArg (fun y => D.values y v w) h1
    rw [e0, e1, mul_zero, add_zero]
  have hB : ∀ {v w}, w ∈ D.set v → S.upper.values x (Sum.inl v) (simpleEnd k C i * w) +
      rootReflection k (C.rootRealization k) i (evalAt w (S.phi v)) * S.lower.values z v
          (simpleEnd k C i * w) = 0 := by
    intro v w hw
    rw [← (S.coord_incl x hw).2.1, ← (S.coord_sect z hw).2.1, add_add_add_comm, ← mul_add,
      ← map_add, ← map_add]
    have e0 : D.values (CFp.p0 C i (S.incl x)) v w +
        D.values (CFp.p0 C i (S.sect z)) v w = 0 :=
      congrArg (fun y => D.values y v w) h0
    have e1 : D.values (CFp.p1 C i (S.incl x)) v w +
        D.values (CFp.p1 C i (S.sect z)) v w = 0 :=
      congrArg (fun y => D.values y v w) h1
    rw [e0, e1, map_zero, mul_zero, add_zero]
  have hσ := isReflection_simpleEnd (k := k) C i
  have hz : ∀ v, ∀ w ∈ S.inter v, S.lower.values z v w = 0 := by
    intro v w hw
    have hw' := (S.isSplit v).inter_stable w hw
    have eA := hA ((S.isSplit v).inter_subset hw)
    have eB := hB ((S.isSplit v).inter_subset hw')
    rw [hσ.mul_mul_self, rootReflection_evalAt_phi, hσ.mul_mul_self] at eB
    have e : (2 * X i) * S.lower.values z v w = 0 := by linear_combination eA - eB
    exact (mul_eq_zero.mp e).resolve_left hσ.two_root_ne_zero
  have hz' : ∀ v w, S.lower.values z v w = 0 := fun v w => by
    by_cases hw : w ∈ S.inter v
    · exact hz v w hw
    · exact S.lower.values_eq_zero hw z
  refine Prod.ext (S.upper.complex_ext fun (u : D.V ⊕ D.V) w hw => ?_)
    (S.lower.complex_ext fun (v : D.V) w _ => ?_)
  · rcases u with v | v
    · rcases (S.isSplit v).union_cover w hw with hI | hI
      · have e := hA hI
        rw [hz' v w, mul_zero, add_zero] at e
        exact e
      · have e := hB hI
        rw [hσ.mul_mul_self, hz' v w, mul_zero, add_zero] at e
        exact e
    · have e2 : D.values (CFp.p2 C i (S.incl x)) v w +
          D.values (CFp.p2 C i (S.sect z)) v w = 0 :=
        congrArg (fun y => D.values y v w) h2
      rw [(S.coord_incl x hw).2.2, (S.coord_sect z hw).2.2, add_zero] at e2
      exact e2
  · exact hz' v w

theorem coprod_surjective : Function.Surjective (S.incl.coprod S.sect) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  rintro u -
  let N := LinearMap.range (S.incl.coprod S.sect)
  have hE : ∀ v t, evenTensor C i t - S.twist v * oddTensor C i t ∈
      fixedTensors (simpleEnd k C i) := fun v t =>
    sub_mem (evenTensor_mem C i t) (mul_mem (S.twist_mem v) (oddTensor_mem C i t))
  have hsum : ∀ v t, (evenTensor C i t - S.twist v * oddTensor C i t) +
      S.phi v * oddTensor C i t = t := fun v t => by
    conv_rhs => rw [← evenTensor_add_root_mul C i t]
    rw [phi]
    ring
  have hA : ∀ a, CFp.lift C i LinearMap.id 0 0 a ∈ N := fun a => by
    refine D.complex_induction (motive := fun a => CFp.lift C i LinearMap.id 0 0 a ∈ N)
      (fun v t => ⟨(S.upper.gen (Sum.inl v) (evenTensor C i t - S.twist v * oddTensor C i t),
        S.lower.gen v (oddTensor C i t)), ?_⟩)
      (fun x y hx hy => by rw [map_add]; exact add_mem hx hy) (by simp) a
    rw [LinearMap.coprod_apply, incl_inl, sect_singleEval]
    refine CFp.ext C i ?_ ?_ ?_ <;> simp only [map_add, p0_toPair, p1_toPair, p2_toPair,
      CFp.p0_lift, CFp.p1_lift, CFp.p2_lift, LinearMap.id_coe, id_eq, LinearMap.zero_apply,
      one_mul, evenTensor_of_mem C i (hE v t), oddTensor_of_mem C i (hE v t),
      evenTensor_of_mem C i (oddTensor_mem C i t), oddTensor_of_mem C i (oddTensor_mem C i t),
      mul_zero, map_zero, add_zero]
    rw [← map_add, hsum]
  have hB : ∀ a, CFp.lift C i 0 LinearMap.id 0 a ∈ N := fun a => by
    refine D.complex_induction (motive := fun a => CFp.lift C i 0 LinearMap.id 0 a ∈ N)
      (fun v t => ⟨(S.upper.gen (Sum.inl v)
          ((X i ⊗ₜ[k] 1) * (evenTensor C i t - S.twist v * oddTensor C i t)),
        S.lower.gen v ((X i ⊗ₜ[k] 1) * oddTensor C i t)), ?_⟩)
      (fun x y hx hy => by rw [map_add]; exact add_mem hx hy) (by simp) a
    rw [LinearMap.coprod_apply, incl_inl, sect_singleEval]
    refine CFp.ext C i ?_ ?_ ?_ <;> simp only [map_add, p0_toPair, p1_toPair, p2_toPair,
      CFp.p0_lift, CFp.p1_lift, CFp.p2_lift, LinearMap.id_coe, id_eq, LinearMap.zero_apply,
      one_mul, evenTensor_root_mul, oddTensor_root_mul, evenTensor_of_mem C i (hE v t),
      oddTensor_of_mem C i (hE v t), evenTensor_of_mem C i (oddTensor_mem C i t),
      oddTensor_of_mem C i (oddTensor_mem C i t), mul_zero, map_zero, add_zero]
    rw [← map_add, hsum]
  have hC : ∀ a, CFp.lift C i 0 0 LinearMap.id a ∈ N := fun a => by
    refine D.complex_induction (motive := fun a => CFp.lift C i 0 0 LinearMap.id a ∈ N)
      (fun v t => ⟨(S.upper.gen (Sum.inr v) t, 0), ?_⟩)
      (fun x y hx hy => by rw [map_add]; exact add_mem hx hy) (by simp) a
    rw [LinearMap.coprod_apply, incl_inr, map_zero, add_zero]
    rfl
  have h : u = CFp.lift C i LinearMap.id 0 0 (CFp.p0 C i u) +
      CFp.lift C i 0 LinearMap.id 0 (CFp.p1 C i u) +
      CFp.lift C i 0 0 LinearMap.id (CFp.p2 C i u) := by
    refine CFp.ext C i ?_ ?_ ?_ <;> simp [CFp.p0_lift, CFp.p1_lift, CFp.p2_lift]
  rw [h]
  exact add_mem (add_mem (hA _) (hB _)) (hC _)

/-- When the diagram of stable parts is contracted by lists, tensoring with the Rouquier complex
of the simple reflection gives the diagram of unions and original sets. -/
theorem htpyEquiv_tensor {h : D.V → List (k × D.V)}
    (hh : Shape.IsSource S.lower.toShape S.lower.toShape (-1) h)
    (hcontr : ∀ v, (S.inter v).Nonempty → ∀ y : D.V → MvPolynomial (Fin n) k,
      lsum (D.src v) (fun u => lsum (h u) y) + lsum (h v) (fun u => lsum (D.src u) y) = y v) :
    HtpyEquiv ((cartanPositive k (C.rootRealization k) i).tensor D.complex) S.upper.complex :=
  (cartanPositive_tensor k C i D.complex).trans
    (htpyEquiv_of_contractible_quotient S.isBimodHom_incl S.isBimodHom_sect
      ⟨S.coprod_injective, S.coprod_surjective⟩ S.incl_d S.sect_d
      (Diagram.isBimodHom_listMap (D := S.lower) (D' := S.lower) hh) fun z =>
        Shape.families_ext fun v w hw =>
          (congrArg₂ (· + ·)
            (Shape.listMap_listMap_apply hh.subset S.lower.isSource.subset z hw)
            (Shape.listMap_listMap_apply S.lower.isSource.subset hh.subset z hw)).trans
            (hcontr v ⟨w, hw⟩ fun u => z.1 u w)).symm

end StepData

end Soergel.GraphBimodule
