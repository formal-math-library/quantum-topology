import Canon.ChainFactorization.MatrixGenerators

/-!
# Quantum traces of the double braiding under a quotient of two algebra maps

Let `L` and `L'` be the two halves of the double braiding `L' * L`, elements of `E ⊗ H` for a Hopf
algebra `H`, and `r` the convolution quotient of two algebra maps `l` and `m` from `H` to `B`.  The
square of the antipode is inner, and a trace `t` of `E` gives the quantum trace `t (g · )`.

## Main results

* `StatementNotions.GenusOne.exists_entriesOf_eq`: `r` takes the quantum trace of the double braiding
  to the one of `l (L' * L)⁻¹ * m (L' * L)`.
-/

open ChainFactorization TensorProduct Coalgebra

namespace StatementNotions.GenusOne

section Convolution

variable {k E H B : Type*} [Field k] [Ring E] [Algebra k E] [Ring H] [Algebra k H] [Ring B]
  [Algebra k B]

private theorem map_id_apply (f : H →ₐ[k] B) (z : E ⊗[k] H) :
    Algebra.TensorProduct.map (AlgHom.id k E) f z = f.toLinearMap.lTensor E z := rfl

private theorem entriesOf_lTensor (f : H →ₗ[k] B) (z : E ⊗[k] H) (ξ : Module.Dual k E) :
    entriesOf (f.lTensor E z) ξ = f (entriesOf z ξ) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | tmul x y => rw [LinearMap.lTensor_tmul, entriesOf_tmul, entriesOf_tmul, map_smul]

/-- The product of two elements in the places (1, 2) and (1, 3). -/
private theorem lTensor_mul (f g : H →ₗ[k] B) (A C : E ⊗[k] H) :
    (LinearMap.mul' k B ∘ₗ TensorProduct.map f g).lTensor E
        (Algebra.TensorProduct.map (AlgHom.id k E) Algebra.TensorProduct.includeLeft A *
          Algebra.TensorProduct.map (AlgHom.id k E) Algebra.TensorProduct.includeRight C) =
      f.lTensor E A * g.lTensor E C := by
  induction A using TensorProduct.induction_on with
  | zero => simp
  | add A A' h h' => simp only [map_add, add_mul, h, h']
  | tmul a a' =>
    induction C using TensorProduct.induction_on with
    | zero => simp
    | add C C' h h' => simp only [map_add, mul_add, h, h']
    | tmul c c' => simp

/-- The product of two elements in the places (1, 3) and (1, 2). -/
private theorem lTensor_mul_comm (f g : H →ₗ[k] B) (A C : E ⊗[k] H) :
    (LinearMap.mul' k B ∘ₗ TensorProduct.map f g ∘ₗ
        (TensorProduct.comm k H H).toLinearMap).lTensor E
        (Algebra.TensorProduct.map (AlgHom.id k E) Algebra.TensorProduct.includeRight A *
          Algebra.TensorProduct.map (AlgHom.id k E) Algebra.TensorProduct.includeLeft C) =
      f.lTensor E A * g.lTensor E C := by
  induction A using TensorProduct.induction_on with
  | zero => simp
  | add A A' h h' => simp only [map_add, add_mul, h, h']
  | tmul a a' =>
    induction C using TensorProduct.induction_on with
    | zero => simp
    | add C C' h h' => simp only [map_add, mul_add, h, h']
    | tmul c c' => simp

omit [Ring H] [Algebra k H] in
private theorem tmul_one_mul_tmul_one {g g' : E} (h : g' * g = 1) :
    (g' ⊗ₜ[k] (1 : B)) * (g ⊗ₜ 1) = 1 := by
  simp [h, Algebra.TensorProduct.one_def]

/-- Conjugations in the two places agree on what commutes with the product of the elements. -/
private theorem conj_eq {g g' : E} (hg : g * g' = 1) {K K' : H} (hK : K * K' = 1)
    {z : E ⊗[k] H} (h : Commute (g' ⊗ₜ[k] K) z) :
    (1 ⊗ₜ K) * z * (1 ⊗ₜ K') = (g ⊗ₜ 1) * z * (g' ⊗ₜ 1) := by
  have h1 : (1 : E) ⊗ₜ[k] K = (g ⊗ₜ 1) * (g' ⊗ₜ K) := by simp [hg]
  have h2 : (g' ⊗ₜ[k] K) * (1 ⊗ₜ K') = g' ⊗ₜ 1 := by simp [hK]
  rw [h1, mul_assoc, mul_assoc, ← mul_assoc _ z, h.eq, mul_assoc, h2, mul_assoc]

omit [Ring B] [Algebra k B] in
private theorem lTensor_conj {f f' : H →ₗ[k] H} {K K' : H} (h : ∀ u, f u = K * f' u * K')
    (z : E ⊗[k] H) : f.lTensor E z = (1 ⊗ₜ K) * f'.lTensor E z * (1 ⊗ₜ K') := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' h h' => simp only [map_add, mul_add, add_mul, h, h']
  | tmul x y => simp [h]

private theorem entriesOf_mul_left (t : Module.Dual k E) (g : E) (z : E ⊗[k] H) :
    entriesOf ((g ⊗ₜ 1) * z) t = entriesOf z (t ∘ₗ LinearMap.mulLeft k g) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' h h' => simp only [map_add, mul_add, LinearMap.add_apply, h, h']
  | tmul x y => simp [entriesOf_tmul]

variable {t : Module.Dual k E} (ht : ∀ x y, t (x * y) = t (y * x))
include ht

/-- A trace of a product under a map that reverses products. -/
private theorem entriesOf_anti {σ : H →ₗ[k] B} (hσ : ∀ a b, σ (a * b) = σ b * σ a) (g : E)
    (A C : E ⊗[k] H) : entriesOf (σ.lTensor E (A * C)) (t ∘ₗ LinearMap.mulLeft k g) =
      entriesOf (σ.lTensor E C * (g ⊗ₜ 1) * σ.lTensor E A) t := by
  induction A using TensorProduct.induction_on with
  | zero => simp
  | add A A' h h' => simp only [map_add, add_mul, mul_add, LinearMap.add_apply, h, h']
  | tmul a a' =>
    induction C using TensorProduct.induction_on with
    | zero => simp
    | add C C' h h' => simp only [map_add, add_mul, mul_add, LinearMap.add_apply, h, h']
    | tmul c c' =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul, entriesOf_tmul, hσ,
        mul_one, LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_assoc c, ht c, mul_assoc]

/-- A trace of a product of elements in the places (1, 2), (1, 3) and (1, 2). -/
private theorem entriesOf_mul_mul {σ m : H →ₗ[k] B} (hσ : ∀ a b, σ (a * b) = σ b * σ a) (g : E)
    (A P C : E ⊗[k] H) :
    entriesOf ((LinearMap.mul' k B ∘ₗ TensorProduct.map σ m).lTensor E
        (Algebra.TensorProduct.map (AlgHom.id k E) Algebra.TensorProduct.includeLeft A *
          Algebra.TensorProduct.map (AlgHom.id k E) Algebra.TensorProduct.includeRight P *
          Algebra.TensorProduct.map (AlgHom.id k E) Algebra.TensorProduct.includeLeft C))
        (t ∘ₗ LinearMap.mulLeft k g) =
      entriesOf (σ.lTensor E C * (g ⊗ₜ 1) * σ.lTensor E A * m.lTensor E P) t := by
  induction A using TensorProduct.induction_on with
  | zero => simp
  | add A A' h h' => simp only [map_add, add_mul, mul_add, LinearMap.add_apply, h, h']
  | tmul a a' =>
    induction C using TensorProduct.induction_on with
    | zero => simp
    | add C C' h h' => simp only [map_add, add_mul, mul_add, LinearMap.add_apply, h, h']
    | tmul c c' =>
      induction P using TensorProduct.induction_on with
      | zero => simp
      | add P P' h h' => simp only [map_add, add_mul, mul_add, LinearMap.add_apply, h, h']
      | tmul p p' =>
        simp [entriesOf_tmul, hσ, ht c, mul_assoc]

end Convolution

section Inverse

variable {k E H : Type*} [Field k] [Ring E] [Algebra k E] [Ring H] [HopfAlgebra k H]

private theorem antipode_mul (a b : H) : HopfAlgebra.antipode k (a * b) =
    HopfAlgebra.antipode k b * HopfAlgebra.antipode k a :=
  HopfAlgebra.antipode_mul_antidistrib a b

/-- If the square of the antipode is inner, the antipode has an inverse. -/
private theorem exists_inverse {K K' : H} (hK : K * K' = 1) (hK' : K' * K = 1)
    (hS : ∀ u, HopfAlgebra.antipode k (HopfAlgebra.antipode k u) = K * u * K') :
    ∃ T : H →ₗ[k] H, (∀ u, T (HopfAlgebra.antipode k u) = u) ∧
      (∀ u, HopfAlgebra.antipode k (T u) = u) ∧ ∀ u, HopfAlgebra.antipode k u = K * T u * K' := by
  let T : H →ₗ[k] H := LinearMap.mulLeft k K' ∘ₗ LinearMap.mulRight k K ∘ₗ HopfAlgebra.antipode k
  have hT (u : H) : T u = K' * (HopfAlgebra.antipode k u * K) := rfl
  have hTS (u : H) : T (HopfAlgebra.antipode k u) = u := by
    rw [hT, hS, mul_assoc, hK', mul_one, ← mul_assoc, hK', one_mul]
  refine ⟨T, hTS, fun u => ?_, fun u => ?_⟩
  · have h : u = HopfAlgebra.antipode k (HopfAlgebra.antipode k (K' * u * K)) := by
      rw [hS, mul_assoc, mul_assoc, hK, mul_one, ← mul_assoc, hK, one_mul]
    rw [h, hTS]
  · rw [hT, ← mul_assoc, hK, one_mul, mul_assoc, hK, mul_one]

private theorem lTensor_eq_one {f : H →ₗ[k] H} (hf : ∀ u, f u = algebraMap k H (counit u))
    {z : E ⊗[k] H}
    (hz : Algebra.TensorProduct.map (AlgHom.id k E) (Bialgebra.counitAlgHom k H) z = 1) :
    f.lTensor E z = 1 := by
  have h : f = Algebra.linearMap k H ∘ₗ (Bialgebra.counitAlgHom k H).toLinearMap :=
    LinearMap.ext hf
  rw [h, LinearMap.lTensor_comp_apply, ← map_id_apply, hz, Algebra.TensorProduct.one_def,
    LinearMap.lTensor_tmul, Algebra.linearMap_apply, map_one, Algebra.TensorProduct.one_def]

/-- The antipode gives the inverse of an element with a multiplicative second place. -/
private theorem antipode_mul_self {z : E ⊗[k] H}
    (hz : Algebra.TensorProduct.map (AlgHom.id k E) (Bialgebra.comulAlgHom k H) z =
      Algebra.TensorProduct.map (AlgHom.id k E) Algebra.TensorProduct.includeLeft z *
        Algebra.TensorProduct.map (AlgHom.id k E) Algebra.TensorProduct.includeRight z)
    (hε : Algebra.TensorProduct.map (AlgHom.id k E) (Bialgebra.counitAlgHom k H) z = 1) :
    (HopfAlgebra.antipode k).lTensor E z * z = 1 ∧
      z * (HopfAlgebra.antipode k).lTensor E z = 1 := by
  have h1 := lTensor_mul (HopfAlgebra.antipode k) LinearMap.id z z
  have h2 := lTensor_mul LinearMap.id (HopfAlgebra.antipode k) z z
  rw [LinearMap.lTensor_id, LinearMap.id_apply, ← hz, map_id_apply,
    ← LinearMap.lTensor_comp_apply] at h1 h2
  exact ⟨h1.symm.trans (lTensor_eq_one HopfAlgebra.mul_antipode_rTensor_comul_apply hε),
    h2.symm.trans (lTensor_eq_one HopfAlgebra.mul_antipode_lTensor_comul_apply hε)⟩

/-- The inverse of the antipode gives the inverse of an element with an antimultiplicative second
place. -/
private theorem inverse_mul_self {T : H →ₗ[k] H} (hTS : ∀ u, T (HopfAlgebra.antipode k u) = u)
    (hST : ∀ u, HopfAlgebra.antipode k (T u) = u) {z : E ⊗[k] H}
    (hz : Algebra.TensorProduct.map (AlgHom.id k E) (Bialgebra.comulAlgHom k H) z =
      Algebra.TensorProduct.map (AlgHom.id k E) Algebra.TensorProduct.includeRight z *
        Algebra.TensorProduct.map (AlgHom.id k E) Algebra.TensorProduct.includeLeft z)
    (hε : Algebra.TensorProduct.map (AlgHom.id k E) (Bialgebra.counitAlgHom k H) z = 1) :
    T.lTensor E z * z = 1 ∧ z * T.lTensor E z = 1 := by
  have hinj : Function.Injective (HopfAlgebra.antipode k : H →ₗ[k] H) :=
    Function.LeftInverse.injective hTS
  have hone (c : k) : HopfAlgebra.antipode k (algebraMap k H c) = algebraMap k H c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one]
  have hl (y : H ⊗[k] H) : HopfAlgebra.antipode k (LinearMap.mul' k H (TensorProduct.map T
      LinearMap.id (TensorProduct.comm k H H y))) =
        LinearMap.mul' k H ((HopfAlgebra.antipode k).rTensor H y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y y' h h' => simp only [map_add, h, h']
    | tmul a b => exact (antipode_mul (T b) a).trans (congrArg (_ * ·) (hST b))
  have hr (y : H ⊗[k] H) : HopfAlgebra.antipode k (LinearMap.mul' k H (TensorProduct.map
      LinearMap.id T (TensorProduct.comm k H H y))) =
        LinearMap.mul' k H ((HopfAlgebra.antipode k).lTensor H y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y y' h h' => simp only [map_add, h, h']
    | tmul a b => exact (antipode_mul b (T a)).trans (congrArg (· * _) (hST a))
  have h1 := lTensor_mul_comm T LinearMap.id z z
  have h2 := lTensor_mul_comm LinearMap.id T z z
  rw [LinearMap.lTensor_id, LinearMap.id_apply, ← hz, map_id_apply,
    ← LinearMap.lTensor_comp_apply] at h1 h2
  exact ⟨h1.symm.trans (lTensor_eq_one (fun u => hinj ((hl (comul u)).trans
      ((HopfAlgebra.mul_antipode_rTensor_comul_apply u).trans (hone _).symm))) hε),
    h2.symm.trans (lTensor_eq_one (fun u => hinj ((hr (comul u)).trans
      ((HopfAlgebra.mul_antipode_lTensor_comul_apply u).trans (hone _).symm))) hε)⟩

end Inverse

/-- **The quantum traces of the double braiding** `L' * L` under the quotient `r` of two algebra
maps `l` and `m` are those of `l (L' * L)⁻¹ * m (L' * L)`. -/
theorem exists_entriesOf_eq {k E H B : Type*} [Field k] [Ring E] [Algebra k E] [Ring H]
    [HopfAlgebra k H] [Ring B] [Algebra k B] {t : Module.Dual k E}
    (ht : ∀ x y, t (x * y) = t (y * x)) {g g' : E} (hg : g * g' = 1) (hg' : g' * g = 1)
    {K K' : H} (hK : K * K' = 1) (hK' : K' * K = 1)
    (hS : ∀ u, HopfAlgebra.antipode k (HopfAlgebra.antipode k u) = K * u * K') {L L' : E ⊗[k] H}
    (hL : Algebra.TensorProduct.map (AlgHom.id k E) (Bialgebra.comulAlgHom k H) L =
      Algebra.TensorProduct.map (AlgHom.id k E) Algebra.TensorProduct.includeRight L *
        Algebra.TensorProduct.map (AlgHom.id k E) Algebra.TensorProduct.includeLeft L)
    (hL' : Algebra.TensorProduct.map (AlgHom.id k E) (Bialgebra.comulAlgHom k H) L' =
      Algebra.TensorProduct.map (AlgHom.id k E) Algebra.TensorProduct.includeLeft L' *
        Algebra.TensorProduct.map (AlgHom.id k E) Algebra.TensorProduct.includeRight L')
    (hε : Algebra.TensorProduct.map (AlgHom.id k E) (Bialgebra.counitAlgHom k H) L = 1)
    (hε' : Algebra.TensorProduct.map (AlgHom.id k E) (Bialgebra.counitAlgHom k H) L' = 1)
    (hLK : Commute (g' ⊗ₜ K) L) (hLK' : Commute (g' ⊗ₜ K) L') {l m r : H →ₐ[k] B}
    (hr : ∀ u, r u = LinearMap.mul' k B
      (TensorProduct.map (l.toLinearMap ∘ₗ HopfAlgebra.antipode k) m.toLinearMap (comul u))) :
    ∃ Q : E ⊗[k] H, Q * (L' * L) = 1 ∧ L' * L * Q = 1 ∧
      HopfAlgebra.antipode k (entriesOf Q (t ∘ₗ LinearMap.mulLeft k g)) =
        entriesOf (L' * L) (t ∘ₗ LinearMap.mulLeft k g) ∧
      r (entriesOf (L' * L) (t ∘ₗ LinearMap.mulLeft k g)) =
        entriesOf (Algebra.TensorProduct.map (AlgHom.id k E) l Q *
          Algebra.TensorProduct.map (AlgHom.id k E) m (L' * L)) (t ∘ₗ LinearMap.mulLeft k g) := by
  obtain ⟨T, hTS, hST, hTK⟩ := exists_inverse hK hK' hS
  obtain ⟨h1, h2⟩ := inverse_mul_self hTS hST hL hε
  obtain ⟨h3, h4⟩ := antipode_mul_self hL' hε'
  refine ⟨T.lTensor E L * (HopfAlgebra.antipode k).lTensor E L', ?_, ?_, ?_, ?_⟩
  · rw [mul_assoc, ← mul_assoc _ L', h3, one_mul, h1]
  · rw [mul_assoc, ← mul_assoc L, h2, one_mul, h4]
  · have h5 : (HopfAlgebra.antipode k).lTensor E ((HopfAlgebra.antipode k).lTensor E L') =
        (g ⊗ₜ 1) * L' * (g' ⊗ₜ 1) := by
      rw [← conj_eq hg hK hLK', ← LinearMap.lTensor_comp_apply,
        lTensor_conj (f' := LinearMap.id) hS, LinearMap.lTensor_id, LinearMap.id_apply]
    have h6 : (HopfAlgebra.antipode k).lTensor E (T.lTensor E L) = L := by
      rw [← LinearMap.lTensor_comp_apply, LinearMap.ext (f := _ ∘ₗ T) (g := LinearMap.id) hST,
        LinearMap.lTensor_id, LinearMap.id_apply]
    rw [← entriesOf_lTensor, entriesOf_anti ht antipode_mul, h5, h6, ← entriesOf_mul_left,
      mul_assoc ((g ⊗ₜ 1) * L'), tmul_one_mul_tmul_one hg', mul_one, mul_assoc]
  · have h5 : Commute (g' ⊗ₜ K) (T.lTensor E L) :=
      Commute.units_inv_right (u := ⟨L, T.lTensor E L, h2, h1⟩) hLK
    have h6 : (l.toLinearMap ∘ₗ HopfAlgebra.antipode k).lTensor E L =
        (g ⊗ₜ 1) * Algebra.TensorProduct.map (AlgHom.id k E) l (T.lTensor E L) * (g' ⊗ₜ 1) := by
      rw [LinearMap.lTensor_comp_apply, lTensor_conj hTK, conj_eq hg hK h5, ← map_id_apply, map_mul,
        map_mul]
      simp only [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
    have h7 : (comul : H →ₗ[k] H ⊗[k] H).lTensor E (L' * L) =
        Algebra.TensorProduct.map (AlgHom.id k E) Algebra.TensorProduct.includeLeft L' *
          Algebra.TensorProduct.map (AlgHom.id k E) Algebra.TensorProduct.includeRight (L' * L) *
          Algebra.TensorProduct.map (AlgHom.id k E) Algebra.TensorProduct.includeLeft L := by
      refine (map_mul (Algebra.TensorProduct.map (AlgHom.id k E) (Bialgebra.comulAlgHom k H)) L'
        L).trans ?_
      rw [hL, hL', map_mul]
      simp only [mul_assoc]
    refine (entriesOf_lTensor r.toLinearMap _ _).symm.trans ?_
    rw [LinearMap.ext (f := r.toLinearMap) (g := (LinearMap.mul' k B ∘ₗ TensorProduct.map
        (l.toLinearMap ∘ₗ HopfAlgebra.antipode k) m.toLinearMap) ∘ₗ comul) hr,
      LinearMap.lTensor_comp_apply, h7, entriesOf_mul_mul ht (fun a b =>
        (congrArg l (antipode_mul a b)).trans (map_mul l _ _)), ← entriesOf_mul_left, h6,
      mul_assoc ((g ⊗ₜ 1) * _), tmul_one_mul_tmul_one hg', mul_one, LinearMap.lTensor_comp_apply,
      ← map_id_apply, ← map_id_apply, map_mul _ (T.lTensor E L)]
    simp only [mul_assoc]

end StatementNotions.GenusOne
