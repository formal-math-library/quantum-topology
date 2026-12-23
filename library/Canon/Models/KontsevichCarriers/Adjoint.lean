import Canon.Models.KontsevichCarriers.Claims

noncomputable section

namespace KontsevichCarriers

namespace SuperSymmetricAlgebra

variable {k L : Type*} [Field k] [AddCommGroup L] [Module k L] (𝓛 : ZMod 2 → Submodule k L)
  [DirectSum.Decomposition 𝓛]

/-- The quotient map from the tensor algebra onto `S(L)`. -/
abbrev mk : TensorAlgebra k L →ₐ[k] SuperSymmetricAlgebra 𝓛 :=
  RingQuot.mkAlgHom k (zeroBracket 𝓛).EnvelopingRel

/-- The generator `ι x` is the class of `x` in the tensor algebra. -/
theorem superSymι_eq_mk (x : L) : superSymι 𝓛 x = mk 𝓛 (TensorAlgebra.ι k x) := rfl

/-- Homogeneous generators supercommute in `S(L)`. -/
theorem ι_mul_ι {i j : ZMod 2} {x y : L} (hx : x ∈ 𝓛 i) (hy : y ∈ 𝓛 j) :
    superSymι 𝓛 x * superSymι 𝓛 y =
      (-1 : k) ^ (i.val * j.val) • (superSymι 𝓛 y * superSymι 𝓛 x) := by
  have h := RingQuot.mkAlgHom_rel k
    (LieSuperalgebra.EnvelopingRel.lie_compat (g := zeroBracket 𝓛) i j x y hx hy)
  simp only [map_mul, map_add, map_smul] at h
  have h0 : (zeroBracket 𝓛).bracket x y = 0 := rfl
  rw [superSymι_eq_mk, superSymι_eq_mk, h, h0, map_zero, map_zero, add_zero]

variable {𝓛}

/-- The algebra map out of `S(L)` given by a linear map whose values on homogeneous vectors
supercommute. -/
def lift {A : Type*} [Ring A] [Algebra k A] (f : L →ₗ[k] A)
    (hf : ∀ (i j : ZMod 2) (x y : L), x ∈ 𝓛 i → y ∈ 𝓛 j →
      f x * f y = (-1 : k) ^ (i.val * j.val) • (f y * f x)) :
    SuperSymmetricAlgebra 𝓛 →ₐ[k] A :=
  RingQuot.liftAlgHom k ⟨TensorAlgebra.lift k f, by
    rintro _ _ ⟨i, j, x, y, hx, hy⟩
    simp only [map_mul, map_add, map_smul, TensorAlgebra.lift_ι_apply]
    simp only [zeroBracket, LinearMap.zero_apply, map_zero, add_zero]
    exact hf i j x y hx hy⟩

/-- The lift sends each generator to its value. -/
@[simp]
theorem lift_ι {A : Type*} [Ring A] [Algebra k A] (f : L →ₗ[k] A)
    (hf : ∀ (i j : ZMod 2) (x y : L), x ∈ 𝓛 i → y ∈ 𝓛 j →
      f x * f y = (-1 : k) ^ (i.val * j.val) • (f y * f x)) (x : L) :
    lift f hf (superSymι 𝓛 x) = f x := by
  rw [superSymι_eq_mk]
  exact (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (TensorAlgebra.lift_ι_apply f x)

/-- Two algebra maps out of `S(L)` that agree on the generators are equal. -/
theorem algHom_ext {A : Type*} [Semiring A] [Algebra k A]
    {φ ψ : SuperSymmetricAlgebra 𝓛 →ₐ[k] A} (h : ∀ x, φ (superSymι 𝓛 x) = ψ (superSymι 𝓛 x)) :
    φ = ψ :=
  RingQuot.ringQuot_ext' k _ _ (TensorAlgebra.hom_ext (LinearMap.ext h))

/-- The induction principle of `S(L)`: a property of `1`, stable under sums, scalars and left
multiplication by a homogeneous generator, holds everywhere. -/
theorem induction {C : SuperSymmetricAlgebra 𝓛 → Prop} (one : C 1)
    (add : ∀ s t, C s → C t → C (s + t)) (smul : ∀ (c : k) s, C s → C (c • s))
    (ι_mul : ∀ (q : ZMod 2) (y : L), y ∈ 𝓛 q → ∀ s, C s → C (superSymι 𝓛 y * s))
    (s : SuperSymmetricAlgebra 𝓛) : C s := by
  have key : ∀ t : TensorAlgebra k L, ∀ n, C n → C (mk 𝓛 t * n) := by
    intro t
    induction t using TensorAlgebra.induction with
    | algebraMap r =>
      intro n hn
      rw [AlgHom.commutes, ← Algebra.smul_def]
      exact smul r n hn
    | ι x =>
      intro n hn
      rw [← superSymι_eq_mk]
      induction x using DirectSum.Decomposition.inductionOn 𝓛 with
      | zero =>
        rw [map_zero, zero_mul, ← zero_smul k n]
        exact smul 0 n hn
      | homogeneous x => exact ι_mul _ x.1 x.2 n hn
      | add x y hx hy =>
        rw [map_add, add_mul]
        exact add _ _ hx hy
    | mul a b ha hb =>
      intro n hn
      rw [map_mul, mul_assoc]
      exact ha _ (hb n hn)
    | add a b ha hb =>
      intro n hn
      rw [map_add, add_mul]
      exact add _ _ (ha n hn) (hb n hn)
  obtain ⟨t, rfl⟩ := RingQuot.mkAlgHom_surjective k _ s
  simpa only [mul_one] using key t 1 one

/-- `S(L)` is spanned by `1` and the products `ι y * s` with `y` homogeneous. -/
theorem span_eq_top :
    Submodule.span k ({1} ∪ {u | ∃ (q : ZMod 2) (y : L) (_ : y ∈ 𝓛 q)
      (s : SuperSymmetricAlgebra 𝓛), u = superSymι 𝓛 y * s}) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun s => induction
    (Submodule.subset_span (Or.inl rfl)) (fun _ _ => Submodule.add_mem _)
    (fun c _ => Submodule.smul_mem _ c) (fun q y hy s _ => ?_) s
  exact Submodule.subset_span (Or.inr ⟨q, y, hy, s, rfl⟩)

/-- Two linear maps out of `S(L)` agreeing at `1` and compatible with left multiplication by
homogeneous generators agree: the form in which the induction principle is used. -/
theorem linearMap_eq {M : Type*} [AddCommGroup M] [Module k M]
    {D E : SuperSymmetricAlgebra 𝓛 →ₗ[k] M} (h1 : D 1 = E 1)
    (h : ∀ (q : ZMod 2) (y : L), y ∈ 𝓛 q → ∀ s, D s = E s →
      D (superSymι 𝓛 y * s) = E (superSymι 𝓛 y * s)) : D = E :=
  LinearMap.ext fun s => induction (C := fun s => D s = E s) h1
    (fun s t hs ht => by rw [map_add, map_add, hs, ht])
    (fun c s hs => by rw [map_smul, map_smul, hs]) h s

variable (𝓛)

/-- The even part of a vector. -/
def evenPart : L →ₗ[k] L :=
  (𝓛 0).subtype ∘ₗ DirectSum.component k (ZMod 2) (fun i => 𝓛 i) 0 ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝓛).toLinearMap

/-- The odd part of a vector. -/
def oddPart : L →ₗ[k] L :=
  (𝓛 1).subtype ∘ₗ DirectSum.component k (ZMod 2) (fun i => 𝓛 i) 1 ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝓛).toLinearMap

/-- The parity map `x₀ + x₁ ↦ x₀ - x₁` of `L`. -/
def parityMap : L →ₗ[k] L := evenPart 𝓛 - oddPart 𝓛

/-- On a vector of parity `i` the parity map is the sign `(-1)^i`. -/
theorem parityMap_of_mem {i : ZMod 2} {x : L} (hx : x ∈ 𝓛 i) :
    parityMap 𝓛 x = (-1 : k) ^ i.val • x := by
  have h2 : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
  have hd := DirectSum.decompose_of_mem 𝓛 hx
  simp only [parityMap, evenPart, oddPart, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, DirectSum.decomposeLinearEquiv_apply, hd, Submodule.subtype_apply]
  rw [← DirectSum.lof_eq_of k]
  rcases h2 i with rfl | rfl
  · simp [DirectSum.component.of]
  · simp [DirectSum.component.of, show (1 : ZMod 2).val = 1 from rfl]

end SuperSymmetricAlgebra

end KontsevichCarriers

end

noncomputable section

namespace KontsevichCarriers

namespace SuperSymmetricAlgebra

variable {k : Type*} [Field k]

/-- The sign `(-1)^(a b)` is additive in its first slot. -/
theorem sign_add_left (a b c : ZMod 2) :
    (-1 : k) ^ ((a + b).val * c.val) = (-1 : k) ^ (a.val * c.val) * (-1 : k) ^ (b.val * c.val) := by
  rw [← pow_add, ← add_mul, ZMod.val_add, neg_one_pow_eq_pow_mod_two,
    neg_one_pow_eq_pow_mod_two (n := (a.val + b.val) * c.val), Nat.mul_mod, Nat.mod_mod,
    ← Nat.mul_mod]

/-- The sign `(-1)^(a b)` is additive in its second slot. -/
theorem sign_add_right (a b c : ZMod 2) :
    (-1 : k) ^ (a.val * (b + c).val) = (-1 : k) ^ (a.val * b.val) * (-1 : k) ^ (a.val * c.val) := by
  rw [mul_comm a.val, mul_comm a.val, mul_comm a.val, sign_add_left]

/-- A sign squares to one. -/
theorem sign_mul_self (n : ℕ) : (-1 : k) ^ n * (-1 : k) ^ n = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

variable {L : Type*} [AddCommGroup L] [Module k L] (𝓛 : ZMod 2 → Submodule k L)
  [DirectSum.Decomposition 𝓛]

/-- Scaled homogeneous generators still supercommute. -/
theorem smul_ι_mul_smul_ι {i j : ZMod 2} {x y : L} (hx : x ∈ 𝓛 i) (hy : y ∈ 𝓛 j) (c d : k) :
    superSymι 𝓛 (c • x) * superSymι 𝓛 (d • y) =
      (-1 : k) ^ (i.val * j.val) • (superSymι 𝓛 (d • y) * superSymι 𝓛 (c • x)) := by
  rw [map_smul, map_smul, smul_mul_smul_comm, smul_mul_smul_comm, ι_mul_ι 𝓛 hx hy, smul_smul,
    smul_smul, mul_comm (c * d), mul_comm d c]

/-- The `p`-th power of the parity map of `L`: the identity for `p = 0`, the parity map for
`p = 1`. -/
def parityPow (p : ZMod 2) : L →ₗ[k] L := parityMap 𝓛 ^ p.val

/-- On a vector of parity `q` the `p`-th power of the parity map is the sign `(-1)^(p q)`. -/
theorem parityPow_of_mem (p : ZMod 2) {q : ZMod 2} {y : L} (hy : y ∈ 𝓛 q) :
    parityPow 𝓛 p y = (-1 : k) ^ (p.val * q.val) • y := by
  have h2 : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
  rcases h2 p with rfl | rfl
  · simp [parityPow]
  · rw [parityPow, show (1 : ZMod 2).val = 1 from rfl, pow_one, one_mul, parityMap_of_mem 𝓛 hy]

/-- The parity automorphism of `S(L)`, as an algebra map: the lift of `x₀ + x₁ ↦ x₀ - x₁`. -/
def parity : SuperSymmetricAlgebra 𝓛 →ₐ[k] SuperSymmetricAlgebra 𝓛 :=
  lift (superSymι 𝓛 ∘ₗ parityMap 𝓛) fun i j x y hx hy => by
    simp only [LinearMap.comp_apply, parityMap_of_mem 𝓛 hx, parityMap_of_mem 𝓛 hy]
    exact smul_ι_mul_smul_ι 𝓛 hx hy _ _

/-- `σ (ι x) = (-1)^i ι x` for `x` of parity `i`. -/
theorem parity_ι_of_mem {i : ZMod 2} {x : L} (hx : x ∈ 𝓛 i) :
    parity 𝓛 (superSymι 𝓛 x) = (-1 : k) ^ i.val • superSymι 𝓛 x := by
  rw [parity, lift_ι, LinearMap.comp_apply, parityMap_of_mem 𝓛 hx, map_smul]

/-- `σ` is an involution. -/
theorem parity_comp_parity : (parity 𝓛).comp (parity 𝓛) = AlgHom.id k _ := by
  refine algHom_ext fun x => ?_
  induction x using DirectSum.Decomposition.inductionOn 𝓛 with
  | zero => simp only [map_zero]
  | homogeneous x =>
    rw [AlgHom.comp_apply, parity_ι_of_mem 𝓛 x.2, map_smul, parity_ι_of_mem 𝓛 x.2, smul_smul,
      sign_mul_self, one_smul, AlgHom.id_apply]
  | add x y hx hy => simp only [map_add, AlgHom.comp_apply] at hx hy ⊢; rw [hx, hy]

/-- The parity automorphism `σ` of `S(L)`. -/
def parityEquiv : SuperSymmetricAlgebra 𝓛 ≃ₐ[k] SuperSymmetricAlgebra 𝓛 :=
  AlgEquiv.ofAlgHom (parity 𝓛) (parity 𝓛) (parity_comp_parity 𝓛) (parity_comp_parity 𝓛)

/-- The counit `ε : S(L) → k`: every generator goes to zero. -/
def counit : SuperSymmetricAlgebra 𝓛 →ₐ[k] k :=
  lift (0 : L →ₗ[k] k) fun _ _ _ _ _ _ => by simp

/-- The counit kills the generators. -/
theorem counit_ι (x : L) : counit 𝓛 (superSymι 𝓛 x) = 0 := by
  rw [counit, lift_ι, LinearMap.zero_apply]

/-- The counit kills every product `ι y * s`. -/
theorem counit_ι_mul (y : L) (s : SuperSymmetricAlgebra 𝓛) :
    counit 𝓛 (superSymι 𝓛 y * s) = 0 := by
  rw [map_mul, counit_ι, zero_mul]

end SuperSymmetricAlgebra

end KontsevichCarriers

end

noncomputable section

namespace KontsevichCarriers

namespace SuperSymmetricAlgebra

variable {k L : Type*} [Field k] [AddCommGroup L] [Module k L] {𝓛 : ZMod 2 → Submodule k L}
  [DirectSum.Decomposition 𝓛]

/-- The matrix of a generator: `[[σ^p (ι y), ι [x, y]], [0, ι y]]`. -/
def adjointGen (g : LieSuperalgebra 𝓛) (p : ZMod 2) (x : L) :
    L →ₗ[k] Matrix (Fin 2) (Fin 2) (SuperSymmetricAlgebra 𝓛) where
  toFun y := !![superSymι 𝓛 (parityPow 𝓛 p y), superSymι 𝓛 (g.bracket x y); 0, superSymι 𝓛 y]
  map_add' a b := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_smul' c a := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- The generator matrices of homogeneous vectors supercommute. -/
theorem adjointGen_supercomm (g : LieSuperalgebra 𝓛) {p : ZMod 2} {x : L} (hx : x ∈ 𝓛 p)
    (q r : ZMod 2) (y z : L) (hy : y ∈ 𝓛 q) (hz : z ∈ 𝓛 r) :
    adjointGen g p x y * adjointGen g p x z =
      (-1 : k) ^ (q.val * r.val) • (adjointGen g p x z * adjointGen g p x y) := by
  have hxy := g.bracket_mem p q x y hx hy
  have hxz := g.bracket_mem p r x z hx hz
  simp only [adjointGen, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_fin_two, Matrix.smul_of,
    Matrix.smul_cons, Matrix.smul_empty, parityPow_of_mem 𝓛 p hy, parityPow_of_mem 𝓛 p hz,
    map_smul, mul_zero, zero_mul, add_zero, zero_add, smul_zero]
  congr 3
  · rw [smul_mul_smul_comm, smul_mul_smul_comm, ι_mul_ι 𝓛 hy hz, smul_smul, smul_smul,
      mul_comm (_ * _) ((-1 : k) ^ (q.val * r.val)), mul_comm ((-1 : k) ^ (p.val * r.val))]
  · rw [smul_mul_assoc, smul_mul_assoc, ι_mul_ι 𝓛 hy hxz, ι_mul_ι 𝓛 hxy hz, smul_smul,
      smul_add, smul_smul, sign_add_right, sign_add_left, mul_comm q.val p.val]
    have h1 : (-1 : k) ^ (p.val * q.val) * ((-1) ^ (p.val * q.val) * (-1) ^ (q.val * r.val)) =
        (-1) ^ (q.val * r.val) := by
      rw [← mul_assoc, sign_mul_self, one_mul]
    rw [h1, add_comm, mul_comm ((-1 : k) ^ (p.val * r.val))]
  · rw [ι_mul_ι 𝓛 hy hz]

/-- The algebra map `S(L) → M₂(S(L))` of the generator matrices. -/
def adjointMatrix (g : LieSuperalgebra 𝓛) {p : ZMod 2} {x : L} (hx : x ∈ 𝓛 p) :
    SuperSymmetricAlgebra 𝓛 →ₐ[k] Matrix (Fin 2) (Fin 2) (SuperSymmetricAlgebra 𝓛) :=
  lift (adjointGen g p x) fun q r y z hy hz => adjointGen_supercomm g hx q r y z hy hz

/-- The lower row of `adjointMatrix` is `(0, s)`. -/
theorem adjointMatrix_lower (g : LieSuperalgebra 𝓛) {p : ZMod 2} {x : L} (hx : x ∈ 𝓛 p)
    (s : SuperSymmetricAlgebra 𝓛) :
    adjointMatrix g hx s 1 0 = 0 ∧ adjointMatrix g hx s 1 1 = s := by
  induction s using induction with
  | one => simp
  | add s t hs ht => simp [hs.1, hs.2, ht.1, ht.2]
  | smul c s hs => simp [hs.1, hs.2]
  | ι_mul q y hy s hs =>
    rw [map_mul, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, hs.1,
      hs.2, adjointMatrix, lift_ι]
    simp [adjointGen]

/-- The superadjoint action of `x` of parity `p`: the `(0, 1)` entry of `adjointMatrix`. -/
def superAdjoint (g : LieSuperalgebra 𝓛) {p : ZMod 2} {x : L} (hx : x ∈ 𝓛 p) :
    SuperSymmetricAlgebra 𝓛 →ₗ[k] SuperSymmetricAlgebra 𝓛 where
  toFun s := adjointMatrix g hx s 0 1
  map_add' s t := by simp
  map_smul' c s := by simp

/-- `superAdjoint g hx` is a superderivation of parity `p` extending `ad x`. -/
theorem isSuperAdjoint_superAdjoint (g : LieSuperalgebra 𝓛) {p : ZMod 2} {x : L}
    (hx : x ∈ 𝓛 p) : IsSuperAdjoint g p x (superAdjoint g hx) := by
  refine ⟨by simp [superAdjoint], fun q y hy s => ?_⟩
  have hs := (adjointMatrix_lower g hx s).2
  simp only [superAdjoint, LinearMap.coe_mk, AddHom.coe_mk, map_mul, Matrix.mul_apply,
    Fin.sum_univ_two] at hs ⊢
  rw [hs, adjointMatrix, lift_ι]
  simp only [adjointGen, LinearMap.coe_mk, AddHom.coe_mk, parityPow_of_mem 𝓛 p hy, map_smul]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, smul_mul_assoc]
  rw [add_comm]

/-- Two superadjoint actions of the same `x` agree. -/
theorem isSuperAdjoint_unique {g : LieSuperalgebra 𝓛} {p : ZMod 2} {x : L}
    {D E : SuperSymmetricAlgebra 𝓛 →ₗ[k] SuperSymmetricAlgebra 𝓛}
    (hD : IsSuperAdjoint g p x D) (hE : IsSuperAdjoint g p x E) : D = E :=
  linearMap_eq (hD.1.trans hE.1.symm) fun q y hy s hs => by
    rw [hD.2 q y hy s, hE.2 q y hy s, hs]

/-- On a generator the superadjoint action is the bracket: `D (ι y) = ι [x, y]`. -/
theorem superAdjoint_ι (g : LieSuperalgebra 𝓛) {p : ZMod 2} {x : L} (hx : x ∈ 𝓛 p) (y : L) :
    superAdjoint g hx (superSymι 𝓛 y) = superSymι 𝓛 (g.bracket x y) := by
  induction y using DirectSum.Decomposition.inductionOn 𝓛 with
  | zero => simp only [map_zero]
  | homogeneous y =>
    have h := (isSuperAdjoint_superAdjoint g hx).2 _ y.1 y.2 1
    rwa [mul_one, mul_one, (isSuperAdjoint_superAdjoint g hx).1, mul_zero, smul_zero,
      add_zero] at h
  | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, map_add]

/-- Each homogeneous `x` acts on `S(𝔤)` by exactly one superderivation extending `ad x`. -/
theorem superAdjointStatement_holds (g : LieSuperalgebra 𝓛) : superAdjointStatement g :=
  fun _ _ hx => ⟨superAdjoint g hx, isSuperAdjoint_superAdjoint g hx,
    fun _ hE => isSuperAdjoint_unique hE (isSuperAdjoint_superAdjoint g hx)⟩

end SuperSymmetricAlgebra

end KontsevichCarriers

end

