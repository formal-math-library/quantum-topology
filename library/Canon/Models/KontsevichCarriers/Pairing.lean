import Canon.Models.KontsevichCarriers.Contraction

noncomputable section

namespace KontsevichCarriers

namespace SuperSymmetricAlgebra

variable {k L : Type*} [Field k] [AddCommGroup L] [Module k L] {𝓛 : ZMod 2 → Submodule k L}
  [DirectSum.Decomposition 𝓛]

variable (𝓛) in
/-- The component of parity `p` of a vector, as a linear map of `L`. -/
def part (p : ZMod 2) : L →ₗ[k] L :=
  (𝓛 p).subtype ∘ₗ DirectSum.component k (ZMod 2) (fun i => 𝓛 i) p ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝓛).toLinearMap

/-- The component of parity `p` lies in `𝓛 p`. -/
theorem part_mem (p : ZMod 2) (x : L) : part 𝓛 p x ∈ 𝓛 p := Submodule.coe_mem _

/-- The component of parity `p` read off the decomposition. -/
theorem part_apply (p : ZMod 2) (x : L) : part 𝓛 p x = (DirectSum.decompose 𝓛 x p : L) := rfl

/-- A vector of parity `p` is its own component of parity `p`. -/
theorem part_of_mem_same {p : ZMod 2} {x : L} (hx : x ∈ 𝓛 p) : part 𝓛 p x = x := by
  rw [part_apply, DirectSum.decompose_of_mem_same 𝓛 hx]

/-- A vector of parity `p` has no component of another parity. -/
theorem part_of_mem_ne {p q : ZMod 2} {x : L} (hx : x ∈ 𝓛 p) (h : p ≠ q) : part 𝓛 q x = 0 := by
  rw [part_apply, DirectSum.decompose_of_mem_ne 𝓛 hx h]

variable {B : LinearMap.BilinForm k L}

/-- The contraction by the component of parity `p`, linear in the vector. -/
def contractionMap (hB : IsEvenForm 𝓛 B) (p : ZMod 2) :
    L →ₗ[k] Module.End k (SuperSymmetricAlgebra 𝓛) where
  toFun x := contraction hB (part_mem (𝓛 := 𝓛) p x)
  map_add' x y := by
    refine isContraction_unique (isContraction_contraction hB (part_mem (𝓛 := 𝓛) p (x + y))) ?_
    rw [map_add (part 𝓛 p) x y]
    exact isContraction_add (isContraction_contraction hB _) (isContraction_contraction hB _)
  map_smul' c x := by
    refine isContraction_unique (isContraction_contraction hB (part_mem (𝓛 := 𝓛) p (c • x))) ?_
    rw [map_smul (part 𝓛 p) c x]
    exact isContraction_smul c (isContraction_contraction hB _)

/-- `contractionMap hB p x` is the contraction by the component of parity `p` of `x`. -/
theorem isContraction_contractionMap (hB : IsEvenForm 𝓛 B) (p : ZMod 2) (x : L) :
    IsContraction B p (part 𝓛 p x) (contractionMap hB p x) :=
  isContraction_contraction hB (part_mem p x)

/-- The contraction operator of any vector: the sum of those of its two components. -/
def contractionOp (hB : IsEvenForm 𝓛 B) : L →ₗ[k] Module.End k (SuperSymmetricAlgebra 𝓛) :=
  contractionMap hB 0 + contractionMap hB 1

/-- On a vector of parity `p` the contraction operator is its contraction of parity `p`. -/
theorem isContraction_contractionOp (hB : IsEvenForm 𝓛 B) {p : ZMod 2} {x : L}
    (hx : x ∈ 𝓛 p) : IsContraction B p x (contractionOp hB x) := by
  have h0 := isContraction_contractionMap hB 0 x
  have h1 := isContraction_contractionMap hB 1 x
  have h2 : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
  rcases h2 p with rfl | rfl
  · rw [part_of_mem_same hx] at h0
    rw [part_of_mem_ne hx (by decide)] at h1
    rw [contractionOp, LinearMap.add_apply, isContraction_unique h1 (isContraction_zero 1),
      add_zero]
    exact h0
  · rw [part_of_mem_same hx] at h1
    rw [part_of_mem_ne hx (by decide)] at h0
    rw [contractionOp, LinearMap.add_apply, isContraction_unique h0 (isContraction_zero 0),
      zero_add]
    exact h1

variable (𝓛) in
/-- For an even form every homogeneous vector has exactly one contraction. -/
theorem contractionStatement_holds (B : LinearMap.BilinForm k L) : contractionStatement 𝓛 B :=
  fun hB _ _ hx => existsUnique_isContraction B hB hx

variable {B : LinearMap.BilinForm k L}

/-- The contraction operator of a homogeneous `x` on a generator is `B(x, z)`. -/
theorem contractionOp_ι (hB : IsEvenForm 𝓛 B) {p r : ZMod 2} {x z : L} (hx : x ∈ 𝓛 p)
    (hz : z ∈ 𝓛 r) : contractionOp hB x (superSymι 𝓛 z) = B x z • 1 := by
  have cx := isContraction_contractionOp hB hx
  rw [← mul_one (superSymι 𝓛 z), cx.2 r z hz, cx.1, mul_zero, smul_zero, add_zero]

end SuperSymmetricAlgebra

end KontsevichCarriers

end

noncomputable section

namespace KontsevichCarriers

namespace SuperSymmetricAlgebra

variable {k L : Type*} [Field k] [AddCommGroup L] [Module k L] {𝓛 : ZMod 2 → Submodule k L}
  [DirectSum.Decomposition 𝓛]

/-- The form `B` is invariant under the bracket: `B([x, y], z) = B(x, [y, z])`. -/
def IsInvariantForm (g : LieSuperalgebra 𝓛) (B : LinearMap.BilinForm k L) : Prop :=
  ∀ x y z : L, B (g.bracket x y) z = B x (g.bracket y z)

variable {B : LinearMap.BilinForm k L}

/-- Invariance moved across the skew bracket: `B([x, y], z) = -(-1)^(p q) B(y, [x, z])`. -/
theorem invariant_swap (g : LieSuperalgebra 𝓛) (hBi : IsInvariantForm g B) {p q : ZMod 2}
    {x y : L} (hx : x ∈ 𝓛 p) (hy : y ∈ 𝓛 q) (z : L) :
    B (g.bracket x y) z = -((-1 : k) ^ (p.val * q.val) * B y (g.bracket x z)) := by
  rw [g.skew p q x y hx hy, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
    hBi y x z, smul_eq_mul]

/-- The supercommutator `D_x ∂_y - (-1)^(p q) ∂_y D_x` is the contraction by `[x, y]`. -/
theorem isContraction_adjoint_comm (g : LieSuperalgebra 𝓛) (hB : IsEvenForm 𝓛 B)
    (hBi : IsInvariantForm g B) {p q : ZMod 2} {x y : L} (hx : x ∈ 𝓛 p) (hy : y ∈ 𝓛 q)
    {D E : SuperSymmetricAlgebra 𝓛 →ₗ[k] SuperSymmetricAlgebra 𝓛}
    (hD : IsSuperAdjoint g p x D) (hE : IsContraction B q y E) :
    IsContraction B (p + q) (g.bracket x y) (D ∘ₗ E - (-1 : k) ^ (p.val * q.val) • (E ∘ₗ D)) := by
  refine ⟨?_, fun r z hz s => ?_⟩
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, hD.1, hE.1,
      map_zero, smul_zero, sub_self]
  have hxz := g.bracket_mem p r x z hx hz
  have hyz : q ≠ r → B y z = 0 := hB q r y z hy hz
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    hE.2 r z hz s, hD.2 r z hz s, map_add, map_smul]
  rw [hD.2 r z hz (E s), hE.2 r z hz (D s), hE.2 (p + r) _ hxz s, mul_sub, mul_smul_comm,
    sign_add_left, sign_add_right, invariant_swap g hBi hx hy z]
  have h2 : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
  have v1 : (1 : ZMod 2).val = 1 := rfl
  rcases h2 p with rfl | rfl <;> rcases h2 q with rfl | rfl <;> rcases h2 r with rfl | rfl <;>
    simp only [ZMod.val_zero, v1, mul_zero, mul_one, pow_zero, pow_one, neg_neg, mul_neg,
      one_smul, neg_smul, one_mul, neg_mul] at hyz ⊢ <;>
    (try rw [hyz (by decide)]) <;> module

/-- The counit kills the image of the superadjoint action. -/
theorem counit_superAdjoint (g : LieSuperalgebra 𝓛) {p : ZMod 2} {x : L}
    {D : SuperSymmetricAlgebra 𝓛 →ₗ[k] SuperSymmetricAlgebra 𝓛} (hD : IsSuperAdjoint g p x D)
    (t : SuperSymmetricAlgebra 𝓛) : counit 𝓛 (D t) = 0 := by
  have h : (counit 𝓛).toLinearMap ∘ₗ D = 0 :=
    linearMap_eq (by simp [hD.1]) fun q y hy s _ => by simp [hD.2 q y hy s, counit_ι_mul]
  exact LinearMap.congr_fun h t

/-- The algebra map `Ψ : S(L) → End(S(L))`, `ι x ↦ ∂_x`. -/
def contractionHom (hB : IsEvenForm 𝓛 B) :
    SuperSymmetricAlgebra 𝓛 →ₐ[k] Module.End k (SuperSymmetricAlgebra 𝓛) :=
  lift (A := Module.End k (SuperSymmetricAlgebra 𝓛)) (contractionOp hB) fun _ _ _ _ hx hy =>
    contraction_supercomm hB hx hy (isContraction_contractionOp hB hx)
      (isContraction_contractionOp hB hy)

/-- `Ψ(ι y s) = ∂_y Ψ(s)`. -/
theorem contractionHom_ι_mul (hB : IsEvenForm 𝓛 B) (y : L) (s : SuperSymmetricAlgebra 𝓛) :
    contractionHom hB (superSymι 𝓛 y * s) = contractionOp hB y * contractionHom hB s := by
  rw [map_mul, contractionHom, lift_ι]

/-- `Ψ(s ι y) = Ψ(s) ∂_y`. -/
theorem contractionHom_mul_ι (hB : IsEvenForm 𝓛 B) (y : L) (s : SuperSymmetricAlgebra 𝓛) :
    contractionHom hB (s * superSymι 𝓛 y) = contractionHom hB s * contractionOp hB y := by
  rw [map_mul, contractionHom, lift_ι]

/-- The `p`-th power of the parity automorphism, as an algebra map. -/
def parityPowAlg (p : ZMod 2) : SuperSymmetricAlgebra 𝓛 →ₐ[k] SuperSymmetricAlgebra 𝓛 :=
  lift (superSymι 𝓛 ∘ₗ parityPow 𝓛 p) fun _ _ _ _ hx hy => by
    simp only [LinearMap.comp_apply, parityPow_of_mem 𝓛 p hx, parityPow_of_mem 𝓛 p hy]
    exact smul_ι_mul_smul_ι 𝓛 hx hy _ _

/-- `σ^p (ι y s) = (-1)^(p q) ι y σ^p s` for `y` of parity `q`. -/
theorem parityPowAlg_ι_mul (p : ZMod 2) {q : ZMod 2} {y : L} (hy : y ∈ 𝓛 q)
    (s : SuperSymmetricAlgebra 𝓛) : parityPowAlg p (superSymι 𝓛 y * s) =
      (-1 : k) ^ (p.val * q.val) • (superSymι 𝓛 y * parityPowAlg p s) := by
  rw [map_mul, parityPowAlg, lift_ι, LinearMap.comp_apply, parityPow_of_mem 𝓛 p hy, map_smul,
    smul_mul_assoc]

/-- `Ψ(D_x u) = D_x Ψ(u) - Ψ(σ^p u) D_x`. -/
theorem contractionHom_adjoint (g : LieSuperalgebra 𝓛) (hB : IsEvenForm 𝓛 B)
    (hBi : IsInvariantForm g B) {p : ZMod 2} {x : L} (hx : x ∈ 𝓛 p)
    {D : SuperSymmetricAlgebra 𝓛 →ₗ[k] SuperSymmetricAlgebra 𝓛} (hD : IsSuperAdjoint g p x D)
    (u : SuperSymmetricAlgebra 𝓛) : contractionHom hB (D u) =
      D ∘ₗ contractionHom hB u - contractionHom hB (parityPowAlg p u) ∘ₗ D := by
  induction u using induction with
  | one =>
    refine LinearMap.ext fun v => ?_
    simp only [hD.1, map_zero, map_one, LinearMap.zero_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, Module.End.one_apply]
    exact (sub_self _).symm
  | add s t hs ht =>
    refine LinearMap.ext fun v => ?_
    simp only [map_add, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, hs, ht]
    abel
  | smul c s hs =>
    refine LinearMap.ext fun v => ?_
    simp only [map_smul, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, hs]
    module
  | ι_mul q y hy s hs =>
    have hT := isContraction_unique (isContraction_contractionOp hB (g.bracket_mem p q x y hx hy))
      (isContraction_adjoint_comm g hB hBi hx hy hD (isContraction_contractionOp hB hy))
    refine LinearMap.ext fun v => ?_
    rw [hD.2 q y hy s]
    simp only [map_add, map_sub, map_smul, contractionHom_ι_mul, hs, parityPowAlg_ι_mul p hy, hT,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply,
      LinearMap.comp_apply]
    module

variable (B) in
/-- The pairing `Q(s, t) = ε(Ψ(s) t)`, in which generators act from the right. -/
def pairingRight (hB : IsEvenForm 𝓛 B) :
    SuperSymmetricAlgebra 𝓛 →ₗ[k] SuperSymmetricAlgebra 𝓛 →ₗ[k] k :=
  LinearMap.mk₂ k (fun s t => counit 𝓛 (contractionHom hB s t))
    (fun s₁ s₂ t => by simp) (fun c s t => by simp) (fun s t₁ t₂ => by simp)
    (fun c s t => by simp)

/-- The value of the right pairing. -/
theorem pairingRight_apply (hB : IsEvenForm 𝓛 B) (s t : SuperSymmetricAlgebra 𝓛) :
    pairingRight B hB s t = counit 𝓛 (contractionHom hB s t) := rfl

/-- `Q(D_x u, t) = -Q(σ^p u, D_x t)`. -/
theorem pairingRight_adjoint (g : LieSuperalgebra 𝓛) (hB : IsEvenForm 𝓛 B)
    (hBi : IsInvariantForm g B) {p : ZMod 2} {x : L} (hx : x ∈ 𝓛 p)
    {D : SuperSymmetricAlgebra 𝓛 →ₗ[k] SuperSymmetricAlgebra 𝓛} (hD : IsSuperAdjoint g p x D)
    (u t : SuperSymmetricAlgebra 𝓛) :
    pairingRight B hB (D u) t = -pairingRight B hB (parityPowAlg p u) (D t) := by
  rw [pairingRight_apply, pairingRight_apply, contractionHom_adjoint g hB hBi hx hD,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, map_sub,
    counit_superAdjoint g hD, zero_sub]

/-- The right pairing vanishes on coinvariant relations against invariants. -/
theorem pairingRight_eq_zero (g : LieSuperalgebra 𝓛) (hB : IsEvenForm 𝓛 B)
    (hBi : IsInvariantForm g B) {s t : SuperSymmetricAlgebra 𝓛}
    (hs : s ∈ superCoinvariantRel g) (ht : t ∈ superInvariants g) : pairingRight B hB s t = 0 := by
  simp only [superInvariants, Submodule.mem_iInf, LinearMap.mem_ker] at ht
  induction hs using Submodule.span_induction with
  | mem u hu =>
    simp only [Set.mem_iUnion, Set.mem_range] at hu
    obtain ⟨p, x, hx, D, hD, u, rfl⟩ := hu
    rw [pairingRight_adjoint g hB hBi hx hD, ht p x hx D hD, map_zero, neg_zero]
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, LinearMap.smul_apply, ha, smul_zero]

/-- The metric statement holds: the right pairing has the three properties and descends. -/
theorem superPairingRightStatement_holds (g : LieSuperalgebra 𝓛)
    (B : LinearMap.BilinForm k L) : superPairingRightStatement g B := by
  intro hB hBi
  change IsEvenForm 𝓛 B at hB
  change IsInvariantForm g B at hBi
  refine ⟨pairingRight B hB, ?_, fun y t => ?_, fun p x hx D hD s t => ?_,
    fun s hs t ht => pairingRight_eq_zero g hB hBi hs ht⟩
  · simp only [pairingRight_apply, map_one, Module.End.one_apply]
  · simp only [pairingRight_apply, map_one, Module.End.one_apply, counit_ι_mul]
  · rw [pairingRight_apply, pairingRight_apply, contractionHom_mul_ι, Module.End.mul_apply,
      isContraction_unique (isContraction_contractionOp hB hx) hD]

end SuperSymmetricAlgebra

end KontsevichCarriers

end

noncomputable section

namespace KontsevichCarriers

namespace SuperSymmetricAlgebra

variable {k L : Type*} [Field k] [AddCommGroup L] [Module k L] {𝓛 : ZMod 2 → Submodule k L}
  [DirectSum.Decomposition 𝓛]

variable (𝓛) in
/-- The reversal `S(L) → S(L)ᵐᵒᵖ`, `ι x ↦ ι x`. -/
def reversal : SuperSymmetricAlgebra 𝓛 →ₐ[k] (SuperSymmetricAlgebra 𝓛)ᵐᵒᵖ :=
  lift (A := (SuperSymmetricAlgebra 𝓛)ᵐᵒᵖ)
    { toFun := fun x => MulOpposite.op (superSymι 𝓛 x)
      map_add' := fun x y => by rw [map_add, MulOpposite.op_add]
      map_smul' := fun c x => by rw [map_smul, MulOpposite.op_smul, RingHom.id_apply] }
    fun i j x y hx hy => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ← MulOpposite.op_mul, ← MulOpposite.op_smul]
      rw [ι_mul_ι 𝓛 hy hx, mul_comm j.val]

/-- The reversal of `ι y * s`, read in `S(L)`, is the reversal of `s` times `ι y`. -/
theorem reversal_ι_mul (y : L) (s : SuperSymmetricAlgebra 𝓛) :
    (reversal 𝓛 (superSymι 𝓛 y * s)).unop = (reversal 𝓛 s).unop * superSymι 𝓛 y := by
  rw [map_mul, MulOpposite.unop_mul, reversal, lift_ι]
  rfl

/-- The reversal of a product `s * ι y`, read in `S(L)`. -/
theorem reversal_mul_ι (y : L) (s : SuperSymmetricAlgebra 𝓛) :
    (reversal 𝓛 (s * superSymι 𝓛 y)).unop = superSymι 𝓛 y * (reversal 𝓛 s).unop := by
  rw [map_mul, MulOpposite.unop_mul, reversal, lift_ι]
  rfl

/-- The reversal, read in `S(L)`, is an involution. -/
theorem reversal_reversal (s : SuperSymmetricAlgebra 𝓛) :
    (reversal 𝓛 (reversal 𝓛 s).unop).unop = s := by
  induction s using induction with
  | one => rw [map_one, MulOpposite.unop_one, map_one, MulOpposite.unop_one]
  | add s t hs ht => rw [map_add, MulOpposite.unop_add, map_add, MulOpposite.unop_add, hs, ht]
  | smul c s hs => rw [map_smul, MulOpposite.unop_smul, map_smul, MulOpposite.unop_smul, hs]
  | ι_mul q y hy s hs => rw [reversal_ι_mul, reversal_mul_ι, hs]

/-- Induction from the right: a property of `1`, stable under sums, scalars and right
multiplication by a homogeneous generator, holds everywhere. -/
theorem induction_right {C : SuperSymmetricAlgebra 𝓛 → Prop} (one : C 1)
    (add : ∀ s t, C s → C t → C (s + t)) (smul : ∀ (c : k) s, C s → C (c • s))
    (mul_ι : ∀ (q : ZMod 2) (y : L), y ∈ 𝓛 q → ∀ s, C s → C (s * superSymι 𝓛 y))
    (s : SuperSymmetricAlgebra 𝓛) : C s := by
  have key : ∀ t, C (reversal 𝓛 t).unop := by
    intro t
    induction t using induction with
    | one => rw [map_one, MulOpposite.unop_one]; exact one
    | add s t hs ht => rw [map_add, MulOpposite.unop_add]; exact add _ _ hs ht
    | smul c s hs => rw [map_smul, MulOpposite.unop_smul]; exact smul c _ hs
    | ι_mul q y hy s hs => rw [reversal_ι_mul]; exact mul_ι q y hy _ hs
  rw [← reversal_reversal s]
  exact key _

variable {B : LinearMap.BilinForm k L}

/-- The right pairing is the only bilinear form with `P(1, 1) = 1`, `P(1, y t) = 0` and
`P(s x, t) = P(s, ∂_x t)`. -/
theorem pairingRight_unique (hB : IsEvenForm 𝓛 B)
    (P : SuperSymmetricAlgebra 𝓛 →ₗ[k] SuperSymmetricAlgebra 𝓛 →ₗ[k] k) (h1 : P 1 1 = 1)
    (h2 : ∀ y t, P 1 (superSymι 𝓛 y * t) = 0)
    (h3 : ∀ (p : ZMod 2) (x : L), x ∈ 𝓛 p → ∀ D, IsContraction B p x D →
      ∀ s t, P (s * superSymι 𝓛 x) t = P s (D t)) : P = pairingRight B hB := by
  have hQ1 : P 1 = pairingRight B hB 1 := by
    refine linearMap_eq ?_ fun q y hy t _ => ?_
    · rw [h1]
      simp only [pairingRight_apply, map_one, Module.End.one_apply]
    · rw [h2]
      simp only [pairingRight_apply, map_one, Module.End.one_apply, counit_ι_mul]
  refine LinearMap.ext fun s => induction_right (C := fun s => P s = pairingRight B hB s) hQ1
    (fun s t hs ht => by rw [map_add, map_add, hs, ht])
    (fun c s hs => by rw [map_smul, map_smul, hs])
    (fun q y hy s hs => LinearMap.ext fun t => ?_) s
  rw [h3 q y hy _ (isContraction_contractionOp hB hy), hs, pairingRight_apply, pairingRight_apply,
    contractionHom_mul_ι, Module.End.mul_apply]

/-- The metric statement with uniqueness: exactly one pairing has the three right-hand
properties, and it descends to coinvariants against invariants. -/
theorem existsUnique_pairingRight (g : LieSuperalgebra 𝓛) (hB : IsEvenForm 𝓛 B)
    (hBi : IsInvariantForm g B) :
    ∃! P : SuperSymmetricAlgebra 𝓛 →ₗ[k] SuperSymmetricAlgebra 𝓛 →ₗ[k] k,
      (P 1 1 = 1 ∧ (∀ y t, P 1 (superSymι 𝓛 y * t) = 0) ∧
        ∀ (p : ZMod 2) (x : L), x ∈ 𝓛 p → ∀ D, IsContraction B p x D →
          ∀ s t, P (s * superSymι 𝓛 x) t = P s (D t)) ∧
      ∀ s ∈ superCoinvariantRel g, ∀ t ∈ superInvariants g, P s t = 0 := by
  obtain ⟨P, h1, h2, h3, h4⟩ := superPairingRightStatement_holds g B hB hBi
  have hP := pairingRight_unique hB P h1 h2 h3
  subst hP
  exact ⟨_, ⟨⟨h1, h2, h3⟩, h4⟩, fun Q hQ => pairingRight_unique hB Q hQ.1.1 hQ.1.2.1 hQ.1.2.2⟩

end SuperSymmetricAlgebra

end KontsevichCarriers

end

