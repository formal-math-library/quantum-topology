import Canon.Models.KontsevichCarriers.Adjoint

noncomputable section

namespace KontsevichCarriers

namespace SuperSymmetricAlgebra

variable {k L : Type*} [Field k] [AddCommGroup L] [Module k L] {𝓛 : ZMod 2 → Submodule k L}
  [DirectSum.Decomposition 𝓛]

/-- `D` is the superderivation of parity `p` with values `f` on the generators. -/
def IsSuperDerivation (p : ZMod 2) (f : L →ₗ[k] SuperSymmetricAlgebra 𝓛)
    (D : SuperSymmetricAlgebra 𝓛 →ₗ[k] SuperSymmetricAlgebra 𝓛) : Prop :=
  D 1 = 0 ∧ ∀ (q : ZMod 2) (y : L), y ∈ 𝓛 q → ∀ s,
    D (superSymι 𝓛 y * s) = f y * s + (-1 : k) ^ (p.val * q.val) • (superSymι 𝓛 y * D s)

/-- The condition on `f`: `ι y` and `f z` supercommute as if `f z` had parity `p + r`. -/
def IsSuperDerivationData (p : ZMod 2) (f : L →ₗ[k] SuperSymmetricAlgebra 𝓛) : Prop :=
  ∀ (q r : ZMod 2) (y z : L), y ∈ 𝓛 q → z ∈ 𝓛 r →
    superSymι 𝓛 y * f z = (-1 : k) ^ (q.val * (p + r).val) • (f z * superSymι 𝓛 y)

/-- The matrix of a generator: `[[σ^p (ι y), f y], [0, ι y]]`. -/
def derivationGen (p : ZMod 2) (f : L →ₗ[k] SuperSymmetricAlgebra 𝓛) :
    L →ₗ[k] Matrix (Fin 2) (Fin 2) (SuperSymmetricAlgebra 𝓛) where
  toFun y := !![superSymι 𝓛 (parityPow 𝓛 p y), f y; 0, superSymι 𝓛 y]
  map_add' a b := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_smul' c a := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- The generator matrices of homogeneous vectors supercommute. -/
theorem derivationGen_supercomm {p : ZMod 2} {f : L →ₗ[k] SuperSymmetricAlgebra 𝓛}
    (hf : IsSuperDerivationData p f) (q r : ZMod 2) (y z : L) (hy : y ∈ 𝓛 q) (hz : z ∈ 𝓛 r) :
    derivationGen p f y * derivationGen p f z =
      (-1 : k) ^ (q.val * r.val) • (derivationGen p f z * derivationGen p f y) := by
  have h1 := hf q r y z hy hz
  have h2 : f y * superSymι 𝓛 z =
      (-1 : k) ^ (r.val * (p + q).val) • (superSymι 𝓛 z * f y) := by
    rw [hf r q z y hz hy, smul_smul, sign_mul_self, one_smul]
  simp only [derivationGen, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_fin_two, Matrix.smul_of,
    Matrix.smul_cons, Matrix.smul_empty, parityPow_of_mem 𝓛 p hy, parityPow_of_mem 𝓛 p hz,
    map_smul, mul_zero, zero_mul, add_zero, zero_add, smul_zero]
  congr 3
  · rw [smul_mul_smul_comm, smul_mul_smul_comm, ι_mul_ι 𝓛 hy hz, smul_smul, smul_smul,
      mul_comm (_ * _) ((-1 : k) ^ (q.val * r.val)), mul_comm ((-1 : k) ^ (p.val * r.val))]
  · rw [smul_mul_assoc, smul_mul_assoc, h1, h2, smul_smul, smul_add, smul_smul, sign_add_right,
      sign_add_right, mul_comm q.val p.val, mul_comm r.val p.val]
    have h3 : (-1 : k) ^ (p.val * q.val) * ((-1) ^ (p.val * q.val) * (-1) ^ (q.val * r.val)) =
        (-1) ^ (q.val * r.val) := by
      rw [← mul_assoc, sign_mul_self, one_mul]
    rw [h3, add_comm, mul_comm r.val q.val, mul_comm ((-1 : k) ^ (p.val * r.val))]
  · rw [ι_mul_ι 𝓛 hy hz]

/-- The algebra map `S(L) → M₂(S(L))` of the generator matrices. -/
def derivationMatrix {p : ZMod 2} {f : L →ₗ[k] SuperSymmetricAlgebra 𝓛}
    (hf : IsSuperDerivationData p f) :
    SuperSymmetricAlgebra 𝓛 →ₐ[k] Matrix (Fin 2) (Fin 2) (SuperSymmetricAlgebra 𝓛) :=
  lift (derivationGen p f) fun q r y z hy hz => derivationGen_supercomm hf q r y z hy hz

/-- The lower row of `derivationMatrix` is `(0, s)`. -/
theorem derivationMatrix_lower {p : ZMod 2} {f : L →ₗ[k] SuperSymmetricAlgebra 𝓛}
    (hf : IsSuperDerivationData p f) (s : SuperSymmetricAlgebra 𝓛) :
    derivationMatrix hf s 1 0 = 0 ∧ derivationMatrix hf s 1 1 = s := by
  induction s using induction with
  | one => simp
  | add s t hs ht => simp [hs.1, hs.2, ht.1, ht.2]
  | smul c s hs => simp [hs.1, hs.2]
  | ι_mul q y hy s hs =>
    rw [map_mul, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, hs.1,
      hs.2, derivationMatrix, lift_ι]
    simp [derivationGen]

/-- The superderivation of parity `p` with values `f` on generators: the `(0, 1)` entry of
`derivationMatrix`. -/
def superDerivation {p : ZMod 2} {f : L →ₗ[k] SuperSymmetricAlgebra 𝓛}
    (hf : IsSuperDerivationData p f) :
    SuperSymmetricAlgebra 𝓛 →ₗ[k] SuperSymmetricAlgebra 𝓛 where
  toFun s := derivationMatrix hf s 0 1
  map_add' s t := by simp
  map_smul' c s := by simp

/-- `superDerivation hf` is a superderivation of parity `p` with values `f`. -/
theorem isSuperDerivation_superDerivation {p : ZMod 2} {f : L →ₗ[k] SuperSymmetricAlgebra 𝓛}
    (hf : IsSuperDerivationData p f) : IsSuperDerivation p f (superDerivation hf) := by
  refine ⟨by simp [superDerivation], fun q y hy s => ?_⟩
  have hs := (derivationMatrix_lower hf s).2
  simp only [superDerivation, LinearMap.coe_mk, AddHom.coe_mk, map_mul, Matrix.mul_apply,
    Fin.sum_univ_two] at hs ⊢
  rw [hs, derivationMatrix, lift_ι]
  simp only [derivationGen, LinearMap.coe_mk, AddHom.coe_mk, parityPow_of_mem 𝓛 p hy, map_smul]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, smul_mul_assoc]
  rw [add_comm]

/-- Two superderivations of parity `p` with the same values on generators agree. -/
theorem isSuperDerivation_unique {p : ZMod 2} {f : L →ₗ[k] SuperSymmetricAlgebra 𝓛}
    {D E : SuperSymmetricAlgebra 𝓛 →ₗ[k] SuperSymmetricAlgebra 𝓛}
    (hD : IsSuperDerivation p f D) (hE : IsSuperDerivation p f E) : D = E :=
  linearMap_eq (hD.1.trans hE.1.symm) fun q y hy s hs => by
    rw [hD.2 q y hy s, hE.2 q y hy s, hs]

/-- The matrix trick: for admissible values `f` there is exactly one superderivation of
parity `p` with values `f` on generators. -/
theorem existsUnique_isSuperDerivation {p : ZMod 2} {f : L →ₗ[k] SuperSymmetricAlgebra 𝓛}
    (hf : IsSuperDerivationData p f) : ∃! D, IsSuperDerivation p f D :=
  ⟨superDerivation hf, isSuperDerivation_superDerivation hf,
    fun _ hE => isSuperDerivation_unique hE (isSuperDerivation_superDerivation hf)⟩

/-- The superadjoint action is the superderivation with values `ι [x, y]`. -/
theorem isSuperAdjoint_iff (g : LieSuperalgebra 𝓛) (p : ZMod 2) (x : L)
    (D : SuperSymmetricAlgebra 𝓛 →ₗ[k] SuperSymmetricAlgebra 𝓛) :
    IsSuperAdjoint g p x D ↔ IsSuperDerivation p (superSymι 𝓛 ∘ₗ g.bracket x) D :=
  Iff.rfl

/-- The values `ι [x, y]` of the superadjoint action are admissible. -/
theorem isSuperDerivationData_bracket (g : LieSuperalgebra 𝓛) {p : ZMod 2} {x : L}
    (hx : x ∈ 𝓛 p) : IsSuperDerivationData p (superSymι 𝓛 ∘ₗ g.bracket x) :=
  fun _ r _ z hy hz => ι_mul_ι 𝓛 hy (g.bracket_mem p r x z hx hz)

/-- A contraction is the superderivation with values `B(x, y) • 1`. -/
theorem isContraction_iff (B : LinearMap.BilinForm k L) (p : ZMod 2) (x : L)
    (D : SuperSymmetricAlgebra 𝓛 →ₗ[k] SuperSymmetricAlgebra 𝓛) :
    IsContraction B p x D ↔
      IsSuperDerivation p (Algebra.linearMap k (SuperSymmetricAlgebra 𝓛) ∘ₗ B x) D := by
  simp only [IsContraction, IsSuperDerivation, LinearMap.comp_apply, Algebra.linearMap_apply,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

end SuperSymmetricAlgebra

end KontsevichCarriers

end

noncomputable section

namespace KontsevichCarriers

namespace SuperSymmetricAlgebra

variable {k L : Type*} [Field k] [AddCommGroup L] [Module k L] {𝓛 : ZMod 2 → Submodule k L}
  [DirectSum.Decomposition 𝓛]

/-- The super-Jacobi identity in derivation form. -/
theorem bracket_bracket (g : LieSuperalgebra 𝓛) {p q r : ZMod 2} {x y z : L} (hx : x ∈ 𝓛 p)
    (hy : y ∈ 𝓛 q) (hz : z ∈ 𝓛 r) :
    g.bracket (g.bracket x y) z =
      g.bracket x (g.bracket y z) - (-1 : k) ^ (p.val * q.val) • g.bracket y (g.bracket x z) := by
  have hj := g.jacobi p q r x y z hx hy hz
  rw [g.skew (q + r) p (g.bracket y z) x (g.bracket_mem q r y z hy hz) hx,
    g.skew (r + p) q (g.bracket z x) y (g.bracket_mem r p z x hz hx) hy,
    g.skew r p z x hz hx] at hj
  simp only [map_neg, map_smul, smul_neg, neg_neg, smul_smul] at hj
  rw [sign_add_left, sign_add_left] at hj
  have h2 : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
  have v1 : (1 : ZMod 2).val = 1 := rfl
  rcases h2 p with rfl | rfl <;> rcases h2 q with rfl | rfl <;> rcases h2 r with rfl | rfl <;>
    simp only [ZMod.val_zero, v1, mul_zero, mul_one, pow_zero, pow_one, neg_neg, mul_neg,
      one_smul, neg_smul] at hj ⊢ <;>
    first
    | linear_combination (norm := module) hj
    | linear_combination (norm := module) -hj

/-- The supercommutator `D E - (-1)^(p q) E D` of the actions of `x` and `y` satisfies the
defining equations of the action of `[x, y]`. -/
theorem isSuperAdjoint_supercommutator (g : LieSuperalgebra 𝓛) {p q : ZMod 2} {x y : L}
    (hx : x ∈ 𝓛 p) (hy : y ∈ 𝓛 q) {D E : SuperSymmetricAlgebra 𝓛 →ₗ[k] SuperSymmetricAlgebra 𝓛}
    (hD : IsSuperAdjoint g p x D) (hE : IsSuperAdjoint g q y E) :
    IsSuperAdjoint g (p + q) (g.bracket x y) (D ∘ₗ E - (-1 : k) ^ (p.val * q.val) • (E ∘ₗ D)) := by
  refine ⟨?_, fun r z hz s => ?_⟩
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, hD.1, hE.1,
      map_zero, smul_zero, sub_self]
  have hyz := g.bracket_mem q r y z hy hz
  have hxz := g.bracket_mem p r x z hx hz
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  rw [hE.2 r z hz s, hD.2 r z hz s, map_add, map_add, map_smul, map_smul, hD.2 _ _ hyz s,
    hD.2 r z hz (E s), hE.2 _ _ hxz s, hE.2 r z hz (D s), bracket_bracket g hx hy hz, map_sub,
    map_smul, sub_mul, smul_mul_assoc, mul_sub, mul_smul_comm, sign_add_left, sign_add_right,
    sign_add_right]
  have h2 : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
  have v1 : (1 : ZMod 2).val = 1 := rfl
  rcases h2 p with rfl | rfl <;> rcases h2 q with rfl | rfl <;> rcases h2 r with rfl | rfl <;>
    simp only [ZMod.val_zero, v1, mul_zero, mul_one, pow_zero, pow_one, neg_neg, mul_neg,
      one_smul, neg_smul] <;>
    module

/-- The action is one of the Lie superalgebra: `D_{[x,y]} = D_x D_y - (-1)^{p q} D_y D_x`. -/
theorem superAdjointBracketStatement_holds (g : LieSuperalgebra 𝓛) :
    superAdjointBracketStatement g :=
  fun _ _ _ _ _ _ _ hx hy hD hE hF =>
    isSuperAdjoint_unique hF (isSuperAdjoint_supercommutator g hx hy hD hE)

/-- The invariants are the common kernel of the constructed actions. -/
theorem mem_superInvariants_iff (g : LieSuperalgebra 𝓛) (s : SuperSymmetricAlgebra 𝓛) :
    s ∈ superInvariants g ↔ ∀ (p : ZMod 2) (x : L) (hx : x ∈ 𝓛 p), superAdjoint g hx s = 0 := by
  simp only [superInvariants, Submodule.mem_iInf, LinearMap.mem_ker]
  refine ⟨fun h p x hx => h p x hx _ (isSuperAdjoint_superAdjoint g hx),
    fun h p x hx D hD => ?_⟩
  rw [isSuperAdjoint_unique hD (isSuperAdjoint_superAdjoint g hx)]
  exact h p x hx

/-- The coinvariant relations are spanned by the images of the constructed actions. -/
theorem superCoinvariantRel_eq (g : LieSuperalgebra 𝓛) :
    superCoinvariantRel g = Submodule.span k
      (⋃ (p : ZMod 2) (x : L) (hx : x ∈ 𝓛 p), Set.range (superAdjoint g hx)) := by
  unfold superCoinvariantRel
  congr 1
  ext u
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨p, x, hx, D, hD, hu⟩
    rw [isSuperAdjoint_unique hD (isSuperAdjoint_superAdjoint g hx)] at hu
    exact ⟨p, x, hx, hu⟩
  · rintro ⟨p, x, hx, hu⟩
    exact ⟨p, x, hx, _, isSuperAdjoint_superAdjoint g hx, hu⟩

end SuperSymmetricAlgebra

end KontsevichCarriers

end

noncomputable section

namespace KontsevichCarriers

namespace SuperSymmetricAlgebra

variable {k L : Type*} [Field k] [AddCommGroup L] [Module k L] {𝓛 : ZMod 2 → Submodule k L}
  [DirectSum.Decomposition 𝓛]

variable (𝓛) in
/-- The form `B` is even: it pairs homogeneous vectors of different parities to zero. -/
def IsEvenForm (B : LinearMap.BilinForm k L) : Prop :=
  ∀ (p q : ZMod 2) (x y : L), x ∈ 𝓛 p → y ∈ 𝓛 q → p ≠ q → B x y = 0

variable {B : LinearMap.BilinForm k L}

/-- The scalar values `B(x, ·)` of a contraction are admissible for the matrix trick. -/
theorem isSuperDerivationData_contraction (hB : IsEvenForm 𝓛 B) {p : ZMod 2} {x : L}
    (hx : x ∈ 𝓛 p) :
    IsSuperDerivationData p (Algebra.linearMap k (SuperSymmetricAlgebra 𝓛) ∘ₗ B x) := by
  intro q r y z hy hz
  simp only [LinearMap.comp_apply, Algebra.linearMap_apply]
  by_cases h : p = r
  · subst h
    have h2 : ∀ s : ZMod 2, s + s = 0 := by decide
    rw [h2 p, ZMod.val_zero, mul_zero, pow_zero, one_smul]
    exact (Algebra.commutes _ _).symm
  · rw [hB p r x z hx hz h, map_zero, mul_zero, zero_mul, smul_zero]

/-- The contraction by `B(x, ·)`, built directly as the superderivation of the matrix trick. -/
def contraction (hB : IsEvenForm 𝓛 B) {p : ZMod 2} {x : L} (hx : x ∈ 𝓛 p) :
    SuperSymmetricAlgebra 𝓛 →ₗ[k] SuperSymmetricAlgebra 𝓛 :=
  superDerivation (isSuperDerivationData_contraction hB hx)

/-- The built contraction is a contraction. -/
theorem isContraction_contraction (hB : IsEvenForm 𝓛 B) {p : ZMod 2} {x : L} (hx : x ∈ 𝓛 p) :
    IsContraction B p x (contraction hB hx) :=
  (isContraction_iff B p x _).2 (isSuperDerivation_superDerivation _)

/-- Two contractions of the same parity by the same vector agree. -/
theorem isContraction_unique {p : ZMod 2} {x : L}
    {D E : SuperSymmetricAlgebra 𝓛 →ₗ[k] SuperSymmetricAlgebra 𝓛}
    (hD : IsContraction B p x D) (hE : IsContraction B p x E) : D = E :=
  isSuperDerivation_unique ((isContraction_iff B p x D).1 hD) ((isContraction_iff B p x E).1 hE)

/-- For an even form, each homogeneous vector has exactly one contraction. -/
theorem existsUnique_isContraction (B : LinearMap.BilinForm k L) (hB : IsEvenForm 𝓛 B)
    {p : ZMod 2} {x : L} (hx : x ∈ 𝓛 p) : ∃! D, IsContraction (𝓛 := 𝓛) B p x D :=
  ⟨contraction hB hx, isContraction_contraction hB hx,
    fun _ hE => isContraction_unique hE (isContraction_contraction hB hx)⟩

/-- The zero map is the contraction by the zero vector, in either parity. -/
theorem isContraction_zero (p : ZMod 2) : IsContraction (𝓛 := 𝓛) B p 0 0 :=
  ⟨LinearMap.zero_apply _, fun q y hy s => by simp⟩

/-- Contractions add with their vectors. -/
theorem isContraction_add {p : ZMod 2} {x y : L}
    {D E : SuperSymmetricAlgebra 𝓛 →ₗ[k] SuperSymmetricAlgebra 𝓛}
    (hD : IsContraction B p x D) (hE : IsContraction B p y E) :
    IsContraction B p (x + y) (D + E) := by
  refine ⟨by rw [LinearMap.add_apply, hD.1, hE.1, add_zero], fun q z hz s => ?_⟩
  rw [LinearMap.add_apply, hD.2 q z hz s, hE.2 q z hz s, LinearMap.add_apply, map_add,
    LinearMap.add_apply, add_smul, mul_add, smul_add]
  abel

/-- Contractions scale with their vectors. -/
theorem isContraction_smul (c : k) {p : ZMod 2} {x : L}
    {D : SuperSymmetricAlgebra 𝓛 →ₗ[k] SuperSymmetricAlgebra 𝓛}
    (hD : IsContraction B p x D) : IsContraction B p (c • x) (c • D) := by
  refine ⟨by rw [LinearMap.smul_apply, hD.1, smul_zero], fun q z hz s => ?_⟩
  simp only [LinearMap.smul_apply, hD.2 q z hz s, map_smul, smul_eq_mul, mul_smul_comm]
  module

/-- Two contractions by homogeneous vectors supercommute: `∂_x ∂_y = (-1)^(p q) ∂_y ∂_x`. -/
theorem contraction_supercomm (hB : IsEvenForm 𝓛 B) {p q : ZMod 2} {x y : L} (hx : x ∈ 𝓛 p)
    (hy : y ∈ 𝓛 q) {D E : SuperSymmetricAlgebra 𝓛 →ₗ[k] SuperSymmetricAlgebra 𝓛}
    (hD : IsContraction B p x D) (hE : IsContraction B q y E) :
    D ∘ₗ E = (-1 : k) ^ (p.val * q.val) • (E ∘ₗ D) := by
  have hC : IsSuperDerivation (p + q) 0 (D ∘ₗ E - (-1 : k) ^ (p.val * q.val) • (E ∘ₗ D)) := by
    refine ⟨?_, fun r z hz s => ?_⟩
    · simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, hD.1, hE.1,
        map_zero, smul_zero, sub_self]
    have hxz : p ≠ r → B x z = 0 := hB p r x z hx hz
    have hyz : q ≠ r → B y z = 0 := hB q r y z hy hz
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.zero_apply, zero_mul, zero_add, hE.2 r z hz s, hD.2 r z hz s, map_add, map_smul]
    rw [hD.2 r z hz (E s), hE.2 r z hz (D s), mul_sub, mul_smul_comm, sign_add_left]
    have h2 : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
    have v1 : (1 : ZMod 2).val = 1 := rfl
    rcases h2 p with rfl | rfl <;> rcases h2 q with rfl | rfl <;> rcases h2 r with rfl | rfl <;>
      simp only [ZMod.val_zero, v1, mul_zero, mul_one, pow_zero, pow_one, neg_neg, mul_neg,
        one_smul, neg_smul] at hxz hyz ⊢ <;>
      (try rw [hxz (by decide)]) <;> (try rw [hyz (by decide)]) <;> module
  have h0 : IsSuperDerivation (p + q) (0 : L →ₗ[k] SuperSymmetricAlgebra 𝓛) 0 :=
    ⟨LinearMap.zero_apply _, fun r z hz s => by simp⟩
  exact sub_eq_zero.1 (isSuperDerivation_unique hC h0)

end SuperSymmetricAlgebra

end KontsevichCarriers

end

