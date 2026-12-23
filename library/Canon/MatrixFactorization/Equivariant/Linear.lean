import Canon.MatrixFactorization.Equivariant.Category

/-!
# Linearity over the scalar forms

Cochains are a module over the scalar forms, a field acts linearly up to the sign of its parity,
and the total operator is a derivation.  So an identity between such operators holds on all
cochains as soon as it holds on constants.
-/

noncomputable section

namespace MatrixFactorization

namespace Forms

variable {I : Type*} [LinearOrder I] {Z : Type*} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The product of a scalar form and a form with values in a vector space. -/
abbrev scalarMul (α : Finset I → Z → ℂ) (m : Finset I → Z → V) : Finset I → Z → V :=
  mul (LinearMap.lsmul ℂ V) LinearMap.id α m

/-- The twist of a scalar form by the sign of a parity `p`, once for each generator. -/
def parityTwist (p : ℤ) (α : Finset I → Z → ℂ) : Finset I → Z → ℂ :=
  fun S z => ((-1 : ℂ) ^ p) ^ S.card * α S z

omit [LinearOrder I] in
@[simp] theorem parityTwist_zero (α : Finset I → Z → ℂ) : parityTwist 0 α = α := by
  funext S z
  simp [parityTwist]

omit [LinearOrder I] in
@[simp] theorem parityTwist_one (α : Finset I → Z → ℂ) :
    parityTwist 1 α = totalSign LinearMap.id α := by
  funext S z
  simp [parityTwist, totalSign]

omit [LinearOrder I] in
@[simp] theorem parityTwist_neg_one (α : Finset I → Z → ℂ) :
    parityTwist (-1) α = totalSign LinearMap.id α := by
  funext S z
  simp [parityTwist, totalSign]

omit [LinearOrder I] in
@[simp] theorem parityTwist_parityTwist (p : ℤ) (α : Finset I → Z → ℂ) :
    parityTwist p (parityTwist p α) = α := by
  funext S z
  simp only [parityTwist]
  rw [← mul_assoc, ← mul_pow, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), Even.neg_one_zpow
    ⟨p, rfl⟩, one_pow, one_mul]

theorem single_empty_scalarMul (c : Z → ℂ) (m : Finset I → Z → V) :
    scalarMul (single ∅ c) m = fun S z => c z • m S z := by
  rw [scalarMul, single_empty_mul]
  funext S z
  simp

theorem scalarMul_const (A : Finset I) (a : Z → ℂ) (v : V) :
    scalarMul (single A a) (single ∅ fun _ => v) = single A fun z => a z • v := by
  rw [scalarMul, mul_single, if_pos (Finset.disjoint_empty_right A), Finset.union_empty]
  congr 1
  funext z
  simp

/-- Multiplication by a scalar form commutes with multiplication by functions. -/
theorem scalarMul_smul (α : Finset I → Z → ℂ) (c : Z → ℂ) (m : Finset I → Z → V) :
    scalarMul α (fun S z => c z • m S z) = fun S z => c z • scalarMul α m S z := by
  funext S z
  simp only [scalarMul, mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp [smul_comm (c z)]

variable [Fintype I]

/-- The product of scalar forms and forms is associative. -/
theorem scalarMul_assoc (α β : Finset I → Z → ℂ) (m : Finset I → Z → V) :
    scalarMul (scalarMul α β) m = scalarMul α (scalarMul β m) :=
  mul_assoc' _ _ _ _ _ LinearMap.id _ (fun a b v => by simp [smul_smul, mul_comm])
    (fun _ _ => rfl) α β m

end Forms

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

namespace BorelSpace

variable {S : BorelSpace G R₀ n ℓ} {W W' : Type*} [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W'] {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'}

theorem conjParity_pow_of_parity {p : ℤ} {f : S.Field W W'} (hσ : ∀ w, σ (σ w) = w)
    (hpar : ∀ T z w, σ' (f T z w) = (-1 : ℂ) ^ (p + T.card) • f T z (σ w))
    (T : Finset (Root n ℓ)) (z : S.Point) (k : ℕ) :
    (conjParity σ σ' ^ k) (f T z) = ((-1 : ℂ) ^ (p + T.card)) ^ k • f T z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul]
    ext w
    simp [hpar, hσ, pow_succ, smul_smul]

/-- A field of parity `p` supercommutes with scalar forms. -/
theorem act_scalarMul {p : ℤ} {f : S.Field W W'} (hσ : ∀ w, σ (σ w) = w)
    (hpar : ∀ T z w, σ' (f T z w) = (-1 : ℂ) ^ (p + T.card) • f T z (σ w))
    (α : Finset (Root n ℓ) → S.Point → ℂ) (m : Finset (Root n ℓ) → S.Point → W) :
    S.act σ σ' f (Forms.scalarMul α m) =
      Forms.scalarMul (Forms.parityTwist p α) (S.act σ σ' f m) := by
  let B : (W →ₗ[ℂ] W') →ₗ[ℂ] ℂ →ₗ[ℂ] (W →ₗ[ℂ] W') :=
    (LinearMap.lsmul ℂ (W →ₗ[ℂ] W')).flip
  have h₁ : S.act σ σ' f (Forms.scalarMul α m) =
      Forms.mul (LinearMap.id : (W →ₗ[ℂ] W') →ₗ[ℂ] W →ₗ[ℂ] W') (conjParity σ σ')
        (Forms.mul B (conjParity σ σ') f α) m :=
    (Forms.mul_assoc' B LinearMap.id (LinearMap.lsmul ℂ W) LinearMap.id (conjParity σ σ')
      LinearMap.id (conjParity σ σ') (fun L c v => by simp [B]) (fun L c => by
        ext w; simp [B]) f α m).symm
  have h₂ : Forms.scalarMul (Forms.parityTwist p α) (S.act σ σ' f m) =
      Forms.mul (LinearMap.id : (W →ₗ[ℂ] W') →ₗ[ℂ] W →ₗ[ℂ] W') (conjParity σ σ')
        (Forms.scalarMul (Forms.parityTwist p α) f) m :=
    (Forms.mul_assoc' (LinearMap.lsmul ℂ (W →ₗ[ℂ] W')) LinearMap.id LinearMap.id
      (LinearMap.lsmul ℂ W') LinearMap.id (conjParity σ σ') (conjParity σ σ')
      (fun c L v => by simp) (fun c L => by ext w; simp) (Forms.parityTwist p α) f m).symm
  rw [h₁, h₂]
  congr 1
  funext T z
  simp only [Forms.mul, Forms.scalarMul]
  refine Finset.sum_nbij' (fun U => T \ U) (fun U => T \ U)
    (fun U _ => Finset.mem_powerset.2 Finset.sdiff_subset)
    (fun U _ => Finset.mem_powerset.2 Finset.sdiff_subset)
    (fun U hU => sdiff_sdiff_eq_self (Finset.mem_powerset.1 hU))
    (fun U hU => sdiff_sdiff_eq_self (Finset.mem_powerset.1 hU)) fun U hU => ?_
  rw [sdiff_sdiff_eq_self (Finset.mem_powerset.1 hU), conjParity_pow_of_parity hσ hpar,
    Forms.shuffle_comm (A := T \ U) (B := U) Finset.sdiff_disjoint, Forms.id_pow]
  simp only [B, LinearMap.flip_apply, LinearMap.lsmul_apply, Forms.parityTwist, smul_smul]
  congr 1
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), mul_pow, zpow_natCast, ← pow_mul,
    mul_comm U.card (T \ U).card]
  have : ((-1 : ℂ) ^ ((T \ U).card * U.card)) * (-1) ^ ((T \ U).card * U.card) = 1 := by
    rw [← mul_pow]; simp
  linear_combination ((-1 : ℂ) ^ p) ^ (T \ U).card * Forms.shuffle (T \ U) U * α (T \ U) z * this

/-- An additive property of cochains holds for all once it holds for products of a scalar cochain
and a constant. -/
theorem cochains_induction {P : (Finset (Root n ℓ) → S.Point → W) → Prop}
    {m : Finset (Root n ℓ) → S.Point → W} (hm : m ∈ S.cochains W) (zero : P 0)
    (add : ∀ x y, x ∈ S.cochains W → y ∈ S.cochains W → P x → P y → P (x + y))
    (gen : ∀ α ∈ S.cochains ℂ, ∀ v : W,
      P (Forms.scalarMul α (Forms.single ∅ fun _ => v))) : P m := by
  have hT : ∀ (T : Finset (Root n ℓ)) (g : S.Point → W), g ∈ regularMaps S.ring W →
      Forms.single T g ∈ S.cochains W ∧ P (Forms.single T g) := by
    intro T g hg
    refine regularMaps_induction (P := fun g => Forms.single T g ∈ S.cochains W ∧
      P (Forms.single T g)) hg (fun a ha v => ⟨single_mem_cochains T
        (smul_vec_mem_regularMaps ha v), ?_⟩) fun f g hf hg => ?_
    · rw [← Forms.scalarMul_const]
      exact gen _ (single_mem_cochains T (regularMaps_complex.2 ha)) v
    · have e : Forms.single T (f + g) = Forms.single T f + Forms.single T g := by
        funext U
        by_cases h : U = T
        · subst h; simp [Forms.single_apply_self]
        · simp [Forms.single_apply_ne h]
      rw [e]
      exact ⟨add_mem hf.1 hg.1, add _ _ hf.1 hg.1 hf.2 hg.2⟩
  rw [← Forms.sum_single m]
  exact (Finset.sum_induction _ (fun x => x ∈ S.cochains W ∧ P x)
    (fun x y hx hy => ⟨add_mem hx.1 hy.1, add x y hx.1 hy.1 hx.2 hy.2⟩)
    ⟨Submodule.zero_mem _, zero⟩ fun T _ => hT T (m T) (hm T)).2

theorem const_mem_cochains (v : W) :
    Forms.single ∅ (fun _ : S.Point => v) ∈ S.cochains W :=
  single_mem_cochains ∅ (const_mem_regularMaps v)

theorem scalarMul_mem_cochains {α : Finset (Root n ℓ) → S.Point → ℂ}
    {m : Finset (Root n ℓ) → S.Point → W} (hα : α ∈ S.cochains ℂ) (hm : m ∈ S.cochains W) :
    Forms.scalarMul α m ∈ S.cochains W :=
  mul_mem_cochains _ _ hα hm

theorem parityTwist_mem_cochains (p : ℤ) {α : Finset (Root n ℓ) → S.Point → ℂ}
    (hα : α ∈ S.cochains ℂ) : Forms.parityTwist p α ∈ S.cochains ℂ := fun T =>
  Submodule.smul_mem _ (((-1 : ℂ) ^ p) ^ T.card) (hα T)

/-- The Chevalley–Eilenberg differential is a derivation over scalar forms. -/
theorem ceOn_scalarMul {ρ : Representation ℂ (EquivGroup G n ℓ) W} (hρ : IsRationalRep R₀ ρ)
    (K : Finset (Fin ℓ)) {α : Finset (Root n ℓ) → S.Point → ℂ}
    {m : Finset (Root n ℓ) → S.Point → W} (hα : α ∈ S.cochains ℂ) (hm : m ∈ S.cochains W) :
    S.ceOn ρ K (Forms.scalarMul α m) =
      Forms.scalarMul (S.ceOn (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) K α) m +
        Forms.scalarMul (Forms.totalSign LinearMap.id α) (S.ceOn ρ K m) :=
  ceOn_mul isRationalRep_trivial hρ hρ _ (fun h c w => by simp) (fun _ => rfl) (fun _ _ => rfl)
    hα hm

/-- A field of parity `p` anticommutes or commutes with the sign of the total degree. -/
theorem totalSign_act {p : ℤ} {f : S.Field W W'} (hσ : ∀ w, σ (σ w) = w)
    (hpar : ∀ T z w, σ' (f T z w) = (-1 : ℂ) ^ (p + T.card) • f T z (σ w))
    (m : Finset (Root n ℓ) → S.Point → W) :
    Forms.totalSign σ' (S.act σ σ' f m) = (-1 : ℂ) ^ p • S.act σ σ' f (Forms.totalSign σ m) := by
  funext T z
  simp only [Forms.totalSign, act, Forms.mul, map_sum, Finset.smul_sum, Pi.smul_apply]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hcard : U.card + (T \ U).card = T.card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.mem_powerset.1 hU)]
  simp only [conjParity_pow_of_parity hσ hpar, LinearMap.id_coe, id_eq, LinearMap.smul_apply,
    map_smul, hpar, smul_smul]
  congr 1
  rw [← hcard, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast, pow_add]
  have : ((-1 : ℂ) ^ U.card) * (-1) ^ U.card = 1 := by rw [← mul_pow]; simp
  linear_combination (-1 : ℂ) ^ (T \ U).card * Forms.shuffle U (T \ U) *
    ((-1 : ℂ) ^ p * (-1) ^ U.card) ^ (T \ U).card * (-1 : ℂ) ^ p * this

/-- A field is determined by its action on constants. -/
theorem act_single_const {f : S.Field W W'} (v : W) (T : Finset (Root n ℓ)) (z : S.Point) :
    S.act σ σ' f (Forms.single ∅ fun _ => v) T z = f T z v := by
  rw [act, Forms.mul_single_empty]
  rfl

theorem field_ext_of_const {f g : S.Field W W'}
    (h : ∀ v, S.act σ σ' f (Forms.single ∅ fun _ => v) =
      S.act σ σ' g (Forms.single ∅ fun _ => v)) : f = g := by
  funext T z
  ext v
  rw [← act_single_const (σ := σ) (σ' := σ'), h v, act_single_const]

end BorelSpace

namespace EquivariantFactorization

variable {S : BorelSpace G R₀ n ℓ} {W W' : Type*} [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W'] {ρ : Representation ℂ (EquivGroup G n ℓ) W}
  {ρ' : Representation ℂ (EquivGroup G n ℓ) W'} {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'}
  {d : S.Field W W} {d' : S.Field W' W'}

/-- The total operator is a derivation over scalar forms. -/
theorem totalOp_scalarMul (hρ : IsRationalRep R₀ ρ) (hσ : ∀ w, σ (σ w) = w)
    (hd : ∀ T z w, σ (d T z w) = (-1 : ℂ) ^ (1 + (T.card : ℤ)) • d T z (σ w))
    {α : Finset (Root n ℓ) → S.Point → ℂ} {m : Finset (Root n ℓ) → S.Point → W}
    (hα : α ∈ S.cochains ℂ) (hm : m ∈ S.cochains W) :
    S.totalOp ρ σ d (Forms.scalarMul α m) =
      Forms.scalarMul (S.ce (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) α) m +
        Forms.scalarMul (Forms.totalSign LinearMap.id α) (S.totalOp ρ σ d m) := by
  simp only [BorelSpace.totalOp, BorelSpace.ce, BorelSpace.ceOn_scalarMul hρ _ hα hm,
    BorelSpace.act_scalarMul hσ hd, Forms.parityTwist_one, Forms.scalarMul, Forms.mul_add]
  abel

/-- The square of a total operator is multiplication by `F` once it is so on constants. -/
theorem total_total_of_const {F : S.Point → ℂ} (hρ : IsRationalRep R₀ ρ) (hσ : ∀ w, σ (σ w) = w)
    (hreg : ∀ T w, (fun z => d T z w) ∈ regularMaps S.ring W)
    (hd : ∀ T z w, σ (d T z w) = (-1 : ℂ) ^ (1 + (T.card : ℤ)) • d T z (σ w))
    (h : ∀ v, S.totalOp ρ σ d (S.totalOp ρ σ d (Forms.single ∅ fun _ => v)) =
      S.potentialMul F (Forms.single ∅ fun _ => v))
    (m : Finset (Root n ℓ) → S.Point → W) (hm : m ∈ S.cochains W) :
    S.totalOp ρ σ d (S.totalOp ρ σ d m) = S.potentialMul F m := by
  have hmem : ∀ {x}, x ∈ S.cochains W → S.totalOp ρ σ d x ∈ S.cochains W := fun hx =>
    add_mem (BorelSpace.ceOn_mem_cochains hρ hx) (BorelSpace.act_mem_cochains hreg hx)
  have hadd : ∀ {x y}, x ∈ S.cochains W → y ∈ S.cochains W →
      S.totalOp ρ σ d (x + y) = S.totalOp ρ σ d x + S.totalOp ρ σ d y := fun hx hy => by
    simp only [BorelSpace.totalOp, BorelSpace.ce, BorelSpace.ceOn_add hρ hx hy,
      BorelSpace.act_add]
    abel
  refine BorelSpace.cochains_induction (P := fun m =>
    S.totalOp ρ σ d (S.totalOp ρ σ d m) = S.potentialMul F m) hm ?_ (fun x y hx hy ex ey => ?_)
    fun α hα v => ?_
  · simp [BorelSpace.totalOp, BorelSpace.ce, BorelSpace.ceOn_zero hρ]
    funext T z
    simp [BorelSpace.potentialMul]
  · rw [hadd hx hy, hadd (hmem hx) (hmem hy), ex, ey]
    funext T z
    simp [BorelSpace.potentialMul]
  · have hv := BorelSpace.const_mem_cochains (S := S) v
    have hce : S.ce (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) α ∈ S.cochains ℂ :=
      BorelSpace.ceOn_mem_cochains isRationalRep_trivial hα
    have hts := BorelSpace.totalSign_mem_cochains (LinearMap.id : ℂ →ₗ[ℂ] ℂ) hα
    rw [totalOp_scalarMul hρ hσ hd hα hv,
      hadd (BorelSpace.scalarMul_mem_cochains hce hv)
        (BorelSpace.scalarMul_mem_cochains hts (hmem hv)),
      totalOp_scalarMul hρ hσ hd hce hv, totalOp_scalarMul hρ hσ hd hts (hmem hv), h v]
    have e₁ : S.ce (1 : Representation ℂ (EquivGroup G n ℓ) ℂ)
        (S.ce (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) α) = 0 :=
      BorelSpace.ceOn_ceOn isRationalRep_trivial hα
    have e₂ : Forms.totalSign LinearMap.id (S.ce (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) α) =
        -S.ce (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) (Forms.totalSign LinearMap.id α) :=
      BorelSpace.totalSign_ceOn isRationalRep_trivial (fun _ _ => rfl) hα
    have e₃ : Forms.totalSign LinearMap.id (Forms.totalSign LinearMap.id α) = α := by
      rw [← Forms.parityTwist_one, ← Forms.parityTwist_one, Forms.parityTwist_parityTwist]
    rw [e₁, e₂, e₃]
    simp only [Forms.scalarMul, Forms.zero_mul, Forms.neg_mul]
    rw [zero_add, ← add_assoc, neg_add_cancel, zero_add]
    exact Forms.scalarMul_smul α F _

/-- A field of degree zero commutes with the totals once it does so on constants. -/
theorem comm_of_const {f : S.Field W W'} (hρ : IsRationalRep R₀ ρ) (hρ' : IsRationalRep R₀ ρ')
    (hσ : ∀ w, σ (σ w) = w) (hσ' : ∀ w, σ' (σ' w) = w)
    (hreg : ∀ T w, (fun z => f T z w) ∈ regularMaps S.ring W')
    (hf : ∀ T z w, σ' (f T z w) = (-1 : ℂ) ^ ((0 : ℤ) + T.card) • f T z (σ w))
    (hd : ∀ T z w, σ (d T z w) = (-1 : ℂ) ^ (1 + (T.card : ℤ)) • d T z (σ w))
    (hd' : ∀ T z w, σ' (d' T z w) = (-1 : ℂ) ^ (1 + (T.card : ℤ)) • d' T z (σ' w))
    (h : ∀ v, S.act σ σ' f (S.totalOp ρ σ d (Forms.single ∅ fun _ => v)) =
      S.totalOp ρ' σ' d' (S.act σ σ' f (Forms.single ∅ fun _ => v)))
    (m : Finset (Root n ℓ) → S.Point → W) (hm : m ∈ S.cochains W) :
    S.act σ σ' f (S.totalOp ρ σ d m) = S.totalOp ρ' σ' d' (S.act σ σ' f m) := by
  refine BorelSpace.cochains_induction (P := fun m =>
    S.act σ σ' f (S.totalOp ρ σ d m) = S.totalOp ρ' σ' d' (S.act σ σ' f m)) hm ?_
    (fun x y hx hy ex ey => ?_) fun α hα v => ?_
  · simp [BorelSpace.totalOp, BorelSpace.ce, BorelSpace.ceOn_zero hρ, BorelSpace.ceOn_zero hρ']
  · have hx' := BorelSpace.act_mem_cochains (σ := σ) (σ' := σ') hreg hx
    have hy' := BorelSpace.act_mem_cochains (σ := σ) (σ' := σ') hreg hy
    simp only [BorelSpace.totalOp, BorelSpace.ce, BorelSpace.ceOn_add hρ hx hy,
      BorelSpace.act_add, BorelSpace.ceOn_add hρ' hx' hy'] at ex ey ⊢
    linear_combination (norm := abel) ex + ey
  · have hv := BorelSpace.const_mem_cochains (S := S) v
    rw [totalOp_scalarMul hρ hσ hd hα hv, BorelSpace.act_add, BorelSpace.act_scalarMul hσ hf,
      BorelSpace.act_scalarMul hσ hf, BorelSpace.act_scalarMul hσ hf, h,
      Forms.parityTwist_zero, Forms.parityTwist_zero, Forms.parityTwist_zero,
      totalOp_scalarMul hρ' hσ' hd' hα (BorelSpace.act_mem_cochains hreg hv)]

/-- A homotopy between fields of degree zero is one once it is one on constants. -/
theorem homotopy_of_const {g k : S.Field W W'} (hρ : IsRationalRep R₀ ρ)
    (hρ' : IsRationalRep R₀ ρ') (hσ : ∀ w, σ (σ w) = w) (hσ' : ∀ w, σ' (σ' w) = w)
    (hg : ∀ T z w, σ' (g T z w) = (-1 : ℂ) ^ ((0 : ℤ) + T.card) • g T z (σ w))
    (hkreg : ∀ T w, (fun z => k T z w) ∈ regularMaps S.ring W')
    (hk : ∀ T z w, σ' (k T z w) = (-1 : ℂ) ^ ((-1 : ℤ) + T.card) • k T z (σ w))
    (hd : ∀ T z w, σ (d T z w) = (-1 : ℂ) ^ (1 + (T.card : ℤ)) • d T z (σ w))
    (hd' : ∀ T z w, σ' (d' T z w) = (-1 : ℂ) ^ (1 + (T.card : ℤ)) • d' T z (σ' w))
    (h : ∀ v, S.act σ σ' g (Forms.single ∅ fun _ => v) =
      S.totalOp ρ' σ' d' (S.act σ σ' k (Forms.single ∅ fun _ => v)) +
        S.act σ σ' k (S.totalOp ρ σ d (Forms.single ∅ fun _ => v)))
    (m : Finset (Root n ℓ) → S.Point → W) (hm : m ∈ S.cochains W) :
    S.act σ σ' g m = S.totalOp ρ' σ' d' (S.act σ σ' k m) + S.act σ σ' k (S.totalOp ρ σ d m) := by
  refine BorelSpace.cochains_induction (P := fun m => S.act σ σ' g m =
    S.totalOp ρ' σ' d' (S.act σ σ' k m) + S.act σ σ' k (S.totalOp ρ σ d m)) hm ?_
    (fun x y hx hy ex ey => ?_) fun α hα v => ?_
  · simp [BorelSpace.totalOp, BorelSpace.ce, BorelSpace.ceOn_zero hρ, BorelSpace.ceOn_zero hρ']
  · have hx' := BorelSpace.act_mem_cochains (σ := σ) (σ' := σ') hkreg hx
    have hy' := BorelSpace.act_mem_cochains (σ := σ) (σ' := σ') hkreg hy
    simp only [BorelSpace.totalOp, BorelSpace.ce, BorelSpace.ceOn_add hρ hx hy,
      BorelSpace.act_add, BorelSpace.ceOn_add hρ' hx' hy'] at ex ey ⊢
    linear_combination (norm := abel) ex + ey
  · have hv := BorelSpace.const_mem_cochains (S := S) v
    have hts := BorelSpace.totalSign_mem_cochains (LinearMap.id : ℂ →ₗ[ℂ] ℂ) hα
    have e₂ : Forms.totalSign LinearMap.id (S.ce (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) α) =
        -S.ce (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) (Forms.totalSign LinearMap.id α) :=
      BorelSpace.totalSign_ceOn isRationalRep_trivial (fun _ _ => rfl) hα
    have e₃ : Forms.totalSign LinearMap.id (Forms.totalSign LinearMap.id α) = α := by
      rw [← Forms.parityTwist_one, ← Forms.parityTwist_one, Forms.parityTwist_parityTwist]
    rw [BorelSpace.act_scalarMul hσ hg, BorelSpace.act_scalarMul hσ hk,
      Forms.parityTwist_zero, Forms.parityTwist_neg_one,
      totalOp_scalarMul hρ' hσ' hd' hts (BorelSpace.act_mem_cochains hkreg hv),
      totalOp_scalarMul hρ hσ hd hα hv, BorelSpace.act_add, BorelSpace.act_scalarMul hσ hk,
      BorelSpace.act_scalarMul hσ hk, Forms.parityTwist_neg_one, Forms.parityTwist_neg_one,
      e₂, e₃, h v]
    simp only [Forms.scalarMul, Forms.mul_add, Forms.neg_mul]
    abel

end EquivariantFactorization

end MatrixFactorization
