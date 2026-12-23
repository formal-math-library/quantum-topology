import Canon.MatrixFactorization.Equivariant.TensorForms

/-!
# Tensor products of equivariant matrix factorizations

The tensor product of factorizations of `F` and of `F'` on one space is one of `F + F'`: the
representations are tensored, the differentials and the corrections are added with the Koszul
sign, and it is a functor of two variables on the homotopy categories.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

namespace BorelSpace

variable {S : BorelSpace G R₀ n ℓ} {W W' V V' : Type*} [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W'] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {ρ : Representation ℂ (EquivGroup G n ℓ) W} {ρ' : Representation ℂ (EquivGroup G n ℓ) W'}
  {θ : Representation ℂ (EquivGroup G n ℓ) V} {θ' : Representation ℂ (EquivGroup G n ℓ) V'}
  {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'} {τ : V →ₗ[ℂ] V} {τ' : V' →ₗ[ℂ] V'}

theorem IsHomogeneous.leftField {p : ℤ} {f : S.Field W W'}
    (hf : S.IsHomogeneous ρ σ ρ' σ' p f) :
    S.IsHomogeneous (ρ.tprod θ) (TensorProduct.map σ τ) (ρ'.tprod θ) (TensorProduct.map σ' τ) p
      (S.leftField V f) where
  regular T t := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]; exact Submodule.zero_mem _
    | tmul w v =>
      exact linearMap_comp_mem_regularMaps ((TensorProduct.mk ℂ W' V).flip v) (hf.regular T w)
    | add a b ha hb => simpa [Pi.add_def] using add_mem ha hb
  parity T z t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul w v => simp [BorelSpace.leftField, hf.parity, TensorProduct.smul_tmul']
    | add a b ha hb => simp [ha, hb]
  equivariant s T z t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul w v =>
      simp [BorelSpace.leftField, Representation.tprod_apply, hf.equivariant,
        TensorProduct.smul_tmul']
    | add a b ha hb => simp only [map_add, ha, hb, smul_add]

theorem IsHomogeneous.rightField {p : ℤ} {g : S.Field V V'}
    (hg : S.IsHomogeneous θ τ θ' τ' p g) (hσρ : ∀ h w, σ (ρ h w) = ρ h (σ w)) :
    S.IsHomogeneous (ρ.tprod θ) (TensorProduct.map σ τ) (ρ.tprod θ') (TensorProduct.map σ τ') p
      (S.rightField σ p g) where
  regular T t := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]; exact Submodule.zero_mem _
    | tmul w v =>
      exact linearMap_comp_mem_regularMaps
        (TensorProduct.mk ℂ W V' ((σ ^ (p + T.card).natAbs) w)) (hg.regular T v)
    | add a b ha hb => simpa [Pi.add_def] using add_mem ha hb
  parity T z t := by
    have hk : ∀ (k : ℕ) w, σ ((σ ^ k) w) = (σ ^ k) (σ w) := fun k w => by
      rw [← Module.End.mul_apply, ← pow_succ', pow_succ, Module.End.mul_apply]
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul w v => simp [BorelSpace.rightField, hg.parity, hk]
    | add a b ha hb => simp [ha, hb]
  equivariant s T z t := by
    have hk : ∀ (k : ℕ) h w, (σ ^ k) (ρ h w) = ρ h ((σ ^ k) w) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => intro h w; simp [pow_succ', ih, hσρ]
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul w v => simp [BorelSpace.rightField, Representation.tprod_apply, hg.equivariant, hk]
    | add a b ha hb => simp only [map_add, ha, hb, smul_add]

theorem isRationalRep_tprod (hρ : IsRationalRep R₀ ρ) (hθ : IsRationalRep R₀ θ) :
    IsRationalRep R₀ (ρ.tprod θ) := fun t => by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]; exact Submodule.zero_mem _
  | tmul w v =>
    simpa [Representation.tprod_apply] using
      bilinear_mem_regularMaps (TensorProduct.mk ℂ W V) (hρ w) (hθ v)
  | add a b ha hb => simpa [Pi.add_def] using add_mem ha hb

theorem tensor_mem_cochains {x : Finset (Root n ℓ) → S.Point → W}
    {y : Finset (Root n ℓ) → S.Point → V} (hx : x ∈ S.cochains W) (hy : y ∈ S.cochains V) :
    Forms.tensor σ x y ∈ S.cochains (W ⊗[ℂ] V) :=
  mul_mem_cochains _ _ hx hy

/-- Two additive operators on cochains agree on constants once they agree on exterior products of
constants. -/
theorem eq_of_tensor_const {U : Type*} [AddCommGroup U] (σ : W →ₗ[ℂ] W)
    (P Q : (Finset (Root n ℓ) → S.Point → W ⊗[ℂ] V) → U) (hP0 : P 0 = 0) (hQ0 : Q 0 = 0)
    (hP : ∀ a b, a ∈ S.cochains (W ⊗[ℂ] V) → b ∈ S.cochains (W ⊗[ℂ] V) → P (a + b) = P a + P b)
    (hQ : ∀ a b, a ∈ S.cochains (W ⊗[ℂ] V) → b ∈ S.cochains (W ⊗[ℂ] V) → Q (a + b) = Q a + Q b)
    (h : ∀ w v, P (Forms.tensor σ (Forms.single ∅ fun _ => w) (Forms.single ∅ fun _ => v)) =
      Q (Forms.tensor σ (Forms.single ∅ fun _ => w) (Forms.single ∅ fun _ => v)))
    (t : W ⊗[ℂ] V) : P (Forms.single ∅ fun _ => t) = Q (Forms.single ∅ fun _ => t) := by
  induction t using TensorProduct.induction_on with
  | zero =>
    have e : Forms.single (∅ : Finset (Root n ℓ)) (fun _ : S.Point => (0 : W ⊗[ℂ] V)) = 0 := by
      funext T z
      by_cases hT : T = ∅ <;> simp [Forms.single, hT]
    rw [e, hP0, hQ0]
  | tmul w v => simpa only [Forms.tensor_const] using h w v
  | add a b ha hb =>
    have e : Forms.single (∅ : Finset (Root n ℓ)) (fun _ : S.Point => a + b) =
        Forms.single ∅ (fun _ => a) + Forms.single ∅ (fun _ => b) := by
      funext T z
      by_cases hT : T = ∅ <;> simp [Forms.single, hT]
    rw [e, hP _ _ (const_mem_cochains a) (const_mem_cochains b),
      hQ _ _ (const_mem_cochains a) (const_mem_cochains b), ha, hb]

end BorelSpace

namespace EquivariantFactorization

variable {S : BorelSpace G R₀ n ℓ} {F F' : S.Point → ℂ}

/-- The differential of a tensor product. -/
def tensorDiff (X : MixedFactorization S F) (Y : MixedFactorization S F') :
    S.Field (X.carrier ⊗[ℂ] Y.carrier) (X.carrier ⊗[ℂ] Y.carrier) :=
  S.leftField Y.carrier X.diff + S.rightField X.sign 1 Y.diff

/-- The parity of a tensor product. -/
abbrev tensorSign (X : MixedFactorization S F) (Y : MixedFactorization S F') :
    X.carrier ⊗[ℂ] Y.carrier →ₗ[ℂ] X.carrier ⊗[ℂ] Y.carrier :=
  TensorProduct.map X.sign Y.sign

/-- The total operator of a tensor product. -/
abbrev tensorTotal (X : MixedFactorization S F) (Y : MixedFactorization S F') :
    (Finset (Root n ℓ) → S.Point → X.carrier ⊗[ℂ] Y.carrier) →
      Finset (Root n ℓ) → S.Point → X.carrier ⊗[ℂ] Y.carrier :=
  S.totalOp (X.rep.tprod Y.rep) (tensorSign X Y) (tensorDiff X Y)

theorem tensorSign_tensorSign (X : MixedFactorization S F)
    (Y : MixedFactorization S F') (t : X.carrier ⊗[ℂ] Y.carrier) :
    tensorSign X Y (tensorSign X Y t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul w v => simp [X.sign_sign, Y.sign_sign]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem isHomogeneous_tensorDiff (X : MixedFactorization S F)
    (Y : MixedFactorization S F') :
    S.IsHomogeneous (X.rep.tprod Y.rep) (TensorProduct.map X.sign Y.sign) (X.rep.tprod Y.rep)
      (TensorProduct.map X.sign Y.sign) 1 (tensorDiff X Y) :=
  X.homogeneous.leftField.add (Y.homogeneous.rightField X.sign_rep)

/-- The total operator of a tensor product is a derivation of exterior products. -/
theorem totalOp_tensor (X : MixedFactorization S F) (Y : MixedFactorization S F')
    {x : Finset (Root n ℓ) → S.Point → X.carrier} {y : Finset (Root n ℓ) → S.Point → Y.carrier}
    (hx : x ∈ S.cochains X.carrier) (hy : y ∈ S.cochains Y.carrier) :
    S.totalOp (X.rep.tprod Y.rep) (TensorProduct.map X.sign Y.sign) (tensorDiff X Y)
        (Forms.tensor X.sign x y) =
      Forms.tensor X.sign (X.total x) y +
        Forms.tensor X.sign (Forms.totalSign X.sign x) (Y.total y) := by
  have hce := BorelSpace.ceOn_mul (K := Finset.univ) X.rational Y.rational
    (BorelSpace.isRationalRep_tprod X.rational Y.rational)
    (TensorProduct.mk ℂ X.carrier Y.carrier)
    (fun h v w => by simp [Representation.tprod_apply]) X.sign_sign X.sign_rep hx hy
  show S.ce _ _ + S.act _ _ _ _ = Forms.tensor _ (S.ce _ _ + S.act _ _ _ _) y +
    Forms.tensor _ _ (S.ce _ _ + S.act _ _ _ _)
  rw [BorelSpace.ce, hce, tensorDiff, BorelSpace.add_act,
    BorelSpace.act_leftField X.sign_sign Y.sign_sign,
    BorelSpace.act_rightField X.sign_sign Y.sign_sign Y.homogeneous.parity, Forms.passing_one]
  simp only [Forms.tensor, BorelSpace.ce, Forms.add_mul, Forms.mul_add]
  abel

/-- The total operator anticommutes with the sign of the total degree. -/
theorem totalSign_total (X : MixedFactorization S F)
    {x : Finset (Root n ℓ) → S.Point → X.carrier} (hx : x ∈ S.cochains X.carrier) :
    Forms.totalSign X.sign (X.total x) = -X.total (Forms.totalSign X.sign x) := by
  show Forms.totalSign X.sign (S.ce _ x + S.act _ _ _ x) = -(S.ce _ _ + S.act _ _ _ _)
  rw [Forms.totalSign_add, BorelSpace.ce, BorelSpace.totalSign_ceOn X.rational X.sign_rep hx,
    BorelSpace.totalSign_act X.sign_sign X.homogeneous.parity, zpow_one, neg_smul, one_smul,
    BorelSpace.ce, neg_add]

theorem totalSign_totalSign (X : MixedFactorization S F)
    (x : Finset (Root n ℓ) → S.Point → X.carrier) :
    Forms.totalSign X.sign (Forms.totalSign X.sign x) = x := by
  funext T z
  simp [Forms.totalSign, X.sign_sign, smul_smul, ← mul_pow]

theorem totalOp_add_of_mem {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup G n ℓ) W} (hρ : IsRationalRep R₀ ρ) (σ : W →ₗ[ℂ] W)
    (d : S.Field W W) {a b : Finset (Root n ℓ) → S.Point → W} (ha : a ∈ S.cochains W)
    (hb : b ∈ S.cochains W) :
    S.totalOp ρ σ d (a + b) = S.totalOp ρ σ d a + S.totalOp ρ σ d b := by
  simp only [BorelSpace.totalOp, BorelSpace.ce, BorelSpace.ceOn_add hρ ha hb, BorelSpace.act_add]
  abel

theorem totalOp_zero {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup G n ℓ) W} (hρ : IsRationalRep R₀ ρ) (σ : W →ₗ[ℂ] W)
    (d : S.Field W W) : S.totalOp ρ σ d 0 = 0 := by
  simp [BorelSpace.totalOp, BorelSpace.ce, BorelSpace.ceOn_zero hρ]

theorem tensorSign_rep (X : MixedFactorization S F) (Y : MixedFactorization S F')
    (h : EquivGroup G n ℓ) (t : X.carrier ⊗[ℂ] Y.carrier) :
    tensorSign X Y (X.rep.tprod Y.rep h t) = X.rep.tprod Y.rep h (tensorSign X Y t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul w v => simp [Representation.tprod_apply, X.sign_rep, Y.sign_rep]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The sum of the filtrations of the factors is raised by the corrections of a tensor product. -/
theorem filtered_tensorDiff (X : MixedFactorization S F)
    (Y : MixedFactorization S F') :
    ∃ (N : ℕ) (Γ : ℕ → Submodule ℂ (X.carrier ⊗[ℂ] Y.carrier)), Γ 0 = ⊤ ∧ Γ N = ⊥ ∧ Antitone Γ ∧
      (∀ k h, ∀ t ∈ Γ k, X.rep.tprod Y.rep h t ∈ Γ k) ∧ (∀ k, ∀ t ∈ Γ k, tensorSign X Y t ∈ Γ k) ∧
      ∀ T : Finset (Root n ℓ), T ≠ ∅ → ∀ z k, ∀ t ∈ Γ k, tensorDiff X Y T z t ∈ Γ (k + 1) := by
  obtain ⟨N, Φ, h0, hN, hanti, hrep, hsign, hraise⟩ := X.filtered
  obtain ⟨M, Ψ, h0', hM, hanti', hrep', hsign', hraise'⟩ := Y.filtered
  let Γ : ℕ → Submodule ℂ (X.carrier ⊗[ℂ] Y.carrier) := fun k =>
    Submodule.span ℂ {t | ∃ a b w v, k ≤ a + b ∧ w ∈ Φ a ∧ v ∈ Ψ b ∧ t = w ⊗ₜ[ℂ] v}
  have hσk : ∀ (j k : ℕ), ∀ w ∈ Φ k, (X.sign ^ j) w ∈ Φ k := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => intro k w hw; rw [pow_succ', Module.End.mul_apply]; exact hsign k _ (ih k w hw)
  have hmap : ∀ (k k' : ℕ) (L : X.carrier ⊗[ℂ] Y.carrier →ₗ[ℂ] X.carrier ⊗[ℂ] Y.carrier),
      (∀ a b w v, k ≤ a + b → w ∈ Φ a → v ∈ Ψ b → L (w ⊗ₜ[ℂ] v) ∈ Γ k') →
        ∀ t ∈ Γ k, L t ∈ Γ k' := fun k k' L hL t ht => by
    induction ht using Submodule.span_induction with
    | mem t ht => obtain ⟨a, b, w, v, hab, hw, hv, rfl⟩ := ht; exact hL a b w v hab hw hv
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  refine ⟨N + M, Γ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq_top_iff, ← TensorProduct.span_tmul_eq_top]
    refine Submodule.span_mono ?_
    rintro t ⟨w, v, rfl⟩
    exact ⟨0, 0, w, v, le_rfl, by rw [h0]; exact Submodule.mem_top,
      by rw [h0']; exact Submodule.mem_top, rfl⟩
  · rw [eq_bot_iff, Submodule.span_le]
    rintro t ⟨a, b, w, v, hab, hw, hv, rfl⟩
    rcases le_or_gt N a with h | h
    · have := hanti h hw
      rw [hN, Submodule.mem_bot] at this
      simp [this]
    · have := hanti' (show M ≤ b by omega) hv
      rw [hM, Submodule.mem_bot] at this
      simp [this]
  · intro i j hij
    refine Submodule.span_mono ?_
    rintro t ⟨a, b, w, v, hab, hw, hv, rfl⟩
    exact ⟨a, b, w, v, hij.trans hab, hw, hv, rfl⟩
  · intro k h
    exact hmap k k _ fun a b w v hab hw hv => Submodule.subset_span
      ⟨a, b, X.rep h w, Y.rep h v, hab, hrep a h w hw, hrep' b h v hv,
        by simp [Representation.tprod_apply]⟩
  · intro k
    exact hmap k k _ fun a b w v hab hw hv => Submodule.subset_span
      ⟨a, b, X.sign w, Y.sign v, hab, hsign a w hw, hsign' b v hv, by simp⟩
  · intro T hT z k
    refine hmap k (k + 1) _ fun a b w v hab hw hv => ?_
    show X.diff T z w ⊗ₜ[ℂ] v + (X.sign ^ _) w ⊗ₜ[ℂ] Y.diff T z v ∈ Γ (k + 1)
    refine add_mem (Submodule.subset_span ⟨a + 1, b, _, v, by omega,
      hraise T hT z a w hw, hv, rfl⟩) (Submodule.subset_span ⟨a, b + 1, _, _, by omega,
      hσk _ a w hw, hraise' T hT z b v hv, rfl⟩)

/-- The total operator of a tensor product squares to the sum of the potentials. -/
theorem tensorTotal_tensorTotal (X : MixedFactorization S F)
    (Y : MixedFactorization S F') (m : Finset (Root n ℓ) → S.Point → X.carrier ⊗[ℂ] Y.carrier)
    (hm : m ∈ S.cochains (X.carrier ⊗[ℂ] Y.carrier)) :
    tensorTotal X Y (tensorTotal X Y m) = S.potentialMul (F + F') m := by
  have hρ := BorelSpace.isRationalRep_tprod X.rational Y.rational
  have hreg := (isHomogeneous_tensorDiff X Y).regular
  have hmem : ∀ {x}, x ∈ S.cochains (X.carrier ⊗[ℂ] Y.carrier) →
      S.totalOp (X.rep.tprod Y.rep) (TensorProduct.map X.sign Y.sign) (tensorDiff X Y) x ∈
        S.cochains _ := fun hx =>
    add_mem (BorelSpace.ceOn_mem_cochains hρ hx) (BorelSpace.act_mem_cochains hreg hx)
  refine total_total_of_const hρ (tensorSign_tensorSign X Y) hreg
    (isHomogeneous_tensorDiff X Y).parity (fun t => ?_) m hm
  refine BorelSpace.eq_of_tensor_const X.sign
    (fun m => S.totalOp _ _ _ (S.totalOp _ _ _ m)) (S.potentialMul (F + F'))
    (by rw [totalOp_zero hρ, totalOp_zero hρ]) (funext fun T => funext fun z => smul_zero _)
    (fun a b ha hb => by
      rw [totalOp_add_of_mem hρ _ _ ha hb, totalOp_add_of_mem hρ _ _ (hmem ha) (hmem hb)])
    (fun a b _ _ => funext fun T => funext fun z => smul_add _ _ _) (fun w v => ?_) t
  have hw := BorelSpace.const_mem_cochains (S := S) w
  have hv := BorelSpace.const_mem_cochains (S := S) v
  have hs := BorelSpace.totalSign_mem_cochains X.sign hw
  have eX : X.total (X.total (Forms.single ∅ fun _ => w)) = _ := X.total_total _ hw
  have eY : Y.total (Y.total (Forms.single ∅ fun _ => v)) = _ := Y.total_total _ hv
  rw [totalOp_tensor X Y hw hv, totalOp_add_of_mem hρ _ _
      (BorelSpace.tensor_mem_cochains (X.total_mem_cochains hw) hv)
      (BorelSpace.tensor_mem_cochains hs (Y.total_mem_cochains hv)),
    totalOp_tensor X Y (X.total_mem_cochains hw) hv,
    totalOp_tensor X Y hs (Y.total_mem_cochains hv), totalSign_total X hw, totalSign_totalSign,
    eX, eY]
  simp only [Forms.tensor, Forms.neg_mul]
  rw [add_assoc, neg_add_cancel_left]
  unfold BorelSpace.potentialMul
  rw [Forms.mul_smul_left, Forms.mul_smul_right]
  funext T z
  exact (add_smul _ _ _).symm

/-- The tensor product of equivariant factorizations of `F` and `F'`.

See more: oblomkov-rozansky-knot-homology-sheaves p.40
Convention: the differential of the right factor acts with the Koszul sign of the left factor. -/
def tensorObj (X : MixedFactorization S F) (Y : MixedFactorization S F') :
    MixedFactorization S (F + F') where
  carrier := X.carrier ⊗[ℂ] Y.carrier
  rep := X.rep.tprod Y.rep
  rational := BorelSpace.isRationalRep_tprod X.rational Y.rational
  sign := TensorProduct.map X.sign Y.sign
  sign_sign := tensorSign_tensorSign X Y
  sign_rep := tensorSign_rep X Y
  diff := tensorDiff X Y
  homogeneous := isHomogeneous_tensorDiff X Y
  filtered := filtered_tensorDiff X Y
  total_total := tensorTotal_tensorTotal X Y

variable {X X' X'' : MixedFactorization S F} {Y Y' Y'' : MixedFactorization S F'}

/-- The field of the tensor product of two fields, the right one of parity `p`. -/
def tensorField (X' : MixedFactorization S F) (Y Y' : MixedFactorization S F') (p : ℤ)
    (f : S.Field X.carrier X'.carrier) (g : S.Field Y.carrier Y'.carrier) :
    S.Field (X.carrier ⊗[ℂ] Y.carrier) (X'.carrier ⊗[ℂ] Y'.carrier) :=
  S.compField (TensorProduct.map X'.sign Y.sign) (TensorProduct.map X'.sign Y'.sign)
    (S.rightField X'.sign p g) (S.leftField Y.carrier f)

theorem act_tensorField {p : ℤ} (f : S.Field X.carrier X'.carrier)
    {g : S.Field Y.carrier Y'.carrier}
    (hg : ∀ T z w, Y'.sign (g T z w) = (-1 : ℂ) ^ (p + T.card) • g T z (Y.sign w))
    (x : Finset (Root n ℓ) → S.Point → X.carrier) (y : Finset (Root n ℓ) → S.Point → Y.carrier) :
    S.act (TensorProduct.map X.sign Y.sign) (TensorProduct.map X'.sign Y'.sign)
        (tensorField X' Y Y' p f g) (Forms.tensor X.sign x y) =
      Forms.tensor X'.sign (Forms.passing X'.sign p (S.act X.sign X'.sign f x))
        (S.act Y.sign Y'.sign g y) := by
  have hsq : ∀ t, TensorProduct.map X'.sign Y.sign (TensorProduct.map X'.sign Y.sign t) = t :=
    fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul w v => simp [X'.sign_sign, Y.sign_sign]
      | add a b ha hb => simp [ha, hb]
  rw [tensorField, BorelSpace.act_compField hsq, BorelSpace.act_leftField X.sign_sign Y.sign_sign,
    BorelSpace.act_rightField X'.sign_sign Y.sign_sign hg]

theorem isHomogeneous_tensorField {p q : ℤ} {f : S.Field X.carrier X'.carrier}
    {g : S.Field Y.carrier Y'.carrier} (hf : S.IsHomogeneous X.rep X.sign X'.rep X'.sign q f)
    (hg : S.IsHomogeneous Y.rep Y.sign Y'.rep Y'.sign p g) :
    S.IsHomogeneous (X.rep.tprod Y.rep) (TensorProduct.map X.sign Y.sign) (X'.rep.tprod Y'.rep)
      (TensorProduct.map X'.sign Y'.sign) (p + q) (tensorField X' Y Y' p f g) :=
  (hg.rightField X'.sign_rep).comp hf.leftField (tensorSign_tensorSign X' Y)

theorem tensorField_comm (f : X ⟶ X') (g : Y ⟶ Y')
    (m : Finset (Root n ℓ) → S.Point → X.carrier ⊗[ℂ] Y.carrier)
    (hm : m ∈ S.cochains (X.carrier ⊗[ℂ] Y.carrier)) :
    S.act (tensorSign X Y) (tensorSign X' Y') (tensorField X' Y Y' 0 f.field g.field)
        (tensorTotal X Y m) =
      tensorTotal X' Y'
        (S.act (tensorSign X Y) (tensorSign X' Y') (tensorField X' Y Y' 0 f.field g.field) m) := by
  have hfg := isHomogeneous_tensorField f.homogeneous g.homogeneous
  rw [show ((0 : ℤ) + 0) = 0 from rfl] at hfg
  have hρ := BorelSpace.isRationalRep_tprod X.rational Y.rational
  have hρ' := BorelSpace.isRationalRep_tprod X'.rational Y'.rational
  refine comm_of_const hρ hρ' (tensorSign_tensorSign X Y) (tensorSign_tensorSign X' Y')
    hfg.regular hfg.parity (isHomogeneous_tensorDiff X Y).parity
    (isHomogeneous_tensorDiff X' Y').parity (fun t => ?_) m hm
  refine BorelSpace.eq_of_tensor_const X.sign
    (fun m => S.act _ _ _ (S.totalOp _ _ _ m)) (fun m => S.totalOp _ _ _ (S.act _ _ _ m))
    (by simp [totalOp_zero hρ]) (by simp [totalOp_zero hρ'])
    (fun a b ha hb => by rw [totalOp_add_of_mem hρ _ _ ha hb, BorelSpace.act_add])
    (fun a b ha hb => by
      rw [BorelSpace.act_add, totalOp_add_of_mem hρ' _ _
        (BorelSpace.act_mem_cochains hfg.regular ha)
        (BorelSpace.act_mem_cochains hfg.regular hb)]) (fun w v => ?_) t
  have hw := BorelSpace.const_mem_cochains (S := S) w
  have hv := BorelSpace.const_mem_cochains (S := S) v
  have ef : S.act X.sign X'.sign f.field (X.total (Forms.single ∅ fun _ => w)) = _ := f.comm _ hw
  have eg : S.act Y.sign Y'.sign g.field (Y.total (Forms.single ∅ fun _ => v)) = _ := g.comm _ hv
  rw [totalOp_tensor X Y hw hv, BorelSpace.act_add, act_tensorField _ g.homogeneous.parity,
    act_tensorField _ g.homogeneous.parity, act_tensorField _ g.homogeneous.parity,
    Forms.passing_zero, Forms.passing_zero, Forms.passing_zero, ef, eg,
    totalOp_tensor X' Y' (BorelSpace.act_mem_cochains f.homogeneous.regular hw)
      (BorelSpace.act_mem_cochains g.homogeneous.regular hv),
    BorelSpace.totalSign_act X.sign_sign f.homogeneous.parity, zpow_zero, one_smul]

/-- Fields out of a tensor product agree once they agree on exterior products. -/
theorem tensorField_ext {W : Type*} [AddCommGroup W] [Module ℂ W] (σ' : W →ₗ[ℂ] W)
    {u v : S.Field (X.carrier ⊗[ℂ] Y.carrier) W}
    (h : ∀ w y, S.act (tensorSign X Y) σ' u
        (Forms.tensor X.sign (Forms.single ∅ fun _ => w) (Forms.single ∅ fun _ => y)) =
      S.act (tensorSign X Y) σ' v
        (Forms.tensor X.sign (Forms.single ∅ fun _ => w) (Forms.single ∅ fun _ => y))) :
    u = v :=
  BorelSpace.field_ext_of_const (σ := tensorSign X Y) (σ' := σ') fun t =>
    BorelSpace.eq_of_tensor_const X.sign (S.act (tensorSign X Y) σ' u)
      (S.act (tensorSign X Y) σ' v) (BorelSpace.act_zero _) (BorelSpace.act_zero _)
      (fun _ _ _ _ => BorelSpace.act_add _ _ _) (fun _ _ _ _ => BorelSpace.act_add _ _ _) h t

theorem tensorField_id (X : MixedFactorization S F) (Y : MixedFactorization S F') :
    tensorField X Y Y 0 (S.idField X.carrier) (S.idField Y.carrier) =
      S.idField (X.carrier ⊗[ℂ] Y.carrier) := by
  refine tensorField_ext (tensorSign X Y) fun w y => ?_
  rw [act_tensorField _ (g := S.idField Y.carrier)
      (BorelSpace.isHomogeneous_idField (ρ := Y.rep)).parity,
    Forms.passing_zero, BorelSpace.act_idField X.sign_sign, BorelSpace.act_idField Y.sign_sign,
    BorelSpace.act_idField (tensorSign_tensorSign X Y)]

theorem tensorField_comp (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    tensorField X'' Y Y'' 0 (f ≫ f').field (g ≫ g').field =
      S.compField (tensorSign X' Y') (tensorSign X'' Y'')
        (tensorField X'' Y' Y'' 0 f'.field g'.field) (tensorField X' Y Y' 0 f.field g.field) := by
  refine tensorField_ext (tensorSign X'' Y'') fun w y => ?_
  rw [act_tensorField _ (g ≫ g').homogeneous.parity, comp_field, comp_field, Forms.passing_zero,
    BorelSpace.act_compField X'.sign_sign, BorelSpace.act_compField Y'.sign_sign,
    BorelSpace.act_compField (tensorSign_tensorSign X' Y'),
    act_tensorField _ (g := g.field) g.homogeneous.parity, Forms.passing_zero,
    act_tensorField _ (g := g'.field) g'.homogeneous.parity, Forms.passing_zero]

theorem isHomogeneous_tensorField_sub {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} :
    S.IsHomogeneous (X.rep.tprod Y.rep) (tensorSign X Y) (X'.rep.tprod Y'.rep) (tensorSign X' Y') 0
      (tensorField X' Y Y' 0 f.field g.field - tensorField X' Y Y' 0 f'.field g'.field) := by
  simpa [sub_eq_add_neg] using (isHomogeneous_tensorField f.homogeneous g.homogeneous).add
    (isHomogeneous_tensorField f'.homogeneous g'.homogeneous).neg

/-- A homotopy of the left maps, tensored with the right map. -/
theorem tensorField_homotopy_left {f f' : X ⟶ X'} (g : Y ⟶ Y') {k : S.Field X.carrier X'.carrier}
    (hk : S.IsHomogeneous X.rep X.sign X'.rep X'.sign (-1) k)
    (e : ∀ m ∈ S.cochains X.carrier, S.act X.sign X'.sign (f.field - f'.field) m =
      X'.total (S.act X.sign X'.sign k m) + S.act X.sign X'.sign k (X.total m))
    (m : Finset (Root n ℓ) → S.Point → X.carrier ⊗[ℂ] Y.carrier)
    (hm : m ∈ S.cochains (X.carrier ⊗[ℂ] Y.carrier)) :
    S.act (tensorSign X Y) (tensorSign X' Y')
        (tensorField X' Y Y' 0 f.field g.field - tensorField X' Y Y' 0 f'.field g.field) m =
      tensorTotal X' Y'
          (S.act (tensorSign X Y) (tensorSign X' Y') (tensorField X' Y Y' 0 k g.field) m) +
        S.act (tensorSign X Y) (tensorSign X' Y') (tensorField X' Y Y' 0 k g.field)
          (tensorTotal X Y m) := by
  have hH := isHomogeneous_tensorField hk g.homogeneous
  rw [zero_add] at hH
  have hρ := BorelSpace.isRationalRep_tprod X.rational Y.rational
  have hρ' := BorelSpace.isRationalRep_tprod X'.rational Y'.rational
  refine homotopy_of_const hρ hρ' (tensorSign_tensorSign X Y)
    (tensorSign_tensorSign X' Y') isHomogeneous_tensorField_sub.parity hH.regular hH.parity
    (isHomogeneous_tensorDiff X Y).parity (isHomogeneous_tensorDiff X' Y').parity (fun t => ?_) m hm
  refine BorelSpace.eq_of_tensor_const X.sign (fun m => S.act _ _ _ m)
    (fun m => S.totalOp _ _ _ (S.act _ _ _ m) + S.act _ _ _ (S.totalOp _ _ _ m))
    (BorelSpace.act_zero _)
    (by simp [totalOp_zero hρ, totalOp_zero hρ'])
    (fun a b _ _ => BorelSpace.act_add _ _ _)
    (fun a b ha hb => by
      rw [BorelSpace.act_add, totalOp_add_of_mem hρ' _ _
          (BorelSpace.act_mem_cochains hH.regular ha) (BorelSpace.act_mem_cochains hH.regular hb),
        totalOp_add_of_mem hρ _ _ ha hb, BorelSpace.act_add]
      abel) (fun w v => ?_) t
  have hw := BorelSpace.const_mem_cochains (S := S) w
  have hv := BorelSpace.const_mem_cochains (S := S) v
  rw [BorelSpace.sub_act, act_tensorField _ (g := g.field) g.homogeneous.parity,
    act_tensorField _ (g := g.field) g.homogeneous.parity, totalOp_tensor X Y hw hv,
    BorelSpace.act_add, act_tensorField _ g.homogeneous.parity,
    act_tensorField _ g.homogeneous.parity, act_tensorField _ g.homogeneous.parity,
    Forms.passing_zero, Forms.passing_zero, Forms.passing_zero, g.comm _ hv,
    totalOp_tensor X' Y' (BorelSpace.act_mem_cochains hk.regular hw)
      (BorelSpace.act_mem_cochains g.homogeneous.regular hv),
    BorelSpace.totalSign_act X.sign_sign hk.parity, Forms.tensor, Forms.tensor, ← Forms.sub_mul,
    ← BorelSpace.sub_act, e _ hw, Forms.add_mul, zpow_neg, zpow_one, Forms.tensor, Forms.tensor,
    Forms.tensor, Forms.tensor, Forms.smul_const_mul]
  norm_num
  abel

/-- A homotopy of the right maps, tensored with the left map. -/
theorem tensorField_homotopy_right (f : X ⟶ X') {g g' : Y ⟶ Y'} {k : S.Field Y.carrier Y'.carrier}
    (hk : S.IsHomogeneous Y.rep Y.sign Y'.rep Y'.sign (-1) k)
    (e : ∀ m ∈ S.cochains Y.carrier, S.act Y.sign Y'.sign (g.field - g'.field) m =
      Y'.total (S.act Y.sign Y'.sign k m) + S.act Y.sign Y'.sign k (Y.total m))
    (m : Finset (Root n ℓ) → S.Point → X.carrier ⊗[ℂ] Y.carrier)
    (hm : m ∈ S.cochains (X.carrier ⊗[ℂ] Y.carrier)) :
    S.act (tensorSign X Y) (tensorSign X' Y')
        (tensorField X' Y Y' 0 f.field g.field - tensorField X' Y Y' 0 f.field g'.field) m =
      tensorTotal X' Y'
          (S.act (tensorSign X Y) (tensorSign X' Y') (tensorField X' Y Y' (-1) f.field k) m) +
        S.act (tensorSign X Y) (tensorSign X' Y') (tensorField X' Y Y' (-1) f.field k)
          (tensorTotal X Y m) := by
  have hH := isHomogeneous_tensorField f.homogeneous hk
  rw [add_zero] at hH
  have hρ := BorelSpace.isRationalRep_tprod X.rational Y.rational
  have hρ' := BorelSpace.isRationalRep_tprod X'.rational Y'.rational
  refine homotopy_of_const hρ hρ' (tensorSign_tensorSign X Y)
    (tensorSign_tensorSign X' Y') isHomogeneous_tensorField_sub.parity hH.regular hH.parity
    (isHomogeneous_tensorDiff X Y).parity (isHomogeneous_tensorDiff X' Y').parity (fun t => ?_) m hm
  refine BorelSpace.eq_of_tensor_const X.sign (fun m => S.act _ _ _ m)
    (fun m => S.totalOp _ _ _ (S.act _ _ _ m) + S.act _ _ _ (S.totalOp _ _ _ m))
    (BorelSpace.act_zero _)
    (by simp [totalOp_zero hρ, totalOp_zero hρ'])
    (fun a b _ _ => BorelSpace.act_add _ _ _)
    (fun a b ha hb => by
      rw [BorelSpace.act_add, totalOp_add_of_mem hρ' _ _
          (BorelSpace.act_mem_cochains hH.regular ha) (BorelSpace.act_mem_cochains hH.regular hb),
        totalOp_add_of_mem hρ _ _ ha hb, BorelSpace.act_add]
      abel) (fun w v => ?_) t
  have hw := BorelSpace.const_mem_cochains (S := S) w
  have hv := BorelSpace.const_mem_cochains (S := S) v
  have hfw := BorelSpace.act_mem_cochains (σ := X.sign) (σ' := X'.sign) f.homogeneous.regular hw
  rw [BorelSpace.sub_act, act_tensorField _ (g := g.field) g.homogeneous.parity,
    act_tensorField _ (g := g'.field) g'.homogeneous.parity, Forms.passing_zero,
    totalOp_tensor X Y hw hv,
    BorelSpace.act_add, act_tensorField _ hk.parity, act_tensorField _ hk.parity,
    act_tensorField _ hk.parity, Forms.passing_neg_one, Forms.passing_neg_one,
    Forms.passing_neg_one, f.comm _ hw, totalSign_total X' hfw,
    totalOp_tensor X' Y' (BorelSpace.totalSign_mem_cochains _ hfw)
      (BorelSpace.act_mem_cochains hk.regular hv),
    totalSign_totalSign, BorelSpace.totalSign_act (m := Forms.totalSign X.sign _) X.sign_sign
      f.homogeneous.parity, totalSign_totalSign, zpow_zero, one_smul, Forms.tensor, Forms.tensor,
    ← Forms.mul_sub, ← BorelSpace.sub_act, e _ hv, Forms.mul_add, Forms.tensor, Forms.tensor,
    Forms.tensor, Forms.tensor, Forms.neg_mul]
  abel

theorem isHomogeneous_tensorHom (f : X ⟶ X') (g : Y ⟶ Y') :
    S.IsHomogeneous (tensorObj X Y).rep (tensorObj X Y).sign (tensorObj X' Y').rep
      (tensorObj X' Y').sign 0 (tensorField X' Y Y' 0 f.field g.field) :=
  isHomogeneous_tensorField f.homogeneous g.homogeneous

theorem comm_tensorHom (f : X ⟶ X') (g : Y ⟶ Y')
    (m : Finset (Root n ℓ) → S.Point → (tensorObj X Y).carrier)
    (hm : m ∈ S.cochains (tensorObj X Y).carrier) :
    S.act (tensorObj X Y).sign (tensorObj X' Y').sign (tensorField X' Y Y' 0 f.field g.field)
        ((tensorObj X Y).total m) =
      (tensorObj X' Y').total (S.act (tensorObj X Y).sign (tensorObj X' Y').sign
        (tensorField X' Y Y' 0 f.field g.field) m) :=
  tensorField_comm f g m hm

/-- The tensor product of maps. -/
def tensorHom (f : X ⟶ X') (g : Y ⟶ Y') : tensorObj X Y ⟶ tensorObj X' Y' :=
  ⟨tensorField X' Y Y' 0 f.field g.field, isHomogeneous_tensorHom f g, comm_tensorHom f g⟩

theorem tensorHom_id (X : MixedFactorization S F) (Y : MixedFactorization S F') :
    tensorHom (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj X Y) :=
  Hom.ext (tensorField_id X Y)

theorem tensorHom_comp (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    tensorHom (f ≫ f') (g ≫ g') = tensorHom f g ≫ tensorHom f' g' :=
  Hom.ext (tensorField_comp f f' g g')

theorem homotopic_tensorHom_left {f f' : X ⟶ X'} (g : Y ⟶ Y') (h : homotopic f f') :
    homotopic (tensorHom f g) (tensorHom f' g) := by
  obtain ⟨k, hk, e⟩ := h
  exact ⟨tensorField X' Y Y' 0 k g.field, isHomogeneous_tensorField hk g.homogeneous,
    tensorField_homotopy_left g hk e⟩

theorem homotopic_tensorHom_right (f : X ⟶ X') {g g' : Y ⟶ Y'} (h : homotopic g g') :
    homotopic (tensorHom f g) (tensorHom f g') := by
  obtain ⟨k, hk, e⟩ := h
  exact ⟨tensorField X' Y Y' (-1) f.field k, isHomogeneous_tensorField f.homogeneous hk,
    tensorField_homotopy_right f hk e⟩

end EquivariantFactorization

variable (S : BorelSpace G R₀ n ℓ) (F F' : S.Point → ℂ)

/-- The tensor product of equivariant factorizations on the homotopy categories.

See more: oblomkov-rozansky-knot-homology-sheaves p.40 -/
def EquivariantHomotopyCategory.tensor :
    LargeHomotopyCategory S F (split := false) × LargeHomotopyCategory S F' (split := false) ⥤
      LargeHomotopyCategory S (F + F') (split := false) where
  obj P := (CategoryTheory.Quotient.functor _).obj
    (EquivariantFactorization.tensorObj P.1.as P.2.as)
  map {P Q} u := Quot.liftOn₂ u.1 u.2
    (fun f g => (CategoryTheory.Quotient.functor _).map (EquivariantFactorization.tensorHom f g))
    (fun f g g' h => CategoryTheory.Quotient.sound _
      (EquivariantFactorization.homotopic_tensorHom_right f
        ((HomRel.compClosure_iff_self _ _ _).1 h)))
    (fun f f' g h => CategoryTheory.Quotient.sound _
      (EquivariantFactorization.homotopic_tensorHom_left g
        ((HomRel.compClosure_iff_self _ _ _).1 h)))
  map_id P := by
    show (CategoryTheory.Quotient.functor _).map
      (EquivariantFactorization.tensorHom (𝟙 P.1.as) (𝟙 P.2.as)) = _
    rw [EquivariantFactorization.tensorHom_id]
    rfl
  map_comp := by
    rintro P Q R ⟨f, g⟩ ⟨f', g'⟩
    induction f using Quot.ind
    induction g using Quot.ind
    induction f' using Quot.ind
    induction g' using Quot.ind
    show (CategoryTheory.Quotient.functor _).map (EquivariantFactorization.tensorHom (_ ≫ _)
      (_ ≫ _)) = _
    rw [EquivariantFactorization.tensorHom_comp, Functor.map_comp]
    rfl

end MatrixFactorization
