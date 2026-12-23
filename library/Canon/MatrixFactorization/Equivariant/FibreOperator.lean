import Canon.MatrixFactorization.Equivariant.FibreModule

/-!
# Operators on forms that descend along a projection

An operator on forms on the source of a projection that keeps regularity and invariance under the
torus of the forgotten copy, and is linear over the scalar forms of the target, is the action of a
field between the representations on invariant forms on the fibre.
-/

noncomputable section

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

namespace BorelSpace.Projection

variable {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ} (P : Projection S' S)
  {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  (ρ : Representation ℂ (EquivGroup G n (ℓ + 1)) W)
  (ρ' : Representation ℂ (EquivGroup G n (ℓ + 1)) W') (σ : W →ₗ[ℂ] W) (σ' : W' →ₗ[ℂ] W')

/-- An operator on the Chevalley–Eilenberg cochains of the source of a projection that descends
along it with degree `p`: a map of cochains that is linear over the functions and the forms of the
target and is equivariant of degree `t ^ p` for `G × T^(ℓ+1) × T_sc`, of parity `p`.  It is what a
map of cochains over the target becomes when its values are forms on the fibre.  Differentials
have `p = 1`, maps `p = 0`, homotopies `p = -1`; it need not commute with a differential or with
the unipotent radicals.

See more: oblomkov-rozansky-knot-homology-sheaves p.40 (maps and homotopies: linear over functions, commuting with `U(h)`); oblomkov-rozansky-knot-homology-sheaves p.47 (the operators over the ring of the target); oblomkov-rozansky-knot-homology-sheaves p.45 (strong `T`-equivariance)
Convention: linearity over forms of the target, with the Koszul sign, is `U(h)`-linearity transposed; scalars: functions of the target only, as the source is target times fibre; `p`: `T_sc`-degree in `μ` and parity, exterior degree included; `σ`, `σ'`: any linear maps, parities in use; free off regular forms. -/
structure IsFibreOperator (p : ℤ)
    (Q : (Finset (Root n (ℓ + 1)) → S'.Point → W) → Finset (Root n (ℓ + 1)) → S'.Point → W') :
    Prop where
  mem : ∀ x ∈ S'.cochains W, Q x ∈ S'.cochains W'
  add : ∀ x y, x ∈ S'.cochains W → y ∈ S'.cochains W → Q (x + y) = Q x + Q y
  smul : ∀ (c : ℂ) x, x ∈ S'.cochains W → Q (c • x) = c • Q x
  weight : ∀ s, ∀ x ∈ S'.cochains W,
    Q (S'.formRep ρ s x) = (s.2.2.2 : ℂ) ^ p • S'.formRep ρ' s (Q x)
  parity : ∀ x ∈ S'.cochains W,
    Forms.totalSign σ' (Q x) = (-1 : ℂ) ^ p • Q (Forms.totalSign σ x)
  linear : ∀ α ∈ S.cochains ℂ, ∀ x ∈ S'.cochains W,
    Q (Forms.scalarMul (P.toMorphism.comap α) x) =
      Forms.scalarMul (P.toMorphism.comap (Forms.parityTwist p α)) (Q x)

variable {P ρ ρ' σ σ'} {p : ℤ}
  {Q : (Finset (Root n (ℓ + 1)) → S'.Point → W) → Finset (Root n (ℓ + 1)) → S'.Point → W'}

theorem IsFibreOperator.invariant (hQ : P.IsFibreOperator ρ ρ' σ σ' p Q)
    {x : Finset (Root n (ℓ + 1)) → S'.Point → W} (hx : x ∈ S'.cochains W)
    (hi : P.IsFibreInvariant ρ x) : P.IsFibreInvariant ρ' (Q x) := fun c => by
  have h := hQ.weight (copyTorus G P.copy c) x hx
  rw [hi c] at h
  have e : ((copyTorus G P.copy c).2.2.2 : ℂ) = 1 := rfl
  rw [e, one_zpow, one_smul] at h
  exact h.symm

variable (P ρ) in
/-- A constant invariant form on the fibre, as a form on the source. -/
abbrev fibreConst (w : P.fibreModule ρ) : Finset (Root n (ℓ + 1)) → S'.Point → W :=
  P.flattenFibre ρ (Forms.single ∅ fun _ : S.Point => w)

theorem fibreConst_mem (w : P.fibreModule ρ) : P.fibreConst ρ w ∈ S'.cochains W :=
  P.flatten_mem_cochains ρ (const_mem_cochains w)

theorem fibreConst_invariant (w : P.fibreModule ρ) :
    P.IsFibreInvariant ρ (P.fibreConst ρ w) :=
  P.isFibreInvariant_flatten ρ _

/-- The value of a constant at a set of roots split at the forgotten copy. -/
theorem fibreConst_join (w : P.fibreModule ρ) (U : Finset (Root n ℓ)) (V : Finset (Root n 1))
    (x : S.Point) (y : P.fibre.Point) :
    P.fibreConst ρ w (Root.join P.copy U V) (P.equiv.symm (x, y)) =
      if U = ∅ then w.1 V y else 0 := by
  rw [fibreConst, P.flatten_apply_join]
  by_cases h : U = ∅
  · subst h
    simp [Forms.single_apply_self]
  · simp [Forms.single_apply_ne h, h]

theorem fibreConst_add (v w : P.fibreModule ρ) :
    P.fibreConst ρ (v + w) = P.fibreConst ρ v + P.fibreConst ρ w := by
  rw [fibreConst, fibreConst, fibreConst, ← P.flattenFibre_add]
  congr 1
  funext U x
  by_cases h : U = ∅
  · subst h; simp [Forms.single_apply_self]
  · simp [Forms.single_apply_ne h]

theorem fibreConst_smul (c : ℂ) (w : P.fibreModule ρ) :
    P.fibreConst ρ (c • w) = c • P.fibreConst ρ w := by
  rw [fibreConst, fibreConst, flattenFibre, flattenFibre, ← P.flatten_smul]
  congr 1
  funext U x
  by_cases h : U = ∅
  · subst h; simp [Forms.single_apply_self]
  · simp [Forms.single_apply_ne h]

/-- The field of an operator that descends along the projection. -/
def pushField (hQ : P.IsFibreOperator ρ ρ' σ σ' p Q) :
    S.Field (P.fibreModule ρ) (P.fibreModule ρ') := fun U x =>
  { toFun := fun w => ⟨P.unflatten (Q (P.fibreConst ρ w)) U x,
      P.unflatten_mem ρ' (hQ.mem _ (fibreConst_mem w))
        (hQ.invariant (fibreConst_mem w) (fibreConst_invariant w)) U x⟩
    map_add' := fun v w => Subtype.ext (funext fun V => funext fun y => by
      simp only [fibreConst_add, hQ.add _ _ (fibreConst_mem v) (fibreConst_mem w),
        Submodule.coe_add, unflatten, Pi.add_apply, smul_add])
    map_smul' := fun c w => Subtype.ext (funext fun V => funext fun y => by
      simp only [fibreConst_smul, hQ.smul c _ (fibreConst_mem w), Submodule.coe_smul, unflatten,
        Pi.smul_apply, RingHom.id_apply, smul_comm c]) }

theorem pushField_apply (hQ : P.IsFibreOperator ρ ρ' σ σ' p Q) (U : Finset (Root n ℓ))
    (x : S.Point) (w : P.fibreModule ρ) :
    (pushField hQ U x w).1 = P.unflatten (Q (P.fibreConst ρ w)) U x :=
  rfl

variable (hσρ : ∀ h w, σ (ρ h w) = ρ h (σ w)) (hσρ' : ∀ h w, σ' (ρ' h w) = ρ' h (σ' w))

theorem totalSign_fibreConst (w : P.fibreModule ρ) :
    Forms.totalSign σ (P.fibreConst ρ w) = P.fibreConst ρ (P.fibreSign ρ σ hσρ w) := by
  funext T z
  obtain ⟨U, V, rfl⟩ : ∃ U V, Root.join P.copy U V = T := ⟨_, _, Root.join_parts P.copy T⟩
  obtain ⟨⟨x, y⟩, rfl⟩ := P.equiv.symm.surjective z
  simp only [Forms.totalSign, fibreConst_join, Root.card_join]
  split_ifs with h
  · subst h; simp
  · simp

theorem pushField_parity (hQ : P.IsFibreOperator ρ ρ' σ σ' p Q) (U : Finset (Root n ℓ))
    (x : S.Point) (w : P.fibreModule ρ) :
    P.fibreSign ρ' σ' hσρ' (pushField hQ U x w) =
      (-1 : ℂ) ^ (p + U.card) • pushField hQ U x (P.fibreSign ρ σ hσρ w) := by
  refine Subtype.ext (funext fun V => funext fun y => ?_)
  have h := congrFun (congrFun (hQ.parity _ (fibreConst_mem w)) (Root.join P.copy U V))
    (P.equiv.symm (x, y))
  rw [totalSign_fibreConst hσρ] at h
  simp only [Forms.totalSign, Root.card_join, Pi.smul_apply, pow_add, mul_smul] at h
  simp only [fibreSign_apply, pushField_apply, Submodule.coe_smul, Pi.smul_apply, unflatten,
    map_smul]
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast, mul_smul,
    smul_comm ((-1 : ℂ) ^ V.card)]
  simp only [smul_comm _ (Root.joinSign P.copy U V)]
  congr 1
  rw [smul_comm ((-1 : ℂ) ^ p), ← h, smul_smul ((-1 : ℂ) ^ U.card), ← mul_pow]
  simp

theorem fibreConst_fibreRep (s : StrongGroup G n ℓ) (w : P.fibreModule ρ) :
    P.fibreConst ρ (P.fibreRep ρ (strongIncl G n ℓ s) w) =
      S'.formRep ρ (extendStrong G n P.copy s) (P.fibreConst ρ w) := by
  funext T z
  obtain ⟨U, V, rfl⟩ : ∃ U V, Root.join P.copy U V = T := ⟨_, _, Root.join_parts P.copy T⟩
  obtain ⟨⟨x, y⟩, rfl⟩ := P.equiv.symm.surjective z
  simp only [formRep, Pi.smul_apply, mapRep_apply, P.monomialWeight_join,
    restrictStrong_extendStrong]
  rw [P.equiv_symm_smul, fibreConst_join, fibreConst_join, ← extendHom_strongIncl]
  split_ifs with h
  · subst h
    show P.rawRep ρ (strongIncl G n ℓ s) w.1 V y = _
    rw [rawRep_apply]
    congr 1
    have hV : ∀ b : Root n 1, rootWeight G (Root.inner P.copy b) (extendStrong G n P.copy s) =
        (s.2.2.2)⁻¹ := fun b => by
      have hb : (Root.inner P.copy b).copy = P.copy := rfl
      simp [rootWeight, extendStrong, hb]
    simp [monomialWeight, hV, strongIncl]
  · simp

theorem isHomogeneous_pushField (hQ : P.IsFibreOperator ρ ρ' σ σ' p Q) :
    S.IsHomogeneous (P.fibreRep ρ) (P.fibreSign ρ σ hσρ) (P.fibreRep ρ')
      (P.fibreSign ρ' σ' hσρ') p (pushField hQ) where
  regular U w := P.unflatten_regular ρ' (hQ.mem _ (fibreConst_mem w))
    (hQ.invariant (fibreConst_mem w) (fibreConst_invariant w)) U
  parity U x w := pushField_parity hσρ hσρ' hQ U x w
  equivariant s U x w := by
    refine Subtype.ext (funext fun V => funext fun y => ?_)
    rw [pushField_apply, fibreConst_fibreRep, hQ.weight _ _ (fibreConst_mem w),
      Submodule.coe_smul]
    show _ = ((monomialWeight G U s : ℂ) * (s.2.2.2 : ℂ) ^ p) •
      P.rawRep ρ' (strongIncl G n ℓ s) (pushField hQ U x w).1 V y
    rw [rawRep_apply, pushField_apply]
    simp only [unflatten, formRep, Pi.smul_apply, mapRep_apply, P.monomialWeight_join,
      restrictStrong_extendStrong, map_smul]
    rw [P.equiv_symm_smul, map_inv, restrictHom_strongIncl, restrictStrong_extendStrong,
      inv_smul_smul, ← extendHom_strongIncl, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    have hV : monomialWeight G (V.map (Root.inner P.copy)) (extendStrong G n P.copy s) =
        (s.2.2.2)⁻¹ ^ V.card := by
      simp only [monomialWeight, MonoidHom.finsetProd_apply, Finset.prod_map]
      refine Finset.prod_eq_pow_card fun b _ => ?_
      have hb : (Root.inner P.copy b).copy = P.copy := rfl
      simp [rootWeight, extendStrong, hb]
    rw [hV]
    simp [strongIncl, extendStrong]
    ring

/-- The action of the field of an operator is that operator, on flattened forms. -/
theorem flatten_act_pushField (hσ : ∀ w, σ (σ w) = w) (hQ : P.IsFibreOperator ρ ρ' σ σ' p Q)
    {m : Finset (Root n ℓ) → S.Point → P.fibreModule ρ}
    (hm : m ∈ S.cochains (P.fibreModule ρ)) :
    P.flattenFibre ρ' (S.act (P.fibreSign ρ σ hσρ) (P.fibreSign ρ' σ' hσρ') (pushField hQ) m) =
      Q (P.flattenFibre ρ m) := by
  have hQ0 : Q 0 = 0 := by
    simpa using hQ.smul 0 0 (Submodule.zero_mem _)
  have hσ2 : ∀ w, P.fibreSign ρ σ hσρ (P.fibreSign ρ σ hσρ w) = w := fun w => by
    refine Subtype.ext (funext fun V => funext fun y => ?_)
    simp [hσ, smul_smul, ← mul_pow]
  refine cochains_induction (P := fun m =>
    P.flattenFibre ρ' (S.act (P.fibreSign ρ σ hσρ) (P.fibreSign ρ' σ' hσρ') (pushField hQ) m) =
      Q (P.flattenFibre ρ m)) hm ?_ (fun a b ha hb ea eb => ?_) fun α hα w => ?_
  · rw [act_zero]
    show P.flatten (0 : Finset (Root n ℓ) → S.Point → Finset (Root n 1) → P.fibre.Point → W') =
      Q (P.flatten 0)
    rw [flatten_zero, flatten_zero, hQ0]
  · rw [act_add, flattenFibre_add, flattenFibre_add, ea, eb,
      hQ.add _ _ (P.flatten_mem_cochains ρ ha) (P.flatten_mem_cochains ρ hb)]
  · rw [act_scalarMul hσ2 (pushField_parity hσρ hσρ' hQ), flattenFibre_scalarMul,
      flattenFibre_scalarMul, hQ.linear α hα _ (fibreConst_mem w)]
    congr 1
    refine Eq.trans (congrArg P.flatten (funext fun U => funext fun x => ?_))
      (P.flatten_unflatten _)
    rw [act_single_const]
    rfl

end BorelSpace.Projection

end MatrixFactorization
