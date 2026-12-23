/-
The determinant of the Mayer–Vietoris sequence in terms of bases.
-/
import Canon.Lemmas.RefinedNotions.DetGluing.Complexes
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.TripleProduct

/-!
# The Mayer–Vietoris sequence in terms of bases

At bases that are adapted to the Mayer–Vietoris sequence of cohomology groups, the values of
elements of the determinant lines of a complex and of its parts multiply, up to a sign that depends
on the numbers of elements of the bases.

## Main definitions

* `RefinedNotions.DetGluing.kerSum`, `RefinedNotions.DetGluing.cokerSum`: the cohomology of a direct sum.

## Main statements

* `RefinedNotions.DetGluing.baseValue_mul_baseValue`
-/

open DetCohomology Function Module StatementNotions.OpenModuli

namespace RefinedNotions.DetGluing

universe u v

noncomputable section

variable {R : Type u} [CommRing R] {A₀ A₁ P₀ P₁ S₀ S₁ T₀ T₁ Z₀ Z₁ : Type v} [AddCommGroup A₀]
  [AddCommGroup A₁] [AddCommGroup P₀] [AddCommGroup P₁] [AddCommGroup S₀] [AddCommGroup S₁]
  [AddCommGroup T₀] [AddCommGroup T₁] [AddCommGroup Z₀] [AddCommGroup Z₁] [Module R A₀]
  [Module R A₁] [Module R P₀] [Module R P₁] [Module R S₀] [Module R S₁] [Module R T₀] [Module R T₁]
  [Module R Z₀] [Module R Z₁] {a : A₀ →ₗ[R] A₁} {p : P₀ →ₗ[R] P₁} {s : S₀ →ₗ[R] S₁}
  {t : T₀ →ₗ[R] T₁} {z : Z₀ →ₗ[R] Z₁}

variable (s t) in
/-- The cohomology of a direct sum in degree `0`. -/
def kerSum : (LinearMap.ker t × LinearMap.ker s) ≃ₗ[R] LinearMap.ker (t.prodMap s) where
  toFun x := ⟨(x.1, x.2), Prod.ext x.1.2 x.2.2⟩
  invFun x := (⟨x.1.1, congrArg Prod.fst x.2⟩, ⟨x.1.2, congrArg Prod.snd x.2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (s t) in
/-- The cohomology of a direct sum in degree `1`. -/
def cokerSum : ((T₁ × S₁) ⧸ LinearMap.range (t.prodMap s)) ≃ₗ[R]
    (T₁ ⧸ LinearMap.range t) × (S₁ ⧸ LinearMap.range s) :=
  (Submodule.quotEquivOfEq _ _ (by simp [LinearMap.ker_prodMap, LinearMap.range_prodMap])).trans
    (((LinearMap.range t).mkQ.prodMap (LinearMap.range s).mkQ).quotKerEquivOfSurjective
      ((Submodule.mkQ_surjective _).prodMap (Submodule.mkQ_surjective _)))

theorem cokerSum_mkQ (x : T₁ × S₁) : cokerSum s t ((LinearMap.range (t.prodMap s)).mkQ x) =
    ((LinearMap.range t).mkQ x.1, (LinearMap.range s).mkQ x.2) :=
  rfl

variable {m m' n n' : ℕ}

theorem baseValue_cast (ω : detLine s) (h : m = m') (h' : n = n')
    (b : Basis (Fin m) R (LinearMap.ker s)) (c : Basis (Fin n) R (S₁ ⧸ LinearMap.range s)) :
    baseValue ω (b.reindex (finCongr h)) (c.reindex (finCongr h')) = baseValue ω b c := by
  subst h h'
  exact congrArg₂ (baseValue ω) (Basis.eq_of_apply_eq fun i => by simp)
    (Basis.eq_of_apply_eq fun i => by simp)

/-- The value of a product in the line of a direct sum. -/
theorem baseValue_sum {ωs : detLine s} {ωt : detLine t} {ω : detLine (t.prodMap s)}
    (h : IsProduct (inr s t) (fst s t) ωs ωt ω) (x : Basis (Fin m) R (LinearMap.ker t))
    (x' : Basis (Fin m') R (T₁ ⧸ LinearMap.range t)) (y : Basis (Fin n) R (LinearMap.ker s))
    (y' : Basis (Fin n') R (S₁ ⧸ LinearMap.range s)) :
    baseValue ω (((x.prod y).reindex finSumFinEquiv).map (kerSum s t))
        (((x'.prod y').reindex finSumFinEquiv).map (cokerSum s t).symm) =
      (-1) ^ (m * (n + n')) * (baseValue ωt x x' * baseValue ωs y y') := by
  let v := surjInv (LinearMap.range t).mkQ_surjective ∘ x'
  let w := surjInv (LinearMap.range s).mkQ_surjective ∘ y'
  have hv : ∀ i, (LinearMap.range t).mkQ (v i) = x' i := fun _ => surjInv_eq _ _
  have hw : ∀ i, (LinearMap.range s).mkQ (w i) = y' i := fun _ => surjInv_eq _ _
  let A : Adapted (inr s t) (fst s t) (basisApprox y w) (basisApprox x v) :=
    { e := 0
      g₀ := (LinearMap.inl R T₀ S₀).comp (basisApprox x v).ψ₀
      g₁ := (LinearMap.inl R T₁ S₁).comp (basisApprox x v).ψ₁
      proj₀ := fun _ => rfl
      proj₁ := fun _ => rfl
      comm' := fun x => by simp }
  have hA : A.approx.IsQuis :=
    A.isQuis (isShortExact_inr s t) (isQuis_basisApprox y y' hw) (isQuis_basisApprox x x' hv)
  let u : Fin (m' + n') → T₁ × S₁ := Fin.append (fun i => (v i, 0)) fun i => (0, w i)
  have hu : ∀ i, (LinearMap.range (t.prodMap s)).mkQ (u i) =
      (((x'.prod y').reindex finSumFinEquiv).map (cokerSum s t).symm) i := fun i => by
    rw [Basis.map_apply, LinearEquiv.eq_symm_apply, cokerSum_mkQ]
    induction i using Fin.addCases with
    | left i => simp [u, ← hv]
    | right i => simp [u, ← hw]
  have key := detLine_apply_perm ω (a := ⟨A.approx, hA⟩)
    (b := ⟨basisApprox (((x.prod y).reindex finSumFinEquiv).map (kerSum s t)) u,
      isQuis_basisApprox _ _ hu⟩) (swapSum m n) (swapSum m' n') (Nat.add_comm _ _)
      (Nat.add_comm _ _) ?_ (fun f => ?_) fun f => ?_
  · rw [← eval_basisApprox ω _ _ hu, key, h ⟨_, isQuis_basisApprox y y' hw⟩
      ⟨_, isQuis_basisApprox x x' hv⟩ A hA, eval_basisApprox ωs y y' hw,
      eval_basisApprox ωt x x' hv, sign_swapSum, sign_swapSum]
    simp only [TwoTerm.Hom.extSign, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [← pow_add, ← mul_assoc, ← pow_add, show m * n + m' * n' + n' * (m + m') =
      m * (n + n') + 2 * (m' * n') by ring, pow_add, (even_two_mul _).neg_one_pow, mul_one,
      mul_comm (baseValue ωs y y')]
  · ext i j
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;>
      obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;> simp [A, swapSum]
  · change (((((x.prod y).reindex finSumFinEquiv).map (kerSum s t)).equivFun.symm
      (f ∘ swapSum m n) : LinearMap.ker (t.prodMap s)) : T₀ × S₀) =
        (0, ((y.equivFun.symm (splitVec R n m f).1 : LinearMap.ker s) : S₀)) +
          (((x.equivFun.symm (splitVec R n m f).2 : LinearMap.ker t) : T₀), 0)
    refine Prod.ext ?_ ?_ <;> simp [Basis.equivFun_symm_apply, Fin.sum_univ_add, swapSum, kerSum,
      splitVec, Prod.fst_sum, Prod.snd_sum]
  · change ofColumns u (f ∘ swapSum m' n') =
      (0, ofColumns w (splitVec R n' m' f).1) + (ofColumns v (splitVec R n' m' f).2, 0)
    refine Prod.ext ?_ ?_ <;> simp [ofColumns, Basis.constr_apply_fintype, Fin.sum_univ_add,
      swapSum, u, splitVec, Prod.fst_sum, Prod.snd_sum]

section Integers

variable {A₀ A₁ P₀ P₁ S₀ S₁ T₀ T₁ Z₀ Z₁ : Type v} [AddCommGroup A₀] [AddCommGroup A₁]
  [AddCommGroup P₀] [AddCommGroup P₁] [AddCommGroup S₀] [AddCommGroup S₁] [AddCommGroup T₀]
  [AddCommGroup T₁] [AddCommGroup Z₀] [AddCommGroup Z₁] {a : A₀ →ₗ[ℤ] A₁} {p : P₀ →ₗ[ℤ] P₁}
  {s : S₀ →ₗ[ℤ] S₁} {t : T₀ →ₗ[ℤ] T₁} {z : Z₀ →ₗ[ℤ] Z₁} {ι : Square a s} {ρ : Square s p}
  {ε : Square a z} {τ : Square z t} {σ : Square z s} {κ : Square t p} {k q r e m m' n n' : ℕ}

/-- The product of values along the Mayer–Vietoris sequence. -/
theorem baseValue_mul_baseValue (hs : IsShortExact ι ρ) (hz : IsShortExact ε τ)
    (hι : ε.comp σ = ι) (hκ : σ.comp ρ = τ.comp κ) (ra : Res a) {ωa : detLine a}
    {ωp : detLine p} {ωs : detLine s} {ωt : detLine t} {ωz : detLine z}
    (pz : IsProduct ε τ ωa ωt ωz) (ps : IsProduct ι ρ ωa ωp ωs)
    {b : Basis (Fin k) ℤ (LinearMap.ker z)} {b' : Basis (Fin (r + e)) ℤ (Z₁ ⧸ LinearMap.range z)}
    {c : Basis (Fin (r + q)) ℤ (LinearMap.ker p)} {c' : Basis (Fin 0) ℤ (P₁ ⧸ LinearMap.range p)}
    {w : Basis (Fin (k + q)) ℤ (LinearMap.ker (t.prodMap s))}
    {w' : Basis (Fin e) ℤ ((T₁ × S₁) ⧸ LinearMap.range (t.prodMap s))}
    (h₁ : ∀ i, (toSum τ σ).φ₀ (b i) = w (i.castAdd q))
    (h₂ : ∀ i : Fin q, (difference κ ρ).φ₀ (w (i.natAdd k)) = c (i.natAdd r))
    (h₃ : ∀ i : Fin r, ∃ F G, (difference κ ρ).φ₀ F = c (i.castAdd q) ∧
      t.prodMap s F = (toSum τ σ).φ₁ G ∧ (LinearMap.range z).mkQ G = b' (i.castAdd e))
    (h₄ : ∀ i : Fin e, ∃ G, (LinearMap.range z).mkQ G = b' (i.natAdd r) ∧
      (LinearMap.range (t.prodMap s)).mkQ ((toSum τ σ).φ₁ G) = w' i)
    (x : Basis (Fin m) ℤ (LinearMap.ker t)) (x' : Basis (Fin m') ℤ (T₁ ⧸ LinearMap.range t))
    (y : Basis (Fin n) ℤ (LinearMap.ker s)) (y' : Basis (Fin n') ℤ (S₁ ⧸ LinearMap.range s))
    (h : m + n = k + q) (h' : m' + n' = e)
    (hw : ((((x.prod y).reindex finSumFinEquiv).map (kerSum s t)).reindex (finCongr h)).det w = 1)
    (hw' : ((((x'.prod y').reindex finSumFinEquiv).map (cokerSum s t).symm).reindex
      (finCongr h')).det w' = 1) :
    baseValue ωz b b' * baseValue ωp c c' = (-1) ^ (e * q + (m + m') * (r + q) + m * (n + n')) *
      (baseValue ωt x x' * baseValue ωs y y') := by
  have res {M₀ M₁ : Type v} [AddCommGroup M₀] [AddCommGroup M₁] {d : M₀ →ₗ[ℤ] M₁} {i j : ℕ}
      (b : Basis (Fin i) ℤ (LinearMap.ker d)) (c : Basis (Fin j) ℤ (M₁ ⧸ LinearMap.range d)) :
      (basisApprox b (surjInv (Submodule.mkQ_surjective _) ∘ c)).IsQuis :=
    isQuis_basisApprox b c fun _ => surjInv_eq _ _
  obtain ⟨ω, pω⟩ := exists_isProduct (isShortExact_difference hs hz hι hκ) ⟨_, res b b'⟩
    ⟨_, res c c'⟩ ωz ωp
  have key := pω.baseValue_eq (isShortExact_difference hs hz hι hκ) (y' := c') h₁ h₂ h₃ h₄
    fun i => i.elim0
  have hp := isProduct_sum hs hz hι hκ ra ⟨_, res c c'⟩ ⟨_, res x x'⟩ pz ps pω
  have hv := baseValue_sum hp x x' y y'
  rw [← baseValue_cast _ h h'] at hv
  rw [baseValue_eq_det_mul _ w _ w', hw, det_comm, hw'] at hv
  change 1 * 1 * ((-1) ^ ((m + m') * (r + q + 0)) * baseValue ω w w') = _ at hv
  rw [key, one_mul, one_mul] at hv
  have sq : ∀ i : ℕ, (-1 : ℤ) ^ i * (-1) ^ i = 1 := fun i => by rw [← mul_pow]; simp
  rw [pow_add, pow_add, mul_assoc _ _ (_ * _), ← hv, add_zero, add_zero]
  linear_combination -(baseValue ωz b b' * baseValue ωp c c') * ((-1) ^ ((m + m') * (r + q)) *
    (-1) ^ ((m + m') * (r + q)) * sq (e * q) + sq ((m + m') * (r + q)))

end Integers

end

end RefinedNotions.DetGluing
