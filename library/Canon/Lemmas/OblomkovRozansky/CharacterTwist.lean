import Canon.OblomkovRozansky.Generators

/-!
# Twisting by a character

A character of `G × B^ℓ × T_sc` with regular values that is trivial on the root subgroups twists
equivariant factorizations, functorially and up to homotopy: only the representation changes.
A stabilisation of a Koszul complex goes to one with the character of the bottom twisted, so a
positive crossing exists once a negative one does.

## Main results

* `MatrixFactorization.EquivariantFactorization.twistFunctor`, `twistHomotopyFunctor`.
* `OblomkovRozansky.IsKoszulStabilisation.twist`.
* `OblomkovRozansky.IsNegativeCrossing.twist_positiveCharacter`.
-/

noncomputable section

open CategoryTheory Matrix

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- The diagonal entry at `i` of an element of the Borel subgroup, as a character. -/
def borelEntry (i : Fin n) : borelSubgroup n →* ℂˣ where
  toFun b := Units.mk0 ((b : GL (Fin n) ℂ).val i i) fun h => by
    have hd := det_of_isUpperTriangular (M := (b : GL (Fin n) ℂ).val) b.2
    exact ((b : GL (Fin n) ℂ).isUnit.map Matrix.detMonoidHom).ne_zero
      (hd.trans (Finset.prod_eq_zero (Finset.mem_univ i) h))
  map_one' := Units.ext (by simp)
  map_mul' a b := Units.ext <| by
    simp only [Subgroup.coe_mul, Units.val_mul, Units.val_mk0, Matrix.mul_apply]
    refine Finset.sum_eq_single i (fun k _ hk => ?_) fun h => absurd (Finset.mem_univ i) h
    rcases lt_or_gt_of_ne hk with h | h
    · rw [(a.2 : BlockTriangular (a : GL (Fin n) ℂ).val id) h, zero_mul]
    · rw [(b.2 : BlockTriangular (b : GL (Fin n) ℂ).val id) h, mul_zero]

@[simp] theorem coe_borelEntry (i : Fin n) (b : borelSubgroup n) :
    (borelEntry i b : ℂ) = (b : GL (Fin n) ℂ).val i i :=
  rfl

/-- The diagonal entry at `i` of the copy `k`, as a character of `G × B^ℓ × T_sc`. -/
def copyEntry (G : Type) [Group G] (k : Fin ℓ) (i : Fin n) : EquivGroup G n ℓ →* ℂˣ :=
  (borelEntry i).comp ((Pi.evalMonoidHom (fun _ : Fin ℓ => borelSubgroup n) k).comp
    ((MonoidHom.fst _ (ℂˣ × ℂˣ)).comp (MonoidHom.snd G _)))

theorem copyEntry_rootSubgroup (k : Fin ℓ) (i : Fin n) (a : Root n ℓ) (t : ℂ) :
    copyEntry G k i (rootSubgroup a t) = 1 := by
  refine Units.ext ?_
  have hd : ¬(a.row = i ∧ a.col = i) := fun e => a.row_lt_col.ne (e.1.trans e.2.symm)
  by_cases hk : k = a.copy <;> simp [copyEntry, rootSubgroup, hk, transvection, hd]

theorem copyEntry_strongIncl (k : Fin ℓ) (i : Fin n) (s : StrongGroup G n ℓ) :
    copyEntry G k i (strongIncl G n ℓ s) = s.2.1 k i := by
  refine Units.ext ?_
  simp [copyEntry, strongIncl]

theorem copyEntry_mem (k : Fin ℓ) (i : Fin n) :
    (fun h => (copyEntry G k i h : ℂ)) ∈ equivGroupRing R₀ n ℓ :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(k, i, i), rfl⟩)))

theorem copyEntry_inv_mem (k : Fin ℓ) (i : Fin n) :
    (fun h => ((copyEntry G k i h)⁻¹ : ℂˣ).val) ∈ equivGroupRing R₀ n ℓ := by
  simp only [Units.val_inv_eq_inv_val]
  exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨(k, i), rfl⟩))

/-- A character with regular values that is trivial on the root subgroups. -/
structure TwistCharacter (R₀ : Subalgebra ℂ (G → ℂ)) (n ℓ : ℕ) where
  /-- The character. -/
  char : EquivGroup G n ℓ →* ℂˣ
  regular : (fun h => (char h : ℂ)) ∈ equivGroupRing R₀ n ℓ
  rootSubgroup_eq_one : ∀ a t, char (rootSubgroup a t) = 1

section TwistRep

variable {W : Type*} [AddCommGroup W] [Module ℂ W] (χ : TwistCharacter R₀ n ℓ)
  (ρ : Representation ℂ (EquivGroup G n ℓ) W)

/-- A representation tensored with a character. -/
def twistRep : Representation ℂ (EquivGroup G n ℓ) W where
  toFun h := (χ.char h : ℂ) • ρ h
  map_one' := by simp
  map_mul' g h := by
    refine LinearMap.ext fun v => ?_
    simp [smul_smul, mul_comm]

theorem twistRep_apply (h : EquivGroup G n ℓ) (v : W) :
    twistRep χ ρ h v = (χ.char h : ℂ) • ρ h v :=
  rfl

variable {χ ρ}

theorem isRationalRep_twistRep (hρ : IsRationalRep R₀ ρ) : IsRationalRep R₀ (twistRep χ ρ) :=
  fun v => smul_mem_regularMaps χ.regular (hρ v)

variable (S : BorelSpace G R₀ n ℓ)

theorem lie_twistRep (a : Root n ℓ) (f : S.Point → W) :
    S.lie (twistRep χ ρ) a f = S.lie ρ a f := by
  unfold BorelSpace.lie
  congr 1
  funext t z
  simp [twistRep_apply, χ.rootSubgroup_eq_one]

theorem ce_twistRep (m : Finset (Root n ℓ) → S.Point → W) :
    S.ce (twistRep χ ρ) m = S.ce ρ m := by
  have h : ∀ a, S.lieForm (twistRep χ ρ) a m = S.lieForm ρ a m := fun a =>
    funext fun T => lie_twistRep S a (m T)
  simp only [BorelSpace.ce, BorelSpace.ceOn, h]

theorem BorelSpace.IsHomogeneous.twist {W' : Type*} [AddCommGroup W'] [Module ℂ W']
    {σ : W →ₗ[ℂ] W} {ρ' : Representation ℂ (EquivGroup G n ℓ) W'} {σ' : W' →ₗ[ℂ] W'} {p : ℤ}
    {f : S.Field W W'} (hf : S.IsHomogeneous ρ σ ρ' σ' p f) :
    S.IsHomogeneous (twistRep χ ρ) σ (twistRep χ ρ') σ' p f where
  regular := hf.regular
  parity := hf.parity
  equivariant s T z w := by
    simp only [twistRep_apply, map_smul, hf.equivariant]
    exact smul_comm _ _ _

end TwistRep

namespace EquivariantFactorization

variable {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ} (χ : TwistCharacter R₀ n ℓ)

/-- The twist of an equivariant factorization by a character. -/
@[reducible]
def twist (X : MixedFactorization S F) : MixedFactorization S F where
  carrier := X.carrier
  rep := twistRep χ X.rep
  rational := isRationalRep_twistRep X.rational
  sign := X.sign
  sign_sign := X.sign_sign
  sign_rep h w := by simp [twistRep_apply, X.sign_rep]
  diff := X.diff
  homogeneous := X.homogeneous.twist S
  filtered := by
    obtain ⟨N, Φ, h0, hN, ha, hr, hs, hd⟩ := X.filtered
    exact ⟨N, Φ, h0, hN, ha, fun k h w hw => Submodule.smul_mem _ _ (hr k h w hw), hs, hd⟩
  total_total m hm := by
    simp only [BorelSpace.totalOp, ce_twistRep]
    exact X.total_total m hm

theorem twist_total {X : MixedFactorization S F}
    (m : Finset (Root n ℓ) → S.Point → X.carrier) : (X.twist χ).total m = X.total m := by
  simp only [total, BorelSpace.totalOp, ce_twistRep]

variable {X Y : MixedFactorization S F}

/-- The twist of a map. -/
def twistHom (f : X ⟶ Y) : X.twist χ ⟶ Y.twist χ where
  field := f.field
  homogeneous := f.homogeneous.twist S
  comm m hm := by
    rw [twist_total, twist_total]
    exact f.comm m hm

/-- Twisting by a character. -/
def twistFunctor : MixedFactorization S F ⥤ MixedFactorization S F where
  obj X := X.twist χ
  map f := twistHom χ f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Homotopic maps have homotopic twists. -/
theorem homotopic_twistHom {f g : X ⟶ Y} (h : homotopic f g) :
    homotopic (twistHom χ f) (twistHom χ g) := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨k, hk.twist S, fun m hm => ?_⟩
  rw [twist_total, twist_total]
  exact e m hm

/-- Twisting by a character, on maps up to homotopy. -/
def twistHomotopyFunctor : LargeHomotopyCategory S F (split := false) ⥤
    LargeHomotopyCategory S F (split := false) :=
  CategoryTheory.Quotient.lift _ (twistFunctor χ ⋙ CategoryTheory.Quotient.functor _)
    fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (homotopic_twistHom χ h)

end EquivariantFactorization

end MatrixFactorization

namespace OblomkovRozansky

open MatrixFactorization

variable {n : ℕ}

/-- Twisting a stabilisation twists the character of its bottom. -/
theorem IsKoszulStabilisation.twist {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {ℓ : ℕ}
    {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ} {ι : Type} [Fintype ι] [LinearOrder ι]
    {row : ι → S.Point → ℂ} {w : ι → StrongGroup G n ℓ → ℂˣ} {w₀ : StrongGroup G n ℓ → ℂˣ}
    {p₀ : ℕ} {X : MixedFactorization S F} (hX : IsKoszulStabilisation row w w₀ p₀ X)
    (χ : TwistCharacter R₀ n ℓ) :
    IsKoszulStabilisation row w (fun s => w₀ s * χ.char (strongIncl G n ℓ s)) p₀ (X.twist χ) := by
  obtain ⟨e, hw, hσ, hd, hb⟩ := hX
  refine ⟨e, fun s A => ?_, hσ, hd, hb⟩
  show (χ.char (strongIncl G n ℓ s) : ℂ) • X.rep (strongIncl G n ℓ s) (e A) = _
  rw [hw, smul_smul]
  simp only [Units.val_mul]
  congr 1
  ring

/-- The character `(b₁)_{ii} (b₂)_{i+1,i+1}⁻¹` of the two copies of `B`, with the weights
`(χ_i, -χ_{i+1})`. -/
def positiveCharacter (i : Fin (n - 1)) :
    TwistCharacter (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2 where
  char := copyEntry (GL (Fin n) ℂ) 0 (leftStrand i) *
    (copyEntry (GL (Fin n) ℂ) 1 (rightStrand i))⁻¹
  regular := by
    simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul]
    exact Subalgebra.mul_mem _ (copyEntry_mem _ _) (copyEntry_inv_mem _ _)
  rootSubgroup_eq_one a t := by simp [copyEntry_rootSubgroup]

/-- The twist of a negative crossing by `(χ_i, -χ_{i+1})` is a positive crossing. -/
theorem IsNegativeCrossing.twist_positiveCharacter {i : Fin (n - 1)}
    {X : MixedFactorization (configurationSpace n 2) (potential n)}
    (hX : IsNegativeCrossing i X) : IsPositiveCrossing i (X.twist (positiveCharacter i)) := by
  have h := IsKoszulStabilisation.twist hX (positiveCharacter i)
  simp only [positiveCharacter, MonoidHom.mul_apply, MonoidHom.inv_apply,
    copyEntry_strongIncl] at h
  exact h

end OblomkovRozansky
