import Canon.MatrixFactorization.Equivariant.Field

/-!
# Fields of operators that are equivariant for the torus

A factorization over a space with an action of `B^ℓ` alone has no grading by `T_sc`: its operators
are equivariant for `T^ℓ`.  This file has the condition on a field of operators, and the one that
covers both this case and that of graded factorizations, which are equivariant for `G` and `T_sc`
too.
-/

noncomputable section

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

namespace BorelSpace

variable (S : BorelSpace G R₀ n ℓ) {W W' W'' : Type*} [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W'] [AddCommGroup W''] [Module ℂ W'']

/-- The columns of a field are regular, the field has parity `p`, with every generator odd, and it
is equivariant for `T^ℓ`. -/
def IsTorusHomogeneous (ρ : Representation ℂ (EquivGroup G n ℓ) W) (σ : W →ₗ[ℂ] W)
    (ρ' : Representation ℂ (EquivGroup G n ℓ) W') (σ' : W' →ₗ[ℂ] W') (p : ℤ)
    (f : S.Field W W') : Prop :=
  (∀ T w, (fun z => f T z w) ∈ regularMaps S.ring W') ∧
  (∀ T z w, σ' (f T z w) = (-1 : ℂ) ^ (p + T.card) • f T z (σ w)) ∧
  ∀ (c : Fin ℓ → Fin n → ℂˣ) T z w,
    f T (strongIncl G n ℓ (1, c, 1) • z) (ρ (strongIncl G n ℓ (1, c, 1)) w) =
      (monomialWeight G T (1, c, 1) : ℂ) • ρ' (strongIncl G n ℓ (1, c, 1)) (f T z w)

/-- The fields of degree `p` of the graded category, and those of parity `p` of the plain one. -/
@[reducible]
def IsHomogeneousIf (graded : Bool) (ρ : Representation ℂ (EquivGroup G n ℓ) W) (σ : W →ₗ[ℂ] W)
    (ρ' : Representation ℂ (EquivGroup G n ℓ) W') (σ' : W' →ₗ[ℂ] W') (p : ℤ)
    (f : S.Field W W') : Prop :=
  match graded with
  | true => S.IsHomogeneous ρ σ ρ' σ' p f
  | false => S.IsTorusHomogeneous ρ σ ρ' σ' p f

variable {S} {graded : Bool} {ρ : Representation ℂ (EquivGroup G n ℓ) W}
  {ρ' : Representation ℂ (EquivGroup G n ℓ) W'} {ρ'' : Representation ℂ (EquivGroup G n ℓ) W''}
  {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'} {σ'' : W'' →ₗ[ℂ] W''} {p q : ℤ}

theorem IsHomogeneous.isTorusHomogeneous {f : S.Field W W'}
    (h : S.IsHomogeneous ρ σ ρ' σ' p f) : S.IsTorusHomogeneous ρ σ ρ' σ' p f :=
  ⟨h.regular, h.parity, fun c T z w => by simpa using h.equivariant (1, c, 1) T z w⟩

namespace IsTorusHomogeneous

theorem add {f g : S.Field W W'} (hf : S.IsTorusHomogeneous ρ σ ρ' σ' p f)
    (hg : S.IsTorusHomogeneous ρ σ ρ' σ' p g) : S.IsTorusHomogeneous ρ σ ρ' σ' p (f + g) :=
  ⟨fun T w => add_mem (hf.1 T w) (hg.1 T w), fun T z w => by simp [hf.2.1, hg.2.1],
    fun c T z w => by simp [hf.2.2, hg.2.2]⟩

theorem neg {f : S.Field W W'} (hf : S.IsTorusHomogeneous ρ σ ρ' σ' p f) :
    S.IsTorusHomogeneous ρ σ ρ' σ' p (-f) :=
  ⟨fun T w => Submodule.neg_mem _ (hf.1 T w), fun T z w => by simp [hf.2.1],
    fun c T z w => by simp [hf.2.2]⟩

theorem conjParity_pow {f : S.Field W W'} (hf : S.IsTorusHomogeneous ρ σ ρ' σ' p f)
    (hσ : ∀ w, σ (σ w) = w) (T : Finset (Root n ℓ)) (z : S.Point) (k : ℕ) :
    (conjParity σ σ' ^ k) (f T z) = ((-1 : ℂ) ^ (p + T.card)) ^ k • f T z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul]
    ext w
    simp [hf.2.1, hσ, pow_succ, smul_smul]

theorem comp {g : S.Field W' W''} {f : S.Field W W'} (hg : S.IsTorusHomogeneous ρ' σ' ρ'' σ'' p g)
    (hf : S.IsTorusHomogeneous ρ σ ρ' σ' q f) (hσ' : ∀ w, σ' (σ' w) = w) :
    S.IsTorusHomogeneous ρ σ ρ'' σ'' (p + q) (S.compField σ' σ'' g f) := by
  refine ⟨fun T w => ?_, fun T z w => ?_, fun c T z w => ?_⟩
  · simp only [compField_apply]
    rw [show (fun z => ∑ U ∈ T.powerset, Forms.shuffle U (T \ U) •
        ((conjParity σ' σ'' ^ (T \ U).card) (g U z)) (f (T \ U) z w)) =
      ∑ U ∈ T.powerset, Forms.shuffle U (T \ U) • fun z =>
        ((conjParity σ' σ'' ^ (T \ U).card) (g U z)) (f (T \ U) z w) from
      funext fun z => by rw [Finset.sum_apply]; rfl]
    exact Submodule.sum_mem _ fun U _ => Submodule.smul_mem _ _
      (apply_mem_regularMaps (conjParity_pow_regular (hg.1 U) _) (hf.1 _ w))
  · simp only [compField_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun U hU => ?_
    have hcard : U.card + (T \ U).card = T.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.mem_powerset.1 hU)]
    simp only [hg.conjParity_pow hσ', LinearMap.smul_apply, map_smul, hg.2.1, hf.2.1, smul_smul]
    congr 1
    have h1 : (-1 : ℂ) ≠ 0 := by norm_num
    rw [← hcard, Nat.cast_add]
    simp only [zpow_add₀ h1, zpow_natCast]
    ring
  · simp only [compField_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun U hU => ?_
    simp only [hg.conjParity_pow hσ', LinearMap.smul_apply, map_smul, hf.2.2, hg.2.2, smul_smul]
    congr 1
    rw [← Finset.union_sdiff_of_subset (Finset.mem_powerset.1 hU),
      monomialWeight_union Finset.disjoint_sdiff, MonoidHom.mul_apply, Units.val_mul,
      Finset.union_sdiff_of_subset (Finset.mem_powerset.1 hU)]
    ring

end IsTorusHomogeneous

namespace IsHomogeneousIf

theorem isTorusHomogeneous {f : S.Field W W'} (h : S.IsHomogeneousIf graded ρ σ ρ' σ' p f) :
    S.IsTorusHomogeneous ρ σ ρ' σ' p f :=
  match graded, h with
  | true, h => BorelSpace.IsHomogeneous.isTorusHomogeneous h
  | false, h => h

theorem zero (p : ℤ) : S.IsHomogeneousIf graded ρ σ ρ' σ' p 0 :=
  match graded with
  | true => isHomogeneous_zero p
  | false => (isHomogeneous_zero p).isTorusHomogeneous

theorem id : S.IsHomogeneousIf graded ρ σ ρ σ 0 (S.idField W) :=
  match graded with
  | true => isHomogeneous_idField
  | false => isHomogeneous_idField.isTorusHomogeneous

theorem add {f g : S.Field W W'} (hf : S.IsHomogeneousIf graded ρ σ ρ' σ' p f)
    (hg : S.IsHomogeneousIf graded ρ σ ρ' σ' p g) :
    S.IsHomogeneousIf graded ρ σ ρ' σ' p (f + g) :=
  match graded, hf, hg with
  | true, hf, hg => IsHomogeneous.add hf hg
  | false, hf, hg => IsTorusHomogeneous.add hf hg

theorem neg {f : S.Field W W'} (hf : S.IsHomogeneousIf graded ρ σ ρ' σ' p f) :
    S.IsHomogeneousIf graded ρ σ ρ' σ' p (-f) :=
  match graded, hf with
  | true, hf => IsHomogeneous.neg hf
  | false, hf => IsTorusHomogeneous.neg hf

theorem comp {g : S.Field W' W''} {f : S.Field W W'}
    (hg : S.IsHomogeneousIf graded ρ' σ' ρ'' σ'' p g)
    (hf : S.IsHomogeneousIf graded ρ σ ρ' σ' q f) (hσ' : ∀ w, σ' (σ' w) = w) :
    S.IsHomogeneousIf graded ρ σ ρ'' σ'' (p + q) (S.compField σ' σ'' g f) :=
  match graded, hg, hf with
  | true, hg, hf => IsHomogeneous.comp hg hf hσ'
  | false, hg, hf => IsTorusHomogeneous.comp hg hf hσ'

end IsHomogeneousIf

end BorelSpace

end MatrixFactorization
