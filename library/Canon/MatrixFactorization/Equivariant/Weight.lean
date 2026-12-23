import Canon.MatrixFactorization.Equivariant.Linear
import Canon.MatrixFactorization.Equivariant.Strict

/-!
# Weights of cochains

`G × T^ℓ × T_sc` acts on cochains, through the space, the representation and the weights of the
generators.  The Chevalley–Eilenberg differential has the weight of `t`, and a field of degree
`p` that of `t ^ p`.
-/

noncomputable section

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- The diagonal matrices conjugate a root subgroup to itself, scaling it by the root. -/
theorem strongIncl_mul_rootSubgroup (s : StrongGroup G n ℓ) (a : Root n ℓ) (t : ℂ) :
    strongIncl G n ℓ s * rootSubgroup a t =
      rootSubgroup a
        (((s.2.1 a.copy a.row * (s.2.1 a.copy a.col)⁻¹ : ℂˣ) : ℂ) * t) * strongIncl G n ℓ s := by
  refine Prod.ext (by simp [rootSubgroup]) (Prod.ext (funext fun k => ?_) (by simp [rootSubgroup]))
  show borelDiag (s.2.1 k) * Function.update (1 : Fin ℓ → borelSubgroup n) a.copy _ k =
    Function.update (1 : Fin ℓ → borelSubgroup n) a.copy _ k * borelDiag (s.2.1 k)
  by_cases hk : k = a.copy
  · subst hk
    rw [Function.update_self, Function.update_self]
    refine Subtype.ext (Units.ext ?_)
    simp only [Subgroup.coe_mul, Units.val_mul, coe_borelTransvection, coe_borelDiag,
      Matrix.transvection, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]
    congr 1
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : a.row = i ∧ a.col = j
    · obtain ⟨rfl, rfl⟩ := h
      simp [Units.val_inv_eq_inv_val]
      field_simp
    · simp [Matrix.single, h]
  · simp [Function.update_of_ne hk]

theorem rootWeight_mul_root (a : Root n ℓ) (s : StrongGroup G n ℓ) :
    (rootWeight G a s : ℂ) * ((s.2.1 a.copy a.row * (s.2.1 a.copy a.col)⁻¹ : ℂˣ) : ℂ) =
      (s.2.2.2 : ℂ)⁻¹ := by
  simp [rootWeight, Units.val_inv_eq_inv_val]
  field_simp

/-- The weight of the bracket of two composable roots. -/
theorem rootWeight_bracket (a : Root n ℓ) (j : Fin n) (h₁ : a.row < j) (h₂ : j < a.col)
    (s : StrongGroup G n ℓ) :
    (rootWeight G (⟨a.copy, a.row, j, h₁⟩ : Root n ℓ) s : ℂ) *
        ((rootWeight G (⟨a.copy, j, a.col, h₂⟩ : Root n ℓ) s : ℂ) * (rootWeight G a s : ℂ)⁻¹) =
      (s.2.2.2 : ℂ)⁻¹ := by
  simp [rootWeight, Units.val_inv_eq_inv_val]
  field_simp

namespace BorelSpace

variable (S : BorelSpace G R₀ n ℓ) {W W' : Type*} [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W']

/-- The action of `G × T^ℓ × T_sc` on cochains. -/
def formRep (ρ : Representation ℂ (EquivGroup G n ℓ) W) (s : StrongGroup G n ℓ)
    (m : Finset (Root n ℓ) → S.Point → W) : Finset (Root n ℓ) → S.Point → W :=
  fun T => (monomialWeight G T s : ℂ) • S.mapRep ρ (strongIncl G n ℓ s) (m T)

variable {S} {ρ : Representation ℂ (EquivGroup G n ℓ) W}
  {ρ' : Representation ℂ (EquivGroup G n ℓ) W'} {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'}
  (s : StrongGroup G n ℓ)

theorem formRep_add (m m' : Finset (Root n ℓ) → S.Point → W) :
    S.formRep ρ s (m + m') = S.formRep ρ s m + S.formRep ρ s m' := by
  funext T
  simp [formRep, map_add, smul_add]

theorem formRep_smul (c : ℂ) (m : Finset (Root n ℓ) → S.Point → W) :
    S.formRep ρ s (c • m) = c • S.formRep ρ s m := by
  funext T
  simp [formRep, smul_comm c]

theorem formRep_sum {α : Type*} (t : Finset α) (m : α → Finset (Root n ℓ) → S.Point → W) :
    S.formRep ρ s (∑ i ∈ t, m i) = ∑ i ∈ t, S.formRep ρ s (m i) :=
  map_sum (AddMonoidHom.mk' (S.formRep ρ s) (formRep_add s)) m t

theorem formRep_sub (m m' : Finset (Root n ℓ) → S.Point → W) :
    S.formRep ρ s (m - m') = S.formRep ρ s m - S.formRep ρ s m' :=
  map_sub (AddMonoidHom.mk' (S.formRep ρ s) (formRep_add s)) m m'

theorem formRep_mem_cochains {m : Finset (Root n ℓ) → S.Point → W} (hm : m ∈ S.cochains W) :
    S.formRep ρ s m ∈ S.cochains W := fun T =>
  Submodule.smul_mem _ _ (mapRep_mem_regularMaps _ (hm T))

theorem formRep_ext (a : Root n ℓ) (m : Finset (Root n ℓ) → S.Point → W) :
    S.formRep ρ s (Forms.ext a m) =
      (rootWeight G a s : ℂ) • Forms.ext a (S.formRep ρ s m) := by
  funext T z
  simp only [formRep, Pi.smul_apply, mapRep_apply]
  rw [Forms.ext_apply, Forms.ext_apply]
  split_ifs with h
  · have hT : monomialWeight G T s =
        rootWeight G a s * monomialWeight G (T.erase a) s := by
      simp only [monomialWeight, MonoidHom.finsetProd_apply]
      exact (Finset.mul_prod_erase T (fun x => rootWeight G x s) h).symm
    rw [hT, map_smul, Units.val_mul]
    simp only [formRep, Pi.smul_apply, mapRep_apply, smul_smul]
    ring_nf
  · simp

theorem formRep_int (a : Root n ℓ) (m : Finset (Root n ℓ) → S.Point → W) :
    S.formRep ρ s (Forms.int a m) =
      (rootWeight G a s : ℂ)⁻¹ • Forms.int a (S.formRep ρ s m) := by
  funext T z
  simp only [formRep, Pi.smul_apply, mapRep_apply, Forms.int]
  split_ifs with h
  · simp
  · have hT : monomialWeight G (insert a T) s =
        rootWeight G a s * monomialWeight G T s := by
      simp only [monomialWeight, MonoidHom.finsetProd_apply]
      rw [Finset.prod_insert h]
    rw [hT, map_smul, Units.val_mul]
    simp only [smul_smul]
    congr 1
    field_simp

theorem mapRep_lie (hρ : IsRationalRep R₀ ρ) (a : Root n ℓ) {f : S.Point → W}
    (hf : f ∈ regularMaps S.ring W) :
    S.mapRep ρ (strongIncl G n ℓ s) (S.lie ρ a f) =
      ((s.2.1 a.copy a.row * (s.2.1 a.copy a.col)⁻¹ : ℂˣ) : ℂ) •
        S.lie ρ a (S.mapRep ρ (strongIncl G n ℓ s) f) := by
  rw [lie, lie, ← curveDeriv_linearMap _ (curve_mem hρ a hf),
    ← curveDeriv_scale _ (curve_mem hρ a (mapRep_mem_regularMaps _ hf))]
  congr 1
  funext t
  show (S.mapRep ρ (strongIncl G n ℓ s) * S.mapRep ρ (rootSubgroup a t)) f =
    (S.mapRep ρ (rootSubgroup a _) * S.mapRep ρ (strongIncl G n ℓ s)) f
  rw [← map_mul, ← map_mul, strongIncl_mul_rootSubgroup]

theorem formRep_lieForm (hρ : IsRationalRep R₀ ρ) (a : Root n ℓ)
    {m : Finset (Root n ℓ) → S.Point → W} (hm : m ∈ S.cochains W) :
    S.formRep ρ s (S.lieForm ρ a m) =
      ((s.2.1 a.copy a.row * (s.2.1 a.copy a.col)⁻¹ : ℂˣ) : ℂ) •
        S.lieForm ρ a (S.formRep ρ s m) := by
  funext T
  simp only [formRep, lieForm, Pi.smul_apply]
  rw [mapRep_lie s hρ a (hm T), lie_smul hρ a _ (mapRep_mem_regularMaps _ (hm T)), smul_comm]

/-- The Chevalley–Eilenberg differential has the weight of `t`. -/
theorem ceOn_formRep (hρ : IsRationalRep R₀ ρ) (K : Finset (Fin ℓ))
    {m : Finset (Root n ℓ) → S.Point → W} (hm : m ∈ S.cochains W) :
    S.ceOn ρ K (S.formRep ρ s m) = (s.2.2.2 : ℂ) • S.formRep ρ s (S.ceOn ρ K m) := by
  rw [ceOn, ceOn, formRep_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [formRep_sub, formRep_ext, formRep_lieForm s hρ a hm, Forms.ext_smul, smul_smul,
    rootWeight_mul_root, bracketForm, bracketForm, formRep_sum, smul_sub, smul_smul,
    mul_inv_cancel₀ (Units.ne_zero _), one_smul, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [formRep_ext, formRep_ext, formRep_int, Forms.ext_smul, Forms.ext_smul, Forms.ext_smul,
    smul_smul, smul_smul, smul_smul, mul_assoc, mul_assoc,
    rootWeight_bracket a j.1 j.2.1 j.2.2 s, mul_inv_cancel₀ (Units.ne_zero _), one_smul]

/-- A field of degree `p` has the weight of `t ^ p`. -/
theorem act_formRep {p : ℤ} {f : S.Field W W'} (hσ : ∀ w, σ (σ w) = w)
    (hf : S.IsHomogeneous ρ σ ρ' σ' p f) (m : Finset (Root n ℓ) → S.Point → W) :
    S.act σ σ' f (S.formRep ρ s m) =
      (s.2.2.2 : ℂ) ^ p • S.formRep ρ' s (S.act σ σ' f m) := by
  funext T z
  simp only [formRep, act, Forms.mul, Pi.smul_apply, mapRep_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hT : monomialWeight G T s = monomialWeight G U s * monomialWeight G (T \ U) s := by
    rw [← MonoidHom.mul_apply, ← monomialWeight_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.mem_powerset.1 hU)]
  have he := hf.equivariant s U ((strongIncl G n ℓ s)⁻¹ • z)
    (m (T \ U) ((strongIncl G n ℓ s)⁻¹ • z))
  rw [smul_inv_smul] at he
  simp only [conjParity_pow_of_parity hσ hf.parity, LinearMap.id_coe, id_eq,
    LinearMap.smul_apply, map_smul, he, smul_smul]
  congr 1
  rw [hT, Units.val_mul]
  ring

end BorelSpace

end MatrixFactorization
