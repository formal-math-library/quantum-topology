/-
The numbers of Jordan blocks of ideals modulo their multiples of `x`.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.Types
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.SubspaceSets
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.WindowQuotient
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Jordan blocks on an ideal modulo its multiples of `x`

A nilpotent operator has as many blocks as the codimension of its image, and its type is fixed
by the dimensions of the images of its powers.  On `I / x I` these are the dimensions of
`y ^ k I + x I`, and where they are given the ideals form a constructible set.

## Main results

* `SkeinStructure.PlaneCurve.map_blockProd_eq_pow`.
* `SkeinStructure.PlaneCurve.blockProd_eq_of_finrank_range_eq`.
* `SkeinStructure.PlaneCurve.exists_operator_idealValue_blockProd`.
* `SkeinStructure.PlaneCurve.isConstructible_setOf_finrank_sup_eq`.
-/

open Set Module Polynomial
open SkeinStructure.Constructible

noncomputable section

namespace SkeinStructure.PlaneCurve

section Nilpotent

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W]
  [Module ℂ W] [FiniteDimensional ℂ W] {A B : Type*} [CommMonoid A] [CommMonoid B]

/-- If every positive size has the value `c`, the value of the type is `c` to the number of
blocks. -/
theorem map_blockProd_eq_pow (ψ : A →* B) (g : ℕ → A) {c : B} (hg : ∀ k, 0 < k → ψ (g k) = c)
    {a : End ℂ V} (ha : IsNilpotent a) :
    ψ (blockProd g a) = c ^ (finrank ℂ V - finrank ℂ (LinearMap.range a)) := by
  obtain ⟨m, L, b, hL, hb⟩ := exists_stringBasis a ha
  have h := finrank_range_pow_stringBasis b hb 1
  rw [pow_one] at h
  have hV : finrank ℂ V = ∑ i, L i := by simp [finrank_eq_card_basis b]
  have hm : ∑ i, L i = ∑ i, (L i - 1) + m := by
    rw [← Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hL i), Finset.sum_add_distrib]
    simp
  rw [blockProd_stringBasis g hL b hb, map_prod, Finset.prod_congr rfl fun i _ => hg _ (hL i),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, h, hV, hm, Nat.add_sub_cancel_left]

/-- The dimensions of the images of the powers determine the type of a nilpotent operator. -/
theorem blockProd_eq_of_finrank_range_eq (g : ℕ → A) {a : End ℂ V} {a' : End ℂ W}
    (ha : IsNilpotent a) (ha' : IsNilpotent a') (hdim : finrank ℂ V = finrank ℂ W)
    (h : ∀ k, finrank ℂ (LinearMap.range (a ^ k)) = finrank ℂ (LinearMap.range (a' ^ k))) :
    blockProd g a = blockProd g a' := by
  have hker : ∀ k, finrank ℂ (LinearMap.ker (a ^ k)) = finrank ℂ (LinearMap.ker (a' ^ k)) :=
    fun k => by
      have h₁ := (a ^ k).finrank_range_add_finrank_ker
      have h₂ := (a' ^ k).finrank_range_add_finrank_ker
      have := h k
      omega
  refine finprod_congr fun c => ?_
  rcases eq_or_ne c 0 with rfl | hc
  · rw [hdim]
    refine Finset.prod_congr rfl fun k _ => ?_
    congr 1
    rw [blocksAtLeast, blocksAtLeast, blocksAtLeast, blocksAtLeast, zero_smul, zero_smul, sub_zero,
      sub_zero, hker, hker, hker, hker]
  · have hno : ∀ {U : Type} [AddCommGroup U] [Module ℂ U] {b : End ℂ U}, IsNilpotent b →
        ¬ b.HasEigenvalue c := by
      intro U _ _ b hb hev
      obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
      obtain ⟨k, hk⟩ := hb
      have h' := hv.pow_apply k
      rw [hk, LinearMap.zero_apply, eq_comm, smul_eq_zero] at h'
      exact h'.elim (pow_ne_zero k hc) hv.2
    rw [Finset.prod_eq_one fun k hk => ?_, Finset.prod_eq_one fun k hk => ?_]
    · rw [blocksAtLeast_eq_zero_of_not_hasEigenvalue a' (hno ha') (Finset.mem_Icc.1 hk).1,
        Nat.zero_sub, pow_zero]
    · rw [blocksAtLeast_eq_zero_of_not_hasEigenvalue a (hno ha) (Finset.mem_Icc.1 hk).1,
        Nat.zero_sub, pow_zero]

end Nilpotent

/-- The dimension of the image of a subspace in a quotient. -/
theorem finrank_map_mkQ_add {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (R U : Submodule ℂ V) :
    finrank ℂ (R.map U.mkQ) + finrank ℂ U = finrank ℂ (R ⊔ U : Submodule ℂ V) := by
  have h := (U.mkQ.domRestrict (R ⊔ U)).finrank_range_add_finrank_ker
  rw [LinearMap.ker_domRestrict, LinearMap.range_domRestrict, Submodule.ker_mkQ,
    (Submodule.comapSubtypeEquivOfLe le_sup_right).finrank_eq, Submodule.map_sup,
    Submodule.mkQ_map_self, sup_bot_eq] at h
  exact h

variable {f : Polynomial (PowerSeries ℂ)} {l : ℕ}
  {W : Submodule ℂ (Fin (l + 1) × Fin f.natDegree → ℂ)}

/-- When `f` is `y ^ n` at `x = 0`, the power `y ^ n` takes an ideal into its multiples of `x`. -/
theorem map_mulY_pow_natDegree_le (hf : f.Monic)
    (hd : f.map PowerSeries.constantCoeff = Polynomial.X ^ f.natDegree)
    (hW : W ∈ idealSubspaces f l) :
    W.map (mulY f (l + 1) f.natDegree ^ f.natDegree) ≤ W.map (mulX (l + 1) f.natDegree) := by
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨h, rfl⟩ := toCoord_surjective hf w
  have hpow : ∀ k, (mulY f (l + 1) f.natDegree ^ k) (toCoord f (l + 1) h) =
      toCoord f (l + 1) (Polynomial.X ^ k * h) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, pow_succ', mul_assoc, toCoord_X_mul hf]
  obtain ⟨r, hr⟩ : Polynomial.C PowerSeries.X ∣ f - Polynomial.X ^ f.natDegree := by
    refine (Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i => PowerSeries.X_dvd_iff.2 ?_
    have := congrArg (fun p => Polynomial.coeff p i) hd
    simp only [Polynomial.coeff_map, Polynomial.coeff_X_pow] at this
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, map_sub, this,
      apply_ite (PowerSeries.constantCoeff (R := ℂ)), map_one, map_zero, sub_self]
  refine ⟨toCoord f (l + 1) (-r * h), toCoord_mul_mem hf hW.1 hW.2.1 hw _, ?_⟩
  rw [← toCoord_C_X_mul, hpow, toCoord_eq_iff hf]
  have e : Polynomial.C PowerSeries.X * (-r * h) - Polynomial.X ^ f.natDegree * h = f * -h := by
    linear_combination h * hr
  exact e ▸ Ideal.mul_mem_right _ _ self_mem_truncIdeal

/-- On an ideal the product over the blocks is that of a nilpotent operator of a space of
dimension `n`, whose powers have images of the dimensions of `y ^ k I + x I`. -/
theorem exists_operator_idealValue_blockProd (hf : f.Monic)
    (hd : f.map PowerSeries.constantCoeff = Polynomial.X ^ f.natDegree)
    (hW : W ∈ idealSubspaces f l) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V) (a : End ℂ V),
      a ^ f.natDegree = 0 ∧ finrank ℂ V = f.natDegree ∧
      (∀ {A : Type} [CommMonoid A] [Zero A] (g : ℕ → A),
        idealValue (fun _ a _ => blockProd g a) f (l + 1) W = blockProd g a) ∧
      ∀ k, finrank ℂ (LinearMap.range (a ^ k)) + finrank ℂ W = f.natDegree +
        finrank ℂ ↥(W.map (mulY f (l + 1) f.natDegree ^ k) ⊔ W.map (mulX (l + 1) f.natDegree)) := by
  classical
  set X := mulX (l + 1) f.natDegree
  set Y := mulY f (l + 1) f.natDegree
  set U := shifted (l + 1) f.natDegree W with hU
  have hY : ∀ v ∈ W, Y v ∈ W := hW.2.1
  have hsh : U ≤ U.comap (Y.restrict hY) := shifted_le_comap_mulY hf hY
  set a := Submodule.mapQ U U (Y.restrict hY) hsh
  have hr : ∀ k, ((Y.restrict hY) ^ k).range.map W.subtype = W.map (Y ^ k) := fun k => by
    have hk : ∀ w : W, ((((Y.restrict hY) ^ k) w : W) : Fin (l + 1) × Fin f.natDegree → ℂ) =
        (Y ^ k) w := fun w => by
      induction k generalizing w with
      | zero => rfl
      | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
          LinearMap.restrict_apply, ← ih]
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_range]
    exact ⟨fun ⟨_, ⟨w, hw⟩, hv⟩ => ⟨w, w.2, by rw [← hk w, hw]; exact hv⟩,
      fun ⟨w, hw, hv⟩ => ⟨_, ⟨⟨w, hw⟩, rfl⟩, (hk _).trans hv⟩⟩
  have hUm : U.map W.subtype = W.map X := Submodule.map_comap_eq_self (by
    rw [Submodule.range_subtype]; exact Submodule.map_le_iff_le_comap.2 hW.1)
  have hapow : ∀ k, LinearMap.range (a ^ k) = ((Y.restrict hY) ^ k).range.map U.mkQ := fun k => by
    have hk : (a ^ k) ∘ₗ U.mkQ = U.mkQ ∘ₗ ((Y.restrict hY) ^ k) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
          LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc]
        rfl
    rw [← LinearMap.range_comp, ← hk,
      LinearMap.range_comp_of_range_eq_top _ (Submodule.range_mkQ U)]
  have hrank : ∀ k, finrank ℂ (LinearMap.range (a ^ k)) + finrank ℂ W = f.natDegree +
      finrank ℂ ↥(W.map (Y ^ k) ⊔ W.map X) := fun k => by
    have h₁ := finrank_map_mkQ_add ((Y.restrict hY) ^ k).range U
    have h₂ := Submodule.finrank_map_subtype_eq W (((Y.restrict hY) ^ k).range ⊔ U)
    have h₃ := Submodule.finrank_map_subtype_eq W U
    have h₄ : finrank ℂ (W.map X) + f.natDegree = finrank ℂ W := finrank_map_mulX_add hf hW
    rw [Submodule.map_sup, hr, hUm] at h₂
    rw [hUm] at h₃
    rw [hapow]
    omega
  refine ⟨W ⧸ U, inferInstance, inferInstance, inferInstance, a, LinearMap.range_eq_bot.1 ?_,
    finrank_quotient_shifted hf hW, fun {A} _ _ g => ?_, hrank⟩
  · refine Submodule.finrank_eq_zero.1 ?_
    have h := hrank f.natDegree
    have hle : W.map (Y ^ f.natDegree) ≤ W.map X := map_mulY_pow_natDegree_le hf hd hW
    rw [sup_eq_right.2 hle] at h
    have : finrank ℂ (W.map X) + f.natDegree = finrank ℂ W := finrank_map_mulX_add hf hW
    omega
  · rw [idealValue, dif_pos ⟨hY, shifted_le_ker_topCoeff W⟩, dif_pos hsh]
    exact blockProd_of_linearEquiv g (Module.finBasis ℂ _).equivFun fun v => by simp [a, U, Y]

/-- The ideals with a given dimension of the sum of two images form a constructible set. -/
theorem isConstructible_setOf_finrank_sup_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Set (Submodule ℂ (ι → ℂ))} (hS : IsConstructible (subspaceCoord '' S))
    (A B : End ℂ (ι → ℂ)) (r : ℕ) :
    IsConstructible (subspaceCoord '' {W ∈ S | finrank ℂ ↥(W.map A ⊔ W.map B) = r}) := by
  let M : (ι × ι × Bool → ℝ) → Matrix ι (ι ⊕ ι) ℂ := fun x =>
    Matrix.fromCols (LinearMap.toMatrix' A * toMatrix x) (LinearMap.toMatrix' B * toMatrix x)
  have hM : ∀ i k, IsRationalOn (fun x => M x i k) (subspaceCoord '' S) := fun i k => by
    rcases k with k | k
    · exact IsRationalOn.matrix_mul (A := fun _ => LinearMap.toMatrix' A) (B := toMatrix)
        (fun a b => IsRationalOn.const _ _) (isRationalOn_toMatrix id _) i k
    · exact IsRationalOn.matrix_mul (A := fun _ => LinearMap.toMatrix' B) (B := toMatrix)
        (fun a b => IsRationalOn.const _ _) (isRationalOn_toMatrix id _) i k
  have hrank : ∀ W, (M (subspaceCoord W)).rank = finrank ℂ ↥(W.map A ⊔ W.map B) := fun W => by
    have hrange : ∀ T : End ℂ (ι → ℂ),
        LinearMap.range (LinearMap.toMatrix' T * toMatrix (subspaceCoord W)).mulVecLin =
          W.map T := fun T => by
      rw [← Matrix.toLin'_apply', Matrix.toLin'_mul, LinearMap.range_comp,
        range_toMatrix_subspaceCoord]
      exact congrArg (fun g => W.map g) (Matrix.toLin'_toMatrix' T)
    rw [Matrix.rank]
    refine congrArg (fun U : Submodule ℂ (ι → ℂ) => finrank ℂ U) ?_
    rw [← hrange A, ← hrange B]
    ext v
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_sup]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨_, ⟨u ∘ Sum.inl, rfl⟩, _, ⟨u ∘ Sum.inr, rfl⟩, (Matrix.fromCols_mulVec _ _ u).symm⟩
    · rintro ⟨_, ⟨u, rfl⟩, _, ⟨u', rfl⟩, rfl⟩
      exact ⟨Sum.elim u u', Matrix.fromCols_mulVec _ _ _⟩
  have hle := fun r => isConstructible_setOf_rank_le hS hM r
  rcases r with _ | r
  · convert hle 0 using 1
    ext x
    simp only [mem_image, mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨W, ⟨hW, h⟩, rfl⟩
      exact ⟨⟨W, hW, rfl⟩, by rw [hrank, h]⟩
    · rintro ⟨⟨W, hW, rfl⟩, h⟩
      rw [hrank] at h
      exact ⟨W, ⟨hW, Nat.le_zero.1 h⟩, rfl⟩
  · convert (hle (r + 1)).diff (hle r) using 1
    ext x
    simp only [mem_image, mem_ofPred_eq, mem_sdiff, mem_inter_iff]
    constructor
    · rintro ⟨W, ⟨hW, h⟩, rfl⟩
      rw [hrank, h]
      exact ⟨⟨⟨W, hW, rfl⟩, le_rfl⟩, by omega⟩
    · rintro ⟨⟨⟨W, hW, rfl⟩, h⟩, h'⟩
      rw [hrank] at h h'
      refine ⟨W, ⟨hW, ?_⟩, rfl⟩
      by_contra hne
      exact h' ⟨⟨W, hW, rfl⟩, by omega⟩

end SkeinStructure.PlaneCurve

end
