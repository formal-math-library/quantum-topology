import Canon.NumberTheory.Automorphic.ArthurClassification.Parameter

noncomputable section

open scoped MatrixGroups TensorProduct DirectSum

open Matrix Matrix.GeneralLinearGroup MvPolynomial ArthurParameter

universe u

namespace ArthurGLData.ParameterSanity

/-- `GL(1)` elements are determined by their entry. -/
theorem gl1_ext {g h : GL (Fin 1) ℂ}
    (H : (g : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = (h : Matrix (Fin 1) (Fin 1) ℂ) 0 0) : g = h :=
  Units.ext <| Matrix.ext fun i j => by rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact H

/-- The entry of a product in `GL(1)`. -/
theorem gl1_mul_apply (g h : GL (Fin 1) ℂ) :
    ((g * h : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 =
      (g : Matrix (Fin 1) (Fin 1) ℂ) 0 0 * (h : Matrix (Fin 1) (Fin 1) ℂ) 0 0 := by
  simp [Matrix.mul_apply]

/-- `GL(1)` is commutative. -/
theorem gl1_comm (g h : GL (Fin 1) ℂ) : g * h = h * g :=
  gl1_ext (by rw [gl1_mul_apply, gl1_mul_apply, mul_comm])

/-- `ᵗg⁻¹ = g⁻¹` in `GL(1)`. -/
theorem transposeInv_gl1 (g : GL (Fin 1) ℂ) : transposeInv ℂ g = g⁻¹ := gl1_ext rfl

/-- Reindexing along `Fin 1 ≃ Fin 1` is the identity. -/
theorem units_map_reindex_gl1 (e : Fin 1 ≃ Fin 1) (g : GL (Fin 1) ℂ) :
    Units.map (MonoidHomClass.toMonoidHom (reindexAlgEquiv ℂ ℂ e)) g = g :=
  gl1_ext (by
    rw [Units.coe_map, MonoidHom.coe_coe, coe_reindexAlgEquiv, reindex_apply, submatrix_apply,
      Subsingleton.elim (e.symm 0) 0])

/-- `g ∈ GL(1)` acts on `ℂ¹` by its entry. -/
theorem toLin'_gl1 (g : GL (Fin 1) ℂ) (v : Fin 1 → ℂ) :
    toLin' (g : Matrix (Fin 1) (Fin 1) ℂ) v = (g : Matrix (Fin 1) (Fin 1) ℂ) 0 0 • v := by
  funext i
  rw [Subsingleton.elim i 0]
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

/-- `-1 ≠ 1` in `GL(1)`. -/
theorem neg_one_ne_one_gl1 : (-1 : GL (Fin 1) ℂ) ≠ 1 := fun h => by
  have := congrArg (fun x : GL (Fin 1) ℂ => (x : Matrix (Fin 1) (Fin 1) ℂ) 0 0) h
  simp only [Units.val_neg, Units.val_one, one_apply_eq] at this
  norm_num at this

/-- For `N = 1`, `θ(g) = g⁻¹`. -/
theorem standardOuterAutomorphism_one (g : GL (Fin 1) ℂ) : standardOuterAutomorphism 1 ℂ g = g⁻¹ :=
  gl1_ext (by rw [standardOuterAutomorphism_apply]; simp only [Subsingleton.elim (Fin.rev 0) 0])

/-- For `N = 1`, `Cent(s ⋊ θ̂) = μ₂`. -/
theorem mem_twistedCentralizer_one {s g : GL (Fin 1) ℂ} :
    g ∈ twistedCentralizer 1 s ↔ g * g = 1 := by
  show MulAut.conj s (standardOuterAutomorphism 1 ℂ g) = g ↔ _
  rw [MulAut.conj_apply, gl1_comm s, mul_assoc, mul_inv_cancel, mul_one,
    standardOuterAutomorphism_one, inv_eq_iff_mul_eq_one]

/-- For `N = 1`, `Cent(s ⋊ θ̂, GL(1, ℂ))° = 1`. -/
theorem map_connectedComponentOfOne_twistedCentralizer_one (s : GL (Fin 1) ℂ) :
    (Subgroup.connectedComponentOfOne (twistedCentralizer 1 s)).map
      (twistedCentralizer 1 s).subtype = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨h, hh, rfl⟩
  rw [Subgroup.mem_bot, Subgroup.subtype_apply]
  have hh' : h ∈ connectedComponent (1 : twistedCentralizer 1 s) := hh
  let f : twistedCentralizer 1 s → ℝ := fun x =>
    (((x : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0).re
  have hf : Continuous f := Complex.continuous_re.comp
    ((Units.continuous_val.comp continuous_subtype_val).matrix_elem 0 0)
  have hpm : ∀ x : twistedCentralizer 1 s, ((x : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 1 ∨
      ((x : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = -1 := fun x => by
    have h2 := congrArg (fun y : GL (Fin 1) ℂ => (y : Matrix (Fin 1) (Fin 1) ℂ) 0 0)
      (mem_twistedCentralizer_one.1 x.2)
    simp only [gl1_mul_apply, Units.val_one, one_apply_eq] at h2
    exact mul_self_eq_one_iff.1 h2
  have hpc := (isPreconnected_connectedComponent (x := (1 : twistedCentralizer 1 s))).image f
    hf.continuousOn
  have h1 : f 1 ∈ f '' connectedComponent (1 : twistedCentralizer 1 s) :=
    ⟨1, mem_connectedComponent, rfl⟩
  have hfh : f h ∈ f '' connectedComponent (1 : twistedCentralizer 1 s) := ⟨h, hh', rfl⟩
  rcases hpm h with h' | h'
  · exact gl1_ext (by rw [h']; simp)
  · exfalso
    have hf1 : f 1 = 1 := by simp [f]
    have hfh' : f h = -1 := by simp [f, h']
    obtain ⟨y, -, hy⟩ := hpc.Icc_subset hfh h1 (show (0 : ℝ) ∈ Set.Icc (f h) (f 1) by
      rw [hf1, hfh']; norm_num)
    rcases hpm y with hy' | hy' <;> simp [f, hy'] at hy

/-- The sign character `ℤˣ → GL(1, ℂ)`. -/
def signChar : ℤˣ →* GL (Fin 1) ℂ := Units.map (algebraMap ℤ (Matrix (Fin 1) (Fin 1) ℂ)).toMonoidHom

/-- `sgn(-1) = -1`. -/
theorem signChar_neg_one : signChar (-1) = -1 :=
  gl1_ext (by simp [signChar])

/-- The scalars `ℂˣ → GL(1, ℂ)`. -/
def scalar : ℂˣ →* GL (Fin 1) ℂ := Units.map (algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ)).toMonoidHom

/-- The entry of a scalar. -/
theorem scalar_apply (c : ℂˣ) : (scalar c : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = c := by
  simp [scalar, Matrix.algebraMap_matrix_apply]

/-- The datum `s = 1`, `ᴸG = 1 × ℤˣ` of `GL(1)`. -/
def trivialDatum : TwistedEndoscopicDatum 1 ℤˣ where
  s := 1
  isSemisimple := by
    rw [map_one, mul_one, Units.val_one, toLin'_one]
    exact Module.End.isSemisimple_id
  L := (⊥ : Subgroup (GL (Fin 1) ℂ)).prod ⊤
  le_centralizer x hx := by
    rw [Subgroup.mem_bot.1 (Subgroup.mem_prod.1 hx).1]
    exact one_mem _
  surjective σ := ⟨(1, σ), Subgroup.mem_prod.2 ⟨one_mem _, Subgroup.mem_top _⟩, rfl⟩
  admissible := ⟨⊤, isOpen_univ, fun _ _ => Subgroup.mem_prod.2 ⟨one_mem _, Subgroup.mem_top _⟩⟩
  dual_eq g := by
    rw [map_connectedComponentOfOne_twistedCentralizer_one, Subgroup.mem_prod]
    simp

/-- The datum `s = 1`, `ᴸG` the graph `{(sgn σ, σ)}` of the sign character. -/
def signDatum : TwistedEndoscopicDatum 1 ℤˣ where
  s := 1
  isSemisimple := trivialDatum.isSemisimple
  L := (signChar.prod (MonoidHom.id ℤˣ)).range
  le_centralizer := by
    rintro _ ⟨u, rfl⟩
    exact mem_twistedCentralizer_one.2 (show signChar u * signChar u = 1 by
      rw [← map_mul, Int.units_mul_self, map_one])
  surjective σ := ⟨_, ⟨σ, rfl⟩, rfl⟩
  admissible := ⟨⊥, isOpen_discrete _, fun u hu => ⟨u, by rw [Subgroup.mem_bot.1 hu]; simp⟩⟩
  dual_eq g := by
    rw [map_connectedComponentOfOne_twistedCentralizer_one, Subgroup.mem_bot]
    constructor
    · rintro ⟨u, hu⟩
      simp only [MonoidHom.prod_apply, MonoidHom.id_apply, Prod.mk.injEq] at hu
      rw [← hu.1, hu.2, map_one]
    · rintro rfl
      exact one_mem _

/-- `ℂ ≅` the binary forms of degree `0` (the constants). -/
def constEquiv : ℂ ≃ₗ[ℂ] homogeneousSubmodule (Fin 2) ℂ 0 :=
  LinearEquiv.ofBijective (LinearMap.codRestrict _ (Algebra.linearMap ℂ (MvPolynomial (Fin 2) ℂ))
      fun c => (mem_homogeneousSubmodule _ _).2 <| by
        rw [← totalDegree_zero_iff_isHomogeneous]; exact totalDegree_C c)
    ⟨fun a b h => C_injective (Fin 2) ℂ (congrArg Subtype.val h), fun p =>
      ⟨coeff 0 p.1, Subtype.ext (totalDegree_eq_zero_iff_eq_C.1
        ((totalDegree_zero_iff_isHomogeneous (Fin 2)).2 p.2)).symm⟩⟩

/-- The homomorphism `(ℤ/3)² ⊇ …`, i.e. the character `χ : ℤˣ → ℂˣ`, `χ(-1) = -1`. -/
def chi : ℤˣ →* ℂˣ := Units.map (Int.castRingHom ℂ).toMonoidHom

/-- `χ ≠ 1`. -/
theorem chi_ne_one : chi ≠ 1 := fun h => by
  have := congrArg (fun f : ℤˣ →* ℂˣ => ((f (-1) : ℂˣ) : ℂ)) h
  norm_num [chi] at this

/-- `χ² = 1`. -/
theorem chi_sq : chi ^ 2 = 1 := by
  rw [sq]
  ext u
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [chi]

/-- Blocks `ZMod 3` of rank `1`, contragredient `μ ↦ -μ`. -/
abbrev toy : ArthurGLData.{0} where
  Block := ZMod 3
  rank _ := 1
  rank_pos _ := Nat.one_pos
  dual μ := -μ
  dual_dual := neg_neg
  rank_dual _ := rfl

/-- The parameter `μ = μ ⊠ ν_1` of `GL(1)`. -/
def single (μ : ZMod 3) : toy.Param 1 := ⟨{(μ, 1)}, rfl⟩

/-- The Speh parameter `μ_0 ⊠ ν_2` of `GL(2)`. -/
def speh : toy.Param 2 := ⟨{(0, 2)}, rfl⟩

/-- `2 (μ_0 ⊠ ν_1)`. -/
def psiTwice : toy.Param 2 := ⟨{(0, 1), (0, 1)}, rfl⟩

/-- `μ_1 ⊞ μ_1^∨`. -/
def psiPair : toy.Param 2 := ⟨{(1, 1), (2, 1)}, rfl⟩

/-- `μ_1 ⊞ μ_1^∨ ⊞ μ_1 ⊠ ν_2 ⊞ μ_1^∨ ⊠ ν_2`, four components on two blocks. -/
def psiComp : toy.Param 6 := ⟨{(1, 1), (2, 1), (1, 2), (2, 2)}, rfl⟩

/-- The entries of `single μ` form a point. -/
instance (μ : ZMod 3) : Unique (single μ).1.ToType where
  default := ⟨(μ, 1), ⟨0, by simp [single]⟩⟩
  uniq := by
    rintro ⟨x, i⟩
    have hx : x = (μ, 1) :=
      Multiset.mem_singleton.1 (Multiset.count_pos.1 (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2))
    subst hx
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (show i.val = 0 by
      have := i.2; simp only [single, Multiset.count_singleton_self] at this; omega)))

/-- Decidable equality on the point `single μ`. -/
instance (μ : ZMod 3) : DecidableEq (single μ).1.ToType := fun a b => isTrue (Subsingleton.elim a b)

/-- `ℂ¹ ⊗ ν_1 ≅ ℂ¹`, the space of `ψ̃` for `ψ = μ`. -/
def paramSpaceEquiv (μ : ZMod 3) : toy.ParamSpace (single μ) ≃ₗ[ℂ] (Fin 1 → ℂ) :=
  (DirectSum.linearEquivFunOnFintype ℂ _ _).trans <| (LinearEquiv.piUnique ℂ _).trans <|
    (TensorProduct.congr (LinearEquiv.refl ℂ (Fin 1 → ℂ)) constEquiv.symm).trans
      (TensorProduct.rid ℂ _)

/-- `G_μ` trivial. -/
def gTriv : ∀ μ : toy.Block, toy.dual μ = μ → TwistedEndoscopicDatum (toy.rank μ) ℤˣ :=
  fun _ _ => trivialDatum

/-- `G_μ` the sign datum. -/
def gSign : ∀ μ : toy.Block, toy.dual μ = μ → TwistedEndoscopicDatum (toy.rank μ) ℤˣ :=
  fun _ _ => signDatum

/-- The component of `single μ` is `(μ, 1)`. -/
theorem mem_single (μ : ZMod 3) : (μ, 1) ∈ (single μ).1 := Multiset.mem_singleton_self _

/-- Every component of `single μ` is `(μ, 1)`. -/
theorem val_eq_of_single {μ : ZMod 3} (x : {x // x ∈ (single μ).1}) : x.1 = (μ, 1) :=
  Multiset.mem_singleton.1 x.2

/-- `Ψ_2(GL(0)) = ∅`: the empty sum is not a single `μ ⊠ ν`. -/
theorem discreteParams_zero (D : ArthurGLData.{u}) : D.discreteParams 0 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun ⟨s, hs⟩ h => ?_
  have : s = 0 := by
    rw [Multiset.sum_eq_zero_iff] at hs
    exact Multiset.eq_zero_of_forall_notMem fun x hx =>
      (Nat.mul_pos (D.rank_pos x.1) x.2.pos).ne' (hs _ (Multiset.mem_map_of_mem _ hx))
  have h' : Multiset.card s = 1 := h
  rw [this, Multiset.card_zero] at h'
  exact zero_ne_one h'

/-- The Speh parameter `μ_0 ⊠ ν_2` and the non-self-dual `μ_1` are discrete; `2 μ_0` is not. -/
theorem discreteParams_values :
    speh ∈ toy.discreteParams 2 ∧ psiTwice ∉ toy.discreteParams 2 ∧
      single 1 ∈ toy.discreteParams 1 := by
  refine ⟨rfl, ?_, rfl⟩
  show ¬ Multiset.card ({(0, 1), (0, 1)} : Multiset (ZMod 3 × ℕ+)) = 1
  decide

/-- The central character of a primitive `ψ` has order `1` or `2` when `ω(μ^∨) = ω(μ)⁻¹`. -/
theorem centralCharacter_sq_of_primitive (D : ArthurGLData.{u}) {C : Type*} [Group C]
    (ω : D.Block → C →* ℂˣ) (hω : ∀ μ, ω (D.dual μ) = (ω μ)⁻¹) {N : ℕ} {ψ : D.Param N}
    (hψ : ψ ∈ D.primitiveParams N) : D.centralCharacter ω ψ ^ 2 = 1 := by
  obtain ⟨μ, h, hd⟩ := hψ
  have h1 : ω μ = (ω μ)⁻¹ := by rw [← hω, hd]
  simp only [centralCharacter, h, Multiset.map_singleton, Multiset.prod_singleton]
  calc (ω μ ^ ((1 : ℕ+) : ℕ)) ^ 2 = ω μ * ω μ := (congrArg (· ^ 2) (pow_one (ω μ))).trans (sq _)
    _ = ω μ * (ω μ)⁻¹ := congrArg (ω μ * ·) h1
    _ = 1 := MonoidHom.ext fun x => by simp

/-- `η_{μ_0} = χ ≠ 1` and `η_{μ_0 ⊠ ν_2} = χ² = 1` for `ω(μ_0) = χ`, `ω(μ_{1,2}) = 1`. -/
theorem centralCharacter_values :
    toy.centralCharacter (fun μ => if μ = 0 then chi else 1) (single 0) = chi ∧ chi ≠ 1 ∧
      toy.centralCharacter (fun μ => if μ = 0 then chi else 1) speh = 1 := by
  refine ⟨?_, chi_ne_one, ?_⟩
  · simp [centralCharacter, single]
    exact pow_one chi
  · simpa [centralCharacter, speh] using chi_sq

/-- `μ_1^θ = μ_1^∨ = μ_2`. -/
theorem thetaDual_single : toy.thetaDual (single 1) = single 2 := Subtype.ext (by decide)

/-- `ψ ↦ ψ^θ` is an involution. -/
theorem thetaDual_thetaDual (D : ArthurGLData.{u}) {N : ℕ} (ψ : D.Param N) :
    D.thetaDual (D.thetaDual ψ) = ψ := Subtype.ext <| by
  show Multiset.map _ (Multiset.map _ ψ.1) = ψ.1
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id ψ.1]
  exact Multiset.map_congr rfl fun x _ => Prod.ext (D.dual_dual x.1) rfl

/-- `μ_1 ⊞ μ_1^∨` is all `J ⊔ J'`; `μ_0 ⊞ μ_0 ⊠ ν_2` is all `I`. -/
theorem thetaSplit_values :
    toy.thetaSplit psiPair.1 = (0, psiPair.1) ∧
      toy.thetaSplit {(0, 1), (0, 2)} = ({(0, 1), (0, 2)}, 0) := by
  decide

/-- `ψ = ψ_I ⊞ ψ_{J ⊔ J'}`. -/
theorem thetaSplit_add (D : ArthurGLData.{u}) [DecidableEq D.Block] (ψ : Multiset (D.Block × ℕ+)) :
    (D.thetaSplit ψ).1 + (D.thetaSplit ψ).2 = ψ := by
  simp only [thetaSplit, ne_eq]
  exact Multiset.filter_add_not _ ψ

/-- `ν_1` is trivial. -/
theorem sl2Rep_one (g : SL(2, ℂ)) (p : homogeneousSubmodule (Fin 2) ℂ (((1 : ℕ+) : ℕ) - 1)) :
    sl2Rep 1 g p = p := by
  apply Subtype.ext
  show bind₁ _ p.1 = p.1
  have hp : p.1 = C (coeff 0 p.1) :=
    totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous (Fin 2)).2 p.2)
  rw [hp, bind₁_C_right]

/-- The unipotent `[[1, 1], [0, 1]] ∈ SL(2, ℂ)`. -/
def unip : SL(2, ℂ) := ⟨!![1, 1; 0, 1], by simp [det_fin_two]⟩

/-- On `ν_2` (linear forms), `-1` acts by `-1` and `[[1, 1], [0, 1]]` sends `x₁ ↦ x₀ + x₁`. -/
theorem sl2Rep_two_values :
    (sl2Rep 2 (-1) ⟨X 0, isHomogeneous_X ℂ 0⟩ : MvPolynomial (Fin 2) ℂ) = -X 0 ∧
      (sl2Rep 2 unip ⟨X 1, isHomogeneous_X ℂ 1⟩ : MvPolynomial (Fin 2) ℂ) = X 0 + X 1 := by
  constructor
  · show bind₁ _ (X 0) = _
    simp [Fin.sum_univ_two]
  · show bind₁ _ (X 1) = _
    simp [Fin.sum_univ_two, unip]

/-- For `G_{μ_0}` the sign datum, `((-1), -1) ∈ L_{μ_0}` but `((-1), 1) ∉ L_{μ_0}`. -/
theorem lPsi_sign :
    ((fun _ => -1, -1) : (∀ x : {x // x ∈ (single 0).1}, GL (Fin (toy.rank x.1.1)) ℂ)
      × ℤˣ) ∈ toy.lPsi gSign (single 0) ∧
    ((fun _ => -1, 1) : (∀ x : {x // x ∈ (single 0).1}, GL (Fin (toy.rank x.1.1)) ℂ)
      × ℤˣ) ∉ toy.lPsi gSign (single 0) := by
  constructor
  · refine Subgroup.mem_inf.2 ⟨Subgroup.mem_iInf.2 fun μ => Subgroup.mem_iInf.2 fun h => ?_,
      Subgroup.mem_iInf.2 fun μ => Subgroup.mem_iInf.2 fun ν => Subgroup.mem_iInf.2 fun h =>
        Subgroup.mem_iInf.2 fun hne => absurd (by rw [val_eq_of_single μ]; exact neg_zero) hne⟩
    exact ⟨-1, by simp [signChar_neg_one]⟩
  · intro h
    obtain ⟨u, hu⟩ := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 h).1
      ⟨(0, 1), mem_single 0⟩) (neg_zero (G := ZMod 3))
    have h1 : signChar u = -1 := congrArg Prod.fst hu
    have h2 : u = 1 := congrArg Prod.snd hu
    rw [h2, map_one] at h1
    exact neg_one_ne_one_gl1 h1.symm

/-- The pairing `g_{μ^∨} = ᵗg_μ⁻¹`: `(g_1, g_2) = (2, 2) ∉ L_{μ_1 ⊞ μ_2}`. -/
theorem not_mem_lPsi_pair :
    ((fun _ => scalar (Units.mk0 2 two_ne_zero), 1) : (∀ x : {x // x ∈ psiPair.1},
      GL (Fin (toy.rank x.1.1)) ℂ) × ℤˣ) ∉ toy.lPsi gTriv psiPair := by
  intro h
  have h2 := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1
    (Subgroup.mem_inf.1 h).2 ⟨(1, 1), by decide⟩) ⟨(2, 1), by decide⟩) (by decide)) (by decide)
  have h3 : Units.map (MonoidHomClass.toMonoidHom (reindexAlgEquiv ℂ ℂ _))
      (scalar (Units.mk0 2 two_ne_zero)) = transposeInv ℂ (scalar (Units.mk0 2 two_ne_zero)) := h2
  rw [units_map_reindex_gl1, transposeInv_gl1, ← map_inv] at h3
  have := congrArg (fun g : GL (Fin 1) ℂ => (g : Matrix (Fin 1) (Fin 1) ℂ) 0 0) h3
  simp only [scalar_apply, Units.val_inv_eq_inv_val, Units.val_mk0] at this
  norm_num at this

/-- One factor per component: on `μ_1 ⊞ μ_1^∨ ⊞ μ_1 ⊠ ν_2 ⊞ μ_1^∨ ⊠ ν_2`, `g_{(μ_1, 1)} = 2`,
`g_{(μ_2, 1)} = 1/2` and `g_{(μ_1, 2)} = g_{(μ_2, 2)} = 1` lie in `L_ψ`, although `μ_1` carries
`2` and `1`; pairing `(μ, n)` with `(μ^∨, n')` for `n' ≠ n` (one factor per block) excludes it. -/
theorem mem_lPsi_components :
    ((fun x => if x.1 = (1, 1) then scalar (Units.mk0 2 two_ne_zero)
        else if x.1 = (2, 1) then (scalar (Units.mk0 2 two_ne_zero))⁻¹ else 1, 1) :
      (∀ x : {x // x ∈ psiComp.1}, GL (Fin (toy.rank x.1.1)) ℂ) × ℤˣ) ∈
      toy.lPsi gTriv psiComp := by
  have hsd : ∀ x ∈ psiComp.1, toy.dual x.1 ≠ x.1 := by decide
  refine Subgroup.mem_inf.2 ⟨Subgroup.mem_iInf.2 fun x => Subgroup.mem_iInf.2 fun h =>
      absurd h (hsd x.1 x.2),
    Subgroup.mem_iInf.2 fun x => Subgroup.mem_iInf.2 fun y => Subgroup.mem_iInf.2 fun h =>
      Subgroup.mem_iInf.2 fun _ => ?_⟩
  obtain ⟨⟨μ, n⟩, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  obtain rfl : y = (-μ, n) := h
  show Units.map _ _ = transposeInv ℂ _
  rw [units_map_reindex_gl1, transposeInv_gl1]
  simp only [psiComp, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
  rcases hx with h | h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;>
    simp (config := { decide := true })

/-- `ψ̃` for `ψ = μ` is the scalar `g_μ`: `L_μ × SL(2, ℂ)` acts on `ℂ¹ ⊗ ν_1` through `g_μ`. -/
theorem lEmbedding_single (Gμ : ∀ μ : toy.Block, toy.dual μ = μ → TwistedEndoscopicDatum
    (toy.rank μ) ℤˣ) (μ : ZMod 3) (x : toy.lPsi Gμ (single μ) × SL(2, ℂ)) :
    toy.lEmbedding Gμ (single μ) x =
      ((x.1.1.1 ⟨(μ, 1), mem_single μ⟩ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 • 1 := by
  refine DirectSum.linearMap_ext ℂ fun i => TensorProduct.ext' fun v p => ?_
  obtain rfl : i = default := Unique.uniq _ i
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Module.End.one_apply]
  rw [lEmbedding, Representation.directSum_apply, DirectSum.lmap_lof, Representation.tprod_apply,
    TensorProduct.map_tmul, ← map_smul, TensorProduct.smul_tmul']
  exact congrArg (DirectSum.lof ℂ _ _ _) (congrArg₂ (fun a b => a ⊗ₜ[ℂ] b)
    (toLin'_gl1 (x.1.1.1 ⟨(μ, 1), mem_single μ⟩) v) (sl2Rep_one x.2 p))

/-- On `L_{μ_0}` for trivial `G_{μ_0}`, `g_{μ_0} = 1`. -/
theorem component_gTriv (x : toy.lPsi gTriv (single 0)) : x.1.1 ⟨(0, 1), mem_single 0⟩ = 1 :=
  Subgroup.mem_bot.1 (Subgroup.mem_prod.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1
    (Subgroup.mem_inf.1 x.2).1 ⟨(0, 1), mem_single 0⟩) (neg_zero (G := ZMod 3)))).1

/-- `L_{μ_1} = ⊤` (no self-dual component, no pair). -/
theorem mem_lPsi_single_one (Gμ : ∀ μ : toy.Block, toy.dual μ = μ → TwistedEndoscopicDatum
    (toy.rank μ) ℤˣ) (y : (∀ x : {x // x ∈ (single 1).1},
      GL (Fin (toy.rank x.1.1)) ℂ) × ℤˣ) : y ∈ toy.lPsi Gμ (single 1) :=
  Subgroup.mem_inf.2 ⟨Subgroup.mem_iInf.2 fun μ => Subgroup.mem_iInf.2 fun h =>
      absurd h (by rw [val_eq_of_single μ]; decide),
    Subgroup.mem_iInf.2 fun μ => Subgroup.mem_iInf.2 fun ν => Subgroup.mem_iInf.2 fun h =>
      absurd h (by rw [val_eq_of_single μ, val_eq_of_single ν]; decide)⟩

/-- `ψ̃(g_{μ_1} = -1, 1) = -1`, `-1` times the direct sum of trivial representations. -/
theorem lEmbedding_neg (Gμ : ∀ μ : toy.Block, toy.dual μ = μ → TwistedEndoscopicDatum
    (toy.rank μ) ℤˣ) :
    toy.lEmbedding Gμ (single 1) (⟨(fun _ => -1, 1), mem_lPsi_single_one Gμ _⟩, 1) =
      (-1 : ℂ) • (Representation.directSum (fun _ => Representation.trivial ℂ
        (toy.lPsi Gμ (single 1) × SL(2, ℂ)) _) (⟨(fun _ => -1, 1), mem_lPsi_single_one Gμ _⟩, 1) :
          Module.End ℂ (toy.ParamSpace (single 1))) := by
  rw [lEmbedding_single]
  refine DirectSum.linearMap_ext ℂ fun i => LinearMap.ext fun t => ?_
  simp [Representation.directSum_apply]

/-- A lift to `1 × Γ` of `ψ̃` for `ψ = μ_0`, `G_{μ_0}` trivial. -/
def liftTriv : toy.lPsi gTriv (single 0) × SL(2, ℂ) →* trivialDatum.L :=
  MonoidHom.codRestrict ((MonoidHom.inr (GL (Fin 1) ℂ) ℤˣ).comp ((MonoidHom.snd _ ℤˣ).comp
    ((Subgroup.subtype _).comp (MonoidHom.fst _ _)))) trivialDatum.L
    fun _ => Subgroup.mem_prod.2 ⟨one_mem _, Subgroup.mem_top _⟩

/-- `ψ̃` for `ψ = μ_0` factors through `ᴸG = 1 × Γ` when `G_{μ_0}` is trivial. -/
theorem liftTriv_mem : liftTriv ∈ toy.lifts gTriv (single 0) trivialDatum := by
  refine ⟨paramSpaceEquiv 0, fun x => ⟨?_, rfl⟩⟩
  rw [lEmbedding_single, component_gTriv, Units.val_one, one_apply_eq, one_smul]
  show toLin' ((1 : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) = _
  rw [Units.val_one, toLin'_one, Module.End.one_eq_id, LinearEquiv.conj_id]

/-- Any `ψ_G` into `1 × Γ` compatible with `Γ` is unique. -/
theorem lift_unique {L : Type*} [Group L] (p : L →* ℤˣ) (a b : L →* trivialDatum.L)
    (ha : ∀ x, (a x).1.2 = p x) (hb : ∀ x, (b x).1.2 = p x) : a = b :=
  MonoidHom.ext fun x => Subtype.ext (Prod.ext
    ((Subgroup.mem_bot.1 (Subgroup.mem_prod.1 (a x).2).1).trans
      (Subgroup.mem_bot.1 (Subgroup.mem_prod.1 (b x).2).1).symm) ((ha x).trans (hb x).symm))

/-- No `ψ_G` for `ψ = μ` into `ᴸG = 1 × Γ` when some `g_μ = -1` at `h = 1`. -/
theorem lifts_eq_empty (Gμ : ∀ μ : toy.Block, toy.dual μ = μ → TwistedEndoscopicDatum
    (toy.rank μ) ℤˣ) (μ : ZMod 3) (x : toy.lPsi Gμ (single μ))
    (hx : x.1.1 ⟨(μ, 1), mem_single μ⟩ = -1) : toy.lifts Gμ (single μ) trivialDatum = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun ψG ⟨e, he⟩ => ?_
  have h1 := (he (x, 1)).1
  rw [Subgroup.mem_bot.1 (Subgroup.mem_prod.1 (ψG (x, 1)).2).1, lEmbedding_single] at h1
  dsimp only at h1
  rw [hx, map_smul, Module.End.one_eq_id, LinearEquiv.conj_id, Units.val_one, toLin'_one] at h1
  have := congrFun (LinearMap.congr_fun h1 1) 0
  norm_num at this

/-- `μ_1` (not self-dual) has no lift through `ᴸG = 1 × Γ`. -/
theorem lifts_single_one : toy.lifts gTriv (single 1) trivialDatum = ∅ :=
  lifts_eq_empty gTriv 1 ⟨(fun _ => -1, 1), mem_lPsi_single_one gTriv _⟩ rfl

/-- `μ_0 ∈ Ψ(G)` for `G = (1, 1 × Γ)` and `G_{μ_0}` trivial. -/
theorem single_zero_mem_factorsParams : single 0 ∈ toy.factorsParams gTriv trivialDatum :=
  ⟨by show Multiset.map _ {((0 : ZMod 3), (1 : ℕ+))} = {(0, 1)}; decide, liftTriv, liftTriv_mem⟩

/-- The self-dual `μ_0 ∉ Ψ(G)` when `G_{μ_0}` carries the sign character and `G` does not. -/
theorem single_zero_not_mem_factorsParams_sign :
    single 0 ∉ toy.factorsParams gSign trivialDatum := fun ⟨_, ψG, h⟩ => by
  rw [lifts_eq_empty gSign 0 ⟨(fun _ => -1, -1), lPsi_sign.1⟩ rfl] at h
  exact h

/-- `μ_1 ∉ Ψ(G)`. -/
theorem single_one_not_mem_factorsParams : single 1 ∉ toy.factorsParams gTriv trivialDatum :=
  fun ⟨_, ψG, h⟩ => by
    rw [lifts_single_one] at h
    exact h

/-- `μ_0 ∈ Ψ̃_prim(G) ∩ Ψ̃_2(G) ∩ Φ̃_2(G)` for `G = (1, 1 × Γ)`. -/
theorem single_zero_mem :
    single 0 ∈ toy.primitiveFactorsParams gTriv trivialDatum ∧
      single 0 ∈ toy.ellipticParams gTriv trivialDatum ∧
        single 0 ∈ toy.temperedEllipticParams gTriv trivialDatum := by
  have h2 : single 0 ∈ toy.ellipticParams gTriv trivialDatum :=
    ⟨single_zero_mem_factorsParams, by
      show Multiset.Nodup {((0 : ZMod 3), (1 : ℕ+))} ∧
        ∀ x ∈ ({((0 : ZMod 3), (1 : ℕ+))} : Multiset (ZMod 3 × ℕ+)), -x.1 = x.1
      decide⟩
  refine ⟨⟨single_zero_mem_factorsParams, 0, rfl, by decide⟩, h2, h2, fun x hx => ?_⟩
  rw [show x = (0, 1) from Multiset.mem_singleton.1 hx]

/-- `μ_0 ⊠ ν_2 ∉ Ψ̃_prim(G)` and `∉ Φ̃_2(G)`; `2 μ_0 ∉ Ψ̃_2(G)`, for every `G`. -/
theorem not_mem_of_shape (G : TwistedEndoscopicDatum 2 ℤˣ) :
    speh ∉ toy.primitiveFactorsParams gTriv G ∧ psiTwice ∉ toy.ellipticParams gTriv G ∧
      speh ∉ toy.temperedEllipticParams gTriv G := by
  refine ⟨fun ⟨_, μ, hx, _⟩ => ?_, fun ⟨_, h⟩ => ?_, fun ⟨_, h⟩ => ?_⟩
  · rw [show speh.1 = {((0 : ZMod 3), (2 : ℕ+))} from rfl, Multiset.singleton_inj,
      Prod.mk.injEq] at hx
    exact absurd hx.2 (by decide)
  · exact absurd h.1 (by decide)
  · exact absurd (h (0, 2) (Multiset.mem_singleton_self _)) (by decide)

/-- The lifts of `μ_0` form a point. -/
theorem lifts_single_zero_subsingleton :
    Subsingleton (toy.lifts gTriv (single 0) trivialDatum) :=
  ⟨fun a b => by
    obtain ⟨_, ha⟩ := a.2
    obtain ⟨_, hb⟩ := b.2
    exact Subtype.ext (lift_unique ((MonoidHom.snd _ ℤˣ).comp
      ((toy.lPsi gTriv (single 0)).subtype.comp (MonoidHom.fst _ SL(2, ℂ)))) _ _
        (fun x => (ha x).2) fun x => (hb x).2)⟩

/-- `m_ψ = 1` for `ψ = μ_0`, `G = (1, 1 × Γ)`, agreeing with `Nat.card` of the lifts (`Ĝ = 1`). -/
theorem multiplicity_single_zero :
    toy.multiplicity gTriv trivialDatum (single 0) = 1 ∧
      Nat.card (toy.lifts gTriv (single 0) trivialDatum) = 1 := by
  have hs := lifts_single_zero_subsingleton
  refine ⟨Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => Quot.inductionOn a fun a =>
    Quot.inductionOn b fun b => congrArg (Quot.mk _) (hs.elim a b)⟩,
    ⟨Quot.mk _ ⟨liftTriv, liftTriv_mem⟩⟩⟩,
    Nat.card_eq_one_iff_unique.2 ⟨hs, ⟨⟨liftTriv, liftTriv_mem⟩⟩⟩⟩

/-- `m_ψ = 0` for `ψ = μ_1`, which has no lift. -/
theorem multiplicity_single_one : toy.multiplicity gTriv trivialDatum (single 1) = 0 :=
  Nat.card_eq_zero.2 (Or.inl ⟨fun q => Quot.inductionOn (motive := fun _ => False) q fun a =>
    (Set.eq_empty_iff_forall_notMem.1 lifts_single_one) a.1 a.2⟩)

/-- `ℂ^{rank μ} ⊗ ν_1` for `ψ = μ` is a line. -/
theorem finrank_paramSpace (μ : ZMod 3) : Module.finrank ℂ (toy.ParamSpace (single μ)) = 1 := by
  rw [(paramSpaceEquiv μ).finrank_eq, Module.finrank_fin_fun]

/-- Under the swap of `Bool`, `1_{true}` is not symmetric and `1` is. -/
theorem outSymmetric_swap :
    (fun b : Bool => if b then (1 : ℂ) else 0) ∉ outSymmetric
      (L := (⊤ : Subgroup (GL (Fin 1) ℂ × Unit))) (fun _ => Equiv.swap true false) ⊤ ∧
    (fun _ : Bool => (1 : ℂ)) ∈ outSymmetric
      (L := (⊤ : Subgroup (GL (Fin 1) ℂ × Unit))) (fun _ => Equiv.swap true false) ⊤ := by
  constructor
  · intro h
    have := congrFun (LinearMap.mem_ker.1 (Submodule.mem_iInf _ |>.1
      (Submodule.mem_inf.1 h).2 1)) true
    simp at this
  · exact Submodule.mem_inf.2 ⟨Submodule.mem_top, Submodule.mem_iInf _ |>.2 fun _ =>
      LinearMap.mem_ker.2 (by ext b; simp)⟩

/-- The symmetric part of `F = 0` is `0`. -/
theorem outSymmetric_bot :
    outSymmetric (L := (⊤ : Subgroup (GL (Fin 1) ℂ × Unit))) (fun _ => (1 : Equiv.Perm Bool)) ⊥ =
      ⊥ :=
  bot_inf_eq _

end ArthurGLData.ParameterSanity
