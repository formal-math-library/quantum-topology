import Canon.Lemmas.ComplementaryLemmas.Hecke.Level
import Canon.NumberTheory.Automorphic.ArthurClassification.TwistedEndoscopy

noncomputable section

open Matrix Matrix.GeneralLinearGroup ArthurParameter

namespace TwistedEndoscopySanity

/-- `x_α(t) = [1, t; 0, 1]`. -/
def xα (t : ℤ) : GL (Fin 2) ℤ :=
  ⟨!![1, t; 0, 1], !![1, -t; 0, 1], by simp [one_fin_two], by simp [one_fin_two]⟩

/-- The sign character `ℤˣ → GL(1, ℂ)`. -/
def signChar : ℤˣ →* GL (Fin 1) ℂ := Units.map (algebraMap ℤ (Matrix (Fin 1) (Fin 1) ℂ)).toMonoidHom

/-- The tautological character `ℂˣ → GL(1, ℂ)`. -/
def tautChar : ℂˣ →* GL (Fin 1) ℂ := Units.map (algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ)).toMonoidHom

theorem gl1_ext {g h : GL (Fin 1) ℂ}
    (H : (g : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = (h : Matrix (Fin 1) (Fin 1) ℂ) 0 0) : g = h :=
  Units.ext <| Matrix.ext fun i j => by rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact H

theorem gl1_mul_apply (g h : GL (Fin 1) ℂ) :
    ((g * h : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 =
      (g : Matrix (Fin 1) (Fin 1) ℂ) 0 0 * (h : Matrix (Fin 1) (Fin 1) ℂ) 0 0 := by
  simp [Matrix.mul_apply]

theorem gl1_comm (g h : GL (Fin 1) ℂ) : g * h = h * g :=
  gl1_ext (by rw [gl1_mul_apply, gl1_mul_apply, mul_comm])

theorem signChar_apply (u : ℤˣ) : (signChar u : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = ((u : ℤ) : ℂ) := by
  simp [signChar, Matrix.algebraMap_matrix_apply]

theorem tautChar_apply (u : ℂˣ) : (tautChar u : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = u := by
  simp [tautChar, Matrix.algebraMap_matrix_apply]

theorem signChar_neg_one : signChar (-1) = -1 :=
  gl1_ext (by rw [signChar_apply]; simp)

theorem neg_one_ne_one_gl1 : (-1 : GL (Fin 1) ℂ) ≠ 1 := fun h => by
  have := congrArg (fun x : GL (Fin 1) ℂ => (x : Matrix (Fin 1) (Fin 1) ℂ) 0 0) h
  simp only [Units.val_neg, Units.val_one, one_apply_eq] at this
  norm_num at this

theorem signChar_neg_one_ne_one : signChar (-1) ≠ 1 := fun h => by
  have := congrArg (fun x : GL (Fin 1) ℂ => (x : Matrix (Fin 1) (Fin 1) ℂ) 0 0) h
  simp only [signChar_apply, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
    one_apply_eq] at this
  norm_num at this

theorem det_signChar (u : ℤˣ) :
    ((Matrix.GeneralLinearGroup.det (signChar u) : ℂˣ) : ℂ) = ((u : ℤ) : ℂ) := by
  change (signChar u : Matrix (Fin 1) (Fin 1) ℂ).det = _
  rw [det_unique]
  exact signChar_apply u

/-- `-1 ∈ SU(2)`. -/
def negOne : specialUnitaryGroup (Fin 2) ℂ :=
  ⟨-1, by simp [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, det_neg]⟩

theorem rev_two_zero : Fin.rev (0 : Fin 2) = 1 := rfl

theorem rev_two_one : Fin.rev (1 : Fin 2) = 0 := rfl

theorem rev_three_one : Fin.rev (1 : Fin 3) = 1 := rfl

theorem rev_three_two : Fin.rev (2 : Fin 3) = 0 := rfl

/-- An involutive matrix (`m² = 1`) is semisimple: `X² - 1` is squarefree. -/
theorem isSemisimple_toLin'_of_mul_self {N : ℕ} {m : Matrix (Fin N) (Fin N) ℂ} (h : m * m = 1) :
    Module.End.IsSemisimple (toLin' m) := by
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := Polynomial.X ^ 2 - Polynomial.C 1)
    (Polynomial.separable_X_pow_sub_C (F := ℂ) (n := 2) 1 (by norm_num) one_ne_zero).squarefree ?_
  rw [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, map_one, sq, Module.End.mul_eq_comp,
    ← toLin'_mul, h, toLin'_one, ← Module.End.one_eq_id, sub_self]

/-- `[1, t; 0, 1] ∈ GL(2, ℂ)`. -/
def upper (t : ℂ) : GL (Fin 2) ℂ :=
  ⟨!![1, t; 0, 1], !![1, -t; 0, 1], by simp [one_fin_two], by simp [one_fin_two]⟩

/-- `[1, 0; t, 1] ∈ GL(2, ℂ)`. -/
def lower (t : ℂ) : GL (Fin 2) ℂ :=
  ⟨!![1, 0; t, 1], !![1, 0; -t, 1], by simp [one_fin_two], by simp [one_fin_two]⟩

/-- `diag(e^t, e^{-t}) ∈ GL(2, ℂ)`. -/
def torus (t : ℂ) : GL (Fin 2) ℂ :=
  ⟨!![Complex.exp t, 0; 0, Complex.exp (-t)], !![Complex.exp (-t), 0; 0, Complex.exp t],
    by simp [one_fin_two, ← Complex.exp_add], by simp [one_fin_two, ← Complex.exp_add]⟩

/-- `diag(-1, 1) ∈ GL(2, ℂ)`. -/
def spS : GL (Fin 2) ℂ :=
  ⟨!![-1, 0; 0, 1], !![-1, 0; 0, 1], by simp [one_fin_two], by simp [one_fin_two]⟩

/-- `diag(-1, 1, 1) ∈ GL(3, ℂ)`. -/
def s3 : GL (Fin 3) ℂ :=
  ⟨diagonal ![-1, 1, 1], diagonal ![-1, 1, 1],
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; fin_cases i <;> simp,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; fin_cases i <;> simp⟩

theorem continuous_upper : Continuous upper := by
  rw [Units.continuous_iff]
  constructor <;> refine continuous_matrix fun i j => ?_ <;> fin_cases i <;> fin_cases j <;>
    simp [upper] <;> fun_prop

theorem continuous_lower : Continuous lower := by
  rw [Units.continuous_iff]
  constructor <;> refine continuous_matrix fun i j => ?_ <;> fin_cases i <;> fin_cases j <;>
    simp [lower] <;> fun_prop

theorem continuous_torus : Continuous torus := by
  rw [Units.continuous_iff]
  constructor <;> refine continuous_matrix fun i j => ?_ <;> fin_cases i <;> fin_cases j <;>
    simp [torus] <;> fun_prop

theorem upper_zero : upper 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [upper]

theorem lower_zero : lower 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [lower]

theorem torus_zero : torus 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [torus]

/-- `diag(i, -i) ∈ SU(2)`. -/
def suA : specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![Complex.I, 0; 0, -Complex.I], by
    refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, by simp [det_fin_two]⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- `[0, 1; -1, 0] ∈ SU(2)`. -/
def suB : specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![0, 1; -1, 0], by
    refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, by simp [det_fin_two]⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

theorem gal_cases (σ : ℂ ≃ₐ[ℝ] ℂ) : σ = 1 ∨ σ = Complex.conjAe := by
  rcases Complex.real_algHom_eq_id_or_conj σ.toAlgHom with h | h
  · exact Or.inl (AlgEquiv.ext fun z => congrArg (fun f : ℂ →ₐ[ℝ] ℂ => f z) h)
  · exact Or.inr (AlgEquiv.ext fun z => congrArg (fun f : ℂ →ₐ[ℝ] ℂ => f z) h)

theorem conjAe_ne_one : Complex.conjAe ≠ 1 := fun h => by
  have := congrArg (fun σ : ℂ ≃ₐ[ℝ] ℂ => σ Complex.I) h
  norm_num [Complex.ext_iff] at this

theorem conjAe_mul_conjAe : Complex.conjAe * Complex.conjAe = 1 :=
  AlgEquiv.ext fun z => by simp

open Classical in
/-- The sign character of `Gal(ℂ/ℝ)`: complex conjugation `↦ -1`. -/
def galSign : (ℂ ≃ₐ[ℝ] ℂ) →* GL (Fin 1) ℂ where
  toFun σ := if σ = 1 then 1 else -1
  map_one' := if_pos rfl
  map_mul' σ τ := by
    rcases gal_cases σ with rfl | rfl <;> rcases gal_cases τ with rfl | rfl <;>
      simp [conjAe_ne_one, conjAe_mul_conjAe]

/-- `ᵗx_α(1)⁻¹ = [1, 0; -1, 1]`.
Catalogue: nt-con-standard-outer-automorphism-of-gl-n. -/
theorem transposeInv_xα : (transposeInv ℤ (xα 1) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `θ` stabilises the standard Borel subgroup (upper triangular matrices), for every `N`, `R`.
Catalogue: nt-con-standard-outer-automorphism-of-gl-n. -/
theorem blockTriangular_standardOuterAutomorphism {N : ℕ} {R : Type*} [CommRing R]
    (x : GL (Fin N) R) (hx : (x : Matrix (Fin N) (Fin N) R).BlockTriangular id) :
    (standardOuterAutomorphism N R x : Matrix (Fin N) (Fin N) R).BlockTriangular id := by
  intro i j hij
  rw [standardOuterAutomorphism_apply, coe_units_inv]
  exact blockTriangular_inv_of_blockTriangular hx (Fin.rev_lt_rev.2 hij)

/-- `θ(x_α(1)) = x_α(-1)`: `θ` does not fix the standard splitting.
Catalogue: nt-con-standard-outer-automorphism-of-gl-n. -/
theorem standardOuterAutomorphism_xα :
    (standardOuterAutomorphism 2 ℤ (xα 1) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -1; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `θ'(x_α(1)) = x_α(1)`: `θ'` fixes the standard splitting.
Catalogue: nt-con-standard-outer-automorphism-of-gl-n. -/
theorem standardOuterAutomorphism'_xα :
    (standardOuterAutomorphism' 2 ℤ (xα 1) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- In `G̃⁺`, conjugation by the generator `θ` sends `x_α(1)` to `x_α(-1)`.
Catalogue: nt-con-standard-outer-automorphism-of-gl-n. -/
theorem twistedGroup_conj_xα :
    (SemidirectProduct.inr (-1) * SemidirectProduct.inl (xα 1) * SemidirectProduct.inr (-1)⁻¹ :
      TwistedGroup 2 ℤ) = SemidirectProduct.inl (xα (-1)) := by
  rw [← SemidirectProduct.inl_aut]
  congr 1
  have hn : (-1 : ℤˣ) ≠ 1 := by decide
  have h : outerAction 2 ℤ (-1) = standardOuterAutomorphism 2 ℤ := by simp [outerAction, hn]
  rw [h]
  exact Units.ext (standardOuterAutomorphism_xα.trans rfl)

/-- `θ ∈ G̃` and `1 ∉ G̃`.
Catalogue: nt-con-standard-outer-automorphism-of-gl-n. -/
theorem twistedComponent_spec :
    (SemidirectProduct.inr (-1) : TwistedGroup 2 ℤ) ∈ twistedComponent 2 ℤ ∧
      (1 : TwistedGroup 2 ℤ) ∉ twistedComponent 2 ℤ :=
  ⟨rfl, fun h => (by decide : (1 : ℤˣ) ≠ -1) h⟩

/-- For `N = 1`, `θ(g) = g⁻¹`.
Catalogue: nt-con-standard-outer-automorphism-of-gl-n. -/
theorem standardOuterAutomorphism_one (g : GL (Fin 1) ℂ) : standardOuterAutomorphism 1 ℂ g = g⁻¹ :=
  gl1_ext (by rw [standardOuterAutomorphism_apply]; simp only [Subsingleton.elim (Fin.rev 0) 0])

/-- `g ∈ Cent(s ⋊ θ̂)` iff `s θ̂(g) s⁻¹ = g`.
Catalogue: nt-def-twisted-endoscopic-datum. -/
theorem mem_twistedCentralizer_iff {N : ℕ} (s g : GL (Fin N) ℂ) :
    g ∈ twistedCentralizer N s ↔ MulAut.conj s (standardOuterAutomorphism N ℂ g) = g :=
  Iff.rfl

/-- For `N = 1`, `Cent(s ⋊ θ̂) = μ₂ = {g | g² = 1}`.
Catalogue: nt-def-twisted-endoscopic-datum. -/
theorem mem_twistedCentralizer_one {s g : GL (Fin 1) ℂ} :
    g ∈ twistedCentralizer 1 s ↔ g * g = 1 := by
  rw [mem_twistedCentralizer_iff, MulAut.conj_apply, gl1_comm s, mul_assoc, mul_inv_cancel,
    mul_one, standardOuterAutomorphism_one, inv_eq_iff_mul_eq_one]

/-- For `N = 1`, `Cent(s ⋊ θ̂, GL(1, ℂ))° = 1`.
Catalogue: nt-def-twisted-endoscopic-datum. -/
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

/-- For `N = 1`, `Ĝ` is trivial (`G = Sp(0)`, `Ĝ = SO(1, ℂ)`).
Catalogue: nt-def-twisted-endoscopic-datum. -/
theorem dual_trivial_of_one {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    (D : TwistedEndoscopicDatum 1 Γ) {g : GL (Fin 1) ℂ} (hg : (g, (1 : Γ)) ∈ D.L) : g = 1 := by
  have := (D.dual_eq g).1 hg
  rwa [map_connectedComponentOfOne_twistedCentralizer_one, Subgroup.mem_bot] at this

/-- The datum `s = 1`, `ᴸG = 1 × Γ`. -/
def trivialDatum (Γ : Type*) [Group Γ] [TopologicalSpace Γ] : TwistedEndoscopicDatum 1 Γ where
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

/-- The datum `s = 1`, `ᴸG` the graph `{(η(σ), σ)}` of a quadratic character `η` of `Γ` whose
kernel contains an open subgroup. -/
def graphDatum {Γ : Type*} [Group Γ] [TopologicalSpace Γ] (η : Γ →* GL (Fin 1) ℂ)
    (hη : ∀ σ, η σ * η σ = 1) (hU : ∃ U : Subgroup Γ, IsOpen (U : Set Γ) ∧ U ≤ η.ker) :
    TwistedEndoscopicDatum 1 Γ where
  s := 1
  isSemisimple := (trivialDatum Γ).isSemisimple
  L := (η.prod (MonoidHom.id Γ)).range
  le_centralizer := by
    rintro _ ⟨u, rfl⟩
    exact mem_twistedCentralizer_one.2 (hη u)
  surjective σ := ⟨_, ⟨σ, rfl⟩, rfl⟩
  admissible := by
    obtain ⟨U, hUo, hUk⟩ := hU
    exact ⟨U, hUo, fun u hu => ⟨u, Prod.ext (MonoidHom.mem_ker.1 (hUk hu)) rfl⟩⟩
  dual_eq g := by
    rw [map_connectedComponentOfOne_twistedCentralizer_one, Subgroup.mem_bot]
    constructor
    · rintro ⟨u, hu⟩
      simp only [MonoidHom.prod_apply, MonoidHom.id_apply, Prod.mk.injEq] at hu
      rw [← hu.1, hu.2, map_one]
    · rintro rfl
      exact one_mem _

/-- The datum `s = 1`, `ᴸG` the graph `{(η(σ), σ)}` of the sign character `η` of `ℤˣ`. -/
def signDatum : TwistedEndoscopicDatum 1 ℤˣ :=
  graphDatum signChar (fun u => by rw [← map_mul, Int.units_mul_self, map_one])
    ⟨⊥, isOpen_discrete _, fun u hu => by rw [Subgroup.mem_bot.1 hu]; exact one_mem _⟩

/-- The datum `s = 1`, `ᴸG` the graph of the sign character of `Gal(ℂ/ℝ)` (`η = sgn`). -/
def realSignDatum : TwistedEndoscopicDatum 1 (ℂ ≃ₐ[ℝ] ℂ) :=
  graphDatum galSign
    (fun σ => by simp only [galSign, MonoidHom.coe_mk, OneHom.coe_mk]; split_ifs <;> simp)
    ⟨⊥, isOpen_discrete _, fun u hu => by rw [Subgroup.mem_bot.1 hu]; exact one_mem _⟩

/-- Every twisted endoscopic datum for `GL(1)` is elliptic and primitive (`s θ̂(s) = 1`).
Catalogue: nt-def-primitive-elliptic-twisted-endoscopic-data-e-prim-g. -/
theorem isPrimitive_of_one {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    (D : TwistedEndoscopicDatum 1 Γ) : D.IsPrimitive :=
  ⟨(Set.finite_singleton 1).subset fun _ hz => dual_trivial_of_one D hz.1,
    Or.inl (by rw [standardOuterAutomorphism_one, mul_inv_cancel])⟩

/-- The sign datum is elliptic: `Z(Ĝ)^Γ = 1`.
Catalogue: nt-def-twisted-endoscopic-datum. -/
theorem signDatum_isElliptic : signDatum.IsElliptic :=
  (isPrimitive_of_one signDatum).1

/-- The trivial and the sign data are not isomorphic (`ᴸG` differ; `GL(1, ℂ)` is abelian).
Catalogue: nt-def-twisted-endoscopic-datum. -/
theorem not_iso_trivialDatum_signDatum : ¬ (trivialDatum ℤˣ).Iso signDatum := by
  rintro ⟨g, hL, -⟩
  have hmem : (signChar (-1), (-1 : ℤˣ)) ∈ signDatum.L := ⟨-1, rfl⟩
  rw [← hL] at hmem
  obtain ⟨y, hy, hyx⟩ := hmem
  have hy1 : y.1 = 1 := Subgroup.mem_bot.1 (Subgroup.mem_prod.1 hy).1
  have := congrArg Prod.fst hyx
  simp [hy1] at this
  exact signChar_neg_one_ne_one this.symm

/-- Over any `Γ`, the class of the trivial datum differs from that of the graph of a nontrivial
quadratic character `η`: `η` is part of the datum (source, p. 235).
Catalogue: nt-def-twisted-endoscopic-datum. -/
theorem ellipticClasses_trivialDatum_ne_graphDatum {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    (η : Γ →* GL (Fin 1) ℂ) (hη : ∀ σ, η σ * η σ = 1)
    (hU : ∃ U : Subgroup Γ, IsOpen (U : Set Γ) ∧ U ≤ η.ker) {σ₀ : Γ} (h₀ : η σ₀ ≠ 1) :
    (Quot.mk _ ⟨trivialDatum Γ, (isPrimitive_of_one _).1⟩ :
      TwistedEndoscopicDatum.EllipticClasses 1 Γ) ≠
      Quot.mk _ ⟨graphDatum η hη hU, (isPrimitive_of_one _).1⟩ := by
  intro h
  have key : ∀ D D' : {D : TwistedEndoscopicDatum 1 Γ // D.IsElliptic}, D.1.Iso D'.1 →
      ((η σ₀, σ₀) ∈ D.1.L ↔ (η σ₀, σ₀) ∈ D'.1.L) := by
    rintro D D' ⟨g, hL, -⟩
    have hfix : (MulAut.conj (g, (1 : Γ))).toMonoidHom (η σ₀, σ₀) = (η σ₀, σ₀) := by
      refine Prod.ext ?_ ?_
      · change g * η σ₀ * g⁻¹ = η σ₀
        rw [gl1_comm g, mul_assoc, mul_inv_cancel, mul_one]
      · change 1 * σ₀ * 1⁻¹ = σ₀
        simp
    rw [← hL]
    constructor
    · intro hx
      exact ⟨_, hx, hfix⟩
    · rintro ⟨y, hy, hyx⟩
      rw [← hfix] at hyx
      rwa [(MulAut.conj (g, (1 : Γ))).injective hyx] at hy
  have := congrArg (Quot.lift (fun D : {D : TwistedEndoscopicDatum 1 Γ // D.IsElliptic} =>
    (η σ₀, σ₀) ∈ D.1.L) fun D D' h => propext (key D D' h)) h
  change ((η σ₀, σ₀) ∈ (trivialDatum Γ).L) = ((η σ₀, σ₀) ∈ (graphDatum η hη hU).L) at this
  have hmem : (η σ₀, σ₀) ∈ (trivialDatum Γ).L := this.mpr ⟨σ₀, rfl⟩
  exact h₀ (Subgroup.mem_bot.1 (Subgroup.mem_prod.1 hmem).1)

/-- `E_ell(GL(1) ⋊ θ)` over `Γ = ℤˣ` has two distinct classes: those of the trivial and sign data.
Catalogue: nt-def-twisted-endoscopic-datum. -/
theorem ellipticClasses_trivial_ne_sign :
    (Quot.mk _ ⟨trivialDatum ℤˣ, (isPrimitive_of_one _).1⟩ :
      TwistedEndoscopicDatum.EllipticClasses 1 ℤˣ) ≠
      Quot.mk _ ⟨signDatum, signDatum_isElliptic⟩ :=
  ellipticClasses_trivialDatum_ne_graphDatum _ _ _ signChar_neg_one_ne_one

/-- `E_prim(GL(1) ⋊ θ) = E_ell(GL(1) ⋊ θ)`.
Catalogue: nt-def-primitive-elliptic-twisted-endoscopic-data-e-prim-g. -/
theorem primitiveClasses_one (Γ : Type*) [Group Γ] [TopologicalSpace Γ] :
    TwistedEndoscopicDatum.primitiveClasses 1 Γ = Set.univ := by
  refine Set.eq_univ_of_forall fun c => ?_
  obtain ⟨D, rfl⟩ := Quot.exists_rep c
  exact ⟨D, isPrimitive_of_one D.1, rfl⟩

/-- Over the completion `ℝ` (`Γ_ℝ = Gal(ℂ/ℝ)`), the class of `G = Sp(0)` lies in
`E_prim(GL(1) ⋊ θ)`.
Catalogue: nt-def-local-twisted-endoscopic-data-eprim-g-eell-g-over-a-completi. -/
theorem trivialDatum_mem_primitiveClasses_real :
    Quot.mk _ ⟨trivialDatum ((ℂ ≃ₐ[ℝ] ℂ)), (isPrimitive_of_one _).1⟩ ∈
      TwistedEndoscopicDatum.primitiveClasses 1 ((ℂ ≃ₐ[ℝ] ℂ)) :=
  ⟨_, isPrimitive_of_one _, rfl⟩

/-- Over the completion `ℝ`, `E_ell(GL(1) ⋊ θ)` has two distinct classes, `η = 1` and
`η = sgn` (the sign of complex conjugation).
Catalogue: nt-def-local-twisted-endoscopic-data-eprim-g-eell-g-over-a-completi. -/
theorem ellipticClasses_real_trivial_ne_sign :
    (Quot.mk _ ⟨trivialDatum (ℂ ≃ₐ[ℝ] ℂ), (isPrimitive_of_one _).1⟩ :
      TwistedEndoscopicDatum.EllipticClasses 1 (ℂ ≃ₐ[ℝ] ℂ)) ≠
      Quot.mk _ ⟨realSignDatum, (isPrimitive_of_one _).1⟩ :=
  ellipticClasses_trivialDatum_ne_graphDatum _ _ _ (σ₀ := Complex.conjAe) <| by
    simp only [galSign, MonoidHom.coe_mk, OneHom.coe_mk, if_neg conjAe_ne_one]
    exact neg_one_ne_one_gl1

/-- The datum `s = 2`, `ᴸG = 1 × ℤˣ`: the trivial datum with `s` rescaled by a central element. -/
def scaledDatum : TwistedEndoscopicDatum 1 ℤˣ where
  s := tautChar (Units.mk0 2 two_ne_zero)
  isSemisimple := by
    rw [standardOuterAutomorphism_one, mul_inv_cancel, Units.val_one, toLin'_one]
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

/-- `s = 1` and `s' = 2` give isomorphic data: `1 · 1 · θ̂(1)⁻¹ = z · 1 · 2` with `z = 1/2` in
`Z(GL(1, ℂ))`.
Catalogue: nt-def-twisted-endoscopic-datum. -/
theorem iso_trivialDatum_scaledDatum : (trivialDatum ℤˣ).Iso scaledDatum := by
  refine ⟨1, ?_, tautChar (Units.mk0 (1 / 2) (by norm_num)),
    Subgroup.mem_center_iff.2 fun g => gl1_comm g _, 1,
    Subgroup.mem_prod.2 ⟨one_mem _, Subgroup.mem_top _⟩, fun y _ => by simp, ?_⟩
  · rw [Prod.mk_one_one, map_one]
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ => by rw [← hyx]; exact hy, fun hx => ⟨x, hx, rfl⟩⟩
  · apply gl1_ext
    change ((1 * 1 * (standardOuterAutomorphism 1 ℂ 1)⁻¹ : GL (Fin 1) ℂ) :
      Matrix (Fin 1) (Fin 1) ℂ) 0 0 = ((tautChar _ * 1 * tautChar _ : GL (Fin 1) ℂ) :
      Matrix (Fin 1) (Fin 1) ℂ) 0 0
    rw [mul_one, mul_one, map_one, inv_one, ← map_mul, tautChar_apply]
    norm_num

/-- `g ∈ Cent(s ⋊ θ̂)` iff `s θ̂(g) = g s`.
Catalogue: nt-def-twisted-endoscopic-datum. -/
theorem mem_twistedCentralizer_iff_mul {N : ℕ} {s g : GL (Fin N) ℂ} :
    g ∈ twistedCentralizer N s ↔ s * standardOuterAutomorphism N ℂ g = g * s := by
  rw [mem_twistedCentralizer_iff, MulAut.conj_apply, mul_inv_eq_iff_eq_mul]

/-- `det θ̂(g) · det g = 1`.
Catalogue: nt-con-standard-outer-automorphism-of-gl-n. -/
theorem det_standardOuterAutomorphism_mul {N : ℕ} (g : GL (Fin N) ℂ) :
    (standardOuterAutomorphism N ℂ g : Matrix (Fin N) (Fin N) ℂ).det *
      (g : Matrix (Fin N) (Fin N) ℂ).det = 1 := by
  have h : (standardOuterAutomorphism N ℂ g : Matrix (Fin N) (Fin N) ℂ) =
      ((↑g⁻¹ : Matrix (Fin N) (Fin N) ℂ)ᵀ).submatrix Fin.revPerm Fin.revPerm := by
    ext i j; rw [standardOuterAutomorphism_apply]; rfl
  rw [h, det_submatrix_equiv_self, det_transpose, ← det_mul, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, det_one]

/-- On `Cent(s ⋊ θ̂)`, `det² = 1`.
Catalogue: nt-def-twisted-endoscopic-datum. -/
theorem det_mul_self_of_mem_twistedCentralizer {N : ℕ} {s g : GL (Fin N) ℂ}
    (hg : g ∈ twistedCentralizer N s) :
    (g : Matrix (Fin N) (Fin N) ℂ).det * (g : Matrix (Fin N) (Fin N) ℂ).det = 1 := by
  have h := congrArg (fun x : GL (Fin N) ℂ => (x : Matrix (Fin N) (Fin N) ℂ).det)
    (mem_twistedCentralizer_iff_mul.1 hg)
  simp only [Units.val_mul, det_mul] at h
  have hs : (s : Matrix (Fin N) (Fin N) ℂ).det ≠ 0 := (isUnits_det_units s).ne_zero
  have h' : (standardOuterAutomorphism N ℂ g : Matrix (Fin N) (Fin N) ℂ).det =
      (g : Matrix (Fin N) (Fin N) ℂ).det := mul_left_cancel₀ hs (by rw [h, mul_comm])
  rw [← det_standardOuterAutomorphism_mul g, h']

/-- On `Ĝ = Cent(s ⋊ θ̂)°`, `det = 1` (the component of `det = -1` is not that of `1`).
Catalogue: nt-def-twisted-endoscopic-datum. -/
theorem det_eq_one_of_mem_dual {N : ℕ} {s g : GL (Fin N) ℂ}
    (hg : g ∈ (Subgroup.connectedComponentOfOne (twistedCentralizer N s)).map
      (twistedCentralizer N s).subtype) :
    (g : Matrix (Fin N) (Fin N) ℂ).det = 1 := by
  obtain ⟨h, hh, rfl⟩ := hg
  have hh' : h ∈ connectedComponent (1 : twistedCentralizer N s) := hh
  let f : twistedCentralizer N s → ℝ := fun x =>
    ((x : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ).det.re
  have hf : Continuous f := Complex.continuous_re.comp
    (Units.continuous_val.comp continuous_subtype_val).matrix_det
  have hpm : ∀ x : twistedCentralizer N s,
      ((x : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ).det = 1 ∨
        ((x : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ).det = -1 := fun x =>
    mul_self_eq_one_iff.1 (det_mul_self_of_mem_twistedCentralizer x.2)
  have hpc := (isPreconnected_connectedComponent (x := (1 : twistedCentralizer N s))).image f
    hf.continuousOn
  have h1 : f 1 ∈ f '' connectedComponent (1 : twistedCentralizer N s) :=
    ⟨1, mem_connectedComponent, rfl⟩
  have hfh : f h ∈ f '' connectedComponent (1 : twistedCentralizer N s) := ⟨h, hh', rfl⟩
  rcases hpm h with h' | h'
  · exact h'
  · exfalso
    have hf1 : f 1 = 1 := by simp [f]
    have hfh' : f h = -1 := by simp [f, h']
    obtain ⟨y, -, hy⟩ := hpc.Icc_subset hfh h1 (show (0 : ℝ) ∈ Set.Icc (f h) (f 1) by
      rw [hf1, hfh']; norm_num)
    rcases hpm y with hy' | hy' <;> simp [f, hy'] at hy

/-- A continuous path `ℂ → Cent(s ⋊ θ̂)` through `1` lies in `Ĝ = Cent(s ⋊ θ̂)°`.
Catalogue: nt-def-twisted-endoscopic-datum. -/
theorem mem_dual_of_path {N : ℕ} {s : GL (Fin N) ℂ} {p : ℂ → GL (Fin N) ℂ} (hp : Continuous p)
    (h0 : p 0 = 1) (hmem : ∀ t, p t ∈ twistedCentralizer N s) (t : ℂ) :
    p t ∈ (Subgroup.connectedComponentOfOne (twistedCentralizer N s)).map
      (twistedCentralizer N s).subtype := by
  let q : ℂ → twistedCentralizer N s := fun t => ⟨p t, hmem t⟩
  have hq : Continuous q := hp.subtype_mk _
  have hsub : Set.range q ⊆ connectedComponent 1 :=
    (isConnected_range hq).isPreconnected.subset_connectedComponent ⟨0, Subtype.ext h0⟩
  exact ⟨q t, hsub ⟨t, rfl⟩, rfl⟩

/-- The datum `ᴸG = Cent(s ⋊ θ̂)° × Γ` (`Γ` acting trivially on `Ĝ`). -/
def productDatum (N : ℕ) (Γ : Type*) [Group Γ] [TopologicalSpace Γ] (s : GL (Fin N) ℂ)
    (hs : Module.End.IsSemisimple
      (toLin' (↑(s * standardOuterAutomorphism N ℂ s) : Matrix (Fin N) (Fin N) ℂ))) :
    TwistedEndoscopicDatum N Γ where
  s := s
  isSemisimple := hs
  L := ((Subgroup.connectedComponentOfOne (twistedCentralizer N s)).map
    (twistedCentralizer N s).subtype).prod ⊤
  le_centralizer x hx := by
    obtain ⟨y, -, hy⟩ := (Subgroup.mem_prod.1 hx).1
    rw [← hy]
    exact y.2
  surjective σ := ⟨(1, σ), Subgroup.mem_prod.2 ⟨one_mem _, Subgroup.mem_top _⟩, rfl⟩
  admissible := ⟨⊤, isOpen_univ, fun _ _ => Subgroup.mem_prod.2 ⟨one_mem _, Subgroup.mem_top _⟩⟩
  dual_eq g := by
    rw [Subgroup.mem_prod]
    exact ⟨fun h => h.1, fun h => ⟨h, Subgroup.mem_top _⟩⟩

theorem standardOuterAutomorphism_upper (t : ℂ) :
    standardOuterAutomorphism 2 ℂ (upper t) = upper (-t) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem standardOuterAutomorphism_lower (t : ℂ) :
    standardOuterAutomorphism 2 ℂ (lower t) = lower (-t) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem standardOuterAutomorphism_torus (t : ℂ) :
    standardOuterAutomorphism 2 ℂ (torus t) = torus t := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `s θ̂(s) = -1` for `s = diag(-1, 1)`: `B = sJ` is alternating.
Catalogue: nt-def-primitive-elliptic-twisted-endoscopic-data-e-prim-g. -/
theorem spS_mul_standardOuterAutomorphism : spS * standardOuterAutomorphism 2 ℂ spS = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spS, Matrix.mul_apply, Fin.sum_univ_two, standardOuterAutomorphism_apply, rev_two_one]

/-- The non-elliptic datum `N = 2`, `s = 1`, `ᴸG = Cent(θ̂)° × ℤˣ`, `Ĝ = SO(2, ℂ)` a torus
(source, p. 236: `N_o = 2` with `η` trivial). -/
def oneDatum : TwistedEndoscopicDatum 2 ℤˣ :=
  productDatum 2 ℤˣ 1 (by
    rw [map_one, mul_one, Units.val_one, toLin'_one]
    exact Module.End.isSemisimple_id)

/-- The elliptic datum `N = 2`, `s = diag(-1, 1)` (`B = sJ` alternating), `ᴸG = Cent(s ⋊ θ̂)° × ℤˣ`
with `Ĝ = Sp(2, ℂ)`, `G = SO(3)`. -/
def spDatum : TwistedEndoscopicDatum 2 ℤˣ :=
  productDatum 2 ℤˣ spS (isSemisimple_toLin'_of_mul_self (by
    rw [spS_mul_standardOuterAutomorphism, Units.val_neg, Units.val_one, neg_mul_neg, mul_one]))

/-- `s θ̂(s) = diag(-1, 1, -1)` for `s = diag(-1, 1, 1)`.
Catalogue: nt-def-primitive-elliptic-twisted-endoscopic-data-e-prim-g. -/
theorem s3_mul_standardOuterAutomorphism :
    ((s3 * standardOuterAutomorphism 3 ℂ s3 : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) =
      diagonal ![-1, 1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [s3, Matrix.mul_apply, Fin.sum_univ_three, standardOuterAutomorphism_apply,
      rev_three_one, rev_three_two, diagonal_apply]

/-- The datum `N = 3`, `s = diag(-1, 1, 1)`, `ᴸG = Cent(s ⋊ θ̂)° × ℤˣ` (`(N_s, N_o) = (2, 1)`,
`Ĝ = Sp(2, ℂ) × SO(1, ℂ)`). -/
def sp3Datum : TwistedEndoscopicDatum 3 ℤˣ :=
  productDatum 3 ℤˣ s3 (isSemisimple_toLin'_of_mul_self (by
    rw [s3_mul_standardOuterAutomorphism, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i; fin_cases i <;> simp))

theorem torus_mem (t : ℂ) : torus t ∈ twistedCentralizer 2 1 := by
  rw [mem_twistedCentralizer_iff_mul, standardOuterAutomorphism_torus, one_mul, mul_one]

theorem upper_mem (t : ℂ) : upper t ∈ twistedCentralizer 2 spS := by
  rw [mem_twistedCentralizer_iff_mul, standardOuterAutomorphism_upper]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper, spS, Matrix.mul_apply, Fin.sum_univ_two]

theorem lower_mem (t : ℂ) : lower t ∈ twistedCentralizer 2 spS := by
  rw [mem_twistedCentralizer_iff_mul, standardOuterAutomorphism_lower]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lower, spS, Matrix.mul_apply, Fin.sum_univ_two]

/-- For `s = 1`, `N = 2`, every element of `Ĝ` is diagonal (`Ĝ = SO(J) = {diag(a, a⁻¹)}`).
Catalogue: nt-def-twisted-endoscopic-datum. -/
theorem offDiag_eq_zero_of_mem_dual_one {g : GL (Fin 2) ℂ}
    (hg : g ∈ (Subgroup.connectedComponentOfOne (twistedCentralizer 2 1)).map
      (twistedCentralizer 2 1).subtype) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 ∧ (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
  have hd := det_eq_one_of_mem_dual hg
  have hmem : g ∈ twistedCentralizer 2 1 := by
    obtain ⟨h, -, rfl⟩ := hg
    exact h.2
  have hθ := mem_twistedCentralizer_iff_mul.1 hmem
  rw [one_mul, mul_one] at hθ
  have hinv : (↑g⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = adjugate (g : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [coe_units_inv, inv_def, hd, Ring.inverse_one, one_smul]
  have e01 := congrArg (fun m : GL (Fin 2) ℂ => (m : Matrix (Fin 2) (Fin 2) ℂ) 0 1) hθ
  have e10 := congrArg (fun m : GL (Fin 2) ℂ => (m : Matrix (Fin 2) (Fin 2) ℂ) 1 0) hθ
  simp only [standardOuterAutomorphism_apply, hinv, adjugate_fin_two, rev_two_zero,
    rev_two_one, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one] at e01 e10
  exact ⟨by linear_combination (-1 / 2 : ℂ) * e01, by linear_combination (-1 / 2 : ℂ) * e10⟩

/-- The datum `s = 1`, `ᴸG = Cent(θ̂)° × ℤˣ` is not elliptic: `Z(Ĝ)^Γ ⊇ {diag(eⁿ, e⁻ⁿ)}`.
Catalogue: nt-def-twisted-endoscopic-datum. -/
theorem oneDatum_not_isElliptic : ¬ oneDatum.IsElliptic := by
  intro h
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => torus n) ?_ (fun n => ?_) h
  · intro m n hmn
    have h00 := congrArg (fun g : GL (Fin 2) ℂ => ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re) hmn
    simp only [torus, of_apply, cons_val', cons_val_zero, empty_val', cons_val_fin_one] at h00
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, Complex.exp_ofReal_re,
      Complex.exp_ofReal_re] at h00
    exact_mod_cast Real.exp_injective h00
  · refine ⟨Subgroup.mem_prod.2 ⟨mem_dual_of_path continuous_torus torus_zero torus_mem _,
      Subgroup.mem_top _⟩, fun x hx => ?_⟩
    obtain ⟨h01, h10⟩ := offDiag_eq_zero_of_mem_dual_one (Subgroup.mem_prod.1 hx).1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [torus, Matrix.mul_apply, Fin.sum_univ_two, h01, h10, mul_comm]

/-- The datum `s = 1`, `ᴸG = Cent(θ̂)° × ℤˣ` is not primitive (it is not elliptic).
Catalogue: nt-def-primitive-elliptic-twisted-endoscopic-data-e-prim-g. -/
theorem oneDatum_not_isPrimitive : ¬ oneDatum.IsPrimitive := fun h => oneDatum_not_isElliptic h.1

/-- `Ĝ = Sp(2, ℂ)` of `spDatum` is nontrivial: it contains `[1, 1; 0, 1] ≠ 1`.
Catalogue: nt-def-twisted-endoscopic-datum. -/
theorem spDatum_dual_nontrivial : (upper 1, (1 : ℤˣ)) ∈ spDatum.L ∧ upper 1 ≠ 1 := by
  refine ⟨Subgroup.mem_prod.2 ⟨mem_dual_of_path continuous_upper upper_zero upper_mem _,
    Subgroup.mem_top _⟩, fun h => ?_⟩
  have := congrArg (fun g : GL (Fin 2) ℂ => (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h
  simp [upper] at this

/-- The datum `s = diag(-1, 1)`, `Ĝ = Sp(2, ℂ)` is elliptic: `Z(Ĝ)^Γ = {±1}`.
Catalogue: nt-def-twisted-endoscopic-datum. -/
theorem spDatum_isElliptic : spDatum.IsElliptic := by
  refine (Set.toFinite ({1, -1} : Set (GL (Fin 2) ℂ))).subset ?_
  rintro z ⟨hz, hzc⟩
  have hu := hzc (upper 1, 1) (Subgroup.mem_prod.2
    ⟨mem_dual_of_path continuous_upper upper_zero upper_mem _, Subgroup.mem_top _⟩)
  have hl := hzc (lower 1, 1) (Subgroup.mem_prod.2
    ⟨mem_dual_of_path continuous_lower lower_zero lower_mem _, Subgroup.mem_top _⟩)
  have hd := det_eq_one_of_mem_dual ((spDatum.dual_eq z).1 hz)
  have u00 := congrArg (fun m : GL (Fin 2) ℂ => (m : Matrix (Fin 2) (Fin 2) ℂ) 0 0) hu
  have u01 := congrArg (fun m : GL (Fin 2) ℂ => (m : Matrix (Fin 2) (Fin 2) ℂ) 0 1) hu
  have l00 := congrArg (fun m : GL (Fin 2) ℂ => (m : Matrix (Fin 2) (Fin 2) ℂ) 0 0) hl
  simp [upper, lower, Matrix.mul_apply, Fin.sum_univ_two] at u00 u01 l00
  rw [det_fin_two] at hd
  have hc : (z : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := u00
  have hda : (z : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = (z : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
    linear_combination u01
  have hb : (z : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := l00
  rw [hc, hda, mul_zero, sub_zero] at hd
  rcases mul_self_eq_one_iff.1 hd with ha | ha
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hda]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hda]

/-- The datum `s = diag(-1, 1)` is primitive: elliptic with `s θ̂(s) = -1` (`N_o = 0`).
Catalogue: nt-def-primitive-elliptic-twisted-endoscopic-data-e-prim-g. -/
theorem spDatum_isPrimitive : spDatum.IsPrimitive :=
  ⟨spDatum_isElliptic, Or.inr spS_mul_standardOuterAutomorphism⟩

/-- For `s = diag(-1, 1, 1)`, `s θ̂(s) = diag(-1, 1, -1)` is neither `1` nor `-1`
(`N_s = 2`, `N_o = 1`), so the datum is not primitive.
Catalogue: nt-def-primitive-elliptic-twisted-endoscopic-data-e-prim-g. -/
theorem sp3Datum_not_isPrimitive :
    sp3Datum.s * standardOuterAutomorphism 3 ℂ sp3Datum.s ≠ 1 ∧
      sp3Datum.s * standardOuterAutomorphism 3 ℂ sp3Datum.s ≠ -1 ∧ ¬ sp3Datum.IsPrimitive := by
  have h1 : sp3Datum.s * standardOuterAutomorphism 3 ℂ sp3Datum.s ≠ 1 := fun h => by
    have := congrArg (fun g : GL (Fin 3) ℂ => (g : Matrix (Fin 3) (Fin 3) ℂ) 0 0) h
    change ((s3 * standardOuterAutomorphism 3 ℂ s3 : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) 0 0 =
      _ at this
    rw [s3_mul_standardOuterAutomorphism] at this
    norm_num at this
  have h2 : sp3Datum.s * standardOuterAutomorphism 3 ℂ sp3Datum.s ≠ -1 := fun h => by
    have := congrArg (fun g : GL (Fin 3) ℂ => (g : Matrix (Fin 3) (Fin 3) ℂ) 1 1) h
    change ((s3 * standardOuterAutomorphism 3 ℂ s3 : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) 1 1 =
      _ at this
    rw [s3_mul_standardOuterAutomorphism] at this
    norm_num at this
  exact ⟨h1, h2, fun h => h.2.elim h1 h2⟩

/-- The sign character of `ℤˣ` is self-contragredient.
Catalogue: nt-def-self-dual-representation. -/
theorem signChar_isSelfContragredient : signChar.IsSelfContragredient := by
  refine ⟨1, fun σ => ?_⟩
  rw [one_mul, inv_one, mul_one]
  apply gl1_ext
  change _ = (↑(signChar σ)⁻¹ : Matrix (Fin 1) (Fin 1) ℂ)ᵀ 0 0
  rw [transpose_apply, ← map_inv, Int.units_inv_eq_self]

/-- The tautological character `ℂˣ → GL(1, ℂ)` is not self-contragredient (`2 ≠ 1/2`).
Catalogue: nt-def-self-dual-representation. -/
theorem tautChar_not_isSelfContragredient : ¬ tautChar.IsSelfContragredient := by
  rintro ⟨g, hg⟩
  have h := hg (Units.mk0 2 two_ne_zero)
  rw [gl1_comm g, mul_assoc, mul_inv_cancel, mul_one] at h
  have h2 := congrArg (fun x : GL (Fin 1) ℂ => (x : Matrix (Fin 1) (Fin 1) ℂ) 0 0) h
  change (tautChar _ : Matrix (Fin 1) (Fin 1) ℂ) 0 0 =
    (↑(tautChar (Units.mk0 2 two_ne_zero))⁻¹ : Matrix (Fin 1) (Fin 1) ℂ)ᵀ 0 0 at h2
  rw [transpose_apply, ← map_inv, tautChar_apply, tautChar_apply] at h2
  norm_num at h2

/-- The representation `σ ↦ r(σ)` of `Γ` on `kⁿ` attached to `r : Γ → GL(n, k)`. -/
def matrixRep {Γ n k : Type*} [Group Γ] [Fintype n] [DecidableEq n] [Field k]
    (r : Γ →* GL n k) : Representation k Γ (n → k) :=
  (Matrix.toLinAlgEquiv' (R := k) (n := n)).toRingEquiv.toMonoidHom.comp
    ((Units.coeHom (Matrix n n k)).comp r)

theorem matrixRep_apply {Γ n k : Type*} [Group Γ] [Fintype n] [DecidableEq n] [Field k]
    (r : Γ →* GL n k) (σ : Γ) (v : n → k) : matrixRep r σ v = (r σ : Matrix n n k) *ᵥ v :=
  rfl

/-- Agreement with Canon's `Representation.IsSelfDual` (`ρ ≅ ρ∨`): `r` is self-contragredient iff
the representation of `Γ` on `kⁿ` through `r` is self-dual.
Catalogue: nt-def-self-dual-representation. -/
theorem isSelfContragredient_iff_isSelfDual {Γ n k : Type*} [Group Γ] [Fintype n] [DecidableEq n]
    [Field k] (r : Γ →* GL n k) : r.IsSelfContragredient ↔ (matrixRep r).IsSelfDual := by
  have hT : ∀ σ, (transposeInv k (r σ) : Matrix n n k) = ((r σ⁻¹ : GL n k) : Matrix n n k)ᵀ :=
    fun σ => by rw [map_inv]; rfl
  have hdual : ∀ (σ : Γ) (f : Module.Dual k (n → k)) (w : n → k),
      (matrixRep r).dual σ f w = f ((r σ⁻¹ : Matrix n n k) *ᵥ w) := fun σ f w => by
    rw [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
      matrixRep_apply]
  have hpi : ∀ u w : n → k, Module.piEquiv n k k u w = w ⬝ᵥ u := fun u w => by
    rw [Module.piEquiv_apply_apply]; rfl
  constructor
  · rintro ⟨g, hg⟩
    have hg' : ∀ σ, (g : Matrix n n k) * r σ = (r σ⁻¹ : Matrix n n k)ᵀ * g := fun σ => by
      rw [← hT, ← hg σ]
      simp [Matrix.mul_assoc]
    let e : (n → k) ≃ₗ[k] Module.Dual k (n → k) :=
      (Matrix.toLin'OfInv g.inv_mul g.mul_inv).trans (Module.piEquiv n k k)
    have he : ∀ u w, e u w = w ⬝ᵥ ((g : Matrix n n k) *ᵥ u) := fun u w => by
      change Module.piEquiv n k k (Matrix.toLin'OfInv g.inv_mul g.mul_inv u) w = _
      rw [hpi]
      congr 1
    refine ⟨{ e with isIntertwining' := fun σ => LinearMap.ext fun v => LinearMap.ext fun w => ?_ }⟩
    change e (matrixRep r σ v) w = (matrixRep r).dual σ (e v) w
    rw [hdual, he, he, matrixRep_apply, mulVec_mulVec, hg', ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose]
  · rintro ⟨E⟩
    let φ : (n → k) ≃ₗ[k] (n → k) := E.toLinearEquiv.trans (Module.piEquiv n k k).symm
    let M : Matrix n n k := LinearMap.toMatrix' (φ : (n → k) →ₗ[k] (n → k))
    let M' : Matrix n n k := LinearMap.toMatrix' (φ.symm : (n → k) →ₗ[k] (n → k))
    have hMM' : M * M' = 1 := by
      simp only [M, M', ← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe,
        LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
    have hM'M : M' * M = 1 := by
      simp only [M, M', ← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe,
        LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
    have hE : ∀ u w, E u w = w ⬝ᵥ (M *ᵥ u) := fun u w => by
      have : E u = Module.piEquiv n k k (φ u) := by simp [φ]
      rw [this, hpi, LinearMap.toMatrix'_mulVec]
      rfl
    refine ⟨⟨M, M', hMM', hM'M⟩, fun σ => ?_⟩
    have hv : ∀ v, M *ᵥ ((r σ : Matrix n n k) *ᵥ v) =
        (r σ⁻¹ : Matrix n n k)ᵀ *ᵥ (M *ᵥ v) := fun v => by
      funext i
      have h : E (matrixRep r σ v) = (matrixRep r).dual σ (E v) :=
        Representation.IntertwiningMap.isIntertwining _ _ E.toIntertwiningMap σ v
      have hw := congrArg (fun f : Module.Dual k (n → k) => f (Pi.single i 1)) h
      rw [hdual, hE, hE, matrixRep_apply, single_dotProduct, one_mul, dotProduct_comm,
        dotProduct_mulVec, dotProduct_single, mul_one] at hw
      rw [mulVec_transpose]
      exact hw
    have key : M * r σ = (r σ⁻¹ : Matrix n n k)ᵀ * M :=
      Matrix.toLin'.injective (LinearMap.ext fun v => by
        rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec, ← mulVec_mulVec, hv])
    apply Units.ext
    change M * r σ * M' = _
    rw [key, Matrix.mul_assoc, hMM', Matrix.mul_one, hT]

theorem sl2Form_two : sl2Form 2 = !![0, 1; -1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Form]

/-- `diag(2, 1/2) ∈ Sp(2, ℂ) = classicalGroup (sl2Form 2)`. -/
def diagTwo : classicalGroup (sl2Form 2) :=
  ⟨⟨!![2, 0; 0, 1 / 2], !![1 / 2, 0; 0, 2], by simp [one_fin_two], by simp [one_fin_two]⟩, by
    refine ⟨?_, Units.ext ?_⟩
    · rw [sl2Form_two]; ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    · change Matrix.det !![(2 : ℂ), 0; 0, 1 / 2] = 1
      rw [det_fin_two_of]; norm_num⟩

theorem e12_mem : !![(0 : ℂ), 1; 0, 0] ∈ skewAdjointMatricesSubmodule (sl2Form 2) := by
  rw [mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, sl2Form_two]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- `Ad(diag(2, 1/2)) E₁₂ = 4 E₁₂` in `sp(2)`.
Catalogue: nt-con-the-orthogonal-representation-and-the-sign-character. -/
theorem adjointRep_diagTwo :
    ((adjointRep (sl2Form 2) diagTwo ⟨_, e12_mem⟩ : skewAdjointMatricesSubmodule (sl2Form 2)) :
      Matrix (Fin 2) (Fin 2) ℂ) = (4 : ℂ) • !![0, 1; 0, 0] := by
  change !![(2 : ℂ), 0; 0, 1 / 2] * (!![0, 1; 0, 0] * !![1 / 2, 0; 0, 2]) = _
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-- `ε_ψ(-1) = -1` for `τ_ψ = sgn ⊗ ν_2 ⊕ sgn ⊗ ν_1`, both self-dual with root number `-1`: only
the even-dimensional `ν_2` counts.
Catalogue: nt-con-the-orthogonal-representation-and-the-sign-character. -/
theorem signCharacter_neg_one :
    signCharacter (d := fun _ : Bool => 1) (fun _ => signChar) (fun _ => True)
      (fun b => if b then 2 else 1) (fun _ => -1) (-1) = -1 := by
  ext
  simp [signCharacter, signChar_apply, Finset.filter_insert, Finset.filter_singleton]

/-- `ε_ψ = 1` when every root number is `+1`.
Catalogue: nt-con-the-orthogonal-representation-and-the-sign-character. -/
theorem signCharacter_rootNumber_one :
    signCharacter (d := fun _ : Bool => 1) (fun _ => signChar) (fun _ => True)
      (fun _ => 2) (fun _ => 1) = 1 := by
  have h : (1 : ℂ) ≠ -1 := by norm_num
  ext u
  simp [signCharacter, h]

/-- One Levi, `W = {1, s}` with `s = -1` on `a_M = ℝ`, trivial operators on `ℂ`:
`I_{t,disc} = |W|⁻¹ |det(s - 1)|⁻¹ = 1/4` (`s = 1` is not regular).
Catalogue: nt-con-twisted-trace-formula-2. -/
theorem twistedDiscretePart_reflection :
    TraceFormula.twistedDiscretePart (ι := Unit) (W := fun _ => Bool) (a := fun _ => ℝ)
      (V := fun _ => ℂ) (fun _ b => (if b then (-1 : ℝ) else 1) • LinearMap.id)
      (fun _ _ => LinearMap.id) (fun _ => LinearMap.id) = 1 / 4 := by
  simp [TraceFormula.twistedDiscretePart, Finset.sum_filter]
  norm_num

/-- The term `M̃⁰ = G̃⁰` alone (`W = 1`, `a = 0`): `I_{t,disc}(f̃) = tr(M_P(1, 0) I_{G̃,t}(f̃))`.
Catalogue: nt-con-twisted-trace-formula-2. -/
theorem twistedDiscretePart_unit {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (m i : V →ₗ[ℂ] V) :
    TraceFormula.twistedDiscretePart (ι := Unit) (W := fun _ => Unit) (a := fun _ => Fin 0 → ℝ)
      (V := fun _ => V) (fun _ _ => 0) (fun _ _ => m) (fun _ => i) =
      LinearMap.trace ℂ V (m ∘ₗ i) := by
  simp [TraceFormula.twistedDiscretePart, LinearMap.det_eq_one_of_subsingleton]

section Local

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (Ks : Type*) [Field Ks] [Algebra K Ks] [IsSepClosure K Ks]

/-- The `SU(2)` factor of `L_{F_v}` is unitary (not the Weil–Deligne `SL(2, ℂ)`).
Catalogue: nt-def-local-langlands-group. -/
theorem langlandsGroup_unitary (x : IsNonarchimedeanLocalField.LanglandsGroup K Ks) :
    star (x.2 : Matrix (Fin 2) (Fin 2) ℂ) * x.2 = 1 :=
  x.2.2.1.1

/-- `(1, -1) ∈ L_{F_v}` is a nontrivial element over `1 ∈ W_{F_v}`.
Catalogue: nt-def-local-langlands-group. -/
theorem langlandsGroup_one_negOne_ne_one :
    ((1, negOne) : IsNonarchimedeanLocalField.LanglandsGroup K Ks) ≠ 1 := fun h => by
  have := congrArg (fun x : IsNonarchimedeanLocalField.LanglandsGroup K Ks =>
    (x.2 : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  simp [negOne] at this
  norm_num at this

/-- The fibre `SU(2)` of `L_{F_v} → W_{F_v}` is non-commutative: `diag(i, -i)` and `[0, 1; -1, 0]`
do not commute (unlike a torus or a scalar substitute).
Catalogue: nt-def-local-langlands-group. -/
theorem langlandsGroup_suA_suB_ne :
    ((1, suA) * (1, suB) : IsNonarchimedeanLocalField.LanglandsGroup K Ks) ≠ (1, suB) * (1, suA) :=
  fun h => by
    have := congrArg (fun x : IsNonarchimedeanLocalField.LanglandsGroup K Ks =>
      (x.2 : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h
    norm_num [suA, suB, Complex.ext_iff] at this

end Local

section GLOne

open MeasureTheory ComplementaryLemmas

universe u

variable {F A : Type u} [Field F] [CommRing A] [Algebra F A]

/-- Every element of `GL_1(A)` is a scalar. -/
theorem scalar_det_fin_one (g : GL (Fin 1) A) :
    GeneralLinearGroup.scalar (Fin 1) (GeneralLinearGroup.det g) = g := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [Matrix.scalar_apply]

/-- `F^× → A^×` and `GL_1(F) → GL_1(A)` are the same map. -/
theorem map_scalar_fin_one (a : Fˣ) :
    GeneralLinearGroup.map (n := Fin 1) (algebraMap F A) (GeneralLinearGroup.scalar (Fin 1) a) =
      GeneralLinearGroup.scalar (Fin 1) (Units.map (algebraMap F A).toMonoidHom a) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [Matrix.scalar_apply, GeneralLinearGroup.map]

variable [TopologicalSpace A]

/-- A cuspidal automorphic representation `π` of `GL(1)` is a unitary idèle class character `ω`: it
has dimension `1`, and `π(g) = ω(det g)` with `ω` trivial on `F^×`.
Catalogue: nt-con-langlands-group. -/
theorem exists_character_of_isUnitaryCuspidal {π : HilbertUnitaryRep (GL (Fin 1) A)}
    (hπ : IsUnitaryCuspidal F π) :
    Module.finrank ℂ π.H = 1 ∧ ∃ ω : Aˣ →* Circle, Continuous ω ∧
      (∀ a : Fˣ, ω (Units.map (algebraMap F A).toMonoidHom a) = 1) ∧
      ∀ g x, (π.ρ g : π.H →L[ℂ] π.H) x = (ω (GeneralLinearGroup.det g) : ℂ) • x := by
  let : MeasurableSpace (GL (Fin 1) A) := borel _
  have : BorelSpace (GL (Fin 1) A) := ⟨rfl⟩
  obtain ⟨⟨hnt, hirr⟩, ω, hω, μ, hμ, μN, hμN, ν, hν, T, hT, hTρ⟩ := hπ
  have h1 : ∀ x g, (T x : GL (Fin 1) A → ℂ) g =
      ω (GeneralLinearGroup.det g) * (T x : GL (Fin 1) A → ℂ) 1 := fun x g => by
    have h := (T x).2.1.2.2.1 (GeneralLinearGroup.det g) 1
    rwa [scalar_det_fin_one, mul_one] at h
  have hinj : ∀ x, (T x : GL (Fin 1) A → ℂ) 1 = 0 → x = 0 := fun x hx => by
    have h := hT x
    have h0 : (fun q => (T x : GL (Fin 1) A → ℂ) (Quotient.out q)) = fun _ : Quotient
        (QuotientGroup.rightRel ((GeneralLinearGroup.map (n := Fin 1) (algebraMap F A)).range ⊔
          (GeneralLinearGroup.scalar (Fin 1)).range)) => (0 : ℂ) := by
      funext q
      rw [h1, hx, mul_zero]
    rw [h0, eLpNorm_zero'] at h
    exact enorm_eq_zero.1 h.symm
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : π.H)
  have hρ : ∀ g x, (π.ρ g : π.H →L[ℂ] π.H) x = (ω (GeneralLinearGroup.det g) : ℂ) • x := by
    intro g x
    have : (ae ν).NeBot := ae_neBot.2 fun h0 =>
      (isOpen_univ.measure_ne_zero ν Set.univ_nonempty) (by simp [h0])
    obtain ⟨y, hy⟩ := (hTρ g x).exists
    dsimp only at hy
    rw [h1, h1 x, map_mul, map_mul, Circle.coe_mul, mul_assoc] at hy
    have hy' := mul_left_cancel₀ (Circle.coe_ne_zero _) hy
    refine sub_eq_zero.1 (hinj _ ?_)
    rw [map_sub, map_smul]
    change (T _ : GL (Fin 1) A → ℂ) 1 - _ * (T x : GL (Fin 1) A → ℂ) 1 = 0
    rw [hy', sub_self]
  refine ⟨?_, ω, hω, fun a => ?_, hρ⟩
  · refine finrank_eq_one x₀ hx₀ fun x => ?_
    have h := (hirr (ℂ ∙ x₀) (Submodule.closed_of_finiteDimensional _) fun g x hx => by
      rw [hρ]
      exact Submodule.smul_mem _ _ hx).resolve_left (by simpa using hx₀)
    exact Submodule.mem_span_singleton.1 (h ▸ Submodule.mem_top : x ∈ ℂ ∙ x₀)
  · have h := (T x₀).2.1.2.1 _ (MonoidHom.mem_range.2
      ⟨GeneralLinearGroup.scalar (Fin 1) a, map_scalar_fin_one (A := A) a⟩) 1
    have h' := (T x₀).2.1.2.2.1 (Units.map (algebraMap F A).toMonoidHom a) 1
    rw [h] at h'
    have hx1 : (T x₀ : GL (Fin 1) A → ℂ) 1 ≠ 0 := fun h => hx₀ (hinj x₀ h)
    have h2 : ((ω (Units.map (algebraMap F A).toMonoidHom a) : Circle) : ℂ) = 1 :=
      mul_right_cancel₀ hx1 (by rw [one_mul]; exact h'.symm)
    exact Circle.coe_eq_one.1 h2

/-- Every unitary idèle class character is a cuspidal automorphic representation of `GL(1)`.
Catalogue: nt-con-langlands-group. -/
theorem isUnitaryCuspidal_of_character [IsTopologicalRing A] [LocallyCompactSpace (GL (Fin 1) A)]
    {π : HilbertUnitaryRep (GL (Fin 1) A)} (hdim : Module.finrank ℂ π.H = 1) (ω : Aˣ →* Circle)
    (hω : Continuous ω) (hωF : ∀ a : Fˣ, ω (Units.map (algebraMap F A).toMonoidHom a) = 1)
    (hρ : ∀ g x, (π.ρ g : π.H →L[ℂ] π.H) x = (ω (GeneralLinearGroup.det g) : ℂ) • x) :
    IsUnitaryCuspidal F π := by
  let : MeasurableSpace (GL (Fin 1) A) := borel _
  have : BorelSpace (GL (Fin 1) A) := ⟨rfl⟩
  have hss : Subsingleton (Quotient (QuotientGroup.rightRel
      ((GeneralLinearGroup.map (n := Fin 1) (algebraMap F A)).range ⊔
        (GeneralLinearGroup.scalar (Fin 1)).range))) := by
    refine ⟨fun p q => ?_⟩
    induction p using Quotient.inductionOn with | _ p => ?_
    induction q using Quotient.inductionOn with | _ q => ?_
    refine Quotient.sound (QuotientGroup.rightRel_apply.2 (Subgroup.mem_sup_right ?_))
    exact ⟨GeneralLinearGroup.det (q * p⁻¹), scalar_det_fin_one _⟩
  obtain ⟨u, hu⟩ : ∃ u : π.H, ‖u‖ = 1 ∧ ∀ x : π.H, x = inner ℂ u x • u := by
    obtain ⟨w, hw, h⟩ := finrank_eq_one_iff'.1 hdim
    have hw' : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw
    refine ⟨(‖w‖ : ℂ)⁻¹ • w, ?_, fun x => ?_⟩
    · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
    · obtain ⟨c, rfl⟩ := h x
      rw [inner_smul_right, inner_smul_left, inner_self_eq_norm_sq_to_K, smul_smul]
      congr 1
      simp only [map_inv₀, Complex.conj_ofReal, Complex.coe_algebraMap]
      field_simp
  have hdet : Continuous fun g : GL (Fin 1) A => GeneralLinearGroup.det g :=
    Units.continuous_iff.2 ⟨Units.continuous_val.matrix_det, Units.continuous_coe_inv.matrix_det⟩
  refine ⟨⟨?_, fun U _ _ => ?_⟩, ω, hω, Measure.dirac (Quotient.mk _ 1), ⟨inferInstance, ?_, ?_⟩,
    fun _ => 0, ?_, Measure.haar, inferInstance, ?_⟩
  · exact Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hdim]; exact one_pos)
  · have : FiniteDimensional ℂ π.H := Module.finite_of_finrank_eq_succ hdim
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hdim ▸ Submodule.finrank_le U) with h | h
    · exact Or.inl (Submodule.finrank_eq_zero.1 h)
    · exact Or.inr (Submodule.eq_top_of_finrank_eq (h.trans hdim.symm))
  · exact Measure.dirac_ne_zero
  · intro g s hs
    rw [show AutomorphicRepresentation.quotientTranslate _ g = id from Subsingleton.elim _ _,
      Set.preimage_id]
  · intro N ⟨b, γ, ⟨i, j, hij⟩, _⟩
    exact absurd (congrArg b (Subsingleton.elim i j)) hij
  · let χ : GL (Fin 1) A → ℂ := fun g => ω (GeneralLinearGroup.det g)
    refine ⟨((LinearMap.toSpanSingleton ℂ _ χ).comp (innerSL ℂ u).toLinearMap).codRestrict _
      fun x => Submodule.smul_mem _ _ ⟨⟨?_, ?_, ?_, fun _ => 1, memLp_const 1, fun g => ?_⟩, ?_⟩,
      fun x => ?_, fun g x => Filter.Eventually.of_forall fun y => ?_⟩
    · exact (continuous_subtype_val.comp (hω.comp hdet)).measurable
    · rintro _ ⟨γ, rfl⟩ g
      have h : ω (GeneralLinearGroup.det
          (GeneralLinearGroup.map (n := Fin 1) (algebraMap F A) γ)) = 1 := by
        rw [← scalar_det_fin_one γ, map_scalar_fin_one]
        refine (congrArg ω ?_).trans (hωF (GeneralLinearGroup.det γ))
        exact Units.ext (by simp)
      simp only [χ, map_mul, h, one_mul]
    · intro a g
      simp only [χ, map_mul, GeneralLinearGroup.det_scalar, Fintype.card_fin, pow_one,
        Circle.coe_mul]
    · simp only [χ, Circle.norm_coe, le_refl]
    · rintro N ⟨b, γ, ⟨i, j, hij⟩, _⟩
      exact absurd (congrArg b (Subsingleton.elim i j)) hij
    · have h : ∀ q : Quotient (QuotientGroup.rightRel
          ((GeneralLinearGroup.map (n := Fin 1) (algebraMap F A)).range ⊔
            (GeneralLinearGroup.scalar (Fin 1)).range)),
          ‖inner ℂ u x * χ q.out‖ = ‖inner ℂ u x‖ := fun q => by
        rw [norm_mul, Circle.norm_coe, mul_one]
      refine (eLpNorm_congr_norm_ae (g := fun _ => inner ℂ u x)
        (Filter.Eventually.of_forall h)).trans ?_
      rw [eLpNorm_const _ two_ne_zero (NeZero.ne _), measure_univ, ENNReal.one_rpow, mul_one]
      conv_rhs => rw [hu.2 x]
      rw [enorm_smul, ← ofReal_norm u, hu.1, ENNReal.ofReal_one, mul_one]
    · change inner ℂ u _ * χ y = inner ℂ u x * χ (y * g)
      rw [hρ, inner_smul_right]
      simp only [χ, map_mul, Circle.coe_mul]
      ring

/-- A unitary character `χ` of `G`, as a one-dimensional unitary representation. -/
def characterRep {G : Type u} [Group G] [TopologicalSpace G] (χ : G →* Circle) (hχ : Continuous χ) :
    HilbertUnitaryRep G where
  H := EuclideanSpace ℂ PUnit.{u + 1}
  ρ :=
    { toFun g := ⟨(χ g : ℂ) • 1, by
        have h : starRingEnd ℂ (χ g) * χ g = 1 := by
          rw [← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]
        rw [Unitary.mem_iff, star_smul, star_one, smul_mul_smul_comm, smul_mul_smul_comm, one_mul]
        exact ⟨by rw [Complex.star_def, h, one_smul],
          by rw [Complex.star_def, mul_comm, h, one_smul]⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' g h := Subtype.ext (by simp [mul_smul, smul_comm (χ h : ℂ)]) }
  continuous_apply x := by
    change Continuous fun g => (χ g : ℂ) • x
    exact (continuous_subtype_val.comp hχ).smul continuous_const

end GLOne

section Adele

open NumberField IsDedekindDomain ComplementaryLemmas
open scoped AdeleRing RestrictedProduct

universe u

variable {F : Type u} [Field F] [NumberField F]

open Classical in
/-- The adèle that is `x` at the finite place `v`, and `y ∈ ℕ` at every other place. -/
def adeleAt (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) (y : ℕ) : 𝔸[F] :=
  (y, (⟨Function.update (fun _ => (y : _)) v x, by
    filter_upwards [(Set.finite_singleton v).compl_mem_cofinite] with w hw
    rw [Function.update_of_ne hw]
    exact natCast_mem _ _⟩ :
      Πʳ v : HeightOneSpectrum (𝓞 F), [v.adicCompletion F, v.adicCompletionIntegers F]))

/-- The projection `𝔸_F → F_v`. -/
def adeleEval (v : HeightOneSpectrum (𝓞 F)) : 𝔸[F] →+* v.adicCompletion F :=
  (RestrictedProduct.evalRingHom (fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F) v).comp
    (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))

/-- The projection `𝔸_F → F_∞`. -/
def adeleInf : 𝔸[F] →+* InfiniteAdeleRing F :=
  RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)

theorem adele_ext {x y : 𝔸[F]} (h : adeleInf x = adeleInf y)
    (h' : ∀ v, adeleEval v x = adeleEval v y) : x = y :=
  Prod.ext h (RestrictedProduct.ext _ _ h')

theorem adeleEval_adeleAt_self (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) (y : ℕ) :
    adeleEval v (adeleAt v x y) = x := by
  classical
  change Function.update (fun w : HeightOneSpectrum (𝓞 F) => (y : w.adicCompletion F)) v x v = x
  convert Function.update_self v x _

theorem adeleEval_adeleAt_of_ne {v w : HeightOneSpectrum (𝓞 F)} (hw : w ≠ v)
    (x : v.adicCompletion F) (y : ℕ) : adeleEval w (adeleAt v x y) = y := by
  classical
  change Function.update (fun w : HeightOneSpectrum (𝓞 F) => (y : w.adicCompletion F)) v x w = y
  convert Function.update_of_ne hw x _

/-- For every `h ∈ GL_n(F_v)` there is a `g ∈ GL_n(𝔸_F)` that is `h` at `v` and `1` elsewhere, so
`HasSatakeParameterAt` speaks about all of `GL_n(F_v)`.
Catalogue: nt-con-langlands-group. -/
theorem exists_gl_adele {n : ℕ} (v : HeightOneSpectrum (𝓞 F))
    (h : GL (Fin n) (v.adicCompletion F)) :
    ∃ g : GL (Fin n) 𝔸[F], ∀ i j, (g i j).1 = (1 : Matrix (Fin n) (Fin n) _) i j ∧
      (g i j).2 v = h i j ∧ ∀ w ≠ v, (g i j).2 w = (1 : Matrix (Fin n) (Fin n) _) i j := by
  classical
  let P (M : Matrix (Fin n) (Fin n) (v.adicCompletion F)) : Matrix (Fin n) (Fin n) 𝔸[F] :=
    of fun i j => adeleAt v (M i j) (if i = j then 1 else 0)
  have h1 : ∀ M, adeleInf.mapMatrix (P M) = 1 := fun M => by
    refine Matrix.ext fun i j => ?_
    change ((if i = j then 1 else 0 : ℕ) : InfiniteAdeleRing F) = _
    rw [one_apply]; split_ifs <;> simp
  have h2 : ∀ M, (adeleEval v).mapMatrix (P M) = M := fun M => by
    exact Matrix.ext fun i j => adeleEval_adeleAt_self v _ _
  have h3 : ∀ M, ∀ w ≠ v, (adeleEval w).mapMatrix (P M) = 1 := fun M w hw => by
    refine Matrix.ext fun i j => ?_
    refine (adeleEval_adeleAt_of_ne hw _ _).trans ?_
    rw [one_apply]; split_ifs <;> simp
  have hP : ∀ M N, M * N = 1 → P M * P N = 1 := fun M N hMN => by
    refine Matrix.ext fun i j => ?_
    refine adele_ext ?_ fun w => ?_
    · have := congrFun₂ (map_mul adeleInf.mapMatrix (P M) (P N)) i j
      rw [h1, h1, one_mul] at this
      exact this.trans (congrFun₂ (map_one adeleInf.mapMatrix) i j).symm
    · have := congrFun₂ (map_mul (adeleEval w).mapMatrix (P M) (P N)) i j
      have h4 : (adeleEval w).mapMatrix (P M) * (adeleEval w).mapMatrix (P N) = 1 := by
        by_cases hw : w = v
        · subst hw; rw [h2, h2, hMN]
        · rw [h3 M w hw, h3 N w hw, one_mul]
      rw [h4] at this
      exact this.trans (congrFun₂ (map_one (adeleEval w).mapMatrix) i j).symm
  refine ⟨⟨P h, P ↑h⁻¹, hP _ _ h.mul_inv, hP _ _ h.inv_mul⟩, fun i j => ⟨?_, ?_, fun w hw => ?_⟩⟩
  · exact congrFun₂ (h1 h) i j
  · exact congrFun₂ (h2 h) i j
  · exact congrFun₂ (h3 h w hw) i j

/-- `a ∈ 𝔸_F^×` is a uniformiser at `v`, and `1` at every other place. -/
def IsUniformizerAt (v : HeightOneSpectrum (𝓞 F)) (a : 𝔸[F]ˣ) : Prop :=
  (a : 𝔸[F]).1 = 1 ∧ Valued.v ((a : 𝔸[F]).2 v) = WithZero.exp (-1 : ℤ) ∧
    ∀ w ≠ v, (a : 𝔸[F]).2 w = 1

theorem exists_isUniformizerAt (v : HeightOneSpectrum (𝓞 F)) : ∃ a, IsUniformizerAt v a := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  rw [← v.valuedAdicCompletion_eq_valuation'] at hπ
  have h0 : (π : v.adicCompletion F) ≠ 0 := fun h => by
    rw [h, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  obtain ⟨g, hg⟩ := exists_gl_adele v (GeneralLinearGroup.scalar (Fin 1) (Units.mk0 _ h0))
  have hd : (GeneralLinearGroup.det g : 𝔸[F]) = g 0 0 := det_fin_one _
  refine ⟨GeneralLinearGroup.det g, ?_, ?_, fun w hw => ?_⟩
  · rw [hd, (hg 0 0).1, one_apply_eq]
  · rw [hd, (hg 0 0).2.1]
    simpa using hπ
  · rw [hd, (hg 0 0).2.2 w hw, one_apply_eq]

/-- The Satake parameter of a character `ω` of `𝔸_F^×` at `v` is its value at a uniformiser of
`F_v`.
Catalogue: nt-con-langlands-group. -/
theorem map_val_of_hasSatakeParameterAt {π : HilbertUnitaryRep (GL (Fin 1) 𝔸[F])}
    {ω : 𝔸[F]ˣ →* Circle}
    (hρ : ∀ g x, (π.ρ g : π.H →L[ℂ] π.H) x = (ω (GeneralLinearGroup.det g) : ℂ) • x)
    {v : HeightOneSpectrum (𝓞 F)} {t : Multiset ℂˣ} (ht : HasSatakeParameterAt π v t) {a : 𝔸[F]ˣ}
    (ha : IsUniformizerAt v a) : t.map Units.val = {(ω a : ℂ)} := by
  obtain ⟨s, V, _, _, ρ, T, -, ⟨b, rfl, W', W, ⟨-, hW, -, hWp, -⟩, φ, hφs, -, hφe⟩, hT, hTe⟩ := ht
  have hav : (a : 𝔸[F]).2 v ≠ 0 := fun h => by
    have := ha.2.1
    rw [h, map_zero] at this
    exact WithZero.exp_ne_zero this.symm
  let h : GL (Fin 1) (v.adicCompletion F) :=
    GeneralLinearGroup.scalar (Fin 1) (Units.mk0 _ hav)
  have hh : (h 0 0) = (a : 𝔸[F]).2 v := by simp [h]
  obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hT (LinearMap.ext hcon)
  obtain ⟨f, rfl⟩ := hφs x
  have hbf : ∀ g, f.1 (g * h) = (b 0 : ℂ) * f.1 g := fun g => by
    have hc : g * h = h * g := Units.ext (Matrix.ext fun i j => by
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [Matrix.mul_apply, mul_comm])
    rw [hc, (hWp f.2).2 h g fun i j hij => absurd hij (by simp [Subsingleton.elim i j])]
    congr 1
    simp [GeneralLinearGroup.unramifiedTorusCharacter, hh, ha.2.1]
  have h1 : ρ h (φ f) = (b 0 : ℂ) • φ f := by
    rw [← map_smul]
    refine (hφe h f ((b 0 : ℂ) • f) fun g => ?_).symm
    rw [hbf]; rfl
  have h2 := hTe (GeneralLinearGroup.scalar (Fin 1) a) h (fun i j => by
    have e : (GeneralLinearGroup.scalar (Fin 1) a : Matrix (Fin 1) (Fin 1) 𝔸[F]) 0 0 = a := by
      simp
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, e, hh, one_apply_eq]
    exact ⟨ha.1, rfl, fun w hw => (ha.2.2 w hw).trans (one_apply_eq _).symm⟩) (φ f)
  rw [h1, map_smul, hρ] at h2
  have h3 := smul_left_injective ℂ hx h2
  simp only [GeneralLinearGroup.det_scalar, Fintype.card_fin, pow_one] at h3
  simp [h3]

/-- `GL_n(𝔸_F)` is locally compact. -/
theorem locallyCompactSpace_gl_adele (n : ℕ) : LocallyCompactSpace (GL (Fin n) 𝔸[F]) := by
  have : ∀ v : HeightOneSpectrum (𝓞 F), CompactSpace (v.adicCompletionIntegers F) := fun v =>
    isCompact_iff_compactSpace.1 (Level.isCompact_adicCompletionIntegers v)
  have : Fact (∀ v : HeightOneSpectrum (𝓞 F),
      IsOpen (v.adicCompletionIntegers F : Set (v.adicCompletion F))) :=
    ⟨fun _ ↦ Valued.isOpen_valuationSubring _⟩
  have : WeaklyLocallyCompactSpace (FiniteAdeleRing (𝓞 F) F) :=
    inferInstanceAs (WeaklyLocallyCompactSpace
      (Πʳ v : HeightOneSpectrum (𝓞 F), [v.adicCompletion F, v.adicCompletionIntegers F]))
  have : LocallyCompactSpace (FiniteAdeleRing (𝓞 F) F) := inferInstance
  have : LocallyCompactSpace 𝔸[F] :=
    inferInstanceAs (LocallyCompactSpace (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F))
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) 𝔸[F]) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → 𝔸[F]))
  have : T1Space (InfiniteAdeleRing F) :=
    inferInstanceAs (T1Space (∀ w : InfinitePlace F, w.Completion))
  have := Level.t2Space_finiteAdeleRing (F := F)
  have : T1Space 𝔸[F] := inferInstanceAs (T1Space (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F))
  have : T1Space (Matrix (Fin n) (Fin n) 𝔸[F]) := inferInstanceAs (T1Space (Fin n → Fin n → 𝔸[F]))
  infer_instance

/-- A number field has infinitely many finite places. -/
theorem infinite_heightOneSpectrum (F : Type*) [Field F] [NumberField F] :
    Infinite (HeightOneSpectrum (𝓞 F)) := by
  have h : ∀ p : Nat.Primes, ∃ v : HeightOneSpectrum (𝓞 F), ((p : ℕ) : 𝓞 F) ∈ v.asIdeal := by
    intro p
    have hp : ¬ IsUnit (((p : ℕ) : 𝓞 F)) := fun h => by
      have h1 := h.map (Algebra.norm ℤ)
      rw [Algebra.norm_natCast, isUnit_pow_iff Module.finrank_pos.ne', Int.isUnit_iff_natAbs_eq,
        Int.natAbs_natCast] at h1
      exact p.2.ne_one h1
    obtain ⟨M, hM, hpM⟩ := exists_max_ideal_of_mem_nonunits hp
    exact ⟨⟨M, hM.isPrime, fun h0 => by
      rw [h0, Ideal.mem_bot] at hpM
      exact p.2.ne_zero (by exact_mod_cast hpM)⟩, hpM⟩
  choose f hf using h
  refine Infinite.of_injective f fun p q hpq => ?_
  by_contra hne
  have hc : Nat.Coprime p q := (Nat.coprime_primes p.2 q.2).2 fun h => hne (Subtype.ext h)
  obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.2 hc)
  have hq := hf q
  rw [← hpq] at hq
  have := add_mem (Ideal.mul_mem_left _ (a : 𝓞 F) (hf p)) (Ideal.mul_mem_left _ (b : 𝓞 F) hq)
  have e : ((a : 𝓞 F) * ((p : ℕ) : 𝓞 F) + (b : 𝓞 F) * ((q : ℕ) : 𝓞 F)) = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 F) hab
  rw [e] at this
  exact (f p).isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)

end Adele

section UnitaryRepresentation

open IsNonarchimedeanLocalField ValuativeRel ComplementaryLemmas

theorem unitaryRepresentation_apply {G : Type*} [Group G] {n : ℕ} (φ : G →* unitaryGroup (Fin n) ℂ)
    (g : G) (v : Fin n → ℂ) :
    unitaryRepresentation φ g v = (φ g : Matrix (Fin n) (Fin n) ℂ) *ᵥ v :=
  rfl

/-- A group acts irreducibly on `ℂ²` if its image in `U(2)` contains `diag(i, -i)` and
`[0, 1; -1, 0]`. -/
theorem isIrreducible_of_suA_suB {G : Type*} [Group G] (φ : G →* unitaryGroup (Fin 2) ℂ) {a b : G}
    (ha : (φ a : Matrix (Fin 2) (Fin 2) ℂ) = suA) (hb : (φ b : Matrix (Fin 2) (Fin 2) ℂ) = suB) :
    (unitaryRepresentation φ).IsIrreducible := by
  have hA : ∀ v : Fin 2 → ℂ,
      unitaryRepresentation φ a v = ![Complex.I * v 0, -Complex.I * v 1] := by
    intro v
    rw [unitaryRepresentation_apply, ha]
    ext i; fin_cases i <;> simp [suA, mulVec, dotProduct, Fin.sum_univ_two]
  have hB : ∀ v : Fin 2 → ℂ, unitaryRepresentation φ b v = ![v 1, -v 0] := by
    intro v
    rw [unitaryRepresentation_apply, hb]
    ext i; fin_cases i <;> simp [suB, mulVec, dotProduct, Fin.sum_univ_two]
  have key : ∀ U : Subrepresentation (unitaryRepresentation φ), ∀ v ∈ U.toSubmodule, v ≠ 0 →
      U.toSubmodule = ⊤ := by
    intro U v hv hv0
    have h0 : ![v 0, 0] ∈ U.toSubmodule := by
      have h := U.toSubmodule.smul_mem (1 / 2 : ℂ) (U.toSubmodule.add_mem hv
        (U.toSubmodule.smul_mem (-Complex.I) (U.apply_mem_toSubmodule a hv)))
      rw [hA] at h
      convert h using 1
      refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cons_val_zero]
        linear_combination (v 0 / 2) * Complex.I_mul_I
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cons_val_one, cons_val_fin_one]
        linear_combination (-v 1 / 2) * Complex.I_mul_I
    have h1 : ![0, v 1] ∈ U.toSubmodule := by
      have h := U.toSubmodule.sub_mem hv h0
      convert h using 1
      refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
        simp only [Pi.sub_apply, cons_val_zero, cons_val_one, cons_val_fin_one, sub_self, sub_zero]
    have e : ![1, 0] ∈ U.toSubmodule := by
      by_cases hv00 : v 0 = 0
      · have hv1 : v 1 ≠ 0 := fun h => hv0 (by ext i; fin_cases i <;> simp [hv00, h])
        have h := U.toSubmodule.smul_mem (v 1)⁻¹ (U.apply_mem_toSubmodule b h1)
        rw [hB] at h
        convert h using 1
        ext i; fin_cases i <;> simp [hv1]
      · have h := U.toSubmodule.smul_mem (v 0)⁻¹ h0
        convert h using 1
        ext i; fin_cases i <;> simp [hv00]
    have e' : ![0, 1] ∈ U.toSubmodule := by
      have h := U.toSubmodule.neg_mem (U.apply_mem_toSubmodule b e)
      rw [hB] at h
      convert h using 1
      ext i; fin_cases i <;> simp
    refine Submodule.eq_top_iff'.2 fun w => ?_
    have h := U.toSubmodule.add_mem (U.toSubmodule.smul_mem (w 0) e)
      (U.toSubmodule.smul_mem (w 1) e')
    convert h using 1
    ext i; fin_cases i <;> simp
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun U => ?_ }
  · exact bot_ne_top (α := Submodule ℂ (Fin 2 → ℂ)) (congrArg Subrepresentation.toSubmodule h)
  · by_cases hU : U.toSubmodule = ⊥
    · exact Or.inl (Subrepresentation.toSubmodule_injective hU)
    · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
      exact Or.inr (Subrepresentation.toSubmodule_injective (key U v hv hv0))

/-- A one-dimensional representation is irreducible. -/
theorem isIrreducible_fin_one {G : Type*} [Group G] (χ : G →* unitaryGroup (Fin 1) ℂ) :
    (unitaryRepresentation χ).IsIrreducible := by
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun U => ?_ }
  · exact bot_ne_top (α := Submodule ℂ (Fin 1 → ℂ)) (congrArg Subrepresentation.toSubmodule h)
  · have h1 : Module.finrank ℂ (Fin 1 → ℂ) = 1 := by simp
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (h1 ▸ Submodule.finrank_le U.toSubmodule) with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective (Submodule.finrank_eq_zero.1 h))
    · exact Or.inr (Subrepresentation.toSubmodule_injective
        (Submodule.eq_top_of_finrank_eq (h.trans h1.symm)))

open scoped ComplexOrder in
/-- An eigenvalue of a unitary matrix has absolute value `1`. -/
theorem norm_eq_one_of_isRoot_charpoly {n : ℕ} (M : unitaryGroup (Fin n) ℂ) {a : ℂ}
    (ha : (M : Matrix (Fin n) (Fin n) ℂ).charpoly.IsRoot a) : ‖a‖ = 1 := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly] at ha
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 ha
  have h1 : (M : Matrix (Fin n) (Fin n) ℂ) *ᵥ v = a • v := by
    rw [sub_mulVec, sub_eq_zero] at hMv
    rw [← hMv]
    ext i
    simp [scalar_apply, mulVec_diagonal]
  have h2 : star ((M : Matrix (Fin n) (Fin n) ℂ) *ᵥ v) ⬝ᵥ ((M : Matrix (Fin n) (Fin n) ℂ) *ᵥ v) =
      star v ⬝ᵥ v := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose,
      UnitaryGroup.star_mul_self, one_mulVec]
  rw [h1, star_smul, smul_dotProduct, dotProduct_smul, smul_smul] at h2
  have h3 : star v ⬝ᵥ v ≠ 0 := fun h => hv (dotProduct_star_self_eq_zero.1 h)
  have h4 : star a * a = 1 := by
    have := sub_eq_zero.2 h2
    rw [smul_eq_mul, ← sub_one_mul] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right h3)
  have h5 : ‖a‖ ^ 2 = 1 := by
    have := congrArg norm h4
    rw [norm_mul, norm_star, norm_one] at this
    rw [sq, this]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg a) two_ne_zero).1 h5

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ks : Type*} [Field Ks] [Algebra K Ks] [IsSepClosure K Ks]

variable (K Ks) in
/-- Some element of `W_K` lies over the arithmetic Frobenius. -/
theorem exists_frobenius_weilGroup :
    ∃ σ : weilGroup K Ks, ∀ x : IntermediateField.maxUnramified 𝒪[K] K Ks,
      (σ : Ks ≃ₐ[K] Ks) x = frobeniusMaxUnramified K Ks x :=
  ⟨⟨(frobeniusMaxUnramified K Ks).liftNormal Ks, 1, fun x => by
    rw [zpow_one]; exact AlgEquiv.liftNormal_commutes _ Ks x⟩,
    fun x => AlgEquiv.liftNormal_commutes _ Ks x⟩

/-- An unramified representation determines its Frobenius eigenvalues.
Catalogue: nt-con-langlands-group. -/
theorem eq_of_isUnramifiedParameter {n : ℕ} {φ : LanglandsGroup K Ks →* unitaryGroup (Fin n) ℂ}
    {t t' : Multiset ℂˣ} (h : IsUnramifiedParameter K Ks φ t)
    (h' : IsUnramifiedParameter K Ks φ t') : t = t' := by
  obtain ⟨σ, hσ⟩ := exists_frobenius_weilGroup K Ks
  have e := ((h σ 1).2 hσ).symm.trans ((h' σ 1).2 hσ)
  have hm : ∀ t : Multiset ℂˣ, (t.map fun a : ℂˣ => Polynomial.X - Polynomial.C (a : ℂ)) =
      (t.map (Units.val : ℂˣ → ℂ)).map fun a => Polynomial.X - Polynomial.C a := fun t => by
    rw [Multiset.map_map]; rfl
  rw [hm, hm] at e
  have e' := congrArg Polynomial.roots e
  rw [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at e'
  exact Multiset.map_injective Units.val_injective e'

end UnitaryRepresentation

section GlobalLanglands

open NumberField IsDedekindDomain IsNonarchimedeanLocalField ValuativeRel ComplementaryLemmas Quaternion
open scoped AdeleRing

universe u

/-- At a complex place the Weil group is `ℂ^×`.
Catalogue: nt-con-langlands-group. -/
theorem mem_infiniteWeilGroup_of_isComplex {F : Type*} [Field F] {w : InfinitePlace F}
    (hw : w.IsComplex) (x : ℍ[ℝ]ˣ) :
    x ∈ infiniteWeilGroup w ↔ ∃ z : ℂˣ, (x : ℍ[ℝ]) = Quaternion.ofComplex (z : ℂ) := by
  rw [infiniteWeilGroup, if_neg (InfinitePlace.not_isReal_iff_isComplex.2 hw), MonoidHom.mem_range]
  exact exists_congr fun z => ⟨fun h => h ▸ rfl, fun h => Units.ext h.symm⟩

attribute [local instance] HeightOneSpectrum.adicCompletionValuativeRel

variable {F : Type u} [Field F] [NumberField F]
  [∀ v : HeightOneSpectrum (𝓞 F), IsNonarchimedeanLocalField (v.adicCompletion F)]
  {W : Type*} [Group W] [TopologicalSpace W]
  {toW : ∀ v : HeightOneSpectrum (𝓞 F),
    WeilGroup (v.adicCompletion F) (SeparableClosure (v.adicCompletion F)) →* W}
  {infToW : ∀ w : InfinitePlace F, infiniteWeilGroup w →* W}
  (𝓛 : GlobalLanglandsGroup F W toW infToW)

/-- `L_F` is not the product `W_F × SU(2)`: no continuous homomorphism `L_F → SU(2)` restricts to
the identity on the factor `SU(2)` of every `L_{F_v}`.
Catalogue: nt-con-langlands-group. -/
theorem globalLanglandsGroup_not_product (e : 𝓛.L →* specialUnitaryGroup (Fin 2) ℂ)
    (he : Continuous e) : ¬ ∀ v k, e (𝓛.embedding v (1, k)) = k := by
  intro h
  have := infinite_heightOneSpectrum F
  obtain ⟨v₀⟩ : Nonempty (HeightOneSpectrum (𝓞 F)) := inferInstance
  let φ : 𝓛.L →* unitaryGroup (Fin 2) ℂ :=
    (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup).comp e
  have hφ : Continuous φ := (continuous_inclusion specialUnitaryGroup_le_unitaryGroup).comp he
  have hi := isIrreducible_of_suA_suB φ (a := 𝓛.embedding v₀ (1, suA))
    (b := 𝓛.embedding v₀ (1, suB))
    (congrArg Subtype.val (h v₀ suA)) (congrArg Subtype.val (h v₀ suB))
  obtain ⟨π, -, hπ⟩ := 𝓛.exists_cuspidal φ hφ hi
  obtain ⟨v, t, -, ht⟩ := hπ.exists
  have h1 := congrArg (fun x : unitaryGroup (Fin 2) ℂ => (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
    ((ht 1 suB).1 fun x => rfl)
  have h2 := congrArg (fun x : specialUnitaryGroup (Fin 2) ℂ => (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
    (h v suB)
  have h3 := h2.symm.trans h1
  simp [suB] at h3

/-- Chebotarev's theorem for `L_F`: two irreducible unitary representations are equivalent if their
Frobenius eigenvalues agree at almost all places.
Catalogue: nt-con-langlands-group. -/
theorem globalLanglandsGroup_exists_conj {n : ℕ} (φ φ' : 𝓛.L →* unitaryGroup (Fin n) ℂ)
    (hφ : Continuous φ) (hφ' : Continuous φ') (hi : (unitaryRepresentation φ).IsIrreducible)
    (hi' : (unitaryRepresentation φ').IsIrreducible)
    (h : ∀ᶠ v in Filter.cofinite, ∃ t, IsUnramifiedParameter _ _ (φ.comp (𝓛.embedding v)) t ∧
      IsUnramifiedParameter _ _ (φ'.comp (𝓛.embedding v)) t) :
    ∃ u : unitaryGroup (Fin n) ℂ, ∀ x, φ' x = u * φ x * u⁻¹ := by
  obtain ⟨π, hπ, hc⟩ := 𝓛.exists_cuspidal φ hφ hi
  refine 𝓛.parameter_unique π φ φ' hπ hφ hφ' hi hi' hc ?_
  filter_upwards [hc, h] with v ⟨t, ht, hφt⟩ ⟨t', hφt', hφ't⟩
  exact ⟨t, ht, eq_of_isUnramifiedParameter hφt hφt' ▸ hφ't⟩

include 𝓛 in
/-- If `L_F` exists, the Ramanujan conjecture holds at almost all places: the Satake parameters of a
cuspidal automorphic representation of `GL(n)` have absolute value `1`.
Catalogue: nt-con-langlands-group. -/
theorem globalLanglandsGroup_ramanujan {n : ℕ} (π : HilbertUnitaryRep (GL (Fin n) 𝔸[F]))
    (hn : 0 < n) (hπ : IsUnitaryCuspidal F π) :
    ∀ᶠ v in Filter.cofinite, ∃ t, HasSatakeParameterAt π v t ∧ ∀ a ∈ t, ‖(a : ℂ)‖ = 1 := by
  obtain ⟨φ, -, -, hc⟩ := 𝓛.exists_parameter π hn hπ
  filter_upwards [hc] with v ⟨t, ht, hφt⟩
  refine ⟨t, ht, fun a ha => ?_⟩
  obtain ⟨σ, hσ⟩ :=
    exists_frobenius_weilGroup (v.adicCompletion F) (SeparableClosure (v.adicCompletion F))
  refine norm_eq_one_of_isRoot_charpoly (φ (𝓛.embedding v (σ, 1))) ?_
  have := (hφt σ 1).2 hσ
  change ((φ (𝓛.embedding v (σ, 1)) : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).charpoly
    = _ at this
  rw [this, Polynomial.IsRoot, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff,
    Multiset.map_map]
  exact Multiset.mem_map.2 ⟨a, ha, by simp⟩

/-- `χ : L_F → U(1)` and the character `ω` of `𝔸_F^×` match: at almost all finite places `v`, the
value of `χ` at a Frobenius element is `ω(ϖ_v)`, `ϖ_v` a uniformiser of `F_v`. -/
def CharacterMatches (χ : 𝓛.L →* unitaryGroup (Fin 1) ℂ) (ω : 𝔸[F]ˣ →* Circle) : Prop :=
  ∀ᶠ v in Filter.cofinite, ∀ (a : 𝔸[F]ˣ)
    (σ : weilGroup (v.adicCompletion F) (SeparableClosure (v.adicCompletion F)))
    (k : specialUnitaryGroup (Fin 2) ℂ), IsUniformizerAt v a →
    (∀ x : IntermediateField.maxUnramified 𝒪[v.adicCompletion F] (v.adicCompletion F)
      (SeparableClosure (v.adicCompletion F)), σ.1 x = frobeniusMaxUnramified _ _ x) →
    (χ (𝓛.embedding v (σ, k)) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = ω a

theorem characterMatches_of_corresponds {π : HilbertUnitaryRep (GL (Fin 1) 𝔸[F])}
    {ω : 𝔸[F]ˣ →* Circle}
    (hρ : ∀ g x, (π.ρ g : π.H →L[ℂ] π.H) x = (ω (GeneralLinearGroup.det g) : ℂ) • x)
    {χ : 𝓛.L →* unitaryGroup (Fin 1) ℂ} (h : LanglandsCorresponds 𝓛.embedding χ π) :
    CharacterMatches 𝓛 χ ω := by
  filter_upwards [h] with v ⟨t, ht, hφt⟩ a σ k ha hσ
  have h1 := (hφt σ k).2 hσ
  have hm : (t.map fun a : ℂˣ => Polynomial.X - Polynomial.C (a : ℂ)) =
      (t.map (Units.val : ℂˣ → ℂ)).map fun a => Polynomial.X - Polynomial.C a := by
    rw [Multiset.map_map]; rfl
  rw [hm, map_val_of_hasSatakeParameterAt hρ ht ha, Multiset.map_singleton,
    Multiset.prod_singleton] at h1
  have h2 := congrArg (Polynomial.eval
    ((χ (𝓛.embedding v (σ, k)) : Matrix (Fin 1) (Fin 1) ℂ) 0 0)) h1
  rw [Matrix.eval_charpoly, Matrix.det_fin_one] at h2
  simp at h2
  exact (sub_eq_zero.1 h2.symm)

/-- Class field theory, first half: every character of `L_F` matches an idèle class character.
Catalogue: nt-con-langlands-group. -/
theorem globalLanglandsGroup_exists_ideleClassCharacter (χ : 𝓛.L →* unitaryGroup (Fin 1) ℂ)
    (hχ : Continuous χ) : ∃ ω : 𝔸[F]ˣ →* Circle, Continuous ω ∧
      (∀ a : Fˣ, ω (Units.map (algebraMap F 𝔸[F]).toMonoidHom a) = 1) ∧ CharacterMatches 𝓛 χ ω := by
  obtain ⟨π, hπ, hc⟩ := 𝓛.exists_cuspidal χ hχ (isIrreducible_fin_one χ)
  obtain ⟨-, ω, hω, hωF, hρ⟩ := exists_character_of_isUnitaryCuspidal hπ
  exact ⟨ω, hω, hωF, characterMatches_of_corresponds 𝓛 hρ hc⟩

/-- Class field theory, second half: every unitary idèle class character matches a character of
`L_F`.
Catalogue: nt-con-langlands-group. -/
theorem globalLanglandsGroup_exists_character (ω : 𝔸[F]ˣ →* Circle) (hω : Continuous ω)
    (hωF : ∀ a : Fˣ, ω (Units.map (algebraMap F 𝔸[F]).toMonoidHom a) = 1) :
    ∃ χ : 𝓛.L →* unitaryGroup (Fin 1) ℂ, Continuous χ ∧ CharacterMatches 𝓛 χ ω := by
  have := locallyCompactSpace_gl_adele (F := F) 1
  have hdet : Continuous fun g : GL (Fin 1) 𝔸[F] => GeneralLinearGroup.det g :=
    Units.continuous_iff.2 ⟨Units.continuous_val.matrix_det, Units.continuous_coe_inv.matrix_det⟩
  let π := characterRep (ω.comp GeneralLinearGroup.det) (hω.comp hdet)
  have hρ : ∀ g x, (π.ρ g : π.H →L[ℂ] π.H) x = (ω (GeneralLinearGroup.det g) : ℂ) • x :=
    fun g x => rfl
  have hd : Module.finrank ℂ π.H = 1 := by
    change Module.finrank ℂ (EuclideanSpace ℂ PUnit) = 1
    rw [finrank_euclideanSpace, Fintype.card_punit]
  obtain ⟨χ, hχ, -, hc⟩ := 𝓛.exists_parameter π one_pos
    (isUnitaryCuspidal_of_character hd ω hω hωF hρ)
  exact ⟨χ, hχ, characterMatches_of_corresponds 𝓛 hρ hc⟩

end GlobalLanglands

end TwistedEndoscopySanity
