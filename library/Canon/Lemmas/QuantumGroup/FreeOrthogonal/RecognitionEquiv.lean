import Canon.Lemmas.QuantumGroup.FreeOrthogonal.ConverseCorep
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.LinkedPair
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.Recognition

/-!
# Quantum groups monoidally equivalent to a free orthogonal one

A unitary monoidal equivalence from the corepresentations of `G` to those of `O⁺(F₁)` pulls the
fundamental corepresentation back to a corepresentation whose tensor powers generate, which
carries an isometric vector with the snake parameter of `F₁` and has the Temperley–Lieb spaces as
intertwiners, by counting dimensions.  Hence `G` is some `O⁺(F)` with the same ratio.

## Main definitions

* `FreeOrth.powObj`: the tensor powers of a corepresentation.

## Main results

* `FreeOrth.exists_isIsomorphic_of_isMonoidallyEquivalent`.
-/

noncomputable section

namespace FreeOrth

open CategoryTheory MonoidalCategory Matrix TensorCat CompactMatrixQuantumGroup
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u v

variable {n m : ℕ} {G : CompactMatrixQuantumGroup.{u} m} {H : CompactMatrixQuantumGroup.{v} n}

/-- The tensor powers of a corepresentation. -/
def powObj (X : UnitaryCorep G) : ℕ → UnitaryCorep G
  | 0 => 𝟙_ (UnitaryCorep G)
  | k + 1 => powObj X k ⊗ X

/-- The numbering of the multi-indices of a tensor power. -/
def powEquiv (X : UnitaryCorep G) : ∀ k, (Fin k → Fin X.dim) ≃ Fin (powObj X k).dim
  | 0 => Equiv.ofUnique (Fin 0 → Fin X.dim) (Fin 1)
  | k + 1 => ((Fin.snocEquiv fun _ => Fin X.dim).symm.trans (Equiv.prodComm _ _)).trans
      (((powEquiv X k).prodCongr (Equiv.refl _)).trans finProdFinEquiv)

/-- The matrix of a tensor power is the numbered word power. -/
theorem powObj_mat (X : UnitaryCorep G) (k : ℕ) :
    (powObj X k).mat = (wordPow X.mat k).submatrix (powEquiv X k).symm (powEquiv X k).symm := by
  induction k with
  | zero =>
    rw [wordPow_zero, submatrix_one_equiv]
    rfl
  | succ k ih =>
    suffices h : (powObj X (k + 1)).mat.submatrix (powEquiv X (k + 1)) (powEquiv X (k + 1)) =
        wordPow X.mat (k + 1) by
      rw [← h, submatrix_submatrix]
      simp
    ext I J
    refine (finKron_apply _ _ _ _ _ _).trans ?_
    rw [wordPow_succ_apply', ih]
    simp [Fin.init_def]

/-- The morphisms between tensor powers are the intertwiners of the word powers. -/
theorem finrank_hom_powObj (X : UnitaryCorep G) (a b : ℕ) :
    Module.finrank ℂ (powObj X a ⟶ powObj X b) =
      Module.finrank ℂ (intertwiners (wordPow X.mat a) (wordPow X.mat b)) := by
  refine ((homEquivIntertwiners _ _).trans
    (LinearEquiv.ofSubmodules
      (Matrix.reindexLinearEquiv ℂ ℂ (powEquiv X b).symm (powEquiv X a).symm) _ _ ?_)).finrank_eq
  rw [powObj_mat X a, powObj_mat X b]
  ext T
  constructor
  · rintro ⟨S, hS, rfl⟩
    simpa [Equiv.symm_comp_self] using submatrix_mem_intertwiners (powEquiv X a) (powEquiv X b) hS
  · intro hT
    exact ⟨_, submatrix_mem_intertwiners (powEquiv X a).symm (powEquiv X b).symm hT,
      by ext i j; simp⟩

/-- A monoidal functor carries tensor powers to tensor powers. -/
theorem nonempty_map_powObj_iso (Φ : UnitaryCorep G ⥤ UnitaryCorep H) [Φ.Monoidal]
    {X : UnitaryCorep G} {Y : UnitaryCorep H} (e : Φ.obj X ≅ Y) :
    ∀ k, Nonempty (Φ.obj (powObj X k) ≅ powObj Y k)
  | 0 => ⟨(Functor.Monoidal.εIso Φ).symm⟩
  | k + 1 => by
    obtain ⟨θ⟩ := nonempty_map_powObj_iso Φ e k
    exact ⟨(Functor.Monoidal.μIso Φ _ _).symm ≪≫ (θ ⊗ᵢ e)⟩

/-- Cup data with one parameter have Temperley–Lieb spaces of the same dimensions. -/
theorem finrank_TL_eq {n' : ℕ} {D : CupData n} {D' : CupData n'} (hβ : D.beta = D'.beta)
    (a b : ℕ) : Module.finrank ℂ (TL D a b) = Module.finrank ℂ (TL D' a b) := by
  choose y hy using fun x : TL D a b => TLPair.exists_right D' x.2
  let f : TL D a b →ₗ[ℂ] TL D' a b :=
    { toFun := fun x => ⟨y x, (hy x).right_mem⟩
      map_add' := fun x z => Subtype.ext ((hy _).unique hβ ((hy x).add (hy z)))
      map_smul' := fun c x => Subtype.ext ((hy _).unique hβ ((hy x).smul c)) }
  refine (LinearEquiv.ofBijective f ⟨fun x z hxz => ?_, fun w => ?_⟩).finrank_eq
  · have e : y x = y z := congrArg Subtype.val hxz
    exact Subtype.ext ((hy x).symm.unique hβ.symm (e ▸ (hy z).symm))
  · obtain ⟨x, hx⟩ := TLPair.exists_right D w.2
    exact ⟨⟨x, hx.right_mem⟩, Subtype.ext ((hy ⟨x, hx.right_mem⟩).unique hβ hx.symm)⟩

/-- An isometric vector in `X ⊗ X` with real nonzero snake is a cup datum fixed by `X`. -/
theorem exists_cupData_of_hasSnake {X : UnitaryCorep G} {r : 𝟙_ (UnitaryCorep G) ⟶ X ⊗ X} {β : ℝ}
    (hβ : β ≠ 0) (hr : HasSnake X r (β : ℂ)) :
    ∃ D : CupData X.dim, D.beta = β ∧ ∀ i j, ∑ a, ∑ b, D.mat a b • (X.mat i a * X.mat j b) =
      algebraMap ℂ G.carrier (D.mat i j) := by
  let M : Matrix (Fin X.dim) (Fin X.dim) ℂ :=
    Matrix.of fun i j => UnitaryCorep.Hom.matrix r (finProdFinEquiv (i, j)) (0 : Fin 1)
  let R : Matrix (Fin (X.dim * X.dim)) (Fin 1) ℂ :=
    Matrix.of fun p _ => M (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  have hR : UnitaryCorep.Hom.matrix r = R := by
    ext p x
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain rfl : x = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) x 0
    change _ = M (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2
    rw [Equiv.symm_apply_apply]
    rfl
  have htrace : (Mᴴ * M).trace = 1 := by
    have h₁ : Rᴴ * R = 1 := hR ▸ congrArg UnitaryCorep.Hom.matrix hr.isometry
    have h₂ := congrFun (congrFun h₁ 0) 0
    rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
      Finset.sum_comm, one_apply_eq] at h₂
    simpa [R, Matrix.trace, Matrix.mul_apply, -finProdFinEquiv_symm_apply] using h₂
  have hconj : M.map (starRingEnd ℂ) * M = (β : ℂ) • 1 := by
    have h₁ : castMat (one_mul X.dim) * finKron Rᴴ (1 : Matrix (Fin X.dim) (Fin X.dim) ℂ) *
        castMat (mul_assoc X.dim X.dim X.dim).symm *
        finKron (1 : Matrix (Fin X.dim) (Fin X.dim) ℂ) R * castMat (mul_one X.dim).symm =
        (β : ℂ) • (1 : Matrix (Fin X.dim) (Fin X.dim) ℂ) :=
      hR ▸ congrArg UnitaryCorep.Hom.matrix hr.snake_eq
    rw [column_snake M] at h₁
    rw [← transpose_transpose (M.map (starRingEnd ℂ) * M), h₁, transpose_smul, transpose_one]
  refine ⟨⟨M, β, hβ, htrace, hconj⟩, rfl, fun i j => ?_⟩
  have h₁ : scalarMat G.carrier R * (1 : Matrix (Fin 1) (Fin 1) G.carrier) =
      finKron X.mat X.mat * scalarMat G.carrier R := hR ▸ UnitaryCorep.Hom.comm r
  have h₂ := congrFun (congrFun h₁ (finProdFinEquiv (i, j))) 0
  rw [Matrix.mul_one, Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv,
    Fintype.sum_prod_type] at h₂
  simpa [R, scalarMat_apply, finKron_apply, ← Algebra.commutes, ← Algebra.smul_def,
    -finProdFinEquiv_symm_apply] using h₂.symm

/-- A cup datum whose parameter is not one has size at least two. -/
theorem CupData.two_le (D : CupData n) (h : D.beta ≠ 1) : 2 ≤ n := by
  by_contra hn
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · simpa [Matrix.trace] using D.trace_eq_one
  · have h₁ := D.trace_eq_one
    have h₂ := congrFun (congrFun D.conj_mul 0) 0
    simp [Matrix.trace, Matrix.mul_apply] at h₁ h₂
    rw [h₁] at h₂
    exact h (by exact_mod_cast h₂.symm)

/-- If an equivalence sends `X` to the fundamental corepresentation of a group whose powers
generate, the powers of `X` span the entries of every corepresentation. -/
theorem mat_mem_span_wordPow (hgen : IsGeneratedByPowers H)
    (Φ : UnitaryCorep G ⥤ UnitaryCorep H) [Φ.Monoidal] [Φ.Additive] [Φ.Full] [Φ.Faithful]
    {X : UnitaryCorep G} (e : Φ.obj X ≅ UnitaryCorep.fundamental H) (U : UnitaryCorep G)
    (i j : Fin U.dim) :
    U.mat i j ∈ Submodule.span ℂ (Set.range fun p : Σ k, (Fin k → Fin X.dim) ×
      (Fin k → Fin X.dim) => wordPow X.mat p.1 p.2.1 p.2.2) := by
  have θ := fun k => (nonempty_map_powObj_iso Φ e k).some
  obtain ⟨o, f, T₀, hT₀, h1⟩ := hgen (Φ.obj U)
  let T : ∀ c, Matrix (Fin (Φ.obj U).dim)
      (Fin (f c) → Fin (UnitaryCorep.fundamental H).dim) ℂ := T₀
  have hT : ∀ c, T c ∈ intertwiners (wordPow (UnitaryCorep.fundamental H).mat (f c))
      (Φ.obj U).mat := hT₀
  let p := powEquiv (UnitaryCorep.fundamental H)
  let τ : ∀ c, powObj (UnitaryCorep.fundamental H) (f c) ⟶ Φ.obj U := fun c =>
    UnitaryCorep.homMk ((T c).submatrix id (p (f c)).symm) (by
      have h := submatrix_mem_intertwiners (p (f c)).symm (Equiv.refl _) (hT c)
      rw [UnitaryCorep.mem_intertwiners, powObj_mat]
      rw [Equiv.coe_refl, submatrix_id_id, mem_intertwiners] at h
      exact h)
  let σ : ∀ c, powObj X (f c) ⟶ U := fun c => Φ.preimage ((θ (f c)).hom ≫ τ c)
  let ρ : ∀ c, U ⟶ powObj X (f c) := fun c =>
    Φ.preimage (DaggerCategory.dagger (τ c) ≫ (θ (f c)).inv)
  let mat : ∀ {V W : UnitaryCorep H}, (V ⟶ W) →+ Matrix (Fin W.dim) (Fin V.dim) ℂ :=
    { toFun := UnitaryCorep.Hom.matrix, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let mat' : ∀ {V W : UnitaryCorep G}, (V ⟶ W) →+ Matrix (Fin W.dim) (Fin V.dim) ℂ :=
    { toFun := UnitaryCorep.Hom.matrix, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hτ : ∑ c, DaggerCategory.dagger (τ c) ≫ τ c = 𝟙 (Φ.obj U) := by
    refine UnitaryCorep.hom_ext ((map_sum mat _ _).trans (Eq.trans ?_ h1))
    refine Finset.sum_congr rfl fun c _ => ?_
    change (T c).submatrix id (p (f c)).symm * ((T c).submatrix id (p (f c)).symm)ᴴ = _
    rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id]
    rfl
  have hσ : ∑ c, ρ c ≫ σ c = 𝟙 U := Φ.map_injective (by simp [σ, ρ, hτ])
  refine entry_mem_of_intertwiners (w := fun k => (powObj X k).mat) f
    (fun c => UnitaryCorep.Hom.matrix (σ c)) (fun c => UnitaryCorep.Hom.matrix (ρ c))
    (fun c => (σ c).2) ?_ (fun k a b => ?_) i j
  · exact (map_sum mat' (fun c => ρ c ≫ σ c) _).symm.trans (congrArg UnitaryCorep.Hom.matrix hσ)
  · rw [powObj_mat]
    exact Submodule.subset_span ⟨⟨k, _, _⟩, rfl⟩

/-- **A quantum group monoidally equivalent to `O⁺(F₁)` is some `O⁺(F)` with the same ratio.** -/
theorem exists_isIsomorphic_of_isMonoidallyEquivalent {G : CompactMatrixQuantumGroup.{0} m}
    {n₁ : ℕ} (hn₁ : 2 ≤ n₁)
    (F₁ : GL (Fin n₁) ℂ) {c₁ : ℝ} (hF₁ : IsAdmissibleParameter F₁ c₁)
    (h : IsMonoidallyEquivalent G (freeOrthogonal F₁)) :
    ∃ (k : ℕ) (F : GL (Fin k) ℂ) (c : ℝ), IsAdmissibleParameter F c ∧
      ((F : Matrix (Fin k) (Fin k) ℂ)ᴴ * (F : Matrix (Fin k) (Fin k) ℂ)).trace.re / c =
        ((F₁ : Matrix (Fin n₁) (Fin n₁) ℂ)ᴴ * (F₁ : Matrix (Fin n₁) (Fin n₁) ℂ)).trace.re / c₁ ∧
      IsIsomorphic G (freeOrthogonal F) := by
  have : NeZero n₁ := ⟨by omega⟩
  have hc₁ := ne_zero_of_mul_conj ((Matrix.isUnit_iff_isUnit_det _).mp F₁.isUnit) hF₁
  obtain ⟨Φ, _, _, _, _, hΦ⟩ := h
  set u₁ := UnitaryCorep.fundamental (freeOrthogonal F₁)
  set X := Φ.objPreimage u₁
  obtain ⟨e, he⟩ : ∃ e : Φ.obj X ≅ u₁, DaggerCategory.dagger e.hom = e.inv :=
    exists_unitary_iso_of_iso (Φ.objObjPreimageIso u₁)
  obtain ⟨s, hs⟩ := exists_hasSnake_fundamental F₁ c₁ hc₁ hF₁
  have ht := hs.of_unitary_iso (fun f g => dagger_tensorHom f g) e.symm
    (show DaggerCategory.dagger e.inv = e.hom by rw [← he, DaggerCategory.dagger_dagger])
  set t := s ≫ (e.inv ⊗ₘ e.inv)
  have hsn : HasSnake X (Φ.preimage (η Φ ≫ t ≫ μ Φ X X))
      ((c₁ / ((F₁ : Matrix (Fin n₁) (Fin n₁) ℂ)ᴴ *
        (F₁ : Matrix (Fin n₁) (Fin n₁) ℂ)).trace.re : ℝ) : ℂ) := by
    refine HasSnake.of_map hΦ ?_
    convert ht using 1
    simp [transportedUnit, t]
  obtain ⟨z, hz, hzF⟩ :=
    CupData.exists_ofAdmissible_mat (F₁ : Matrix (Fin n₁) (Fin n₁) ℂ) c₁ hc₁ hF₁
  set D₁ := CupData.ofAdmissible (F₁ : Matrix (Fin n₁) (Fin n₁) ℂ) c₁ hc₁ hF₁
  have hb : D₁.beta = c₁ / ((F₁ : Matrix (Fin n₁) (Fin n₁) ℂ)ᴴ *
      (F₁ : Matrix (Fin n₁) (Fin n₁) ℂ)).trace.re := rfl
  obtain ⟨D, hβ, hfix⟩ := exists_cupData_of_hasSnake D₁.beta_ne hsn
  have hn : 2 ≤ X.dim := D.two_le fun h1 => by
    have h2 := two_le_abs_trace_div hn₁ hc₁ hF₁
    rw [hβ, hb] at h1
    rw [← inv_div, h1] at h2
    norm_num at h2
  have hv : IsCorepMat G X.mat := .of_comul X.mat_mem_unitary X.comul_mat
  have hle : ∀ a b, TL D a b ≤ intertwiners (wordPow X.mat a) (wordPow X.mat b) :=
    TL_le_intertwiners hv.unitary (cupVec_mem_intertwiners D hfix)
  have hmodel₁ := isTLModel_freeOrthogonal hc₁ hz hF₁ hzF
  have hmodel : IsTLModel D X.mat := by
    refine ⟨hv.unitary, hle, fun a b => (Submodule.eq_of_le_of_finrank_eq (hle a b) ?_).ge⟩
    obtain ⟨θa⟩ := nonempty_map_powObj_iso Φ e a
    obtain ⟨θb⟩ := nonempty_map_powObj_iso Φ e b
    rw [← finrank_hom_powObj X a b,
      (LinearEquiv.ofBijective (Φ.mapLinearMap ℂ (X := powObj X a) (Y := powObj X b))
        ⟨Φ.map_injective, Φ.map_surjective⟩).finrank_eq,
      (Linear.homCongr ℂ θa θb).finrank_eq, finrank_hom_powObj,
      finrank_TL_eq (show D.beta = D₁.beta from hβ)]
    exact congrArg (fun S : Submodule ℂ (TMat n₁ a b) => Module.finrank ℂ S)
      (le_antisymm (hmodel₁.le_intertwiners a b) (hmodel₁.intertwiners_le a b))
  have hgen : IsGeneratedByPowers (freeOrthogonal F₁) := fun V =>
    isGenerated_wordPow_freeOrthogonal hc₁ hz hF₁ hzF V.mat_mem_unitary V.comul_mat
  refine ⟨X.dim, D.isUnit_transpose.unit, D.beta, D.transpose_mul_map_star, ?_,
    (isIsomorphic_freeOrthogonal hn hv hmodel hfix
      (mat_mem_span_wordPow hgen Φ e (UnitaryCorep.fundamental G))
      D.isUnit_transpose.unit_spec).symm⟩
  rw [D.isUnit_transpose.unit_spec, D.trace_transpose_mat, hβ, hb, Complex.one_re,
    one_div_div]

end FreeOrth
