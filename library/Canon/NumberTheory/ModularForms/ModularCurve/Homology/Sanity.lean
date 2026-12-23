import Canon.NumberTheory.ModularForms.ModularCurve.Homology

open Matrix CategoryTheory CategoryTheory.Limits CongruenceSubgroup ModularCurve
  ExtendedUpperHalfPlane OnePoint ConjAct Pointwise
open scoped MatrixGroups UpperHalfPlane ModularForm Simplicial

noncomputable section

namespace ModularForms.HomologySanity

/-- `Im (γ i) ≤ 1` for every `γ ∈ SL(2, ℤ)`: `Im (γ i) = 1 / (c² + d²)` and `(c, d) ≠ 0`. -/
lemma im_smul_I_le_one (γ : SL(2, ℤ)) : (γ • UpperHalfPlane.I).im ≤ 1 := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rwa [det_fin_two] at this
  have hcd : (1 : ℤ) ≤ γ 1 0 ^ 2 + γ 1 1 ^ 2 := by
    rcases eq_or_ne (γ 1 0) 0 with hc | hc
    · have hd : γ 1 1 ≠ 0 := by
        rintro hd
        rw [hc, hd] at hdet
        simp at hdet
      have := lt_of_le_of_ne (sq_nonneg (γ 1 1)) (Ne.symm (pow_ne_zero 2 hd))
      linarith [sq_nonneg (γ 1 0)]
    · have := lt_of_le_of_ne (sq_nonneg (γ 1 0)) (Ne.symm (pow_ne_zero 2 hc))
      linarith [sq_nonneg (γ 1 1)]
  have hn : Complex.normSq (((γ 1 0 : ℤ) : ℂ) * (UpperHalfPlane.I : ℂ) + ((γ 1 1 : ℤ) : ℂ)) =
      ((γ 1 0 ^ 2 + γ 1 1 ^ 2 : ℤ) : ℝ) := by
    simp [Complex.normSq_apply, UpperHalfPlane.coe_I]
    ring
  have hcd' : (1 : ℝ) ≤ ((γ 1 0 ^ 2 + γ 1 1 ^ 2 : ℤ) : ℝ) := by exact_mod_cast hcd
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply, hn, UpperHalfPlane.I_im,
    div_le_one (by linarith)]
  exact hcd'

/-- The point `2i` of `ℍ`. -/
def twoI : ℍ := ⟨2 * Complex.I, by simp⟩

/-- The point `i/2 = S(2i)` of `ℍ`. -/
def halfI : ℍ := ⟨Complex.I / 2, by simp⟩

/-- `Im (γ (i/2)) ≤ 1/2` for `γ ∈ Γ₀(2)`: `Im (γ (i/2)) = 2 / (c² + 4d²)` and `c² + 4d² ≥ 4`
since `c` is even and `(c, d) ≠ 0`. -/
lemma im_smul_halfI_le (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 2) : (γ • halfI).im ≤ 1 / 2 := by
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
  push_cast at hm
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rwa [det_fin_two] at this
  have hcd : (4 : ℤ) ≤ γ 1 0 ^ 2 + 4 * γ 1 1 ^ 2 := by
    rcases eq_or_ne m 0 with h0 | h0
    · have hd : γ 1 1 ≠ 0 := by
        rintro hd
        rw [hm, h0, hd] at hdet
        simp at hdet
      have := lt_of_le_of_ne (sq_nonneg (γ 1 1)) (Ne.symm (pow_ne_zero 2 hd))
      nlinarith [sq_nonneg (γ 1 0)]
    · have := lt_of_le_of_ne (sq_nonneg m) (Ne.symm (pow_ne_zero 2 h0))
      rw [hm]
      nlinarith [sq_nonneg (γ 1 1)]
  have hn : Complex.normSq (((γ 1 0 : ℤ) : ℂ) * (halfI : ℂ) + ((γ 1 1 : ℤ) : ℂ)) =
      ((γ 1 0 ^ 2 + 4 * γ 1 1 ^ 2 : ℤ) : ℝ) / 4 := by
    simp [Complex.normSq_apply, halfI]
    ring
  have hcd' : (4 : ℝ) ≤ ((γ 1 0 ^ 2 + 4 * γ 1 1 ^ 2 : ℤ) : ℝ) := by exact_mod_cast hcd
  have him : halfI.im = 1 / 2 := by simp [halfI, UpperHalfPlane.im]
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply, hn, him,
    div_le_iff₀ (by linarith)]
  linarith

/-- The entries of `α = (n 0; 0 1)`. -/
lemma degeneracyMatrix_apply (n : ℕ) [NeZero n] (i j : Fin 2) :
    (degeneracyMatrix n : Matrix (Fin 2) (Fin 2) ℝ) i j = !![(n : ℝ), 0; 0, 1] i j := by
  fin_cases i <;> fin_cases j <;> simp [degeneracyMatrix, degeneracyMatrixRat]

/-- `det α = n`. -/
lemma degeneracyMatrix_det (n : ℕ) [NeZero n] : (degeneracyMatrix n).det.val = n := by
  rw [GeneralLinearGroup.val_det_apply, det_fin_two]
  simp [degeneracyMatrix_apply]

/-- `α = (1 0; 0 1)` for `n = 1`, in `GL(2, ℝ)`. -/
lemma degeneracyMatrix_one : degeneracyMatrix 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [degeneracyMatrix_apply]

/-- `α = (1 0; 0 1)` for `n = 1`, in `GL(2, ℚ)`. -/
lemma degeneracyMatrixRat_one : degeneracyMatrixRat 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [degeneracyMatrixRat]

/-- The element `(2 1; 5 3)` of `SL(2, ℤ)`. -/
def gammaFive : SL(2, ℤ) := ⟨!![2, 1; 5, 3], by norm_num [det_fin_two_of]⟩

/-- `(2 1; 5 3) ∈ Γ₀(5) \ Γ₁(5)` identifies `z` with `(2z + 1)/(5z + 3)` in `Y₀(5)`.
Catalogue: nt-def-modular-curve-y0-n. -/
theorem Y0_five_mk_gammaFive_smul (z : ℍ) :
    (Quotient.mk _ (gammaFive • z) : Y0 5) = Quotient.mk _ z :=
  Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr
    ⟨⟨gammaFive, Gamma0_mem.mpr (by simp [gammaFive]; decide)⟩, rfl⟩))

/-- `2i` and `i/2 = S(2i)` are distinct points of `Y₀(2)`, although they are `SL(2, ℤ)`-equivalent.
Catalogue: nt-def-modular-curve-y0-n. -/
theorem Y0_two_twoI_ne_halfI : (Quotient.mk _ twoI : Y0 2) ≠ Quotient.mk _ halfI := by
  intro h
  obtain ⟨⟨γ, hγ⟩, hγ'⟩ :=
    MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h))
  have h1 := im_smul_halfI_le γ hγ
  have h2 : (γ • halfI).im = 2 := by
    rw [show γ • halfI = twoI from hγ']
    simp [twoI, UpperHalfPlane.im]
  linarith

/-- Level one: `Γ₀(1) = SL(2, ℤ)` contains `S = (0 -1; 1 0)`, so `z` and `S z = -1/z` are the same
point of `Y₀(1)`.
Catalogue: nt-def-modular-curve-y0-n. -/
theorem Y0_one_mk_S_smul (z : ℍ) :
    (Quotient.mk _ (ModularGroup.S • z) : Y0 1) = Quotient.mk _ z :=
  Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr
    ⟨⟨ModularGroup.S, Gamma0_mem.mpr (Subsingleton.elim _ _)⟩, rfl⟩))

/-- `α = (n 0; 0 1)` acts on `ℍ` by `τ ↦ nτ`.
Catalogue: nt-con-degeneracy-maps-on-modular-curves. -/
theorem degeneracyMatrix_smul_coe (n : ℕ) [NeZero n] (τ : ℍ) :
    ((degeneracyMatrix n • τ : ℍ) : ℂ) = n * τ := by
  have hpos : 0 < (degeneracyMatrix n).det.val := by
    rw [degeneracyMatrix_det]; exact_mod_cast NeZero.pos n
  rw [UpperHalfPlane.coe_smul_of_det_pos hpos, UpperHalfPlane.num, UpperHalfPlane.denom]
  simp [degeneracyMatrix_apply]

/-- `π₂ : Y₀(2) → Y₀(1)` sends `i` to `2i ≠ i`: it is not the forgetful map `π₁`.
Catalogue: nt-con-degeneracy-maps-on-modular-curves. -/
theorem Y0_degeneracy₂_I_ne :
    Y0.degeneracy₂ 2 1 (Quotient.mk _ UpperHalfPlane.I) ≠
      (Quotient.mk _ UpperHalfPlane.I : Y0 1) := by
  intro h
  obtain ⟨⟨γ, _⟩, hγ⟩ :=
    MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h))
  have h1 := im_smul_I_le_one γ
  have h2 : (γ • UpperHalfPlane.I).im = 2 := by
    rw [show γ • UpperHalfPlane.I = degeneracyMatrix 2 • UpperHalfPlane.I from hγ,
      UpperHalfPlane.im, degeneracyMatrix_smul_coe]
    simp
  linarith

/-- `π₁ : X₀(2) → X₀(1)` separates the point `i` from the cusp `∞`.
Catalogue: nt-con-degeneracy-maps-on-modular-curves. -/
theorem X0_degeneracy₁_I_ne_infty :
    X0.degeneracy₁ 2 1 (Quotient.mk _ (ofUpperHalfPlane UpperHalfPlane.I)) ≠
      X0.degeneracy₁ 2 1 (Quotient.mk _ (cusp ∞)) := by
  intro h
  change (Quotient.mk _ (ofUpperHalfPlane UpperHalfPlane.I) : X0 1) = Quotient.mk _ (cusp ∞) at h
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h))
  exact Sum.inr_ne_inl hg

/-- The image of `Y₀(N)` in `X₀(N)` contains no cusp.
Catalogue: nt-con-degeneracy-maps-on-modular-curves. -/
theorem Y0_toX0_not_mem_cusps (N : ℕ) (y : Y0 N) : Y0.toX0 N y ∉ cusps N := by
  obtain ⟨τ, rfl⟩ := Quotient.mk_surjective y
  rintro ⟨α, hα⟩
  change (Quotient.mk _ (cusp α) : X0 N) = Quotient.mk _ (ofUpperHalfPlane τ) at hα
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact hα))
  exact Sum.inl_ne_inr hg

/-- `π₁` on `Y₀` is the restriction of `π₁` on `X₀`: `ι ∘ π₁ = π₁ ∘ ι`.
Catalogue: nt-con-degeneracy-maps-on-modular-curves. -/
theorem Y0_toX0_degeneracy₁ (n N : ℕ) (y : Y0 (n * N)) :
    Y0.toX0 N (Y0.degeneracy₁ n N y) = X0.degeneracy₁ n N (Y0.toX0 (n * N) y) := by
  obtain ⟨τ, rfl⟩ := Quotient.mk_surjective y
  rfl

/-- `π₁, π₂ : Y₀(2) → Y₀(1)` differ at `i` (`π₁ i = i`, `π₂ i = 2i`).
Catalogue: nt-con-degeneracy-maps-on-modular-curves. -/
theorem Y0_degeneracy₂_ne_degeneracy₁ :
    Y0.degeneracy₂ 2 1 (Quotient.mk _ UpperHalfPlane.I) ≠
      Y0.degeneracy₁ 2 1 (Quotient.mk _ UpperHalfPlane.I) :=
  Y0_degeneracy₂_I_ne

/-- `π₂ : X₀(nN) → X₀(N)` is `τ ↦ nτ` on `ℍ`.
Catalogue: nt-con-degeneracy-maps-on-modular-curves. -/
theorem X0_degeneracy₂_mk_upperHalfPlane (n N : ℕ) [NeZero n] (τ : ℍ) :
    X0.degeneracy₂ n N (Quotient.mk _ (ofUpperHalfPlane τ)) =
      Quotient.mk _ (ofUpperHalfPlane (degeneracyMatrix n • τ)) :=
  rfl

/-- `π₂ : X₀(nN) → X₀(N)` is `α ↦ nα` on the cusps.
Catalogue: nt-con-degeneracy-maps-on-modular-curves. -/
theorem X0_degeneracy₂_mk_cusp (n N : ℕ) [NeZero n] (α : OnePoint ℚ) :
    X0.degeneracy₂ n N (Quotient.mk _ (cusp α)) =
      Quotient.mk _ (cusp (degeneracyMatrixRat n • α)) :=
  rfl

/-- For `n = 1`, `π₂ = π₁ : X₀(N) → X₀(N)` (both the identity).
Catalogue: nt-con-degeneracy-maps-on-modular-curves. -/
theorem X0_degeneracy₂_one (N : ℕ) : X0.degeneracy₂ 1 N = X0.degeneracy₁ 1 N := by
  funext x
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective x
  rcases x with τ | α
  · rw [X0_degeneracy₂_mk_upperHalfPlane, degeneracyMatrix_one, one_smul]
    rfl
  · rw [X0_degeneracy₂_mk_cusp, degeneracyMatrixRat_one, one_smul]
    rfl

/-- `π₂ : X₀(2) → X₀(1)` is not `π₁`: it moves `i` to `2i`.
Catalogue: nt-con-degeneracy-maps-on-modular-curves. -/
theorem X0_degeneracy₂_ne : X0.degeneracy₂ 2 1 ≠ X0.degeneracy₁ 2 1 := by
  intro h
  have h' := congrFun h (Quotient.mk _ (ofUpperHalfPlane UpperHalfPlane.I))
  rw [X0_degeneracy₂_mk_upperHalfPlane] at h'
  obtain ⟨⟨γ, _⟩, hγ⟩ :=
    MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h'))
  have hγ' : γ • UpperHalfPlane.I = degeneracyMatrix 2 • UpperHalfPlane.I :=
    Sum.inl_injective hγ
  have h1 := im_smul_I_le_one γ
  have h2 : (γ • UpperHalfPlane.I).im = 2 := by
    rw [hγ', UpperHalfPlane.im, degeneracyMatrix_smul_coe]
    simp
  linarith

/-- A constant map `X₀(N) → X₀(N)` induces `0` on `H₁`: it factors through a point, whose `H₁`
vanishes (this fails for `H₀`).
Catalogue: nt-def-first-singular-homology-group. -/
theorem H1_map_const (N : ℕ) (x : X0 N) : H1.map (ContinuousMap.const (X0 N) x) = 0 := by
  have hz := AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat.{0} ℤ) 1 (ModuleCat.of ℤ ℤ) (TopCat.of PUnit.{1}) one_ne_zero
  have : TopCat.ofHom (ContinuousMap.const (X0 N) x) =
      TopCat.ofHom (⟨fun _ => PUnit.unit, continuous_const⟩ : C(X0 N, PUnit.{1})) ≫
        TopCat.ofHom (⟨fun _ => x, continuous_const⟩ : C(PUnit.{1}, X0 N)) := by
    ext; rfl
  unfold H1.map
  rw [this, Functor.map_comp]
  exact (congrArg (· ≫ _) (hz.eq_of_tgt _ 0)).trans zero_comp

/-- The identity of `X₀(N)` induces the identity of `H₁(X₀(N), ℤ)`.
Catalogue: nt-def-first-singular-homology-group. -/
theorem H1_map_id (N : ℕ) : H1.map (ContinuousMap.id (X0 N)) = 𝟙 (H1 N) := by
  unfold H1.map H1
  exact CategoryTheory.Functor.map_id _ _

/-- `H₁(X₀(N), X₀(N); ℤ) = 0`: relative homology kills the chains of the subspace.
Catalogue: nt-def-relative-homology-group. -/
theorem relativeH1_univ_isZero (N : ℕ) : IsZero (relativeH1 N Set.univ) := by
  have : IsIso (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
      TopCat.of (Set.univ : Set (X0 N)) ⟶ TopCat.of (X0 N)) :=
    ⟨⟨TopCat.ofHom ⟨fun x => ⟨x, Set.mem_univ x⟩, continuous_id.subtype_mk fun x => Set.mem_univ x⟩,
      by ext; rfl, by ext; rfl⟩⟩
  have hc := isZero_cokernel_of_epi (((AlgebraicTopology.singularChainComplexFunctor
    (ModuleCat.{0} ℤ)).obj (.of ℤ ℤ)).map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
      TopCat.of (Set.univ : Set (X0 N)) ⟶ TopCat.of (X0 N)))
  exact (HomologicalComplex.ExactAt.of_isZero
    (Functor.map_isZero (HomologicalComplex.eval _ _ 1) hc)).isZero_homology

/-- `H₁(X₀(N), ∅; ℤ) = H₁(X₀(N), ℤ)`: there are no singular simplices in `∅`, so `C_•(∅) = 0` and
the map `H₁(X₀(N)) → H₁(X₀(N), ∅)` is an isomorphism.
Catalogue: nt-def-relative-homology-group. -/
theorem relativeH1_empty_isIso (N : ℕ) :
    IsIso (HomologicalComplex.homologyMap (cokernel.π
      (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (.of ℤ ℤ)).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
          TopCat.of (∅ : Set (X0 N)) ⟶ TopCat.of (X0 N)))) 1 : H1 N ⟶ relativeH1 N ∅) := by
  have hz : IsZero ((TopCat.toSSet.obj (TopCat.of (∅ : Set (X0 N)))).chainComplex
      (ModuleCat.of ℤ ℤ)) := by
    rw [IsZero.iff_id_eq_zero]
    ext i : 1
    have : IsEmpty ((TopCat.toSSet.obj (TopCat.of (∅ : Set (X0 N)))) _⦋i⦌) :=
      ⟨fun σ => ((TopCat.toSSetObjEquiv _ _ σ)
        ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩).2⟩
    exact SSet.chainComplex_hom_ext fun x => isEmptyElim x
  have key : ∀ {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : C ⟶ D), f = 0 →
      IsIso (HomologicalComplex.homologyMap (cokernel.π f) 1) := by
    rintro C D _ rfl
    exact Functor.map_isIso (HomologicalComplex.homologyFunctor _ _ 1) (cokernel.π (0 : C ⟶ D))
  exact key _ (hz.eq_of_src _ _)

/-- The point `i` of `X₀(N)` is not a cusp.
Catalogue: nt-def-relative-homology-group. -/
theorem I_not_mem_cusps (N : ℕ) :
    (Quotient.mk _ (ofUpperHalfPlane UpperHalfPlane.I) : X0 N) ∉ cusps N := by
  rintro ⟨α, hα⟩
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact hα))
  exact Sum.inl_ne_inr hg

/-- The cusp `∞` of `X₀(N)` is a cusp.
Catalogue: nt-def-relative-homology-group. -/
theorem infty_mem_cusps (N : ℕ) : (Quotient.mk _ (cusp ∞) : X0 N) ∈ cusps N :=
  ⟨∞, rfl⟩

/-- For `n = 1` (`π₂ = π₁ = id`, degree 1) the Hecke operator `T₁` is the identity of `H₁`.
Catalogue: nt-con-hecke-action-on-homology-of-a-modular-curve. -/
theorem HeckeHomologyData.heckeOperator_one (d : HeckeHomologyData 1 1) :
    d.heckeOperator = 𝟙 (H1 1) := by
  have hπ : (⟨X0.degeneracy₂ 1 1, d.continuous_degeneracy₂⟩ : C(X0 (1 * 1), X0 1)) =
      X0.degeneracy₁ 1 1 := by
    ext x
    exact congrFun (X0_degeneracy₂_one 1) x
  unfold HeckeHomologyData.heckeOperator
  rw [← hπ, d.transfer_comp]
  simp [Subgroup.relIndex_self]

/-- The transfer law pins `Tₙ`: any two Hecke data for `(N, n)` give the same `Tₙ` on `H₁(X₀(N))`,
given that the classes `[γ]`, `γ ∈ Γ₀(N)`, span `H₁(X₀(N), ℤ)` (`Γ₀(N)` maps onto `π₁(X₀(N))`).
Catalogue: nt-con-hecke-action-on-homology-of-a-modular-curve. -/
theorem HeckeHomologyData.heckeOperator_eq_of_span {N n : ℕ} [NeZero N] [NeZero n]
    (hspan : Submodule.span ℤ (Set.range (H1.ofGamma0 N)) = ⊤) (d₁ d₂ : HeckeHomologyData N n) :
    d₁.heckeOperator = d₂.heckeOperator := by
  have key : d₁.transfer = d₂.transfer := by
    ext1
    refine LinearMap.ext_on_range hspan fun g => ?_
    let H : Subgroup (Gamma0 N) := (toConjAct (degeneracyMatrixRat n) •
      (Gamma0 (n * N)).map (SpecialLinearGroup.mapGL ℚ)).comap
        ((SpecialLinearGroup.mapGL ℚ).comp (Gamma0 N).subtype)
    let t : Gamma0 N ⧸ H → Gamma0 N := fun q =>
      @ite _ (q = ((1 : Gamma0 N) : Gamma0 N ⧸ H)) (Classical.propDecidable _) 1 q.out
    have ht : ∀ q, ((t q : Gamma0 N) : Gamma0 N ⧸ H) = q := fun q => by
      simp only [t]
      split_ifs with h
      · exact h.symm
      · exact QuotientGroup.out_eq' q
    have hk : ∀ q, ∃ k : Gamma0 (n * N), SpecialLinearGroup.mapGL ℚ (k : SL(2, ℤ)) =
        (degeneracyMatrixRat n)⁻¹ * SpecialLinearGroup.mapGL ℚ
          (((t q)⁻¹ * g * t (g⁻¹ • q) : Gamma0 N) : SL(2, ℤ)) * degeneracyMatrixRat n := by
      intro q
      have hmem : (t q)⁻¹ * g * t (g⁻¹ • q) ∈ H := by
        rw [mul_assoc]
        refine QuotientGroup.eq.mp ?_
        rw [ht, show ((g * t (g⁻¹ • q) : Gamma0 N) : Gamma0 N ⧸ H) =
          g • ((t (g⁻¹ • q) : Gamma0 N) : Gamma0 N ⧸ H) from rfl, ht, smul_inv_smul]
      obtain ⟨k, hk, hk'⟩ := Subgroup.mem_map.mp
        (Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp (Subgroup.mem_comap.mp hmem))
      refine ⟨⟨k, hk⟩, ?_⟩
      rw [hk', ConjAct.smul_def, map_inv, ConjAct.ofConjAct_toConjAct, inv_inv]
      rfl
    choose k hk using hk
    exact (d₁.transfer_ofGamma0 g k hk).trans (d₂.transfer_ofGamma0 g k hk).symm
  unfold HeckeHomologyData.heckeOperator
  rw [key]

/-- Degenerate Hecke data at `N = n = 1`: `π₂ = π₁ = id` on `X₀(1)`, `π₂^* = id`, degree `1`.
It only shows the fields are jointly satisfiable; `T₁` is the identity.
Catalogue: nt-con-hecke-action-on-homology-of-a-modular-curve. -/
def heckeHomologyDataOne : HeckeHomologyData 1 1 where
  continuous_degeneracy₂ := by
    rw [X0_degeneracy₂_one]
    exact (X0.degeneracy₁ 1 1).continuous
  transfer := 𝟙 _
  transfer_comp := by
    have hπ : (⟨X0.degeneracy₂ 1 1, by
        rw [X0_degeneracy₂_one]; exact (X0.degeneracy₁ 1 1).continuous⟩ :
          C(X0 (1 * 1), X0 1)) = ContinuousMap.id (X0 1) := by
      ext x
      rw [ContinuousMap.coe_mk, X0_degeneracy₂_one]
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective x
      rfl
    rw [Category.id_comp, hπ, H1_map_id]
    simp [Subgroup.relIndex_self]
  transfer_ofGamma0 := by
    intro H t g k hk
    have hmem : ∀ h : Gamma0 1, h ∈ H := fun h => by
      refine Subgroup.mem_comap.mpr (Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr
        (Subgroup.mem_map.mpr ⟨h, h.2, ?_⟩))
      rw [degeneracyMatrixRat_one, ConjAct.smul_def, map_inv, ConjAct.ofConjAct_toConjAct]
      simp
    have hq : ∀ q : Gamma0 1 ⧸ H, q = ((1 : Gamma0 1) : Gamma0 1 ⧸ H) := fun q => by
      induction q using QuotientGroup.induction_on with
      | H a => exact QuotientGroup.eq.mpr (hmem _)
    have ht : ∀ q, t q = 1 := fun q => if_pos (hq q)
    have hkg : ((k ((1 : Gamma0 1) : Gamma0 1 ⧸ H) : Gamma0 (1 * 1)) : SL(2, ℤ)) = g := by
      apply SpecialLinearGroup.mapGL_injective (S := ℚ)
      rw [hk, ht, ht, degeneracyMatrixRat_one]
      simp
    rw [finsum_eq_single _ ((1 : Gamma0 1) : Gamma0 1 ⧸ H) fun q hq' => absurd (hq q) hq']
    change H1.ofGamma0 1 g = H1.ofGamma0 1 (k ((1 : Gamma0 1) : Gamma0 1 ⧸ H))
    congr 1
    exact Subtype.ext hkg.symm

/-- The pull-back along `τ ↦ nτ` is `f(z) dz ↦ n f(nz) dz`.
Catalogue: nt-def-hecke-operator-8. -/
theorem degeneracyPullback_apply (n : ℕ) [NeZero n] {N : ℕ} (f : CuspForm (Gamma0 N) 2)
    (τ : ℍ) : CuspForm.degeneracyPullback n f τ = n * f (degeneracyMatrix n • τ) := by
  have hpos : 0 < (degeneracyMatrix n).det.val := by
    rw [degeneracyMatrix_det]; exact_mod_cast NeZero.pos n
  have hpos' : 0 < (degeneracyMatrix n : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rwa [GeneralLinearGroup.val_det_apply] at hpos
  change (⇑f ∣[(2 : ℤ)] degeneracyMatrix n) τ = _
  rw [ModularForm.slash_apply, degeneracyMatrix_det]
  simp [UpperHalfPlane.σ, hpos', UpperHalfPlane.denom, degeneracyMatrix_apply]
  ring

/-- `α⁻¹ Γ₀(N) α` and `Γ₀(N)` are commensurable, as in the body of `CuspForm.heckeOperator`. -/
instance isFiniteRelIndex_conj_degeneracyMatrix (n N : ℕ) [NeZero n] [NeZero N] :
    (toConjAct (degeneracyMatrix n)⁻¹ • (Gamma0 N : Subgroup (GL (Fin 2) ℝ))).IsFiniteRelIndex
      (Gamma0 N) := by
  have h := Subgroup.IsArithmetic.conj (Gamma0 N : Subgroup (GL (Fin 2) ℝ))
    (degeneracyMatrixRat n)⁻¹
  rw [map_inv] at h
  exact ⟨(h.is_commensurable.trans (Subgroup.IsArithmetic.is_commensurable
    (𝒢 := (Gamma0 N : Subgroup (GL (Fin 2) ℝ)))).symm).1⟩

/-- The coset formula `Tₙ f = Σ_{q ∈ Γ₀(N) / (Γ₀(N) ∩ α⁻¹Γ₀(N)α)} (n f(nz)) ∣[2] q⁻¹`: the
push-forward along `π₁` of the pull-back `n f(nz) dz` (fails for `Tₙ = id`).
Catalogue: nt-def-hecke-operator-8. -/
theorem heckeOperator_coe (n : ℕ) [NeZero n] {N : ℕ} [NeZero N] (hn : n.Coprime N)
    (f : CuspForm (Gamma0 N) 2) :
    ⇑(CuspForm.heckeOperator n hn f) = ∑ᶠ q : (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) ⧸
      (toConjAct (degeneracyMatrix n)⁻¹ • (Gamma0 N : Subgroup (GL (Fin 2) ℝ))).subgroupOf
        (Gamma0 N : Subgroup (GL (Fin 2) ℝ)),
      (fun τ => (n : ℂ) * f (degeneracyMatrix n • τ)) ∣[(2 : ℤ)] ((q.out : GL (Fin 2) ℝ)⁻¹) := by
  have hp : (fun τ => (n : ℂ) * f (degeneracyMatrix n • τ)) = ⇑(CuspForm.degeneracyPullback n f) :=
    funext fun τ => (degeneracyPullback_apply n f τ).symm
  rw [hp]
  change ⇑(CuspForm.trace (Gamma0 N : Subgroup (GL (Fin 2) ℝ))
    (CuspForm.degeneracyPullback n f)) = _
  rw [CuspForm.coe_trace, ← @finsum_eq_sum_of_fintype _ _ _ (Fintype.ofFinite _)]
  refine finsum_congr fun q => ?_
  conv_lhs => rw [← QuotientGroup.out_eq' q]
  rfl

/-- `Tₙ` is additive: `Tₙ (f + g) = Tₙ f + Tₙ g`.
Catalogue: nt-def-hecke-operator-8. -/
theorem heckeOperator_add (n : ℕ) [NeZero n] {N : ℕ} [NeZero N] (hn : n.Coprime N)
    (f g : CuspForm (Gamma0 N) 2) :
    CuspForm.heckeOperator n hn (f + g) =
      CuspForm.heckeOperator n hn f + CuspForm.heckeOperator n hn g := by
  apply DFunLike.coe_injective
  rw [FunLike.coe_add, heckeOperator_coe, heckeOperator_coe, heckeOperator_coe,
    ← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
  refine finsum_congr fun q => ?_
  rw [← SlashAction.add_slash]
  congr 1
  funext τ
  simp [mul_add]

/-- `T₁ = id`: for `n = 1`, `α = 1` and `Γ₀(N) / (Γ₀(N) ∩ α⁻¹Γ₀(N)α)` is a single coset.
Catalogue: nt-def-hecke-operator-8. -/
theorem heckeOperator_one {N : ℕ} [NeZero N] (f : CuspForm (Gamma0 N) 2) :
    CuspForm.heckeOperator 1 (Nat.coprime_one_left N) f = f := by
  let ℋ : Subgroup (GL (Fin 2) ℝ) := Gamma0 N
  let 𝒢 := toConjAct (degeneracyMatrix 1)⁻¹ • ℋ
  have : Subsingleton (ℋ ⧸ 𝒢.subgroupOf ℋ) := ⟨fun a b => by
    induction a using QuotientGroup.induction_on with | H a =>
    induction b using QuotientGroup.induction_on with | H b =>
    refine QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr ?_)
    simp only [𝒢, degeneracyMatrix_one, inv_one, map_one, one_smul]
    exact ℋ.mul_mem (ℋ.inv_mem a.2) b.2⟩
  ext τ
  change (CuspForm.trace ℋ (CuspForm.degeneracyPullback 1 f)) τ = f τ
  let := Fintype.ofFinite (ℋ ⧸ 𝒢.subgroupOf ℋ)
  rw [CuspForm.coe_trace, Finset.sum_apply,
    Fintype.sum_subsingleton _ (((1 : ℋ) : ℋ ⧸ 𝒢.subgroupOf ℋ))]
  change (⇑(CuspForm.degeneracyPullback 1 f) ∣[(2 : ℤ)] ((1 : ℋ) : GL (Fin 2) ℝ)⁻¹) τ = f τ
  rw [OneMemClass.coe_one, inv_one, SlashAction.slash_one, degeneracyPullback_apply,
    degeneracyMatrix_one, one_smul, Nat.cast_one, one_mul]

/-- `2πi ∫_z^w dτ = 2πi (w - z)`: the normalisation `2πi` and the orientation from `z` to `w`.
Catalogue: nt-def-period-pairing-3. -/
theorem periodIntegral_one (z w : ℍ) :
    UpperHalfPlane.periodIntegral (fun _ => 1) z w = 2 * Real.pi * Complex.I * (w - z) := by
  simp [UpperHalfPlane.periodIntegral]

/-- `⟨f, 1⟩ = 0`: the identity gives the constant path.
Catalogue: nt-def-period-pairing-3. -/
theorem periodPairing_one {N : ℕ} (f : CuspForm (Gamma0 N) 2) : f.periodPairing 1 = 0 := by
  simp [CuspForm.periodPairing, UpperHalfPlane.periodIntegral]

/-- `⟨f, γ⟩ = -2πi ∫_{γ i}^{i} f(z) dz`: the pairing integrates from `i` to `γ i`.
Catalogue: nt-def-period-pairing-3. -/
theorem periodPairing_eq_neg {N : ℕ} (f : CuspForm (Gamma0 N) 2) (γ : Gamma0 N) :
    f.periodPairing γ = -UpperHalfPlane.periodIntegral f ((γ : SL(2, ℤ)) • UpperHalfPlane.I)
      UpperHalfPlane.I := by
  simp only [CuspForm.periodPairing, UpperHalfPlane.periodIntegral]
  set z : ℂ := (UpperHalfPlane.I : ℂ)
  set w : ℂ := (((γ : SL(2, ℤ)) • UpperHalfPlane.I : ℍ) : ℂ)
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun t : ℝ => f (UpperHalfPlane.ofComplex (w + t * (z - w))) * (z - w)) (1 : ℝ)
  simp only [sub_zero, sub_self] at h
  rw [← h, ← mul_neg, ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [show w + ((1 - t : ℝ) : ℂ) * (z - w) = z + (t : ℂ) * (w - z) by push_cast; ring]
  ring

/-- `[γ]` is the class of any singular 1-simplex of `X₀(N)` whose path is the image of the segment
from `i` to `γ i`.
Catalogue: nt-def-period-pairing-3. -/
theorem H1_ofGamma0_eq (N : ℕ) (γ : Gamma0 N) (σ : (TopCat.toSSet.obj (TopCat.of (X0 N))) _⦋1⦌)
    (hσ : ∀ (t : stdSimplex ℝ (Fin 2)) (τ : ℍ), (τ : ℂ) = (UpperHalfPlane.I : ℂ) +
      (t 1 : ℝ) * ((((γ : SL(2, ℤ)) • UpperHalfPlane.I : ℍ) : ℂ) - UpperHalfPlane.I) →
        TopCat.toSSetObjEquiv _ _ σ t = Quotient.mk _ (ofUpperHalfPlane τ))
    (hc : ((forget₂ (ModuleCat.{0} ℤ) Ab).map
      (((TopCat.toSSet.obj (TopCat.of (X0 N))).chainComplex (ModuleCat.of ℤ ℤ)).d 1 0))
        ((forget₂ (ModuleCat.{0} ℤ) Ab).map
          ((TopCat.toSSet.obj (TopCat.of (X0 N))).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ)
            (1 : ℤ)) = 0) :
    H1.ofGamma0 N γ = (forget₂ (ModuleCat.{0} ℤ) Ab).map
      (((TopCat.toSSet.obj (TopCat.of (X0 N))).chainComplex (ModuleCat.of ℤ ℤ)).homologyπ 1)
      (((TopCat.toSSet.obj (TopCat.of (X0 N))).chainComplex (ModuleCat.of ℤ ℤ)).cyclesMk
        ((forget₂ (ModuleCat.{0} ℤ) Ab).map
          ((TopCat.toSSet.obj (TopCat.of (X0 N))).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ)
            (1 : ℤ)) 0 (by simp) hc) := by
  unfold H1.ofGamma0
  dsimp only
  congr 4
  refine congrArg (fun s => (forget₂ (ModuleCat.{0} ℤ) Ab).map
    ((TopCat.toSSet.obj (TopCat.of (X0 N))).ιChainComplex (R := ModuleCat.of ℤ ℤ) s)) ?_
  apply (TopCat.toSSetObjEquiv _ _).injective
  ext t
  simp only [Equiv.apply_symm_apply, ContinuousMap.coe_mk]
  refine (hσ t _ ?_).symm
  rfl

/-- `[1] = 0`: the identity gives a constant loop, the boundary of a constant 2-simplex.
Catalogue: nt-def-period-pairing-3. -/
theorem H1_ofGamma0_one (N : ℕ) : H1.ofGamma0 N 1 = 0 := by
  set X := TopCat.toSSet.obj (TopCat.of (X0 N))
  set K := X.chainComplex (ModuleCat.of ℤ ℤ)
  let c : ∀ k : ℕ, X _⦋k⦌ := fun k => (TopCat.toSSetObjEquiv _ _).symm
    (ContinuousMap.const _ (Quotient.mk _ (ofUpperHalfPlane UpperHalfPlane.I)))
  have hδ : ∀ i : Fin 3, X.δ i (c 2) = c 1 := fun i => by
    apply (TopCat.toSSetObjEquiv _ _).injective
    ext p
    rfl
  have hd : (forget₂ (ModuleCat.{0} ℤ) Ab).map (X.ιChainComplex (R := ModuleCat.of ℤ ℤ) (c 1))
      (1 : ℤ) = (forget₂ (ModuleCat.{0} ℤ) Ab).map (K.d 2 1)
        ((forget₂ (ModuleCat.{0} ℤ) Ab).map (X.ιChainComplex (R := ModuleCat.of ℤ ℤ) (c 2))
          (1 : ℤ)) := by
    rw [← ConcreteCategory.forget₂_comp_apply]
    change _ = (forget₂ (ModuleCat.{0} ℤ) Ab).map (X.ιChainComplex (c 2) ≫ K.d (1 + 1) 1) _
    rw [SSet.ιChainComplex_d]
    simp [Fin.sum_univ_three, hδ]
  have hc : (forget₂ (ModuleCat.{0} ℤ) Ab).map (K.d 1 0)
      ((forget₂ (ModuleCat.{0} ℤ) Ab).map (X.ιChainComplex (R := ModuleCat.of ℤ ℤ) (c 1))
        (1 : ℤ)) = 0 := by
    rw [hd, ← ConcreteCategory.forget₂_comp_apply, HomologicalComplex.d_comp_d, Functor.map_zero]
    rfl
  rw [H1_ofGamma0_eq N 1 (c 1) (fun t τ hτ => by
    simp only [c, Equiv.apply_symm_apply, ContinuousMap.const_apply]
    refine congrArg (fun z => Quotient.mk _ (ofUpperHalfPlane z)) ?_
    ext
    rw [hτ]
    simp) hc]
  have hcyc : K.cyclesMk ((forget₂ (ModuleCat.{0} ℤ) Ab).map
        (X.ιChainComplex (R := ModuleCat.of ℤ ℤ) (c 1)) (1 : ℤ)) 0 (by simp) hc =
      (forget₂ (ModuleCat.{0} ℤ) Ab).map (K.toCycles 2 1)
        ((forget₂ (ModuleCat.{0} ℤ) Ab).map (X.ιChainComplex (R := ModuleCat.of ℤ ℤ) (c 2))
          (1 : ℤ)) := by
    apply (Preadditive.mono_iff_injective (K.iCycles 1)).1 inferInstance
    rw [HomologicalComplex.i_cyclesMk, ← ConcreteCategory.forget₂_comp_apply,
      HomologicalComplex.toCycles_i, hd]
  rw [hcyc, ← ConcreteCategory.forget₂_comp_apply, HomologicalComplex.toCycles_comp_homologyπ,
    Functor.map_zero]
  rfl

/-- `Γ₀(nN) ≤ Γ₀(N)`. -/
lemma mem_Gamma0_of_mem_Gamma0_mul (n N : ℕ) (γ : Gamma0 (n * N)) : (γ : SL(2, ℤ)) ∈ Gamma0 N :=
  Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans ⟨n, by push_cast; ring⟩
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp γ.2))))

/-- Naturality under `π₁`: `π₁_* [γ]_{nN} = [γ]_N` for `γ ∈ Γ₀(nN) ≤ Γ₀(N)`, as `π₁` maps the
segment from `i` to `γ i` in `X₀(nN)` onto the same segment in `X₀(N)`.
Catalogue: nt-def-period-pairing-3. -/
theorem H1_map_degeneracy₁_ofGamma0 (n N : ℕ) (γ : Gamma0 (n * N)) :
    H1.map (X0.degeneracy₁ n N) (H1.ofGamma0 (n * N) γ) =
      H1.ofGamma0 N ⟨γ, mem_Gamma0_of_mem_Gamma0_mul n N γ⟩ := by
  let g := TopCat.toSSet.map (TopCat.ofHom (X0.degeneracy₁ n N))
  have hH : H1.map (X0.degeneracy₁ n N) =
      HomologicalComplex.homologyMap (SSet.chainComplexMap g (ModuleCat.of ℤ ℤ)) 1 := rfl
  rw [hH]
  unfold H1.ofGamma0
  dsimp only
  change (forget₂ (ModuleCat.{0} ℤ) Ab).map _ ((forget₂ (ModuleCat.{0} ℤ) Ab).map _ _) = _
  erw [← ConcreteCategory.forget₂_comp_apply, HomologicalComplex.homologyπ_naturality,
    ConcreteCategory.forget₂_comp_apply]
  congr 1
  apply (Preadditive.mono_iff_injective
    (((TopCat.toSSet.obj (TopCat.of (X0 N))).chainComplex (ModuleCat.of ℤ ℤ)).iCycles 1)).1
    inferInstance
  rw [← ConcreteCategory.forget₂_comp_apply, HomologicalComplex.cyclesMap_i,
    ConcreteCategory.forget₂_comp_apply, HomologicalComplex.i_cyclesMk,
    HomologicalComplex.i_cyclesMk, ← ConcreteCategory.forget₂_comp_apply,
    SSet.ι_chainComplexMap_f]
  congr 3

end ModularForms.HomologySanity
