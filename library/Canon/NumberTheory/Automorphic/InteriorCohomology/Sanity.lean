import Canon.Lemmas.ComplementaryLemmas.SplitCentre.BorelQuotient
import Canon.Lemmas.ComplementaryLemmas.SplitCentre.DiagonalReductive
import Canon.Lemmas.ComplementaryLemmas.SplitCentre.Examples
import Canon.Lemmas.ComplementaryLemmas.SplitCentre.Invariance
import Canon.LinearAlgebraicGroup.Basic.Sanity
import Canon.NumberTheory.Automorphic.InteriorCohomology

open CategoryTheory Limits Opposite TopologicalSpace NumberField IsDedekindDomain
open scoped TensorProduct

noncomputable section

namespace LinearAlgebraicGroup

variable {N : ℕ} (G : LinearAlgebraicGroup N) {L : LinearAlgebraicGroup N}
  (hL : ComplementaryLemmas.IsLeviFactor G L) (Kinf : Subgroup (L.points ℝ))
  (K : Subgroup (G.points (FiniteAdeleRing ℤ ℚ)))

/-- Rational points act trivially on `X_K`: `[γ x] = [x]` for `γ ∈ G(ℚ)`. -/
theorem locallySymmetricSpace_diagonal_mul (γ : G.points ℚ)
    (x : G.points ℝ × G.points (FiniteAdeleRing ℤ ℚ)) :
    (Quotient.mk'' (G.diagonal γ * x) : G.LocallySymmetricSpace hL Kinf K) = Quotient.mk'' x :=
  (DoubleCoset.eq _ _ _ _).2
    ⟨(G.diagonal γ)⁻¹, inv_mem (MonoidHom.mem_range.2 ⟨γ, rfl⟩), 1, one_mem _, by simp⟩

/-- The level acts trivially on `X_K`: `[x (h, k)] = [x]` for `h ∈ K'_∞`, `k ∈ K`. -/
theorem locallySymmetricSpace_mul_level (x : G.points ℝ × G.points (FiniteAdeleRing ℤ ℚ))
    (h : G.points ℝ) (hh : h ∈ G.archimedeanLevel hL Kinf) (k : G.points (FiniteAdeleRing ℤ ℚ))
    (hk : k ∈ K) :
    (Quotient.mk'' (x * (h, k)) : G.LocallySymmetricSpace hL Kinf K) = Quotient.mk'' x :=
  ((DoubleCoset.eq _ _ _ _).2 ⟨1, one_mem _, (h, k), Subgroup.mem_prod.2 ⟨hh, hk⟩, by simp⟩).symm

/-- For the trivial group (`N = 0`) the locally symmetric space is (at most) a point. -/
theorem subsingleton_locallySymmetricSpace_of_dim_zero {G L : LinearAlgebraicGroup 0}
    (hL : ComplementaryLemmas.IsLeviFactor G L) (Kinf : Subgroup (L.points ℝ))
    (K : Subgroup (G.points (FiniteAdeleRing ℤ ℚ))) :
    Subsingleton (G.LocallySymmetricSpace hL Kinf K) := by
  have hxy : ∀ x y : G.points ℝ × G.points (FiniteAdeleRing ℤ ℚ), x = y := fun x y =>
    Prod.ext (Subtype.ext (Units.ext (Matrix.ext fun i => i.elim0)))
      (Subtype.ext (Units.ext (Matrix.ext fun i => i.elim0)))
  exact ⟨fun a b => Quotient.inductionOn₂' a b fun x y => congrArg Quotient.mk'' (hxy x y)⟩

/-- Every tame level `K_pK^p` lies inside `U = G(ℚ_p)K^p`. -/
theorem le_of_mem_tameLevels (p : ℕ) [Fact p.Prime]
    (U L : Subgroup (G.points (FiniteAdeleRing ℤ ℚ))) (hL : L ∈ G.tameLevels p U) : L ≤ U := by
  obtain ⟨Kp, -, -, rfl⟩ := hL
  exact inf_le_left

/-- `SL_N` over `ℚ` as a linear algebraic group: the single equation `det (x_{ij}) - 1 = 0`, whose
solutions in `GL_N(A)` are the kernel of `det : GL_N(A) → Aˣ`. -/
def specialLinear (N : ℕ) : LinearAlgebraicGroup N where
  eqns := {(Matrix.mvPolynomialX (Fin N) (Fin N) ℚ).det - 1}
  isSubgroup A _ _ := ⟨Matrix.GeneralLinearGroup.det.ker, fun g => by
    simp only [Set.mem_singleton_iff, forall_eq]
    rw [MonoidHom.mem_ker, map_sub, map_one, AlgHom.map_det,
      Matrix.mvPolynomialX_mapMatrix_aeval, sub_eq_zero, Units.ext_iff]
    rfl⟩

/-- The `A`-points of `SL_N` are the matrices of determinant one. -/
theorem mem_points_specialLinear (N : ℕ) (A : Type) [CommRing A] [Algebra ℚ A]
    (g : GL (Fin N) A) :
    g ∈ (specialLinear N).points A ↔ (g : Matrix (Fin N) (Fin N) A).det = 1 := by
  change (∀ f ∈ (specialLinear N).eqns, _) ↔ _
  simp only [specialLinear, Set.mem_singleton_iff, forall_eq]
  rw [map_sub, map_one, AlgHom.map_det, Matrix.mvPolynomialX_mapMatrix_aeval, sub_eq_zero]

/-- The linear algebraic group `SL_{2,ℚ}` (Scholze, Def. V.2.1, takes `G` a `ℚ`-group; `SL_2` is
the smallest non-commutative semisimple one). -/
def specialLinearTwo : LinearAlgebraicGroup 2 := specialLinear 2

/-- Every prime of `ℤ` has a generator, a unit at all other primes. -/
theorem exists_rat_uniformiser (v : HeightOneSpectrum ℤ) :
    ∃ π : ℚˣ, v.valuation ℚ (π : ℚ) = WithZero.exp (-1 : ℤ) ∧
      ∀ w ≠ v, w.valuation ℚ (π : ℚ) = 1 := by
  obtain ⟨n, hn⟩ := (IsPrincipalIdealRing.principal v.asIdeal).principal
  have hn' : v.asIdeal = Ideal.span {n} := hn
  have h0 : n ≠ 0 := by
    rintro rfl
    exact v.ne_bot (hn'.trans (Ideal.span_singleton_eq_bot.2 rfl))
  refine ⟨Units.mk0 (algebraMap ℤ ℚ n) (by simpa using h0), ?_, fun w hw => ?_⟩ <;>
    rw [Units.val_mk0]
  · rw [HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_singleton h0 hn']
  · rw [HeightOneSpectrum.valuation_eq_one_iff_notMem]
    intro hm
    refine hw (HeightOneSpectrum.ext ?_)
    refine (v.isMaximal.eq_of_le w.isPrime.ne_top ?_).symm
    rw [hn', Ideal.span_singleton_le_iff_mem]
    exact hm

/-- Rational numbers have any prescribed valuations, finitely many of them not trivial. -/
theorem exists_rat_valuation_eq {f : HeightOneSpectrum ℤ → ℤ} (hf : f.support.Finite) :
    ∃ q : ℚˣ, ∀ v : HeightOneSpectrum ℤ, v.valuation ℚ (q : ℚ) = WithZero.exp (f v) := by
  classical
  choose π hπ hπ' using exists_rat_uniformiser
  refine ⟨∏ v ∈ hf.toFinset, π v ^ (-f v), fun w => ?_⟩
  rw [Units.coe_prod, map_prod, Finset.prod_eq_single w]
  · rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hπ, ← WithZero.exp_zsmul]
    simp
  · intro v _ hv
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hπ' v w hv.symm, one_zpow]
  · intro hw
    have : f w = 0 := by simpa using hw
    simp [this]

/-- The class number of `ℚ` is one: every finite idèle has the valuations of a rational
number. -/
theorem exists_rat_valuation_eq_idele (x : (FiniteAdeleRing ℤ ℚ)ˣ) :
    ∃ q : ℚˣ, ∀ v : HeightOneSpectrum ℤ,
      v.valuation ℚ (q : ℚ) = Valued.v ((x : FiniteAdeleRing ℤ ℚ) v) := by
  have h1 (v : HeightOneSpectrum ℤ) : (x : FiniteAdeleRing ℤ ℚ) v *
      ((x⁻¹ : (FiniteAdeleRing ℤ ℚ)ˣ) : FiniteAdeleRing ℤ ℚ) v = 1 :=
    congrArg (fun y : FiniteAdeleRing ℤ ℚ => y v) x.mul_inv
  have h0 (v : HeightOneSpectrum ℤ) : Valued.v ((x : FiniteAdeleRing ℤ ℚ) v) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (left_ne_zero_of_mul_eq_one (h1 v))
  have hf : (fun v : HeightOneSpectrum ℤ =>
      WithZero.log (Valued.v ((x : FiniteAdeleRing ℤ ℚ) v))).support.Finite := by
    have e1 := (x : FiniteAdeleRing ℤ ℚ).2
    have e2 := ((x⁻¹ : (FiniteAdeleRing ℤ ℚ)ˣ) : FiniteAdeleRing ℤ ℚ).2
    refine Filter.eventually_cofinite.1 ((e1.and e2).mono fun v hv => ?_)
    have a1 : Valued.v ((x : FiniteAdeleRing ℤ ℚ) v) ≤ 1 := hv.1
    have a2 : Valued.v (((x⁻¹ : (FiniteAdeleRing ℤ ℚ)ˣ) : FiniteAdeleRing ℤ ℚ) v) ≤ 1 := hv.2
    have a3 := congrArg Valued.v (h1 v)
    rw [map_mul, map_one] at a3
    have a4 : Valued.v ((x : FiniteAdeleRing ℤ ℚ) v) = 1 :=
      a1.antisymm (a3 ▸ mul_le_of_le_one_right' a2)
    change WithZero.log (Valued.v ((x : FiniteAdeleRing ℤ ℚ) v)) = 0
    rw [a4, WithZero.log_one]
  obtain ⟨q, hq⟩ := exists_rat_valuation_eq hf
  exact ⟨q, fun v => (hq v).trans (WithZero.exp_log (h0 v))⟩

/-- `GL_N` over `ℚ`, without equations. -/
def generalLinear (N : ℕ) : LinearAlgebraicGroup N where
  eqns := ∅
  isSubgroup _ _ _ := ⟨⊤, fun _ => by simp⟩

/-- `GL_N` is reductive, hence its own Levi factor. -/
theorem isLeviFactor_generalLinear (N : ℕ) :
    ComplementaryLemmas.IsLeviFactor (generalLinear N) (generalLinear N) :=
  .refl (Eq.subst (motive := IsReductive) (eq_top_iff.2 fun _ _ _ hf => hf.elim).symm
    BasicSanity.isReductive_top)

/-- `SL_N` is reductive, hence its own Levi factor. -/
theorem isLeviFactor_specialLinear (N : ℕ) :
    ComplementaryLemmas.IsLeviFactor (specialLinear N) (specialLinear N) := by
  refine .refl (Eq.subst (motive := IsReductive) (Subgroup.ext fun g => ?_)
    BasicSanity.isReductive_ker_det)
  rw [mem_points_specialLinear, MonoidHom.mem_ker, Units.ext_iff]
  rfl

/-- The split component of `GL_N` consists of the positive real scalars. -/
theorem splitComponent_generalLinear (N : ℕ) : (generalLinear N).splitComponent =
    ((Units.posSubgroup ℝ).map (Matrix.GeneralLinearGroup.scalar (Fin N))).subgroupOf
      ((generalLinear N).points ℝ) :=
  ComplementaryLemmas.SplitCentre.splitComponent_of_det fun _ _ _ hf => hf.elim

/-- Agreement: for a reductive `G` the group `K'_∞` is the one by which `G(ℝ)` is divided in the
Shimura manifold `AGS`. -/
theorem archimedeanLevel_self (h : ComplementaryLemmas.IsLeviFactor G G) (Kinf : Subgroup (G.points ℝ)) :
    G.archimedeanLevel h Kinf = G.splitComponent ⊔ Kinf :=
  Subgroup.map_id _

/-- An isomorphism of reductive groups, of matrices of any sizes, carries `K'_∞` to `K'_∞`. -/
theorem map_archimedeanLevel {M : ℕ} {H : LinearAlgebraicGroup M}
    (hG : ComplementaryLemmas.IsLeviFactor G G) (hH : ComplementaryLemmas.IsLeviFactor H H)
    (e : G.toGroupFunctor ≅ H.toGroupFunctor) (Kinf : Subgroup (G.points ℝ)) :
    (G.archimedeanLevel hG Kinf).map ((e.hom.app (.of ℚ ℝ)).hom : G.points ℝ →* H.points ℝ) =
      H.archimedeanLevel hH
        (Kinf.map ((e.hom.app (.of ℚ ℝ)).hom : G.points ℝ →* H.points ℝ)) := by
  rw [archimedeanLevel_self, archimedeanLevel_self]
  exact (Subgroup.map_sup _ _ ((e.hom.app (.of ℚ ℝ)).hom : G.points ℝ →* H.points ℝ)).trans
    (congrArg (· ⊔ _) (ComplementaryLemmas.SplitCentre.map_splitComponent_linear e))

/-- A compact group `K_∞` meets the split component in `1`, so `K'_∞` is their direct product. -/
theorem splitComponent_inf_eq_bot {Kinf : Subgroup (G.points ℝ)}
    (hK : IsCompact (Kinf : Set (G.points ℝ))) : G.splitComponent ⊓ Kinf = ⊥ :=
  ComplementaryLemmas.SplitCentre.splitComponent_inf_eq_bot hK

/-- Agreement: for a reductive `G` the space `X_K` is the Shimura manifold `Sh_K`. -/
theorem locallySymmetricSpace_self (h : ComplementaryLemmas.IsLeviFactor G G)
    (Kinf : Subgroup (G.points ℝ)) (K : Subgroup (G.points (FiniteAdeleRing ℤ ℚ))) :
    G.LocallySymmetricSpace h Kinf K = G.ShimuraManifold Kinf K := by
  rw [LocallySymmetricSpace, archimedeanLevel_self]

/-- `GL_1(A) = Aˣ`. -/
def glOne (A : Type) [CommRing A] [Algebra ℚ A] : Aˣ ≃* (generalLinear 1).points A where
  toFun u := ⟨Matrix.GeneralLinearGroup.scalar (Fin 1) u, fun f hf => hf.elim⟩
  invFun g := Matrix.GeneralLinearGroup.det g.1
  left_inv u := by simp [Matrix.GeneralLinearGroup.det_scalar]
  right_inv g := Subtype.ext <| Units.ext <| Matrix.ext fun i j => by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [Matrix.GeneralLinearGroup.scalar]
  map_mul' u v := Subtype.ext (map_mul _ u v)

/-- `GL_1(A) → GL_1(B)` is `Aˣ → Bˣ`. -/
theorem pointsMap_glOne {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (φ : A →ₐ[ℚ] B) (u : Aˣ) :
    (generalLinear 1).pointsMap φ (glOne A u) = glOne B (Units.map (φ : A →* B) u) := by
  refine Subtype.ext <| Units.ext <| Matrix.ext fun i j => ?_
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  rfl

/-- A rational number as a real one. -/
def ratReal : ℚˣ →* ℝˣ := Units.map (Algebra.ofId ℚ ℝ : ℚ →* ℝ)

/-- The finite idèle of a rational number. -/
def ratIdele : ℚˣ →* (FiniteAdeleRing ℤ ℚ)ˣ :=
  Units.map (Algebra.ofId ℚ (FiniteAdeleRing ℤ ℚ) : ℚ →* FiniteAdeleRing ℤ ℚ)

/-- The valuations of the finite idèle of a rational number. -/
theorem valuation_ratIdele (q : ℚˣ) (v : HeightOneSpectrum ℤ) :
    Valued.v ((ratIdele q : FiniteAdeleRing ℤ ℚ) v) = v.valuation ℚ (q : ℚ) :=
  v.valuedAdicCompletion_eq_valuation' (q : ℚ)

/-- The diagonal of `GL_1`. -/
theorem diagonal_glOne (q : ℚˣ) : (generalLinear 1).diagonal (glOne ℚ q) =
    (glOne ℝ (ratReal q), glOne _ (ratIdele q)) :=
  Prod.ext (pointsMap_glOne _ _) (pointsMap_glOne _ _)

/-- `K_∞ = {±1} ≤ GL_1(ℝ)`, the maximal compact subgroup. -/
def glOneSigns : Subgroup ((generalLinear 1).points ℝ) :=
  (rootsOfUnity 2 ℝ).map (glOne ℝ).toMonoidHom

/-- The units `Ẑ^×` of the integral finite adèles. -/
def zhatUnits : Subgroup (FiniteAdeleRing ℤ ℚ)ˣ where
  carrier := {x | ∀ v, Valued.v ((x : FiniteAdeleRing ℤ ℚ) v) = 1}
  one_mem' v := map_one _
  mul_mem' {x y} hx hy v := (map_mul Valued.v _ _).trans <|
    (congrArg₂ (· * ·) (hx v) (hy v)).trans (one_mul _)
  inv_mem' {x} hx v := by
    have h := congrArg (fun y : FiniteAdeleRing ℤ ℚ => Valued.v (y v)) x.inv_mul
    exact (mul_one _).symm.trans <| (congrArg _ (hx v).symm).trans <|
      (map_mul Valued.v _ _).symm.trans <| h.trans (map_one _)

/-- `K = Ẑ^× ≤ GL_1(𝔸_f)`, the maximal compact open subgroup. -/
def glOneLevel : Subgroup ((generalLinear 1).points (FiniteAdeleRing ℤ ℚ)) :=
  zhatUnits.map (glOne _).toMonoidHom

/-- `ℝ_{>0}K_∞ = GL_1(ℝ)` for `K_∞ = {±1}`. -/
theorem archimedeanLevel_glOneSigns :
    (generalLinear 1).archimedeanLevel (isLeviFactor_generalLinear 1) glOneSigns = ⊤ := by
  rw [archimedeanLevel_self, splitComponent_generalLinear]
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨u, rfl⟩ := (glOne ℝ).surjective g
  have hp {t : ℝˣ} (ht : 0 < (t : ℝ)) : glOne ℝ t ∈
      ((Units.posSubgroup ℝ).map (Matrix.GeneralLinearGroup.scalar (Fin 1))).subgroupOf
        ((generalLinear 1).points ℝ) ⊔ glOneSigns :=
    Subgroup.mem_sup_left (Subgroup.mem_subgroupOf.2 ⟨t, ht, rfl⟩)
  rcases lt_or_gt_of_ne u.ne_zero with h | h
  · have h1 : glOne ℝ (-1) ∈
        ((Units.posSubgroup ℝ).map (Matrix.GeneralLinearGroup.scalar (Fin 1))).subgroupOf
          ((generalLinear 1).points ℝ) ⊔ glOneSigns :=
      Subgroup.mem_sup_right ⟨-1, by simp, rfl⟩
    have h2 := mul_mem h1 (hp (t := -u) (by simpa using h))
    rwa [← map_mul, neg_mul_neg, one_mul] at h2
  · exact hp h

/-- For `GL_1` with `K_∞ = {±1}` and `K = Ẑ^×`, both maximal compact, `X_K` is a point: the class
number of `ℚ` is one and the positive real scalars act trivially. -/
theorem subsingleton_locallySymmetricSpace_glOne : Subsingleton
    ((generalLinear 1).LocallySymmetricSpace (isLeviFactor_generalLinear 1) glOneSigns
      glOneLevel) := by
  refine ⟨fun a b => ?_⟩
  suffices h : ∀ a : (generalLinear 1).LocallySymmetricSpace (isLeviFactor_generalLinear 1)
      glOneSigns glOneLevel, a = DoubleCoset.mk _ _ 1 from (h a).trans (h b).symm
  refine fun a => Quotient.inductionOn' a fun x => ?_
  obtain ⟨⟨y, z⟩, rfl⟩ : ∃ y : ℝˣ × (FiniteAdeleRing ℤ ℚ)ˣ, (glOne ℝ y.1, glOne _ y.2) = x :=
    ⟨((glOne ℝ).symm x.1, (glOne _).symm x.2), by simp⟩
  obtain ⟨q, hq⟩ := exists_rat_valuation_eq_idele z
  have hz : glOne _ ((ratIdele q)⁻¹ * z) ∈ glOneLevel := ⟨(ratIdele q)⁻¹ * z, fun v => ?_, rfl⟩
  · refine ((DoubleCoset.eq _ _ _ _).2 ⟨(generalLinear 1).diagonal (glOne ℚ q),
      MonoidHom.mem_range.2 ⟨_, rfl⟩, (glOne ℝ ((ratReal q)⁻¹ * y), glOne _ ((ratIdele q)⁻¹ * z)),
      Subgroup.mem_prod.2 ⟨archimedeanLevel_glOneSigns ▸ Subgroup.mem_top _, hz⟩, ?_⟩).symm
    rw [mul_one, diagonal_glOne, Prod.mk_mul_mk, ← map_mul, ← map_mul, mul_inv_cancel_left,
      mul_inv_cancel_left]
  · have e := congrArg (fun x : (FiniteAdeleRing ℤ ℚ)ˣ => Valued.v ((x : FiniteAdeleRing ℤ ℚ) v))
      (mul_inv_cancel_left (ratIdele q) z)
    have e1 := (valuation_ratIdele q v).trans (hq v)
    have e2 := (map_mul Valued.v ((ratIdele q : FiniteAdeleRing ℤ ℚ) v)
      ((((ratIdele q)⁻¹ * z : (FiniteAdeleRing ℤ ℚ)ˣ) : FiniteAdeleRing ℤ ℚ) v)).symm.trans
      (e.trans e1.symm)
    exact mul_left_cancel₀ ((valuation_ratIdele q v).trans_ne
      ((Valuation.ne_zero_iff _).2 q.ne_zero)) (e2.trans (mul_one _).symm)

/-- A rational number that is a unit at every prime is `1` or `-1`. -/
theorem abs_eq_one_of_valuation_eq_one {q : ℚˣ}
    (hq : ∀ v : HeightOneSpectrum ℤ, v.valuation ℚ (q : ℚ) = 1) : |(q : ℚ)| = 1 := by
  obtain ⟨m, hm⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := ℤ) ℚ q
    fun v => (hq v).le
  obtain ⟨n, hn⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := ℤ) ℚ (q : ℚ)⁻¹
    fun v => by rw [map_inv₀, hq v, inv_one]
  have h1 : m * n = 1 := (algebraMap ℤ ℚ).injective_int <| by
    rw [map_mul, hm, hn, map_one, mul_inv_cancel₀ q.ne_zero]
  rw [← hm, eq_intCast, ← Int.cast_abs, Int.isUnit_iff_abs_eq.1 (IsUnit.of_mul_eq_one _ h1),
    Int.cast_one]

/-- Without the positive real scalars the double quotient for `GL_1`, `K_∞ = {±1}`, `K = Ẑ^×` is
not a point: it is `ℝ_{>0}`, and the classes of `(2, 1)` and `1` differ. -/
theorem not_subsingleton_adelicQuotient_glOne :
    ¬ Subsingleton ((generalLinear 1).AdelicQuotient glOneSigns glOneLevel) := by
  intro h
  obtain ⟨_, ⟨g, rfl⟩, ⟨a, u⟩, hk, e⟩ := (DoubleCoset.eq _ _ _ _).1 (h.elim (DoubleCoset.mk _ _ 1)
    (DoubleCoset.mk _ _ (glOne ℝ (Units.mk0 2 two_ne_zero), 1)))
  obtain ⟨⟨a, ha, rfl⟩, ⟨u, hu, rfl⟩⟩ := Subgroup.mem_prod.1 hk
  obtain ⟨q, rfl⟩ := (glOne ℚ).surjective g
  rw [mul_one, diagonal_glOne] at e
  have e1 : Units.mk0 2 two_ne_zero = ratReal q * a :=
    (glOne ℝ).injective ((congrArg Prod.fst e).trans (map_mul _ _ _).symm)
  have e2 : 1 = ratIdele q * u := (glOne (FiniteAdeleRing ℤ ℚ)).injective <|
    (map_one _).trans ((congrArg Prod.snd e).trans (map_mul _ _ _).symm)
  have hq : |(q : ℚ)| = 1 := abs_eq_one_of_valuation_eq_one fun v => by
    rw [← valuation_ratIdele, ← inv_inv (ratIdele q), ← eq_inv_of_mul_eq_one_right e2.symm]
    exact zhatUnits.inv_mem hu v
  have ha1 : (a : ℝ) ^ 2 = 1 := congrArg Units.val ha
  have e3 : (2 : ℝ) = (q : ℚ) * a := congrArg Units.val e1
  have hq2 : (q : ℚ) ^ 2 = 1 := by rw [← sq_abs, hq, one_pow]
  have e4 : (2 : ℝ) ^ 2 = ((q : ℚ) ^ 2 : ℚ) * (a : ℝ) ^ 2 := by rw [e3]; push_cast; ring
  rw [ha1, hq2] at e4
  norm_num at e4

/-- The centre of `SL_N` is finite, so `K'_∞ = K_∞`. -/
theorem archimedeanLevel_specialLinear {N : ℕ} (Kinf : Subgroup ((specialLinear N).points ℝ)) :
    (specialLinear N).archimedeanLevel (isLeviFactor_specialLinear N) Kinf = Kinf := by
  rw [archimedeanLevel_self,
    ComplementaryLemmas.SplitCentre.splitComponent_specialLinear (mem_points_specialLinear N), bot_sup_eq]

section Torus

/-- The inverse of an upper triangular matrix in `SL_2`. -/
theorem inv_of_upper {A : Type} [CommRing A] {g : GL (Fin 2) A} (h0 : g.val 1 0 = 0)
    (h1 : g.val 0 0 * g.val 1 1 = 1) : g⁻¹.val = !![g.val 1 1, -g.val 0 1; 0, g.val 0 0] := by
  refine Units.inv_eq_of_mul_eq_one_left (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, h0, h1, mul_comm]

/-- The upper triangular matrices in `SL_2`, with the equations `x₁₀ = 0` and `x₀₀ x₁₁ = 1`. -/
def borelTwo : LinearAlgebraicGroup 2 where
  eqns := {.X (1, 0), .X (0, 0) * .X (1, 1) - 1}
  isSubgroup A _ _ := by
    refine ⟨{ carrier := {g | g.val 1 0 = 0 ∧ g.val 0 0 * g.val 1 1 = 1}
              one_mem' := by simp
              mul_mem' := fun {a b} ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ?_
              inv_mem' := fun {a} ⟨ha, ha'⟩ => by simp [inv_of_upper ha ha', ha', mul_comm] },
      fun g => by simp [sub_eq_zero]⟩
    simp only [Set.mem_ofPred_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
    exact ⟨by ring, by linear_combination b.val 0 0 * b.val 1 1 * ha' + hb'⟩

variable {A : Type} [CommRing A] [Algebra ℚ A]

theorem mem_points_borelTwo {g : GL (Fin 2) A} :
    g ∈ borelTwo.points A ↔ g.val 1 0 = 0 ∧ g.val 0 0 * g.val 1 1 = 1 := by
  change (∀ f ∈ borelTwo.eqns, _) ↔ _
  simp [borelTwo, sub_eq_zero]

/-- The diagonal matrices in `SL_2`, a torus isomorphic to `GL_1`. -/
def torusTwo : LinearAlgebraicGroup 2 where
  eqns := {.X (0, 1)} ∪ borelTwo.eqns
  isSubgroup A _ _ := by
    refine ⟨{ carrier := {g | g.val 0 1 = 0 ∧ g ∈ borelTwo.points A}
              one_mem' := ⟨rfl, one_mem _⟩
              mul_mem' := fun {a b} ⟨ha, ha'⟩ ⟨hb, hb'⟩ =>
                ⟨by simp [Matrix.mul_apply, ha, hb], mul_mem ha' hb'⟩
              inv_mem' := fun {a} ⟨ha, ha'⟩ => ⟨?_, inv_mem ha'⟩ }, fun g => ?_⟩
    · obtain ⟨h0, h1⟩ := mem_points_borelTwo.1 ha'
      simp [inv_of_upper h0 h1, ha]
    · rw [Set.singleton_union, Set.forall_mem_insert, MvPolynomial.aeval_X]
      rfl

theorem mem_points_torusTwo {g : GL (Fin 2) A} :
    g ∈ torusTwo.points A ↔ g.val 0 1 = 0 ∧ g.val 1 0 = 0 ∧ g.val 0 0 * g.val 1 1 = 1 := by
  rw [← mem_points_borelTwo]
  change (∀ f ∈ {.X (0, 1)} ∪ borelTwo.eqns, _) ↔ _
  rw [Set.singleton_union, Set.forall_mem_insert, MvPolynomial.aeval_X]
  rfl

/-- The matrix `diag(a, 1/a)`. -/
def torusPoint (A : Type) [CommRing A] [Algebra ℚ A] : Aˣ →* torusTwo.points A :=
  MonoidHom.mk' (fun a => ⟨⟨!![(a : A), 0; 0, (a⁻¹ : Aˣ)], !![((a⁻¹ : Aˣ) : A), 0; 0, a],
    by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩, mem_points_torusTwo.2 (by simp)⟩)
    fun a b => Subtype.ext (Units.ext (by simp [mul_comm]))

/-- The first entry of an upper triangular matrix in `SL_2`. -/
def firstEntry (A : Type) [CommRing A] [Algebra ℚ A] : borelTwo.points A →* Aˣ :=
  MonoidHom.mk' (fun g => ⟨g.1.val 0 0, g.1.val 1 1, (mem_points_borelTwo.1 g.2).2,
    by rw [mul_comm, (mem_points_borelTwo.1 g.2).2]⟩)
    fun g h => Units.ext (by
      simp [Matrix.mul_apply, (mem_points_borelTwo.1 h.2).1])

/-- A torus is its own Levi factor. -/
theorem isLeviFactor_torusTwo : ComplementaryLemmas.IsLeviFactor torusTwo torusTwo :=
  .refl (ComplementaryLemmas.SplitCentre.isReductive_of_isDiag torusTwo.eqns (fun _ => Iff.rfl)
    fun g hg => by
      obtain ⟨h0, h1, -⟩ := mem_points_torusTwo.1 hg
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all)

/-- The diagonal matrices are a Levi factor of the upper triangular matrices in `SL_2`. -/
theorem isLeviFactor_borelTwo : ComplementaryLemmas.IsLeviFactor borelTwo torusTwo where
  isReductive := isLeviFactor_torusTwo.isReductive
  points_le A _ _ g hg := mem_points_borelTwo.2 (mem_points_torusTwo.1 hg).2
  exists_projection := by
    refine ⟨{ app A := GrpCat.ofHom ((torusPoint A).comp (firstEntry A))
              naturality A B f := GrpCat.hom_ext (MonoidHom.ext fun g => Subtype.ext (Units.ext
                (Matrix.ext fun i j => ?_))) }, fun A l => ?_, fun g hg => ?_⟩
    · fin_cases i <;> fin_cases j
      exacts [rfl, (map_zero f.hom).symm, (map_zero f.hom).symm, rfl]
    · obtain ⟨h0, h1, -⟩ := mem_points_torusTwo.1 l.2
      refine Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
      fin_cases i <;> fin_cases j
      exacts [rfl, h0.symm, h1.symm, rfl]
    · have h (i : Fin 2) : g.1.val i i = 1 := by
        have := congrArg (fun g : torusTwo.points ℂ => g.1.val i i) hg
        fin_cases i <;> exact this
      refine ⟨2, Matrix.ext fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;>
        simp [sq, Matrix.mul_apply, h, (mem_points_borelTwo.1 g.2).1]

/-- The group of upper triangular matrices in `SL_2` is not its own Levi factor, as it is not
reductive. -/
theorem not_isLeviFactor_borelTwo : ¬ ComplementaryLemmas.IsLeviFactor borelTwo borelTwo := fun h => by
  obtain ⟨hc, hconn, hu, hne, -⟩ := BasicSanity.upperUnipotentGroup_not_normal
  refine hne (h.isReductive.2 BasicSanity.upperUnipotentGroup (fun u hu => mem_points_borelTwo.2
    ⟨hu.2.1, by rw [hu.1, hu.2.2, one_mul]⟩) (fun g hg u hu => ?_) hc hconn hu)
  obtain ⟨h0, h1⟩ := mem_points_borelTwo.1 hg
  obtain ⟨u0, u10, u1⟩ := hu
  have e : (g * u * g⁻¹).val = g.val * u.val * !![g.val 1 1, -g.val 0 1; 0, g.val 0 0] := by
    rw [Units.val_mul, Units.val_mul, inv_of_upper h0 h1]
  refine ⟨?_, ?_, ?_⟩ <;> rw [e] <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h0, h1, u0, u10, u1, mul_comm]

/-- The subgroup `{1, -1}` of a group of matrices. -/
def signs (G : LinearAlgebraicGroup 2) : Subgroup (G.points ℝ) where
  carrier := {g | g.1 = 1 ∨ g.1 = -1}
  one_mem' := .inl rfl
  mul_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, Subgroup.coe_mul]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [-Subgroup.coe_mul, ha, hb]
  inv_mem' {a} ha := by
    rw [Set.mem_ofPred_eq, Subgroup.coe_inv]
    rcases ha with ha | ha <;> simp [ha]

/-- The torus `diag(a, 1/a)`, like `GL_1`, has `K'_∞ = G(ℝ)` for the maximal compact `K_∞ = {±1}`,
although it contains no positive real scalar matrix but `1`. -/
theorem archimedeanLevel_torusTwo :
    torusTwo.archimedeanLevel isLeviFactor_torusTwo (signs torusTwo) = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  rw [archimedeanLevel_self]
  obtain ⟨h0, h1, h2⟩ := mem_points_torusTwo.1 g.2
  have hp {g : torusTwo.points ℝ} (h : 0 < g.1.val 0 0) :
      g ∈ torusTwo.splitComponent ⊔ signs torusTwo :=
    Subgroup.mem_sup_left ((ComplementaryLemmas.SplitCentre.mem_splitComponent_torus
      fun _ _ _ _ => mem_points_torusTwo).2 h)
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul_eq_one h2) with h | h
  · let s : torusTwo.points ℝ := ⟨-1, mem_points_torusTwo.2 (by simp)⟩
    rw [← inv_mul_cancel_left s g]
    exact mul_mem (inv_mem (Subgroup.mem_sup_right (.inr rfl))) (hp (by simpa [s] using h))
  · exact hp h

/-- For the upper triangular matrices in `SL_2` and `K_∞ = {±1}` the group `K'_∞` consists of all
real diagonal matrices: it contains the positive ones, the split component of the Levi factor. -/
theorem mem_archimedeanLevel_borelTwo {g : borelTwo.points ℝ} :
    g ∈ borelTwo.archimedeanLevel isLeviFactor_borelTwo (signs torusTwo) ↔ g.1.val 0 1 = 0 := by
  have h := archimedeanLevel_torusTwo
  rw [archimedeanLevel_self] at h
  rw [archimedeanLevel, h]
  refine ⟨?_, fun hg => ⟨⟨g.1, mem_points_torusTwo.2 ⟨hg, mem_points_borelTwo.1 g.2⟩⟩,
    Subgroup.mem_top _, rfl⟩⟩
  rintro ⟨l, -, rfl⟩
  exact (mem_points_torusTwo.1 l.2).1

/-- The integral points of the group of upper triangular matrices in `SL_2`. -/
def borelTwoLevel : Subgroup (borelTwo.points (FiniteAdeleRing ℤ ℚ)) where
  carrier := {g | ∀ i j, ∀ v : HeightOneSpectrum ℤ, g.1.val i j v ∈ v.adicCompletionIntegers ℚ}
  one_mem' i j v := by
    fin_cases i <;> fin_cases j
    exacts [one_mem _, zero_mem _, zero_mem _, one_mem _]
  mul_mem' {a b} ha hb i j v := by
    have e : (a * b).1.val i j = a.1.val i 0 * b.1.val 0 j + a.1.val i 1 * b.1.val 1 j := by
      simp [Matrix.mul_apply]
    rw [e]
    exact add_mem (mul_mem (ha i 0 v) (hb 0 j v)) (mul_mem (ha i 1 v) (hb 1 j v))
  inv_mem' {a} ha i j v := by
    obtain ⟨h0, h1⟩ := mem_points_borelTwo.1 a.2
    rw [Subgroup.coe_inv, inv_of_upper h0 h1]
    fin_cases i <;> fin_cases j
    exacts [ha 1 1 v, neg_mem (ha 0 1 v), zero_mem _, ha 0 0 v]

/-- For the upper triangular matrices in `SL_2` the space `X_K` of the integral points `K` is a
circle, the quotient of `ℝ` by `ℤ`. -/
theorem nonempty_homeomorph_circle_borelTwo : Nonempty (UnitAddCircle ≃ₜ
    borelTwo.LocallySymmetricSpace isLeviFactor_borelTwo (signs torusTwo) borelTwoLevel) :=
  ComplementaryLemmas.SplitCentre.nonempty_homeomorph_circle (fun _ _ _ _ => mem_points_borelTwo)
    (fun _ => Iff.rfl) fun _ => mem_archimedeanLevel_borelTwo

/-- The Levi factor is needed: the group of upper triangular matrices in `SL_2` has itself a trivial
split component, and without that of the Levi factor the quotient is not compact. -/
theorem not_compactSpace_adelicQuotient_borelTwo : ¬ CompactSpace
    (borelTwo.AdelicQuotient (borelTwo.splitComponent ⊔ signs borelTwo) borelTwoLevel) := by
  rw [ComplementaryLemmas.SplitCentre.splitComponent_borel fun _ _ _ _ => mem_points_borelTwo, bot_sup_eq]
  refine ComplementaryLemmas.SplitCentre.not_compactSpace (fun _ _ _ _ => mem_points_borelTwo)
    (fun _ => Iff.rfl) fun g hg => ?_
  rcases hg with hg | hg <;> simp [hg]

/-- The diagonal matrices in `GL_N`. -/
def diagonalTorusGL (N : ℕ) : LinearAlgebraicGroup N where
  eqns := {f | ∃ i j, i ≠ j ∧ f = .X (i, j)}
  isSubgroup A _ _ := by
    refine ⟨(Units.map (Matrix.diagonalRingHom (Fin N) A).toMonoidHom).range, fun g => ⟨?_, ?_⟩⟩
    · rintro ⟨u, rfl⟩ _ ⟨i, j, h, rfl⟩
      simp [h]
    · intro h
      have hd : g.val.IsDiag := fun i j hij => by simpa using h _ ⟨i, j, hij, rfl⟩
      obtain ⟨u, hu⟩ := Matrix.isUnit_diagonal.1 (hd.diagonal_diag.symm ▸ g.isUnit)
      exact ⟨u, Units.ext (by simpa [hu] using hd.diagonal_diag)⟩

/-- The split component of the torus of all diagonal matrices consists of the diagonal matrices with
positive real entries, not only of the positive real scalar matrices. -/
theorem mem_splitComponent_diagonalTorusGL {N : ℕ} {g : (diagonalTorusGL N).points ℝ} :
    g ∈ (diagonalTorusGL N).splitComponent ↔
      ∃ t : Fin N → ℝ, (∀ i, 0 < t i) ∧ g.1.val = Matrix.diagonal t :=
  ComplementaryLemmas.SplitCentre.mem_splitComponent_levi id fun A _ _ g =>
    ⟨fun h i j hij => by simpa using h _ ⟨i, j, hij, rfl⟩, by
      rintro h _ ⟨i, j, hij, rfl⟩
      simpa using h i j hij⟩

end Torus

/-- `ℚ ⊗ ℝ = ℝ`, the infinite adèles of `ℚ`. -/
def infiniteAdeleRingRat : InfiniteAdeleRing ℚ ≃+* ℝ :=
  (RingEquiv.piUnique fun v : InfinitePlace ℚ => v.Completion).trans
    (InfinitePlace.Completion.ringEquivRealOfIsReal
      (Subsingleton.elim Rat.infinitePlace default ▸ Rat.isReal_infinitePlace))

/-- `infiniteAdeleRingRat` is a homeomorphism onto `ℝ`. -/
theorem isInducing_infiniteAdeleRingRat : Topology.IsInducing infiniteAdeleRingRat :=
  ((Homeomorph.piUnique _).trans
    (InfinitePlace.Completion.isometryEquivRealOfIsReal _).toHomeomorph).isInducing

/-- The closure of `ℚ_{>0}` in `ℚ ⊗ ℝ` consists of the real numbers `≥ 0`. -/
theorem mem_closure_rat_iff (x : InfiniteAdeleRing ℚ) :
    x ∈ closure ((fun q : ℚ => algebraMap ℚ (InfiniteAdeleRing ℚ) q) '' Set.Ioi 0) ↔
      0 ≤ infiniteAdeleRingRat x := by
  rw [isInducing_infiniteAdeleRingRat.closure_eq_preimage_closure_image, Set.mem_preimage,
    Set.image_image]
  have e (q : ℚ) : infiniteAdeleRingRat (algebraMap ℚ (InfiniteAdeleRing ℚ) q) = q :=
    RingHom.congr_fun (RingHom.ext_rat (infiniteAdeleRingRat.toRingHom.comp (algebraMap ℚ _))
      (Rat.castHom ℝ)) q
  simp only [e]
  constructor
  · intro h
    refine closure_minimal ?_ isClosed_Ici h
    rintro _ ⟨q, hq, rfl⟩
    exact Set.mem_Ici.2 (Rat.cast_nonneg.2 (le_of_lt hq))
  · intro h
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_add_of_pos_right (infiniteAdeleRingRat x) hε)
    refine ⟨q, ⟨q, Rat.cast_pos.1 (h.trans_lt hq), rfl⟩, ?_⟩
    rw [dist_comm, Real.dist_eq, abs_of_pos (sub_pos.2 hq)]
    linarith

/-- `GL_N(ℚ ⊗ ℝ) → GL_N(ℝ)`. -/
def realPoints (N : ℕ) : GL (Fin N) (InfiniteAdeleRing ℚ) →* (generalLinear N).points ℝ :=
  (Matrix.GeneralLinearGroup.map infiniteAdeleRingRat.toRingHom).codRestrict _
    fun _ _ hf => hf.elim

/-- Agreement: for `GL_N` over `ℚ` the group `ℝ_{>0}K_∞` is the one in the locally symmetric spaces
of `GL_N` over a number field. -/
theorem map_glArchimedeanLevel {N : ℕ} (Kinf : Subgroup (GL (Fin N) (InfiniteAdeleRing ℚ))) :
    (glArchimedeanLevel ℚ N Kinf).map (realPoints N) =
      (generalLinear N).archimedeanLevel (isLeviFactor_generalLinear N)
        (Kinf.map (realPoints N)) := by
  rw [glArchimedeanLevel, Subgroup.closure_union, Subgroup.closure_eq, Subgroup.map_sup,
    archimedeanLevel_self, MonoidHom.map_closure, sup_comm, splitComponent_generalLinear]
  congr 1
  refine Eq.trans (congrArg Subgroup.closure (Set.ext fun g => ?_)) (Subgroup.closure_eq _)
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    have h0 := (mem_closure_rat_iff _).1 hc
    have h1 : 0 < infiniteAdeleRingRat c :=
      h0.lt_of_ne' (c.isUnit.map infiniteAdeleRingRat).ne_zero
    refine ⟨Units.map (infiniteAdeleRingRat.toRingHom : InfiniteAdeleRing ℚ →* ℝ) c, ?_,
      (Matrix.GeneralLinearGroup.map_scalar _ _).symm⟩
    exact h1
  · rintro ⟨t, ht, hg⟩
    refine ⟨_, ⟨Units.map infiniteAdeleRingRat.symm.toRingHom t, (mem_closure_rat_iff _).2 ?_, rfl⟩,
      Subtype.ext (((Matrix.GeneralLinearGroup.map_scalar _ _).trans (congrArg _ ?_)).trans hg)⟩
    · exact (le_of_lt ht).trans_eq (infiniteAdeleRingRat.apply_symm_apply t).symm
    · exact Units.ext (infiniteAdeleRingRat.apply_symm_apply t)

end LinearAlgebraicGroup

namespace NumberField

section IdentityComponent

variable {F : Type} [Field F] {n : ℕ} (Kinf : Subgroup (GL (Fin n) (InfiniteAdeleRing F)))

/-- A totally disconnected `K_∞` (e.g. finite) has trivial identity component. -/
theorem identityComponentLevel_eq_bot
    (h : IsTotallyDisconnected (Kinf : Set (GL (Fin n) (InfiniteAdeleRing F)))) :
    identityComponentLevel Kinf = ⊥ := by
  rw [identityComponentLevel]
  have hs : (connectedComponentIn (Kinf : Set (GL (Fin n) (InfiniteAdeleRing F))) 1).Subsingleton :=
    h _ (connectedComponentIn_subset _ _) isPreconnected_connectedComponentIn
  have h1 : connectedComponentIn (Kinf : Set (GL (Fin n) (InfiniteAdeleRing F))) 1 ⊆ {1} :=
    fun x hx => hs hx (mem_connectedComponentIn Kinf.one_mem)
  exact Subgroup.closure_eq_bot_iff.2 h1

/-- The identity component lies in `K_∞`: `K_∞° ≤ K_∞`. -/
theorem identityComponentLevel_le : identityComponentLevel Kinf ≤ Kinf :=
  (Subgroup.closure_le _).2 (connectedComponentIn_subset _ _)

/-- A connected `K_∞` is its own identity component. -/
theorem identityComponentLevel_eq_self
    (h : IsPreconnected (Kinf : Set (GL (Fin n) (InfiniteAdeleRing F)))) :
    identityComponentLevel Kinf = Kinf := by
  rw [identityComponentLevel, h.connectedComponentIn Kinf.one_mem, Subgroup.closure_eq]

end IdentityComponent

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  (Kinf : Subgroup (GL (Fin n) (InfiniteAdeleRing F)))
  (K : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)))

/-- For a connected `K_∞`, `X̃_K = X_K`. -/
theorem connectedLocallySymmetricSpace_eq_of_isPreconnected
    (h : IsPreconnected (Kinf : Set (GL (Fin n) (InfiniteAdeleRing F)))) :
    ConnectedLocallySymmetricSpace Kinf K = LocallySymmetricSpace Kinf K := by
  show LocallySymmetricSpace (identityComponentLevel Kinf) K = _
  rw [identityComponentLevel_eq_self Kinf h]

/-- The projection `X̃_K → X_K` sends the class of `x` to the class of `x`. -/
theorem ConnectedLocallySymmetricSpace.toLocallySymmetricSpace_mk
    (x : GL (Fin n) (InfiniteAdeleRing F) × GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :
    ConnectedLocallySymmetricSpace.toLocallySymmetricSpace Kinf K (Quotient.mk'' x) =
      Quotient.mk'' x :=
  rfl

/-- The projection `X̃_K → X_K` is surjective. -/
theorem ConnectedLocallySymmetricSpace.surjective_toLocallySymmetricSpace :
    Function.Surjective (ConnectedLocallySymmetricSpace.toLocallySymmetricSpace Kinf K) :=
  fun a => Quotient.inductionOn' a fun x => ⟨Quotient.mk'' x, rfl⟩

/-- For a connected `K_∞` the projection `X̃_K → X_K` is a bijection (the identity). -/
theorem ConnectedLocallySymmetricSpace.bijective_toLocallySymmetricSpace_of_isPreconnected
    (h : IsPreconnected (Kinf : Set (GL (Fin n) (InfiniteAdeleRing F)))) :
    Function.Bijective (ConnectedLocallySymmetricSpace.toLocallySymmetricSpace Kinf K) := by
  refine ⟨fun a b => Quotient.inductionOn₂' a b fun x y hxy => ?_,
    ConnectedLocallySymmetricSpace.surjective_toLocallySymmetricSpace Kinf K⟩
  obtain ⟨g, hg, k, hk, e⟩ := (DoubleCoset.eq _ _ _ _).1 hxy
  rw [← identityComponentLevel_eq_self Kinf h] at hk
  exact (DoubleCoset.eq _ _ _ _).2 ⟨g, hg, k, hk, e⟩

variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]

/-- For the trivial representation, constant functions are sections of `M_{ξ,K}`. -/
theorem const_mem_automorphicSections_one (U : Opens (TopCat.of (LocallySymmetricSpace Kinf K)))
    (m : M) : (fun _ => m) ∈ automorphicSections Kinf K (1 : Representation R K M) U :=
  And.intro (fun _ _ _ _ _ _ _ => rfl) fun _ => IsLocallyConstant.const m

/-- A section satisfies `ρ(k) f(y (1, k)) = f(y)`: the level acts through `ρ(k)⁻¹`. -/
theorem automorphicSections_apply_mul_level (ρ : Representation R K M)
    (U : Opens (TopCat.of (LocallySymmetricSpace Kinf K)))
    {f : DoubleCoset.mk (glDiagonal F n).range ((glArchimedeanLevel F n Kinf).prod K) ⁻¹'
      (U : Set (LocallySymmetricSpace Kinf K)) → M} (hf : f ∈ automorphicSections Kinf K ρ U)
    (y y' : DoubleCoset.mk (glDiagonal F n).range ((glArchimedeanLevel F n Kinf).prod K) ⁻¹'
      (U : Set (LocallySymmetricSpace Kinf K))) (k : K)
    (e : Subtype.val y' = Subtype.val y * (1, k.1)) : ρ k (f y') = f y := by
  rw [hf.1 y y' 1 1 k (by rw [map_one, one_mul]; exact e) (one_mem _)]
  change (ρ k * ρ k⁻¹) (f y) = f y
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl

/-- A constant `m` with `ρ(k)⁻¹ m ≠ m` is not a section over any `U` with nonempty preimage. -/
theorem const_not_mem_automorphicSections (ρ : Representation R K M)
    (U : Opens (TopCat.of (LocallySymmetricSpace Kinf K)))
    (y : DoubleCoset.mk (glDiagonal F n).range ((glArchimedeanLevel F n Kinf).prod K) ⁻¹'
      (U : Set (LocallySymmetricSpace Kinf K))) (k : K) (m : M) (hm : ρ k⁻¹ m ≠ m) :
    (fun _ => m) ∉ automorphicSections Kinf K ρ U := by
  intro h
  have e : DoubleCoset.mk (glDiagonal F n).range ((glArchimedeanLevel F n Kinf).prod K) y.1 =
      DoubleCoset.mk _ _ (y.1 * (1, k.1)) :=
    (DoubleCoset.eq _ _ _ _).2 ⟨1, one_mem _, (1, k.1), Subgroup.mem_prod.2 ⟨one_mem _, k.2⟩,
      by simp⟩
  have hy : y.1 * (1, k.1) ∈ DoubleCoset.mk (glDiagonal F n).range
      ((glArchimedeanLevel F n Kinf).prod K) ⁻¹' (U : Set (LocallySymmetricSpace Kinf K)) := by
    show DoubleCoset.mk (glDiagonal F n).range ((glArchimedeanLevel F n Kinf).prod K)
      (y.1 * (1, k.1)) ∈ (U : Set (LocallySymmetricSpace Kinf K))
    rw [← e]
    exact y.2
  exact hm (h.1 y ⟨_, hy⟩ 1 1 k (by simp) (one_mem _)).symm

end NumberField

namespace TopCat

variable {R : Type} [CommRing R] (X : TopCat.{0}) (π : ModuleCat.{0} R) (q : ℤ)

/-- On a compact space every class is interior: `H^q_!(X) = H^q(X)`. -/
theorem interiorCohomology_eq_top [CompactSpace X] : interiorCohomology X π q = ⊤ := by
  have h : ((⊤ : Compacts X) : Set X)ᶜ ⊆ ∅ := by simp
  have key : ((relativeSingularCohomologyFunctor R π q).map (pairRestrict X h).op ≫
      colimit.ι (compactComplementPairs X ⋙ relativeSingularCohomologyFunctor R π q) ⊤) ≫
        forgetSupports X π q = 𝟙 _ :=
    (Category.assoc _ _ _).trans ((congrArg
      (fun g => (relativeSingularCohomologyFunctor R π q).map (pairRestrict X h).op ≫ g)
      (colimit.ι_desc _ _ : colimit.ι (compactComplementPairs X ⋙
        relativeSingularCohomologyFunctor R π q) ⊤ ≫ forgetSupports X π q =
          (relativeSingularCohomologyFunctor R π q).map
            (pairRestrict X (Set.empty_subset _)).op)).trans
      (((relativeSingularCohomologyFunctor R π q).map_comp _ _).symm.trans
        ((relativeSingularCohomologyFunctor R π q).map_id (op (pair X ∅)))))
  refine LinearMap.range_eq_top.2 fun c => ⟨((relativeSingularCohomologyFunctor R π q).map
    (pairRestrict X h).op ≫ colimit.ι (compactComplementPairs X ⋙
      relativeSingularCohomologyFunctor R π q) ⊤).hom c, ?_⟩
  exact congrArg (fun f => ModuleCat.Hom.hom f c) key

/-- A class supported in a compact `K` (from `H^q(X, X - K)`) is interior. -/
theorem mem_interiorCohomology_of_compact (K : Compacts X)
    (c : (relativeSingularCohomologyFunctor R π q).obj (op (pair X (K : Set X)ᶜ))) :
    ((relativeSingularCohomologyFunctor R π q).map
      (pairRestrict X (Set.empty_subset ((K : Set X)ᶜ))).op).hom c ∈ interiorCohomology X π q :=
  LinearMap.mem_range.2 ⟨(colimit.ι (compactComplementPairs X ⋙
      relativeSingularCohomologyFunctor R π q) K).hom c, by
    change (colimit.ι (compactComplementPairs X ⋙ relativeSingularCohomologyFunctor R π q) K ≫
      forgetSupports X π q).hom c = _
    exact congrArg (fun f => ModuleCat.Hom.hom f c) (colimit.ι_desc _ _)⟩

/-- A class is interior exactly when it is restricted from `H^q(X, X - K)` for some compact `K`. -/
theorem mem_interiorCohomology_iff
    (c : (relativeSingularCohomologyFunctor R π q).obj (op (pair X ∅))) :
    c ∈ interiorCohomology X π q ↔ ∃ (K : Compacts X)
      (c' : (relativeSingularCohomologyFunctor R π q).obj (op (pair X (K : Set X)ᶜ))),
      ((relativeSingularCohomologyFunctor R π q).map
        (pairRestrict X (Set.empty_subset ((K : Set X)ᶜ))).op).hom c' = c := by
  refine ⟨fun hc => ?_, fun ⟨K, c', e⟩ => e ▸ mem_interiorCohomology_of_compact X π q K c'⟩
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.1 hc
  obtain ⟨K, c', rfl⟩ := Concrete.colimit_exists_rep
    (compactComplementPairs X ⋙ relativeSingularCohomologyFunctor R π q) x
  refine ⟨K, c', ?_⟩
  change _ = (colimit.ι (compactComplementPairs X ⋙ relativeSingularCohomologyFunctor R π q) K ≫
    forgetSupports X π q).hom c'
  rw [forgetSupports, colimit.ι_desc]
  rfl

variable {J : Type} [Preorder J] (S : J ⥤ TopCat.{0})

/-- The transition `m + 1 → m` of the completed system is reduction `ℤ/p^{m+1} → ℤ/p^m` at
every level. -/
theorem ordinaryCompletedSystem_map_succ (j : J) (p m : ℕ) :
    colimit.ι (S.op ⋙ absoluteCohomology (ModuleCat.of ℤ (ZMod (p ^ (m + 1)))) q) (op j) ≫
      (ordinaryCompletedSystem S p q).map (homOfLE (Nat.le_add_right m 1)).op =
    (LevelTower.coeffMap (ModuleCat.ofHom (ZMod.castHom (pow_dvd_pow p m.le_succ)
        (ZMod (p ^ m))).toAddMonoidHom.toIntLinearMap) q).app (op (pair (S.obj j) ∅)) ≫
      colimit.ι (S.op ⋙ absoluteCohomology (ModuleCat.of ℤ (ZMod (p ^ m))) q) (op j) := by
  simp only [ordinaryCompletedSystem, Functor.ofOpSequence_map_homOfLE_succ]
  exact ι_colimMap (Functor.whiskerLeft S.op (absoluteCohomologyReduction p m q)) (op j)

/-- Completed cohomology is the inverse limit of the system `m ↦ colim_K H^q(S_K; ℤ/p^m)`. -/
theorem ordinaryCompletedCohomology_isLimit (p : ℕ) :
    ∃ c : Cone (ordinaryCompletedSystem S p q),
      c.pt = ordinaryCompletedCohomology S p q ∧ Nonempty (IsLimit c) :=
  ⟨limit.cone _, rfl, ⟨limit.isLimit _⟩⟩

/-- With a smallest level `⊥`, `colim_K H^q(S_K; π) = H^q(S_⊥; π)`. -/
theorem isIso_ι_towerOrdinaryCohomology_bot [OrderBot J] (π : ModuleCat.{0} ℤ) :
    IsIso (colimit.ι (S.op ⋙ absoluteCohomology π q) (op ⊥) :
      _ ⟶ towerOrdinaryCohomology S π q) :=
  isIso_ι_of_isTerminal isInitialBot.op _

/-- The natural map followed by the `m`-th projection is the insertion of `H^q(S_j; ℤ/p^m)`
into `colim_K H^q(S_K; ℤ/p^m)`. -/
theorem toOrdinaryCompleted_π (j : J) (p m : ℕ) :
    toOrdinaryCompleted S j p q ≫ limit.π _ (op m) = limit.π _ (op m) ≫
      colimit.ι (S.op ⋙ absoluteCohomology (ModuleCat.of ℤ (ZMod (p ^ m))) q) (op j) := by
  exact limMap_π _ _

/-- With a smallest level `⊥`, the natural map `lim_m H^q(S_⊥; ℤ/p^m) → H̃^q` is an isomorphism. -/
theorem isIso_toOrdinaryCompleted_bot [OrderBot J] (p : ℕ) :
    IsIso (toOrdinaryCompleted S ⊥ p q) := by
  have : ∀ m : ℕ, IsIso (colimit.ι (S.op ⋙ absoluteCohomology
      (ModuleCat.of ℤ (ZMod (p ^ m))) q) (op ⊥)) := fun _ =>
    isIso_ι_of_isTerminal isInitialBot.op _
  unfold toOrdinaryCompleted
  apply (config := { allowSynthFailures := true }) isIso_limMap
  exact (NatTrans.isIso_iff_isIso_app _).2 fun m => this m.unop

/-- The rational natural map is the integral one on `x ⊗ r`. -/
theorem toOrdinaryCompletedRat_tmul (j : J) (p : ℕ)
    (x : (limit (levelCompletedSystem S j p q) : ModuleCat.{0} ℤ)) (r : ℚ) :
    toOrdinaryCompletedRat S j p q (x ⊗ₜ[ℤ] r) = (toOrdinaryCompleted S j p q).hom x ⊗ₜ[ℤ] r :=
  rfl

end TopCat
