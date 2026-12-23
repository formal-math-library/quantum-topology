import Canon.NumberTheory.Automorphic.LocallySymmetric.Neat
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Real.Sqrt

open CategoryTheory IsDedekindDomain Polynomial Matrix.GeneralLinearGroup LinearAlgebraicGroup
open scoped TensorProduct

noncomputable section

namespace LocallySymmetricNeat.Sanity

/-- `GL_N` itself as a linear algebraic group (no equations). -/
def glGroup (N : ℕ) : LinearAlgebraicGroup N :=
  ⟨∅, fun _ _ _ => ⟨⊤, fun _ => iff_of_true trivial fun f hf => absurd hf (Set.notMem_empty f)⟩⟩

/-- Every matrix in `GL_N(A)` is a point of `glGroup N`. -/
theorem mem_glGroup {N : ℕ} (A : Type) [CommRing A] [Algebra ℚ A] (g : GL (Fin N) A) :
    g ∈ (glGroup N).points A := by
  intro f hf; exact absurd hf (Set.notMem_empty f)

/-- The diagonal matrix `diag(d)` in `GL_n(ℚ)`. -/
def diagGL {n : ℕ} (d : Fin n → ℚˣ) : GL (Fin n) ℚ :=
  ⟨Matrix.diagonal fun i => (d i : ℚ), Matrix.diagonal fun i => (((d i)⁻¹ : ℚˣ) : ℚ),
    by simp only [Units.val_inv_eq_inv_val, Matrix.diagonal_mul_diagonal, ne_eq, Units.ne_zero,
      not_false_eq_true, mul_inv_cancel₀, Matrix.diagonal_one],
    by simp only [Units.val_inv_eq_inv_val, Matrix.diagonal_mul_diagonal, ne_eq, Units.ne_zero,
      not_false_eq_true, inv_mul_cancel₀, Matrix.diagonal_one]⟩

/-- `2 ∈ ℚˣ`. -/
def two : ℚˣ := Units.mk0 2 two_ne_zero

/-- `ℚˣ → ℚ̄ˣ`. -/
def qbar (u : ℚˣ) : (AlgebraicClosure ℚ)ˣ :=
  Units.map (algebraMap ℚ (AlgebraicClosure ℚ) : ℚ →* AlgebraicClosure ℚ) u

/-- The eigenvalues of `diag(d)` are the `d i`. -/
theorem mem_rootSet_diagGL {n : ℕ} (d : Fin n → ℚˣ) (x : AlgebraicClosure ℚ) :
    x ∈ ((diagGL d : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ).charpoly.rootSet
      (AlgebraicClosure ℚ) ↔ ∃ i, x = algebraMap ℚ _ (d i) := by
  rw [Monic.mem_rootSet (Matrix.charpoly_monic _)]
  show aeval x (Matrix.diagonal fun i => (d i : ℚ)).charpoly = 0 ↔ _
  rw [Matrix.charpoly_diagonal]
  simp only [map_prod, aeval_sub, aeval_X, aeval_C, eq_ratCast, Finset.prod_eq_zero_iff,
      Finset.mem_univ, sub_eq_zero, true_and]

/-- The identity of `GL_n(ℚ)` is neat (its eigenvalues generate the trivial group).
Catalogue: nt-def-neat-element. -/
theorem isNeat_one (n : ℕ) : IsNeat (1 : GL (Fin n) ℚ) := by
  refine IsMulTorsionFree.of_not_isOfFinOrder fun ⦃a⦄ ha _ => ha ?_
  have hS : Subgroup.closure {u : (AlgebraicClosure ℚ)ˣ | (u : AlgebraicClosure ℚ) ∈
      ((1 : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ).charpoly.rootSet
        (AlgebraicClosure ℚ)} = ⊥ := by
    refine Subgroup.closure_eq_bot_iff.mpr fun u hu => ?_
    replace hu : (u : AlgebraicClosure ℚ) ∈
        ((1 : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ).charpoly.rootSet (AlgebraicClosure ℚ) := hu
    rw [Monic.mem_rootSet (Matrix.charpoly_monic _), Units.val_one,
      Matrix.charpoly_one, map_pow, map_sub, aeval_X, map_one] at hu
    exact Set.mem_singleton_iff.mpr (Units.ext (sub_eq_zero.mp (pow_eq_zero_iff'.mp hu).1))
  have ha : (a : (AlgebraicClosure ℚ)ˣ) ∈ (⊥ : Subgroup (AlgebraicClosure ℚ)ˣ) := hS ▸ a.2
  exact Subtype.ext (Subgroup.mem_bot.mp ha)

/-- `diag(2) ∈ GL_1(ℚ)` is neat: `⟨2⟩ ⊆ ℚ̄ˣ` is torsion-free (neat elements need not be unipotent).
Catalogue: nt-def-neat-element. -/
theorem isNeat_diagGL_two : IsNeat (diagGL ![two]) := by
  refine IsMulTorsionFree.of_not_isOfFinOrder fun ⦃a⦄ ha hfin => ha ?_
  have hle : Subgroup.closure {u : (AlgebraicClosure ℚ)ˣ | (u : AlgebraicClosure ℚ) ∈
      ((diagGL ![two] : GL (Fin 1) ℚ) : Matrix (Fin 1) (Fin 1) ℚ).charpoly.rootSet
        (AlgebraicClosure ℚ)} ≤ Subgroup.zpowers (qbar two) := by
    refine (Subgroup.closure_le _).mpr fun u hu => ?_
    obtain ⟨i, hi⟩ := (mem_rootSet_diagGL _ _).mp hu
    fin_cases i
    have hu2 : u = qbar two := Units.ext (by simpa only [qbar, two, Units.coe_map, Units.val_mk0,
        MonoidHom.coe_coe, eq_ratCast, Rat.cast_ofNat, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_fin_one] using hi)
    exact hu2 ▸ Subgroup.mem_zpowers _
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hle a.2)
  obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have h1 : qbar two ^ (k * m) = 1 := by
    rw [zpow_mul, hk, zpow_natCast]; exact congrArg Subtype.val hpow
  have h2 : algebraMap ℚ (AlgebraicClosure ℚ) ((2 : ℚ) ^ (k * m)) = algebraMap ℚ _ 1 := by
    rw [map_zpow₀, map_one]; simpa only [eq_ratCast, Rat.cast_ofNat, qbar, two,
        Units.val_zpow_eq_zpow_val, Units.coe_map, Units.val_mk0, MonoidHom.coe_coe, Units.val_one]
        using congrArg Units.val h1
  have h3 : k * m = 0 :=
    (zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).mp ((algebraMap ℚ _).injective h2)
  have hk0 : k = 0 := (mul_eq_zero.mp h3).resolve_right (by exact_mod_cast hm.ne')
  exact Subtype.ext (hk.symm.trans (by rw [hk0, zpow_zero]; rfl))

/-- `diag(2, -2) ∈ GL_2(ℚ)` is not neat: no eigenvalue is a root of unity, but `-2/2 = -1` is
torsion; and `diag(2,-2)` has infinite order.
Catalogue: nt-def-neat-element. -/
theorem not_isNeat_diagGL_two_negTwo : ¬ IsNeat (diagGL ![two, -two]) := by
  intro h
  have hmem : ∀ i, qbar (![two, -two] i) ∈ Subgroup.closure {u : (AlgebraicClosure ℚ)ˣ |
      (u : AlgebraicClosure ℚ) ∈ ((diagGL ![two, -two] : GL (Fin 2) ℚ) :
        Matrix (Fin 2) (Fin 2) ℚ).charpoly.rootSet (AlgebraicClosure ℚ)} := fun i =>
    Subgroup.subset_closure ((mem_rootSet_diagGL _ _).mpr ⟨i, rfl⟩)
  let c : Subgroup.closure {u : (AlgebraicClosure ℚ)ˣ | (u : AlgebraicClosure ℚ) ∈
      ((diagGL ![two, -two] : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).charpoly.rootSet
        (AlgebraicClosure ℚ)} := ⟨qbar (-two) * (qbar two)⁻¹, mul_mem (hmem 1) (inv_mem (hmem 0))⟩
  have hv : ((c : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ) = algebraMap ℚ _ (-1) := by
    rw [show (-1 : ℚ) = (-2) * 2⁻¹ by norm_num, map_mul, map_inv₀]
    simp only [qbar, two, Units.map_neg, neg_mul, mul_inv_cancel, Units.val_neg, Units.val_one,
        eq_ratCast, Rat.cast_neg, Rat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        mul_inv_cancel₀, c]
  refine not_isMulTorsionFree_iff_isOfFinOrder.mpr ⟨c, fun hc => ?_, ?_⟩ h
  · have := congrArg Units.val (congrArg Subtype.val hc)
    simp only [hv, OneMemClass.coe_one, Units.val_one] at this
    exact absurd ((algebraMap ℚ (AlgebraicClosure ℚ)).injective (this.trans (map_one _).symm))
      (by norm_num)
  · refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, Subtype.ext (Units.ext ?_)⟩
    simp only [SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val, hv, OneMemClass.coe_one,
      Units.val_one]
    rw [← map_pow]; norm_num

/-- The trivial subgroup of `G(ℚ)` is neat.
Catalogue: nt-def-neat-subgroup. -/
theorem isNeatSubgroup_bot {N : ℕ} (G : LinearAlgebraicGroup N) : G.IsNeatSubgroup ⊥ :=
  fun γ hγ => by rw [Subgroup.mem_bot.mp hγ]; exact isNeat_one N

/-- `⟨diag(2,-2)⟩ ≤ GL_2(ℚ)` is torsion-free (infinite cyclic) but not neat.
Catalogue: nt-def-neat-subgroup. -/
theorem not_isNeatSubgroup_zpowers :
    ¬ (glGroup 2).IsNeatSubgroup (Subgroup.zpowers ⟨diagGL ![two, -two], mem_glGroup _ _⟩) :=
  fun h => not_isNeat_diagGL_two_negTwo
    (h ⟨diagGL ![two, -two], mem_glGroup _ _⟩ (Subgroup.mem_zpowers _))

/-- A subgroup of a neat level is neat.
Catalogue: nt-def-neat-compact-open-subgroup. -/
theorem isNeatAdelicLevel_mono {N : ℕ} {G : LinearAlgebraicGroup N}
    {K₁ K₂ : Subgroup (G.points (FiniteAdeleRing ℤ ℚ))} (hle : K₁ ≤ K₂)
    (h : G.IsNeatAdelicLevel K₂) : G.IsNeatAdelicLevel K₁ :=
  fun g γ hγ => h g γ (Subgroup.comap_mono hle hγ)

/-- The trivial level `K = 1` is neat: `G(ℚ) ∩ g⁻¹·1·g = 1` for every `g`, since `ℚ → 𝔸^∞` is
injective (degenerate case).
Catalogue: nt-def-neat-compact-open-subgroup. -/
theorem isNeatAdelicLevel_bot {N : ℕ} (G : LinearAlgebraicGroup N) : G.IsNeatAdelicLevel ⊥ := by
  intro g γ hγ
  have h1 : G.pointsMap (Algebra.ofId ℚ (FiniteAdeleRing ℤ ℚ)) γ = 1 :=
    (MulAut.conj g).injective ((Subgroup.mem_bot.mp (Subgroup.mem_comap.mp hγ)).trans
      (map_one (MulAut.conj g)).symm)
  have h2 : G.pointsMap (Algebra.ofId ℚ (FiniteAdeleRing ℤ ℚ)) γ =
      G.pointsMap (Algebra.ofId ℚ (FiniteAdeleRing ℤ ℚ)) 1 := h1.trans (map_one _).symm
  let v : HeightOneSpectrum ℤ := ⟨Ideal.span {2},
    (Ideal.span_singleton_prime two_ne_zero).2 Int.prime_two,
    Ideal.span_singleton_eq_bot.not.mpr two_ne_zero⟩
  have : Nontrivial (FiniteAdeleRing ℤ ℚ) := ⟨⟨0, 1, fun h => zero_ne_one
    (α := v.adicCompletion ℚ) (congrArg (fun a : FiniteAdeleRing ℤ ℚ => a v) h)⟩⟩
  have hγ1 : γ = 1 := Subtype.ext (Units.ext (Matrix.ext fun i j =>
    (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)).injective (congrArg
      (fun x : G.points (FiniteAdeleRing ℤ ℚ) =>
        ((x : GL (Fin N) (FiniteAdeleRing ℤ ℚ)) : Matrix (Fin N) (Fin N) (FiniteAdeleRing ℤ ℚ)) i j)
      h2)))
  rw [hγ1]
  exact isNeat_one N

/-- `K = ⟨diag(2,-2)⟩ ≤ GL_2(𝔸^∞)` is not neat (`G(ℚ) ∩ K ∋ diag(2,-2)`), although every
`G(ℚ) ∩ g⁻¹Kg` is torsion-free.
Catalogue: nt-def-neat-compact-open-subgroup. -/
theorem not_isNeatAdelicLevel_zpowers :
    ¬ (glGroup 2).IsNeatAdelicLevel (Subgroup.zpowers ((glGroup 2).pointsMap
      (Algebra.ofId ℚ (FiniteAdeleRing ℤ ℚ)) ⟨diagGL ![two, -two], mem_glGroup _ _⟩)) :=
  fun h => not_isNeat_diagGL_two_negTwo (h 1 ⟨diagGL ![two, -two], mem_glGroup _ _⟩
    (Subgroup.mem_comap.mpr (by simp only [map_one, MulEquiv.toMonoidHom_eq_coe,
        MonoidHom.coe_comp, MonoidHom.coe_coe, MulAut.coe_one, Function.comp_apply, id_eq,
        Subgroup.mem_zpowers])))

/-- `GL_1(A)` is commutative. -/
theorem glOne_mul_comm {A : Type} [CommRing A] [Algebra ℚ A] (a b : (glGroup 1).points A) :
    a * b = b * a :=
  Subtype.ext (Units.ext (Matrix.ext fun i j => by
    fin_cases i; fin_cases j; simp only [Subgroup.coe_mul, Fin.zero_eta, Fin.isValue,
        Units.val_mul, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, mul_comm]))

/-- The identity cocharacter `t ↦ 1 ⊗ t` of `GL_1` over `ℚ` (central).
See more: Getz–Hahn, An Introduction to Automorphic Representations, equation (3.4.1), p. 18. -/
def glOneCocharacter : AlgebraicGroup.CentralCocharacter (F := ℚ) (glGroup 1).toGroupFunctor where
  app R := ((Matrix.GeneralLinearGroup.scalar (Fin 1)).comp
      (Units.map (Algebra.TensorProduct.includeRight : (R : Type) →ₐ[ℚ] ℚ ⊗[ℚ] R).toMonoidHom)
      ).codRestrict ((glGroup 1).points (ℚ ⊗[ℚ] R)) fun _ => mem_glGroup _ _
  naturality f t := Subtype.ext (Units.ext (Matrix.ext fun i j => by
    fin_cases i; fin_cases j; rfl))
  app_mem_center _ _ := ⟨trivial, fun _ _ _ _ => glOne_mul_comm _ _⟩

/-- `A_{GL_1} ∋ t` for every `t > 0` (`A_{GL_1} = ℝ_{>0}`, through the identity cocharacter).
Catalogue: nt-con-the-space-x-ag-g-r-k. -/
theorem scalar_mem_splitComponent (t : ℝˣ) (ht : 0 < (t : ℝ)) :
    (⟨scalar (Fin 1) t, mem_glGroup _ _⟩ : (glGroup 1).points ℝ) ∈ (glGroup 1).splitComponent :=
  ⟨glOneCocharacter.app (.of ℚ ℝ) t, Subgroup.subset_closure ⟨glOneCocharacter, t, ht, rfl⟩,
    Subtype.ext (Units.ext (Matrix.ext fun i j => by
      fin_cases i; fin_cases j
      show Algebra.TensorProduct.lid ℚ ℝ ((1 : ℚ) ⊗ₜ[ℚ] (t : ℝ)) = (t : ℝ)
      simp only [Algebra.TensorProduct.lid_tmul, one_smul]))⟩

/-- In `X = A_{GL_1}\GL_1(ℝ)` every `t > 0` is the base point (`A_{GL_1} = ℝ_{>0}` is quotiented).
Catalogue: nt-con-the-space-x-ag-g-r-k. -/
theorem symmetricSpace_mk_pos (t : ℝˣ) (ht : 0 < (t : ℝ)) :
    (QuotientGroup.mk ⟨scalar (Fin 1) t, mem_glGroup _ _⟩ : (glGroup 1).SymmetricSpace ⊥) =
      QuotientGroup.mk 1 :=
  QuotientGroup.eq.mpr (by
    rw [mul_one]; exact Subgroup.mem_sup_left (inv_mem (scalar_mem_splitComponent t ht)))

/-- In `X = A_{GL_1}\GL_1(ℝ)`, `-1` is not the base point: `A_G` is the identity component only.
Catalogue: nt-con-the-space-x-ag-g-r-k. -/
theorem symmetricSpace_mk_neg_one_ne :
    (QuotientGroup.mk ⟨scalar (Fin 1) (-1), mem_glGroup _ _⟩ : (glGroup 1).SymmetricSpace ⊥) ≠
      QuotientGroup.mk 1 := by
  intro h
  rw [QuotientGroup.eq, mul_one, sup_bot_eq, inv_mem_iff] at h
  let ε : (glGroup 1).points ℝ →* ℝˣ :=
    Matrix.GeneralLinearGroup.det.comp ((glGroup 1).points ℝ).subtype
  have hle : (glGroup 1).splitComponent ≤ (Units.posSubgroup ℝ).comap ε := by
    refine Subgroup.map_le_iff_le_comap.mpr ((Subgroup.closure_le _).mpr ?_)
    rintro _ ⟨c, t, ht, rfl⟩
    let s : ℝˣ := Units.mk0 (Real.sqrt t) (Real.sqrt_pos.mpr ht).ne'
    have hts : t = s * s := Units.ext (by simp only [Units.val_mul, Units.val_mk0,
        Real.mul_self_sqrt ht.le, s])
    have key : ∀ x, ε ((glGroup 1).pointsMap (A := CommAlgCat.of ℚ (ℚ ⊗[ℚ] ℝ))
        (Algebra.TensorProduct.lid ℚ ℝ).toAlgHom (x * x)) ∈ Units.posSubgroup ℝ := fun x => by
      rw [map_mul, map_mul, Units.mem_posSubgroup, Units.val_mul]
      exact mul_self_pos.mpr (Units.ne_zero _)
    rw [hts, map_mul]
    exact key _
  have h' := (Units.mem_posSubgroup _).mp (Subgroup.mem_comap.mp (hle h))
  have hv : ((ε ⟨scalar (Fin 1) (-1), mem_glGroup _ _⟩ : ℝˣ) : ℝ) = -1 := by
      simp only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply, det_scalar,
      Fintype.card_unique, pow_one, Units.val_neg, Units.val_one, ε]
  linarith

/-- `Sh_K` is a quotient by `G(ℚ)`: `G(ℚ)(γx) = G(ℚ)x`.
Catalogue: nt-con-the-shimura-manifold-shk-sh-g-x-k. -/
theorem shimuraManifold_mk_diagonal_mul {N : ℕ} (G : LinearAlgebraicGroup N)
    (Kinf : Subgroup (G.points ℝ)) (K : Subgroup (G.points (FiniteAdeleRing ℤ ℚ)))
    (γ : G.points ℚ) (x : G.points ℝ × G.points (FiniteAdeleRing ℤ ℚ)) :
    (DoubleCoset.mk G.diagonal.range ((G.splitComponent ⊔ Kinf).prod K) (G.diagonal γ * x) :
      G.ShimuraManifold Kinf K) = DoubleCoset.mk _ _ x :=
  (DoubleCoset.eq _ _ _ _).mpr
    ⟨(G.diagonal γ)⁻¹, inv_mem (MonoidHom.mem_range.mpr ⟨γ, rfl⟩), 1, one_mem _, by
        simp only [inv_mul_cancel_left, mul_one]⟩

/-- In `Sh_K(GL_1)` (`K_∞ = 1`, `K = GL_1(𝔸^∞)`) every archimedean `t > 0` (e.g. `√2`, not
rational) is absorbed by `A_G`.
Catalogue: nt-con-the-shimura-manifold-shk-sh-g-x-k. -/
theorem shimuraManifold_mk_pos (t : ℝˣ) (ht : 0 < (t : ℝ)) :
    (DoubleCoset.mk (glGroup 1).diagonal.range (((glGroup 1).splitComponent ⊔ ⊥).prod ⊤)
      (⟨scalar (Fin 1) t, mem_glGroup _ _⟩, 1) : (glGroup 1).ShimuraManifold ⊥ ⊤) =
      DoubleCoset.mk _ _ 1 :=
  (DoubleCoset.eq _ _ _ _).mpr ⟨1, one_mem _, ((⟨scalar (Fin 1) t, mem_glGroup _ _⟩ :
      (glGroup 1).points ℝ)⁻¹, 1), Subgroup.mem_prod.mpr
    ⟨Subgroup.mem_sup_left (inv_mem (scalar_mem_splitComponent t ht)), Subgroup.mem_top _⟩,
    by ext <;> simp only [Prod.fst_one, OneMemClass.coe_one, Units.val_one, one_mul,
        Prod.mk_mul_mk, mul_inv_cancel, mul_one, Prod.snd_one]⟩

variable {N : ℕ} (G : LinearAlgebraicGroup N) (Kinf : Subgroup (G.points ℝ))

/-- `T_1 : Sh_K → Sh_K` is the identity.
Catalogue: nt-con-hecke-correspondence-3. -/
theorem heckeCorrespondence_one (K : Subgroup (G.points (FiniteAdeleRing ℤ ℚ)))
    (h : K ≤ K.map (MulAut.conj (1 : G.points (FiniteAdeleRing ℤ ℚ))).toMonoidHom) :
    G.heckeCorrespondence Kinf 1 h = id :=
  funext fun z => by
    obtain ⟨q, rfl⟩ := Quotient.exists_rep z
    exact congrArg Quotient.mk'' (show q * (1, 1) = q by simp only [mul_eq_left, Prod.mk_eq_one,
        and_self])

/-- `T_g ∘ T_{g'} = T_{g'g}`.
Catalogue: nt-con-hecke-correspondence-3. -/
theorem heckeCorrespondence_comp {K'' K' K : Subgroup (G.points (FiniteAdeleRing ℤ ℚ))}
    (g g' : G.points (FiniteAdeleRing ℤ ℚ)) (h₁ : K' ≤ K.map (MulAut.conj g).toMonoidHom)
    (h₂ : K'' ≤ K'.map (MulAut.conj g').toMonoidHom)
    (h₃ : K'' ≤ K.map (MulAut.conj (g' * g)).toMonoidHom) :
    G.heckeCorrespondence Kinf g h₁ ∘ G.heckeCorrespondence Kinf g' h₂ =
      G.heckeCorrespondence Kinf (g' * g) h₃ :=
  funext fun z => by
    obtain ⟨q, rfl⟩ := Quotient.exists_rep z
    exact congrArg Quotient.mk'' (show q * (1, g') * (1, g) = q * (1, g' * g) by
        simp only [mul_assoc, Prod.mk_mul_mk, mul_one])

/-- In `Γ\X` for `GL_1`, `Γ = 1`, `K_∞ = 1`, every `t > 0` is the base point.
Catalogue: nt-con-hecke-correspondence-3. -/
theorem arithmeticQuotient_mk_pos (t : ℝˣ) (ht : 0 < (t : ℝ)) :
    (DoubleCoset.mk ((⊥ : Subgroup ((glGroup 1).points ℚ)).map
      ((glGroup 1).pointsMap (Algebra.ofId ℚ ℝ))) ((glGroup 1).splitComponent ⊔ ⊥)
      ⟨scalar (Fin 1) t, mem_glGroup _ _⟩ : (glGroup 1).ArithmeticQuotient ⊥ ⊥) =
      DoubleCoset.mk _ _ 1 :=
  (DoubleCoset.eq _ _ _ _).mpr ⟨1, one_mem _, (⟨scalar (Fin 1) t, mem_glGroup _ _⟩ :
      (glGroup 1).points ℝ)⁻¹, Subgroup.mem_sup_left (inv_mem (scalar_mem_splitComponent t ht)),
    by simp only [one_mul, mul_inv_cancel]⟩

/-- The projection `G(ℝ) → Γ\X` is continuous for the topology of `Γ\X`.
Catalogue: nt-con-hecke-correspondence-3. -/
theorem continuous_arithmeticQuotient_mk (Γ : Subgroup (G.points ℚ)) :
    Continuous (DoubleCoset.mk (Γ.map (G.pointsMap (Algebra.ofId ℚ ℝ)))
      (G.splitComponent ⊔ Kinf) : G.points ℝ → G.ArithmeticQuotient Γ Kinf) :=
  continuous_quotient_mk'

/-- `T_γ : Γ'\X → Γ\X` is continuous for the topologies of `Γ'\X` and `Γ\X`.
Catalogue: nt-con-hecke-correspondence-3. -/
theorem continuous_arithmeticHeckeCorrespondence {Γ' Γ : Subgroup (G.points ℚ)}
    (γ : G.points ℚ) (h : Γ' ≤ Γ.map (MulAut.conj γ).toMonoidHom) :
    Continuous (G.arithmeticHeckeCorrespondence Kinf γ h) :=
  continuous_quot_lift _ (continuous_quotient_mk'.comp (continuous_const.mul continuous_id))

/-- `T_1 : Γ\X → Γ\X` is the identity.
Catalogue: nt-con-hecke-correspondence-3. -/
theorem arithmeticHeckeCorrespondence_one (Γ : Subgroup (G.points ℚ))
    (h : Γ ≤ Γ.map (MulAut.conj (1 : G.points ℚ)).toMonoidHom) :
    G.arithmeticHeckeCorrespondence Kinf 1 h = id :=
  funext fun z => by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    exact congrArg Quotient.mk'' (show G.pointsMap (Algebra.ofId ℚ ℝ) 1⁻¹ * x = x by
        simp only [inv_one, map_one, one_mul])

/-- `T_γ ∘ T_{γ'} = T_{γ'γ}` on the classical quotients.
Catalogue: nt-con-hecke-correspondence-3. -/
theorem arithmeticHeckeCorrespondence_comp {Γ'' Γ' Γ : Subgroup (G.points ℚ)}
    (γ γ' : G.points ℚ) (h₁ : Γ' ≤ Γ.map (MulAut.conj γ).toMonoidHom)
    (h₂ : Γ'' ≤ Γ'.map (MulAut.conj γ').toMonoidHom)
    (h₃ : Γ'' ≤ Γ.map (MulAut.conj (γ' * γ)).toMonoidHom) :
    G.arithmeticHeckeCorrespondence Kinf γ h₁ ∘ G.arithmeticHeckeCorrespondence Kinf γ' h₂ =
      G.arithmeticHeckeCorrespondence Kinf (γ' * γ) h₃ :=
  funext fun z => by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    exact congrArg Quotient.mk'' (show G.pointsMap (Algebra.ofId ℚ ℝ) γ⁻¹ *
      (G.pointsMap (Algebra.ofId ℚ ℝ) γ'⁻¹ * x) = G.pointsMap (Algebra.ofId ℚ ℝ) (γ' * γ)⁻¹ * x
      by simp only [map_inv, mul_inv_rev, map_mul, mul_assoc])

/-- `T(1) = id` on functions `Sh_K → ℂ`.
Catalogue: nt-con-geometric-realization-t-g-of-the-hecke-operator-of-a-double. -/
theorem geometricHeckeOperator_one (K : Subgroup (G.points (FiniteAdeleRing ℤ ℚ)))
    (φ : G.ShimuraManifold Kinf K → ℂ) : G.geometricHeckeOperator Kinf K 1 φ = φ := by
  funext y
  obtain ⟨p, rfl⟩ := Quotient.exists_rep y
  unfold LinearAlgebraicGroup.geometricHeckeOperator
  refine (finsum_mem_congr (t := {(Quotient.mk _ p : G.ShimuraManifold Kinf
    (K ⊓ K.map (MulAut.conj (1 : G.points (FiniteAdeleRing ℤ ℚ))).toMonoidHom))}) ?_
    fun _ _ => rfl).trans (finsum_mem_singleton.trans ?_)
  rotate_left
  · exact congrArg φ (congrArg Quotient.mk'' (show p * (1, 1) = p by simp only [mul_eq_left,
      Prod.mk_eq_one, and_self]))
  · ext z
    obtain ⟨q, rfl⟩ := Quotient.exists_rep z
    show _ = _ ↔ _ = _
    constructor
    · intro hq
      obtain ⟨d, hd, k, hk, hp⟩ := (DoubleCoset.eq _ _ _ _).mp hq
      refine (DoubleCoset.eq _ _ _ _).mpr ⟨d, hd, k, Subgroup.mem_prod.mpr
        ⟨(Subgroup.mem_prod.mp hk).1, Subgroup.mem_inf.mpr ⟨(Subgroup.mem_prod.mp hk).2,
          ⟨k.2, (Subgroup.mem_prod.mp hk).2, by simp only [map_one, MulEquiv.toMonoidHom_eq_coe,
              MonoidHom.coe_coe, MulAut.one_apply]⟩⟩⟩, ?_⟩
      rw [hp]; simp only [mul_left_inj, mul_right_inj, mul_eq_left, Prod.mk_eq_one, and_self]
    · intro hq
      obtain ⟨d, hd, k, hk, hp⟩ := (DoubleCoset.eq _ _ _ _).mp hq
      refine (DoubleCoset.eq _ _ _ _).mpr ⟨d, hd, k, Subgroup.mem_prod.mpr
        ⟨(Subgroup.mem_prod.mp hk).1, (Subgroup.mem_inf.mp (Subgroup.mem_prod.mp hk).2).1⟩, ?_⟩
      rw [hp]; simp only [mul_left_inj, mul_right_inj, left_eq_mul, Prod.mk_eq_one, and_self]

/-- At level `K = 1`, `T(g)φ(x, h) = φ(x, hg⁻¹)`: the fibre of `T_g` over `(x, h)` is the single
point `(x, hg⁻¹)`, so `T(g)` is right translation by `g⁻¹`.
Catalogue: nt-con-geometric-realization-t-g-of-the-hecke-operator-of-a-double. -/
theorem geometricHeckeOperator_bot (g : G.points (FiniteAdeleRing ℤ ℚ))
    (φ : G.ShimuraManifold Kinf ⊥ → ℂ) (p : G.points ℝ × G.points (FiniteAdeleRing ℤ ℚ)) :
    G.geometricHeckeOperator Kinf ⊥ g φ (Quotient.mk _ p) = φ (Quotient.mk _ (p * (1, g⁻¹))) := by
  unfold LinearAlgebraicGroup.geometricHeckeOperator
  refine (finsum_mem_congr (t := {(Quotient.mk _ (p * (1, g⁻¹)) : G.ShimuraManifold Kinf
    ((⊥ : Subgroup (G.points (FiniteAdeleRing ℤ ℚ))) ⊓
      (⊥ : Subgroup (G.points (FiniteAdeleRing ℤ ℚ))).map (MulAut.conj g).toMonoidHom))}) ?_
    fun _ _ => rfl).trans (finsum_mem_singleton.trans ?_)
  rotate_left
  · exact congrArg φ (congrArg Quotient.mk'' (show p * (1, g⁻¹) * (1, 1) = p * (1, g⁻¹) by
      simp only [mul_eq_left, Prod.mk_eq_one, and_self]))
  · ext z
    obtain ⟨q, rfl⟩ := Quotient.exists_rep z
    show _ = _ ↔ _ = _
    constructor
    · intro hq
      obtain ⟨d, hd, k, hk, hp⟩ := (DoubleCoset.eq _ _ _ _).mp hq
      have hk2 : k.2 = 1 := Subgroup.mem_bot.mp (Subgroup.mem_prod.mp hk).2
      refine (DoubleCoset.eq _ _ _ _).mpr ⟨d, hd, (k.1, 1), Subgroup.mem_prod.mpr
        ⟨(Subgroup.mem_prod.mp hk).1, one_mem _⟩, ?_⟩
      rw [hp]; ext <;> simp only [mul_assoc, Prod.fst_mul, mul_one, one_mul, Subgroup.coe_mul,
          Units.val_mul, Prod.snd_mul, hk2, mul_inv_cancel]
    · intro hq
      rw [hq]
      exact congrArg Quotient.mk'' (show p * (1, g⁻¹) * (1, g) = p by simp only [mul_assoc,
          Prod.mk_mul_mk, mul_one, inv_mul_cancel, mul_eq_left, Prod.mk_eq_one, and_self])

end LocallySymmetricNeat.Sanity
