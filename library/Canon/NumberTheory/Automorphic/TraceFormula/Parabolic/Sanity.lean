import Canon.NumberTheory.Automorphic.TraceFormula.Parabolic
import Canon.AlgebraicGeometry.Group.Reductive.ParabolicSubgroup.Sanity
import Canon.NumberTheory.Automorphic.TraceFormula.SplitComponent.Sanity

open CategoryTheory AlgebraicGroup NumberField Matrix.GeneralLinearGroup
open AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.AffineGroupScheme.ClosedSubgroup
open AlgebraicGeometry.AffineGroupScheme.Example AlgebraicGeometry.AffineGroupScheme.TorusExample
open AlgebraicGeometry.AffineGroupScheme.ParabolicExample
open AlgebraicGeometry.AffineGroupScheme.ParabolicSubgroupExample
open AdelicQuotient.Sanity SplitComponent.Sanity
open scoped NumberField.AdeleRing

noncomputable section

namespace TraceFormulaParabolicSanity

/-- The composition `(1, …, 1)` puts `k` in block `k`. -/
theorem ones_index {n : ℕ} (k : Fin n) : ((Composition.ones n).index k : ℕ) = k := by
  have h := (Composition.ones n).index_embedding ⟨k, by rw [Composition.ones_length]; exact k.2⟩
    ⟨0, by rw [Composition.ones_blocksFun]; exact one_pos⟩
  rw [Composition.ones_embedding] at h
  exact congrArg Fin.val h

/-- The composition `(n)` has a single block. -/
theorem single_index_eq {n : ℕ} (h : 0 < n) (i j : Fin n) :
    (Composition.single n h).index i = (Composition.single n h).index j := by
  ext
  have := ((Composition.single n h).index i).2
  have := ((Composition.single n h).index j).2
  simp only [Composition.single_length] at *
  omega

/-- `(1, 1)` separates `0` and `1`. -/
theorem ones_index_lt : (Composition.ones 2).index 0 < (Composition.ones 2).index 1 := by
  rw [Fin.lt_def, ones_index, ones_index]
  decide

/-- A `1 × 1` diagonal block of `(1, 1)` has determinant its diagonal entry. -/
theorem det_toSquareBlock_ones {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (k : Fin (Composition.ones 2).length) (j : Fin 2) (hj : (Composition.ones 2).index j = k) :
    (M.toSquareBlock (Composition.ones 2).index k).det = M j j :=
  letI : Unique {a // (Composition.ones 2).index a = k} :=
    ⟨⟨⟨j, hj⟩⟩, fun a => Subtype.ext (Fin.ext (by
      have h := congrArg Fin.val (a.2.trans hj.symm)
      rwa [ones_index, ones_index] at h))⟩
  (Matrix.det_unique _).trans rfl

/-- The one block of `(n)` is the whole matrix. -/
theorem det_toSquareBlock_single {R : Type*} [CommRing R] {n : ℕ} (h : 0 < n)
    (M : Matrix (Fin n) (Fin n) R) (k : Fin (Composition.single n h).length) :
    (M.toSquareBlock (Composition.single n h).index k).det = M.det :=
  Matrix.det_submatrix_equiv_self (Equiv.subtypeUnivEquiv fun a => Fin.ext (by
    have := ((Composition.single n h).index a).2
    have := k.2
    simp only [Composition.single_length] at *
    omega)) M

/-- The point `w = [[0,1],[1,0]] ∈ GL₂(𝔽₂)`. -/
private def wPt : (GL2Model.GL2 (ZMod 2)).obj (CommAlgCat.of (ZMod 2) (ZMod 2)) :=
  (GL2Model.glMatEquiv (ZMod 2) 2 (CommAlgCat.of (ZMod 2) (ZMod 2))).symm
    (⟨!![0, 1; 1, 0], !![0, 1; 1, 0],
      by simp only [Matrix.mul_fin_two, Matrix.one_fin_two, mul_zero, mul_one, zero_add, add_zero],
      by simp only [Matrix.mul_fin_two, Matrix.one_fin_two, mul_zero, mul_one, zero_add,
        add_zero]⟩ : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ)

open GL2Model in
/-- Both off-diagonal entries of a point of `T(R)` are `0`. -/
private theorem entries_of_mem_range_torus (R : CommAlgCat.{0} (ZMod 2))
    (g : (GL2Model.GL2 (ZMod 2)).obj R) (h : g ∈ (GL2Model.torus.ι.app R).hom.range) :
    ((GL2Model.glMatEquiv (ZMod 2) 2 R g : (Matrix (Fin 2) (Fin 2) R)ˣ) :
        Matrix (Fin 2) (Fin 2) R) 1 0 = 0 ∧
      ((GL2Model.glMatEquiv (ZMod 2) 2 R g : (Matrix (Fin 2) (Fin 2) R)ˣ) :
        Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := by
  obtain ⟨t, rfl⟩ := h
  erw [glMatEquiv_ιT]
  simp [diagT, bmat]

/-- `w = [[0,1],[1,0]] ∈ GL₂(𝔽₂)` has upper right entry `1`. -/
theorem wPt_apply_zero_one :
    ((GL2Model.glMatEquiv (ZMod 2) 2 (CommAlgCat.of (ZMod 2) (ZMod 2))
      wPt :
      (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ) : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 = 1 := by
  rw [wPt, MulEquiv.apply_symm_apply]
  rfl

/-- `w = [[0,1],[1,0]] ∈ GL₂(𝔽₂)` has lower left entry `1`. -/
theorem wPt_apply_one_zero :
    ((GL2Model.glMatEquiv (ZMod 2) 2 (CommAlgCat.of (ZMod 2) (ZMod 2))
      wPt :
      (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ) : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 = 1 := by
  rw [wPt, MulEquiv.apply_symm_apply]
  rfl

/-- `w ∉ T(𝔽₂)`: it is not diagonal. -/
theorem wPt_not_mem_torus :
    wPt ∉ (GL2Model.torus.ι.app (.of (ZMod 2) (ZMod 2))).hom.range :=
  fun h => by
    have h' := (entries_of_mem_range_torus _ _ h).2
    rw [wPt_apply_zero_one] at h'
    exact one_ne_zero h'

/-- `u = [[1,1],[0,1]]`. -/
def upperU : GL (Fin 2) ℚ := .mkOfDetNeZero !![1, 1; 0, 1] (by
  simp only [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero, ne_eq, one_ne_zero,
    not_false_eq_true])

/-- `l = [[1,0],[1,1]]`. -/
def lowerL : GL (Fin 2) ℚ := .mkOfDetNeZero !![1, 0; 1, 1] (by
  simp only [Matrix.det_fin_two_of, mul_one, sub_zero, ne_eq, one_ne_zero, not_false_eq_true])

/-- `d = diag(1, 2)`. -/
def diagD : GL (Fin 2) ℚ := .mkOfDetNeZero !![1, 0; 0, 2] (by
  simp only [Matrix.det_fin_two_of, one_mul, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true])

/-- `s = diag(2, 2)`. -/
def scalarS : GL (Fin 2) ℚ := .mkOfDetNeZero (Matrix.scalar (Fin 2) 2) (by
  simp only [Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff])

/-- `𝔾_m → 1`. -/
def toTrivial : unitsFunctor ⟶ trivialFunctor ℚ where
  app _ := GrpCat.ofHom 1
  naturality _ _ _ := rfl

/-- Conjugation by `1` is the identity on points. -/
theorem map_conj_one {K : Type} [Field K] {G : CommAlgCat.{0} K ⥤ GrpCat.{0}}
    (R : CommAlgCat.{0} K) (S : Subgroup (G.obj R)) :
    S.map (MulAut.conj ((G.map (CommAlgCat.ofHom (Algebra.ofId K R))).hom 1)).toMonoidHom =
      S := by
  ext x
  simp only [map_one, MulEquiv.toMonoidHom_eq_coe, Subgroup.mem_map, MonoidHom.coe_coe,
    MulAut.one_apply, exists_eq_right]

/-- `K = 1 ≤ 𝔾_m(𝔸_ℚ)`: a closed embedding is injective on points. -/
def gmCompact : NormOneAdelicSubgroup (multiplicativeGroup ℚ) where
  carrier := ⊥
  mem_normOne H h hh := by
    have : h = 1 := GL2Model.injective_app_of_isClosedEmbedding H.isClosedEmbedding _
      (by rw [map_one]; exact Subgroup.mem_bot.mp hh)
    rw [this]
    exact one_mem _

/-- `𝔾_m(𝔸) = 𝔾_m(𝔸) · 1`. -/
theorem gmDecomp : ∀ x : (multiplicativeGroup ℚ).obj (.of ℚ 𝔸[ℚ]),
    ∃ p, ∃ k ∈ gmCompact.carrier,
      x = ((selfSub (multiplicativeGroup ℚ)).ι.app _).hom p * k :=
  fun x => ⟨x, 1, one_mem _, (mul_one _).symm⟩

/-- The trivial group over `ℚ`: `P₀ = 1`, `K = 1`. -/
def trivialIwasawa : NormOneIwasawaDatum (trivialGroup ℚ) where
  carrier := ⊤
  mem_normOne H h _ := by
    have : h = 1 := GL2Model.injective_app_of_isClosedEmbedding H.isClosedEmbedding _
      (@Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit)) _ _)
    rw [this]
    exact one_mem _
  minimalParabolic := selfSub _
  isMinimalParabolic := isMinimalParabolic_self_trivialGroup ℚ
  exists_mul x := ⟨x, 1, Subgroup.mem_top _, (mul_one _).symm⟩

/-- Degenerate: for the trivial group, `1 ∈ F(1)`. -/
theorem trivialGroup_mem_parabolicSubgroupsContaining :
    (fun R => ((selfSub (trivialGroup ℚ)).ι.app R).hom.range) ∈
      parabolicSubgroupsContaining (selfSub (trivialGroup ℚ)) :=
  ⟨_, isParabolic_self_trivialGroup ℚ, fun _ => le_rfl, rfl⟩

/-- Non-member: `T ∉ F(GL₂)`: a parabolic containing `GL₂` has the point
`w ∉ T(𝔽₂)`. -/
theorem torus_not_mem_parabolicSubgroupsContaining :
    (fun R => (GL2Model.torus.ι.app R).hom.range) ∉
      parabolicSubgroupsContaining (selfSub (GL2Model.GL2 (ZMod 2))) := by
  rintro ⟨Q, -, hle, hS⟩
  have h := hle (.of (ZMod 2) (ZMod 2)) ⟨wPt, rfl⟩
  have hT : (GL2Model.torus.ι.app (.of (ZMod 2) (ZMod 2))).hom.range =
      (Q.ι.app (.of (ZMod 2) (ZMod 2))).hom.range := congrFun hS _
  rw [← hT] at h
  exact wPt_not_mem_torus h

/-- Restriction along `𝟙` fixes the identity character of `𝔾_m`. -/
theorem restrictCharacters_id_unitsCharacter :
    restrictCharacters (𝟙 unitsFunctor) (Additive.ofMul unitsCharacter) =
      Additive.ofMul unitsCharacter :=
  rfl

/-- `𝔞_{𝔾_m} → 𝔞_{𝔾_m}` along `𝟙` fixes `H(2_∞) ≠ 0`. -/
theorem splitComponentRestriction_id_apply :
    splitComponentRestriction (𝟙 unitsFunctor)
        (harishChandraMap unitsFunctor twoAtInfinity).toAdd =
      (harishChandraMap unitsFunctor twoAtInfinity).toAdd :=
  rfl

/-- Agreement: `𝔞_G^G` is the kernel of the identity. -/
theorem relativeSplitComponentSpace_id :
    relativeSplitComponentSpace (𝟙 unitsFunctor) =
      LinearMap.ker (LinearMap.id : SplitComponentSpace unitsFunctor →ₗ[ℝ] _) :=
  congrArg LinearMap.ker (LinearMap.ext fun _ => AddMonoidHom.ext fun _ => rfl)

/-- Degenerate: `𝔞_G^G ≠ 𝔞_G` for `G = 𝔾_m` (it is `0`). -/
theorem relativeSplitComponentSpace_id_ne_top :
    relativeSplitComponentSpace (𝟙 unitsFunctor) ≠ ⊤ := by
  intro h
  have hX : (harishChandraMap unitsFunctor twoAtInfinity).toAdd ∈
      relativeSplitComponentSpace (𝟙 unitsFunctor) := h ▸ Submodule.mem_top
  have h0 := LinearMap.mem_ker.mp hX
  have h1 : (harishChandraMap unitsFunctor twoAtInfinity).toAdd = 0 :=
    AddMonoidHom.ext fun χ => DFunLike.congr_fun h0 χ
  exact harishChandraMap_units_ne_one (Multiplicative.toAdd.injective h1)

/-- `𝔞_{𝔾_m}^{1} = 𝔞_{𝔾_m}` (`𝔞_1 = 0`). -/
theorem relativeSplitComponentSpace_toTrivial : relativeSplitComponentSpace toTrivial = ⊤ := by
  have := subsingleton_splitComponentSpace_trivial
  exact (Submodule.eq_top_iff'.mpr fun _ => LinearMap.mem_ker.mpr (Subsingleton.elim _ _))

/-- Guard: `H_P(pk) = H_P(p)` for every factorisation `x = pk`. -/
theorem heightMap_eq {F : Type} [Field F] [NumberField F] {G : CommAlgCat.{0} F ⥤ GrpCat.{0}}
    [(G ⋙ forget GrpCat).IsCorepresentable] (K : NormOneAdelicSubgroup G) (P : ClosedSubgroup G)
    (hP : ∀ x : G.obj (.of F 𝔸[F]), ∃ p, ∃ k ∈ K.carrier, x = (P.ι.app _).hom p * k)
    (x : G.obj (.of F 𝔸[F])) (p : P.group.obj (.of F 𝔸[F])) (k : G.obj (.of F 𝔸[F]))
    (hk : k ∈ K.carrier) (hx : x = (P.ι.app _).hom p * k) :
    K.heightMap P hP x = harishChandraMap P.group p := by
  obtain ⟨k', hk', hx'⟩ := Classical.choose_spec (hP x)
  have e : (P.ι.app _).hom (Classical.choose (hP x)) = (P.ι.app _).hom p * k * k'⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, ← hx']
    exact hx
  have hmem : (P.ι.app _).hom (p⁻¹ * Classical.choose (hP x)) ∈ K.carrier := by
    rw [map_mul, map_inv, e]
    simp only [mul_assoc, inv_mul_cancel_left]
    exact mul_mem hk (inv_mem hk')
  have h1 := K.mem_normOne P _ hmem
  rw [← ker_harishChandraMap, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h1
  exact h1.symm

/-- Guard: the factorisation exists, and every one gives the value of `H_P`. -/
theorem heightMap_guard {F : Type} [Field F] [NumberField F] {G : CommAlgCat.{0} F ⥤ GrpCat.{0}}
    [(G ⋙ forget GrpCat).IsCorepresentable] (K : NormOneAdelicSubgroup G) (P : ClosedSubgroup G)
    (hP : ∀ x : G.obj (.of F 𝔸[F]), ∃ p, ∃ k ∈ K.carrier, x = (P.ι.app _).hom p * k)
    (x : G.obj (.of F 𝔸[F])) :
    (∃ p, ∃ k ∈ K.carrier, x = (P.ι.app _).hom p * k) ∧ ∀ p, ∀ k ∈ K.carrier,
      x = (P.ι.app _).hom p * k → K.heightMap P hP x = harishChandraMap P.group p :=
  ⟨hP x, fun p k hk hx => heightMap_eq K P hP x p k hk hx⟩

/-- Characterisation: the datum's `G(𝔸) = P₀(𝔸) K` feeds `H_{P₀}`, and
`H_{P₀}(p₀ k) = H_{P₀}(p₀)`. Catches the factorisation written `K P₀(𝔸)`. -/
theorem heightMap_minimalParabolic {F : Type} [Field F] [NumberField F]
    {G : CommAlgCat.{0} F ⥤ GrpCat.{0}} [(G ⋙ forget GrpCat).IsCorepresentable]
    (I : NormOneIwasawaDatum G) (p : I.minimalParabolic.group.obj (.of F 𝔸[F]))
    (k : G.obj (.of F 𝔸[F])) (hk : k ∈ I.carrier) :
    I.toNormOneAdelicSubgroup.heightMap I.minimalParabolic I.exists_mul
        ((I.minimalParabolic.ι.app _).hom p * k) = harishChandraMap I.minimalParabolic.group p :=
  heightMap_eq I.toNormOneAdelicSubgroup _ I.exists_mul _ p k hk rfl

/-- Test (`GL(1)`, `P = G`, `K = 1`): `⟨H_P(2_∞), id⟩ = log 2`. -/
theorem heightMap_twoAtInfinity :
    (gmCompact.heightMap (selfSub (multiplicativeGroup ℚ)) gmDecomp twoAtInfinity).toAdd
      (Additive.ofMul (unitsCharacter : Character (multiplicativeGroup ℚ))) = Real.log 2 := by
  rw [heightMap_eq gmCompact _ gmDecomp twoAtInfinity twoAtInfinity 1 (one_mem _)
    (mul_one _).symm]
  exact harishChandraMap_twoAtInfinity

/-- Non-instance: no `NormOneAdelicSubgroup` of `𝔾_m` over `ℚ` is all of `𝔸_ℚ^×`:
the idèle `2_∞` has content `2`, so `H_G(2_∞) ≠ 0`. Catches the law
`K ∩ H(𝔸) ⊆ H(𝔸)¹` dropped. -/
theorem normOneAdelicSubgroup_carrier_ne_top
    (K : NormOneAdelicSubgroup (multiplicativeGroup ℚ)) : K.carrier ≠ ⊤ := by
  intro hK
  have h := K.mem_normOne (selfSub _) twoAtInfinity (hK ▸ Subgroup.mem_top _)
  rw [← ker_harishChandraMap] at h
  exact harishChandraMap_units_ne_one h

/-- `u ∈ P_{(1,1)}` (upper triangular). -/
theorem upperU_mem_standardParabolic : upperU ∈ standardParabolic (Composition.ones 2) ℚ := by
  intro i j hij
  have hji : (j : ℕ) < i := by
    have := Fin.lt_def.mp hij
    rwa [ones_index, ones_index] at this
  fin_cases i <;> fin_cases j <;> first | exact absurd hji (by decide) | rfl

/-- Non-instance: `l ∉ P_{(1,1)}`. -/
theorem lowerL_not_mem_standardParabolic :
    lowerL ∉ standardParabolic (Composition.ones 2) ℚ := by
  intro h
  have h' : (lowerL : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 := h ones_index_lt
  exact one_ne_zero h'

/-- Degenerate: `P_{(2)} = GL₂`. -/
theorem standardParabolic_single : standardParabolic (Composition.single 2 two_pos) ℚ = ⊤ :=
  eq_top_iff.mpr fun _ _ i j hij => (hij.ne (single_index_eq two_pos j i)).elim

/-- `d = diag(1,2) ∈ M_{(1,1)}`. -/
theorem diagD_mem_standardLevi : diagD ∈ standardLevi (Composition.ones 2) ℚ := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl

/-- Non-instance: `u ∉ M_{(1,1)}`. -/
theorem upperU_not_mem_standardLevi : upperU ∉ standardLevi (Composition.ones 2) ℚ := by
  intro h
  have h' : (upperU : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 0 := h 0 1 ones_index_lt.ne
  exact one_ne_zero h'

/-- `u ∈ N_{(1,1)}`. -/
theorem upperU_mem_standardUnipotentRadical :
    upperU ∈ standardUnipotentRadical (Composition.ones 2) ℚ := by
  refine ⟨upperU_mem_standardParabolic, fun i j hij => ?_⟩
  have hij' : (i : ℕ) = j := by
    have := congrArg Fin.val hij
    rwa [ones_index, ones_index] at this
  fin_cases i <;> fin_cases j <;> first | exact absurd hij' (by decide) | rfl

/-- Non-instance: `d ∉ N_{(1,1)}` (its diagonal blocks are not `1`). -/
theorem diagD_not_mem_standardUnipotentRadical :
    diagD ∉ standardUnipotentRadical (Composition.ones 2) ℚ := by
  intro h
  have h' : (diagD : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = 1 := h.2 1 1 rfl
  norm_num [diagD] at h'

/-- Degenerate: `N_{(2)} = 1`, so `u ∉ N_{(2)}`. -/
theorem upperU_not_mem_standardUnipotentRadical_single :
    upperU ∉ standardUnipotentRadical (Composition.single 2 two_pos) ℚ := by
  intro h
  have h' : (upperU : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = (1 : Matrix (Fin 2) (Fin 2) ℚ) 0 1 :=
    h.2 0 1 (single_index_eq two_pos 0 1)
  norm_num [upperU] at h'

/-- Agreement: `A_{(2)}` is the centre `Z(GL₂(ℚ))`. -/
theorem standardSplitComponent_single :
    standardSplitComponent (Composition.single 2 two_pos) ℚ =
      Subgroup.center (GL (Fin 2) ℚ) := by
  have hL : ∀ g : GL (Fin 2) ℚ, g ∈ standardLevi (Composition.single 2 two_pos) ℚ :=
    fun _ i j h => (h (single_index_eq two_pos i j)).elim
  ext g
  constructor
  · intro hg
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hg
    exact Subgroup.mem_center_iff.mpr fun h =>
      congrArg Subtype.val (Subgroup.mem_center_iff.mp hx ⟨h, hL h⟩)
  · intro hg
    exact Subgroup.mem_map.mpr ⟨⟨g, hL g⟩, Subgroup.mem_center_iff.mpr fun h =>
      Subtype.ext (Subgroup.mem_center_iff.mp hg h), rfl⟩

/-- `s = diag(2,2) ∈ A_{(2)}`. -/
theorem scalarS_mem_standardSplitComponent :
    scalarS ∈ standardSplitComponent (Composition.single 2 two_pos) ℚ := by
  rw [standardSplitComponent_single]
  exact Subgroup.mem_center_iff.mpr fun g => Units.ext
    (Matrix.scalar_commute (2 : ℚ) (fun r => Commute.all _ r) _).eq.symm

/-- Non-instance: `d = diag(1,2) ∉ A_{(2)}`. -/
theorem diagD_not_mem_standardSplitComponent :
    diagD ∉ standardSplitComponent (Composition.single 2 two_pos) ℚ := by
  rw [standardSplitComponent_single]
  intro h
  have := congrArg (fun y : GL (Fin 2) ℚ => (y : Matrix (Fin 2) (Fin 2) ℚ) 0 1)
    (Subgroup.mem_center_iff.mp h upperU)
  simp only [Units.val_mul] at this
  have hD : (diagD : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 0; 0, 2] := rfl
  have hU : (upperU : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 1; 0, 1] := rfl
  rw [hD, hU] at this
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at this

/-- `d = diag(1,2) ∈ A_{(1,1)}`, the diagonal torus. -/
theorem diagD_mem_standardSplitComponent_ones :
    diagD ∈ standardSplitComponent (Composition.ones 2) ℚ := by
  refine Subgroup.mem_map.mpr ⟨⟨diagD, diagD_mem_standardLevi⟩,
    Subgroup.mem_center_iff.mpr fun g => Subtype.ext (Units.ext ?_), rfl⟩
  have h01 : ((g : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 0 := g.2 0 1 ones_index_lt.ne
  have h10 : ((g : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 :=
    g.2 1 0 ones_index_lt.ne'
  have hD : (diagD : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 0; 0, 2] := rfl
  simp only [Subgroup.coe_mul, Units.val_mul, hD]
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_comm, one_mul,
      mul_one, zero_mul, mul_zero, add_zero, zero_add, h01, h10]

/-- `χ₂(diag(1, 2)) = 2` for `c = (1, 1)`, the second diagonal block. -/
theorem standardLeviBlockDet_diagD_one :
    (standardLeviBlockDet (Composition.ones 2) ℚ ⟨1, by decide⟩
      ⟨diagD, diagD_mem_standardLevi⟩ : ℚ) = 2 :=
  det_toSquareBlock_ones _ _ 1 (Fin.ext (ones_index 1))

/-- `χ₁(diag(1, 2)) = 1` for `c = (1, 1)`, the first diagonal block. Catches
`χ_i = det` (which is `2`). -/
theorem standardLeviBlockDet_diagD_zero :
    (standardLeviBlockDet (Composition.ones 2) ℚ ⟨0, by decide⟩
      ⟨diagD, diagD_mem_standardLevi⟩ : ℚ) = 1 :=
  det_toSquareBlock_ones _ _ 0 (Fin.ext (ones_index 0))

/-- Agreement: for `c = (n)` the one block is the whole matrix, so `χ₁ = det` on
`M_{(n)} = GL_n`. -/
theorem standardLeviBlockDet_single {n : ℕ} (h : 0 < n) (k : Fin (Composition.single n h).length)
    (g : standardLevi (Composition.single n h) ℚ) :
    standardLeviBlockDet (Composition.single n h) ℚ k g =
      Matrix.GeneralLinearGroup.det (g : GL (Fin n) ℚ) :=
  Units.ext ((det_toSquareBlock_single h _ k).trans
    (Matrix.GeneralLinearGroup.val_det_apply _).symm)

/-- Naturality in `R`: along `φ : R →+* S`, `χ_i(φ(m)) = φ(χ_i(m))`. -/
theorem standardLeviBlockDet_map {n : ℕ} (c : Composition n) {R S : Type*} [CommRing R]
    [CommRing S] (φ : R →+* S) (i : Fin c.length) (g : standardLevi c R) :
    standardLeviBlockDet c S i ⟨Matrix.GeneralLinearGroup.map φ g, fun a b h => by
      change φ _ = 0
      rw [g.2 a b h, map_zero]⟩ =
      Units.map φ (standardLeviBlockDet c R i g) :=
  Units.ext (RingHom.map_det φ _).symm

end TraceFormulaParabolicSanity
