import Canon.Lemmas.OblomkovRozansky.GeneratorEquations
import Canon.Lemmas.OblomkovRozansky.GeneratorExistence
import Canon.Lemmas.OblomkovRozansky.GeneratorUniqueness
import Canon.Lemmas.RefinedNotions.OblomkovRozansky.CrossingPages
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.StrandWord
import Canon.MatrixFactorization.Equivariant.Strict
import Canon.OblomkovRozansky.Generators
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests of the unit and of the crossings

In rank one the trivial factorization is the unit and the zero factorization is not. A
stabilisation has rank `2` to the number of equations, on the line the matrix factorization of
zero by the coordinate is one, and on the plane that of `x y` by `x` and `y`. Every equation has
the weight opposite to that of its generator, up to the degree `t` of the differential. At `g₁ =
g₂ = 1` the equation of a crossing is the difference of two diagonal entries of `X`. A negative
crossing is never a positive one.

The unit and both crossings exist in every rank and are unique up to isomorphism in the homotopy
category. For two strands the potential factors through the equations, with the sign reversed
there is no stabilisation, and no crossing is the unit. A correction may raise the Koszul degree.
The generators of the entries of `X̃` reduce the unit to an even vector of trivial weight, a
negative crossing with equal tori to an odd one of weight `λ⁻¹`, a positive one to one of weight
`λ⁻¹ a_i a_{i+1}⁻¹`.

The negative crossing is the inverse of the positive one.  For two strands the positive crossing
twisted by the inverse character is not.  The matrix of p. 67, read by the rule of p. 14, gives the
crossings of the same signs.
-/

noncomputable section

open Matrix MatrixFactorization CategoryTheory

namespace OblomkovRozansky.GeneratorsSanity

section Stabilisation

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {ι : Type} [Fintype ι] [LinearOrder ι]

/-- A stabilisation has rank `2` to the number of equations. -/
theorem finrank_of_isKoszulStabilisation {row : ι → S.Point → ℂ}
    {χ : ι → StrongGroup G n ℓ → ℂˣ} {χ₀ : StrongGroup G n ℓ → ℂˣ} {p₀ : ℕ}
    {X : MixedFactorization S F} (h : IsKoszulStabilisation row χ χ₀ p₀ X) :
    Module.finrank ℂ X.carrier = 2 ^ Fintype.card ι := by
  obtain ⟨e, -⟩ := h
  rw [Module.finrank_eq_card_basis e, Fintype.card_finset]

omit [Fintype ι] in
/-- The degree zero generator has parity `p₀` and character `χ₀`. -/
theorem exists_bottom {row : ι → S.Point → ℂ}
    {χ : ι → StrongGroup G n ℓ → ℂˣ} {χ₀ : StrongGroup G n ℓ → ℂˣ} {p₀ : ℕ}
    {X : MixedFactorization S F} (h : IsKoszulStabilisation row χ χ₀ p₀ X) :
    ∃ w : X.carrier, w ≠ 0 ∧ X.sign w = (-1 : ℂ) ^ p₀ • w ∧
      ∀ s, X.rep (strongIncl G n ℓ s) w = (χ₀ s : ℂ) • w := by
  obtain ⟨e, h1, h2, -⟩ := h
  exact ⟨e ∅, e.ne_zero ∅, by simpa using h2 ∅, fun s => by simpa using h1 s ∅⟩

omit [Fintype ι] in
/-- Where an equation does not vanish, neither does the differential. -/
theorem diff_ne_zero_of_row_ne_zero {row : ι → S.Point → ℂ}
    {χ : ι → StrongGroup G n ℓ → ℂˣ} {χ₀ : StrongGroup G n ℓ → ℂˣ} {p₀ : ℕ}
    {X : MixedFactorization S F} (h : IsKoszulStabilisation row χ χ₀ p₀ X) {a : ι}
    {z : S.Point} (ha : row a z ≠ 0) : X.diff ∅ z ≠ 0 := by
  obtain ⟨e, -, -, h3, -⟩ := h
  intro h0
  have h := h3 z {a} ∅ (by simp)
  simp [h0, koszulCoeff, Forms.shuffle] at h
  exact ha h.symm

omit [Fintype ι] in
/-- The contraction of the generator of two equations: each is replaced by its function, with
the sign of the generator passed over. -/
theorem koszulCoeff_pair (row : ι → S.Point → ℂ) (z : S.Point) {a b : ι} (hab : a < b) :
    koszulCoeff row z {a, b} {b} = row a z ∧ koszulCoeff row z {a, b} {a} = -row b z := by
  have hba : ¬ b < a := hab.le.not_gt
  have ea : ({a, b} : Finset ι).erase a = {b} := by simp [hab.ne]
  have eb : ({a, b} : Finset ι).erase b = {a} := by
    rw [Finset.pair_comm]; simp [hab.ne']
  constructor <;>
    simp [koszulCoeff, Finset.sum_pair hab.ne, ea, eb, Forms.shuffle, Finset.filter_singleton,
      hab, hba, hab.ne, hab.ne']

/-- The differential without corrections squares to the potential at every point. -/
theorem diff_empty_sq (X : MixedFactorization S F) (z : S.Point) (v : X.carrier) :
    X.diff ∅ z (X.diff ∅ z v) = F z • v := by
  have h := congrFun (congrFun (X.total_total _ (BorelSpace.const_mem_cochains v)) ∅) z
  have hce : ∀ m : Finset (Root n ℓ) → S.Point → X.carrier, S.ce X.rep m ∅ z = 0 := fun m => by
    simp only [BorelSpace.ce, BorelSpace.ceOn, Finset.sum_apply, BorelSpace.bracketForm,
      Pi.sub_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    simp [Forms.ext_apply]
  have hact : ∀ m : Finset (Root n ℓ) → S.Point → X.carrier,
      S.act X.sign X.sign X.diff m ∅ z = X.diff ∅ z (m ∅ z) := fun m => by
    simp [BorelSpace.act, Forms.mul]
  simpa [BorelSpace.totalOp, hce, hact, BorelSpace.potentialMul, Forms.single_apply_self] using h

omit [Fintype ι] in
/-- A stabilisation projects equivariantly to the functions on the common zeros of the equations:
there is a form that no correction reaches anywhere and the differential does not reach there. -/
theorem exists_projection {row : ι → S.Point → ℂ}
    {χ : ι → StrongGroup G n ℓ → ℂˣ} {χ₀ : StrongGroup G n ℓ → ℂˣ} {p₀ : ℕ}
    {X : MixedFactorization S F} (h : IsKoszulStabilisation row χ χ₀ p₀ X) :
    ∃ φ : X.carrier →ₗ[ℂ] ℂ, φ ≠ 0 ∧
      (∀ s v, φ (X.rep (strongIncl G n ℓ s) v) = χ₀ s * φ v) ∧
      ∀ T z v, (T = ∅ → ∀ a, row a z = 0) → φ (X.diff T z v) = 0 := by
  classical
  obtain ⟨e, hrep, hsign, hlow, hcor⟩ := h
  have hmul {f : Module.End ℂ X.carrier} {c : Finset ι → ℂ} (hf : ∀ A, f (e A) = c A • e A) (v) :
      e.repr (f v) ∅ = c ∅ * e.repr v ∅ :=
    LinearMap.congr_fun (f := e.coord ∅ ∘ₗ f) (g := c ∅ • e.coord ∅) (e.ext fun A => by
      rcases eq_or_ne A ∅ with rfl | hA
      · simp [hf]
      · simp [hf, Ne.symm hA]) v
  have hz (T) (z) (hT : T = ∅ → ∀ a, row a z = 0) (A) : e.repr (X.diff T z (e A)) ∅ = 0 := by
    rcases eq_or_ne T ∅ with rfl | hT'
    · rcases eq_or_ne A ∅ with rfl | hA
      · have hp := congrArg (fun v => e.repr v ∅) (X.homogeneous.parity ∅ z (e ∅))
        simp only [hmul hsign, hsign, map_smul, Finsupp.smul_apply, smul_eq_mul,
          Finset.card_empty, add_zero, Nat.cast_zero, zpow_one] at hp
        have h2 : (-1 : ℂ) ^ p₀ * (e.repr (X.diff ∅ z (e ∅)) ∅ * 2) = 0 := by
          linear_combination hp
        simpa using h2
      · rw [hlow z A ∅ (by simpa [Finset.card_pos] using Finset.nonempty_iff_ne_empty.2 hA)]
        exact Finset.sum_eq_zero fun a _ => by simp [hT rfl a]
    · exact hcor T hT' z A ∅ (Or.inr rfl)
  refine ⟨e.coord ∅, fun h0 => ?_, fun s v => ?_, fun T z v hT => ?_⟩
  · simpa using LinearMap.congr_fun h0 (e ∅)
  · simpa using hmul (hrep s) v
  · exact LinearMap.congr_fun (f := e.coord ∅ ∘ₗ X.diff T z) (g := 0) (e.ext fun A => hz T z hT A) v

omit [Fintype ι] in
/-- A stabilisation exists only if the potential vanishes at the common zeros of the
equations. -/
theorem potential_eq_zero_of_stabilisation {row : ι → S.Point → ℂ}
    {χ : ι → StrongGroup G n ℓ → ℂˣ} {χ₀ : StrongGroup G n ℓ → ℂˣ} {p₀ : ℕ}
    {X : MixedFactorization S F} (h : IsKoszulStabilisation row χ χ₀ p₀ X)
    {z : S.Point} (hz : ∀ a, row a z = 0) : F z = 0 := by
  obtain ⟨φ, h0, -, hφ⟩ := exists_projection h
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 h0
  have h1 := hφ ∅ z (X.diff ∅ z v) fun _ => hz
  rw [diff_empty_sq, map_smul, smul_eq_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_right hv

/-- An eigenvalue of an operator diagonal in a basis is one of its values there. -/
theorem exists_eq_of_eigen {I : Type*} {W : Type*} [AddCommGroup W] [Module ℂ W]
    (e : Module.Basis I ℂ W) {f : W →ₗ[ℂ] W} {c : I → ℂ} (hf : ∀ A, f (e A) = c A • e A)
    {v : W} (hv : v ≠ 0) {d : ℂ} (hd : f v = d • v) : ∃ A, c A = d := by
  classical
  obtain ⟨A, hA⟩ : ∃ A, e.repr v A ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hv (e.repr.injective (Finsupp.ext fun A => by simpa using hno A))
  refine ⟨A, ?_⟩
  have h : e.coord A ∘ₗ f = c A • e.coord A := e.ext fun B => by
    rcases eq_or_ne B A with rfl | hB
    · simp [hf]
    · simp [hf, hB]
  have h2 := LinearMap.congr_fun h v
  simp only [LinearMap.comp_apply, hd, map_smul, LinearMap.smul_apply, Module.Basis.coord_apply,
    smul_eq_mul] at h2
  exact (mul_right_cancel₀ hA h2).symm

end Stabilisation

section Raising

/-- A point with one copy of the Borel subgroup of `GL₂`, acting trivially. -/
def rootPoint : BorelSpace Unit (⊤ : Subalgebra ℂ (Unit → ℂ)) 2 1 where
  Point := Unit
  action :=
    { smul := fun _ z => z
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  ring := ⊤
  regular_inv _ _ := Algebra.mem_top
  regular_smul _ ha := snd_mem_prodRing ha

/-- The only root. -/
def onlyRoot : Root 2 1 :=
  ⟨0, 0, 1, by decide⟩

theorem eq_onlyRoot : ∀ a : Root 2 1, a = onlyRoot := by
  decide

theorem rootForms_cases (T : Finset (Root 2 1)) : T = ∅ ∨ T = {onlyRoot} := by
  rcases T.eq_empty_or_nonempty with h | ⟨a, ha⟩
  · exact Or.inl h
  · exact Or.inr (Finset.eq_singleton_iff_unique_mem.2
      ⟨eq_onlyRoot a ▸ ha, fun b _ => eq_onlyRoot b⟩)

theorem rootPoint_ce {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (EquivGroup Unit 2 1) W) (m : Finset (Root 2 1) → rootPoint.Point → W)
    (z : rootPoint.Point) :
    rootPoint.ce ρ m ∅ z = 0 ∧
      rootPoint.ce ρ m {onlyRoot} z = rootPoint.lie ρ onlyRoot (m ∅) z := by
  have hb : rootPoint.bracketForm onlyRoot m = 0 := by
    have : IsEmpty {j : Fin 2 // onlyRoot.row < j ∧ j < onlyRoot.col} := ⟨fun j => by
      have h₁ : (0 : ℕ) < (j.1 : ℕ) := j.2.1
      have h₂ : (j.1 : ℕ) < 1 := j.2.2
      omega⟩
    exact Finset.sum_eq_zero fun j _ => isEmptyElim j
  have h : rootPoint.ce ρ m = Forms.ext onlyRoot (rootPoint.lieForm ρ onlyRoot m) := by
    have : Subsingleton (Root 2 1) := ⟨fun a b => (eq_onlyRoot a).trans (eq_onlyRoot b).symm⟩
    simp only [BorelSpace.ce, BorelSpace.ceOn, Finset.mem_univ, Finset.filter_true]
    rw [Fintype.sum_subsingleton _ onlyRoot, hb, sub_zero]
  rw [h]
  simp [Forms.ext_apply, BorelSpace.lieForm]

theorem rootPoint_act {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    (σ : W →ₗ[ℂ] W) (σ' : W' →ₗ[ℂ] W') (d : rootPoint.Field W W')
    (m : Finset (Root 2 1) → rootPoint.Point → W) (z : rootPoint.Point) :
    rootPoint.act σ σ' d m ∅ z = d ∅ z (m ∅ z) ∧
      rootPoint.act σ σ' d m {onlyRoot} z =
        σ' (d ∅ z (σ (m {onlyRoot} z))) + d {onlyRoot} z (m ∅ z) := by
  have hp : ({onlyRoot} : Finset (Root 2 1)).powerset = {∅, {onlyRoot}} := by
    ext T
    rcases rootForms_cases T with rfl | rfl <;> simp
  constructor <;> simp [BorelSpace.act, Forms.mul, hp]

/-- Two characters of `T × T_sc`, neither trivial, whose product is that of the root. -/
def raisingChar (a : Fin 2) : StrongGroup Unit 2 1 →* ℂˣ where
  toFun s := if a = 0 then s.2.2.1 else s.2.2.1⁻¹ * (s.2.1 0 0 * (s.2.1 0 1)⁻¹)
  map_one' := by split <;> simp
  map_mul' s t := by split <;> simp [mul_comm, mul_left_comm, mul_assoc]

/-- The representation on the monomials of two generators with these characters. -/
def raisingRep : Representation ℂ (EquivGroup Unit 2 1) (Finset (Fin 2) → ℂ) :=
  diagRep fun A => ∏ a ∈ A, raisingChar a

/-- A correction from `θ^∅` to `θ^{0,1}`. -/
def raisingField : rootPoint.Field (Finset (Fin 2) → ℂ) (Finset (Fin 2) → ℂ) :=
  Forms.single {onlyRoot} fun _ =>
    (LinearMap.single ℂ (fun _ : Finset (Fin 2) => ℂ) Finset.univ).comp (LinearMap.proj ∅)

theorem raisingField_empty : raisingField ∅ = 0 :=
  Forms.single_apply_ne (Finset.singleton_ne_empty _).symm _

theorem raisingField_root (z : rootPoint.Point) (v : Finset (Fin 2) → ℂ) :
    raisingField {onlyRoot} z v = Pi.single Finset.univ (v ∅) := by
  rw [raisingField, Forms.single_apply_self]
  rfl

theorem raisingChar_mem (A : Finset (Fin 2)) :
    (fun h => ((∏ a ∈ A, raisingChar a) (strongProj Unit 2 1 h) : ℂ)) ∈
      equivGroupRing (⊤ : Subalgebra ℂ (Unit → ℂ)) 2 1 := by
  induction A using Finset.induction_on with
  | empty =>
    convert (equivGroupRing (⊤ : Subalgebra ℂ (Unit → ℂ)) 2 1).one_mem using 1
    funext h
    simp
  | insert a A ha ih =>
    have e : (fun h => ((∏ b ∈ insert a A, raisingChar b) (strongProj Unit 2 1 h) : ℂ)) =
        (fun h => (raisingChar a (strongProj Unit 2 1 h) : ℂ)) *
          fun h => ((∏ b ∈ A, raisingChar b) (strongProj Unit 2 1 h) : ℂ) := by
      funext h
      simp [Finset.prod_insert ha]
    rw [e]
    refine mul_mem ?_ ih
    by_cases h0 : a = 0
    · have hl : (fun h : EquivGroup Unit 2 1 => (h.2.2.1 : ℂ)) ∈
          equivGroupRing (⊤ : Subalgebra ℂ (Unit → ℂ)) 2 1 :=
        Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _))
      convert hl using 1
      funext h
      simp [raisingChar, h0, strongProj_apply]
    · have hl : (fun h : EquivGroup Unit 2 1 => (h.2.2.1 : ℂ)⁻¹) ∈
          equivGroupRing (⊤ : Subalgebra ℂ (Unit → ℂ)) 2 1 :=
        Algebra.subset_adjoin (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      convert mul_mem hl (mul_mem (copyEntry_mem (G := Unit) (R₀ := ⊤) 0 0)
        (copyEntry_inv_mem (G := Unit) (R₀ := ⊤) 0 1)) using 1
      funext h
      simp [raisingChar, h0, strongProj_apply]

theorem raisingField_homogeneous :
    rootPoint.IsHomogeneous raisingRep (diagSign Finset.card)
      raisingRep (diagSign Finset.card) 1 raisingField where
  regular T v := by
    rcases rootForms_cases T with rfl | rfl
    · simp only [raisingField_empty]
      exact Submodule.zero_mem _
    · simp only [raisingField_root]
      exact const_mem_regularMaps _
  parity T z v := by
    rcases rootForms_cases T with rfl | rfl
    · simp [raisingField_empty]
    · funext B
      rw [raisingField_root, raisingField_root]
      by_cases hB : B = Finset.univ <;> simp [hB]
  equivariant s T z v := by
    rcases rootForms_cases T with rfl | rfl
    · simp [raisingField_empty]
    · rw [raisingField_root, raisingField_root]
      funext B
      by_cases hB : B = Finset.univ
      · simp [raisingRep, hB, strongProj_strongIncl, monomialWeight, rootWeight, onlyRoot,
          Fin.prod_univ_two,
          raisingChar]
        field_simp
      · simp [raisingRep, hB]

theorem raisingField_total
    (m : Finset (Root 2 1) → rootPoint.Point → Finset (Fin 2) → ℂ) :
    rootPoint.totalOp raisingRep (diagSign Finset.card) raisingField
      (rootPoint.totalOp raisingRep (diagSign Finset.card) raisingField
        m) = 0 := by
  have e : ∀ x z, rootPoint.totalOp raisingRep (diagSign Finset.card)
      raisingField x ∅ z = 0 := fun x z => by
    simp [BorelSpace.totalOp, (rootPoint_ce _ x z).1, (rootPoint_act _ _ _ x z).1,
      raisingField_empty]
  funext T z
  rcases rootForms_cases T with rfl | rfl
  · exact e _ z
  · conv_lhs => rw [BorelSpace.totalOp]
    rw [Pi.add_apply, Pi.add_apply, (rootPoint_ce _ _ z).2, (rootPoint_act _ _ _ _ z).2,
      raisingField_empty, funext (e m)]
    rw [show (fun _ : rootPoint.Point => (0 : Finset (Fin 2) → ℂ)) = 0 from rfl,
      BorelSpace.lie_zero]
    simp

/-- The factorization of zero with this correction and no differential. -/
def raisingObject : MixedFactorization rootPoint 0 where
  carrier := Finset (Fin 2) → ℂ
  rep := raisingRep
  rational := isRationalRep_diagRep raisingChar_mem
  sign := diagSign Finset.card
  sign_sign := diagSign_diagSign
  sign_rep := diagSign_diagRep
  diff := raisingField
  homogeneous := raisingField_homogeneous
  filtered := ⟨2, fun k => if k = 0 then ⊤ else if k = 1 then
      LinearMap.ker (LinearMap.proj ∅ : (Finset (Fin 2) → ℂ) →ₗ[ℂ] ℂ) else ⊥, rfl, rfl,
    fun i j hij => by
      rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp_all,
    fun k h v hv => by rcases k with _ | _ | k <;> simp_all [raisingRep],
    fun k v hv => by rcases k with _ | _ | k <;> simp_all,
    fun T hT z k v hv => by
      rcases rootForms_cases T with rfl | rfl
      · exact absurd rfl hT
      · rcases k with _ | _ | k <;> simp_all [raisingField_root, Finset.univ_eq_empty_iff]⟩
  total_total := fun m _ => by
    rw [raisingField_total]
    funext T z
    simp [BorelSpace.potentialMul]

theorem raisingObject_stabilisation :
    IsKoszulStabilisation (fun (_ : Fin 2) (_ : rootPoint.Point) => (0 : ℂ))
      (fun a s => raisingChar a s) (fun _ => 1) 0 raisingObject := by
  refine ⟨Pi.basisFun ℂ (Finset (Fin 2)), fun s A => ?_, fun A => ?_, fun z A A' _ => ?_,
    fun T hT z A A' hA => ?_⟩
  · show raisingRep (strongIncl Unit 2 1 s) (Pi.basisFun ℂ (Finset (Fin 2)) A) =
      ((1 * ∏ a ∈ A, raisingChar a s : ℂˣ) : ℂ) • Pi.basisFun ℂ (Finset (Fin 2)) A
    rw [Pi.basisFun_apply, raisingRep, diagRep_single, strongProj_strongIncl]
    simp [MonoidHom.finsetProd_apply]
  · show diagSign Finset.card (Pi.basisFun ℂ (Finset (Fin 2)) A) =
      (-1 : ℂ) ^ (0 + A.card) • Pi.basisFun ℂ (Finset (Fin 2)) A
    rw [Pi.basisFun_apply, zero_add]
    exact diagSign_single A
  · show (Pi.basisFun ℂ (Finset (Fin 2))).repr
      (raisingField ∅ z (Pi.basisFun ℂ (Finset (Fin 2)) A)) A' = _
    rw [raisingField_empty]
    simp [koszulCoeff]
  · show (Pi.basisFun ℂ (Finset (Fin 2))).repr
      (raisingField T z (Pi.basisFun ℂ (Finset (Fin 2)) A)) A' = 0
    rcases rootForms_cases T with rfl | rfl
    · exact absurd rfl hT
    · rw [Pi.basisFun_apply, Pi.basisFun_repr, raisingField_root]
      by_cases h0 : A = ∅
      · subst h0
        rcases hA with hA | rfl
        · simp at hA
        · exact Pi.single_eq_of_ne Finset.univ_nonempty.ne_empty.symm _
      · simp [Pi.single_apply, Ne.symm h0]

/-- Corrections may raise `|A|`: a stabilisation of two zero equations has one from the degree
zero generator, the only invariant monomial, to the top one. -/
theorem exists_raising_correction :
    ∃ X : MixedFactorization rootPoint 0,
      IsKoszulStabilisation (fun (_ : Fin 2) (_ : rootPoint.Point) => (0 : ℂ))
        (fun a s => raisingChar a s) (fun _ => 1) 0 X ∧
      ∃ (z : rootPoint.Point) (v : X.carrier), (∀ s, X.rep (strongIncl Unit 2 1 s) v = v) ∧
        X.diff {onlyRoot} z v ≠ 0 := by
  let z₀ : rootPoint.Point := ()
  refine ⟨raisingObject, raisingObject_stabilisation, z₀,
    (Pi.single ∅ 1 : Finset (Fin 2) → ℂ), fun s => ?_, fun h => ?_⟩
  · show raisingRep (strongIncl Unit 2 1 s) (Pi.single ∅ 1) =
      (Pi.single ∅ 1 : Finset (Fin 2) → ℂ)
    rw [raisingRep, diagRep_single, strongProj_strongIncl]
    simp
  · have h' : raisingField {onlyRoot} z₀ (Pi.single ∅ 1) = (0 : Finset (Fin 2) → ℂ) := h
    rw [raisingField_root] at h'
    simpa using congrFun h' Finset.univ

end Raising

section Line

instance : IsEmpty (Root 0 0) :=
  ⟨fun a => a.copy.elim0⟩

/-- The line with the trivial action of `T_sc`, with no copy of the Borel subgroup. -/
def line : BorelSpace Unit (⊤ : Subalgebra ℂ (Unit → ℂ)) 0 0 where
  Point := ℂ
  action :=
    { smul := fun _ z => z
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  ring := Algebra.adjoin ℂ {id}
  variety := isCoordinateRing_adjoin (Subalgebra.fg_def.2 ⟨_, Set.finite_singleton _, rfl⟩)
    (fun _ _ h => h id rfl) fun χ =>
      ⟨χ ⟨id, Algebra.subset_adjoin rfl⟩, by rintro _ rfl; rfl⟩
  regular_inv _ _ := Algebra.mem_top
  regular_smul _ ha := snd_mem_prodRing ha

/-- The coordinate of the line. -/
def coord (z : line.Point) : ℂ := z

theorem coord_smul (h : EquivGroup Unit 0 0) (z : line.Point) : coord (h • z) = coord z :=
  rfl

/-- The representation by `μ` and the trivial character. -/
def lineRep : Representation ℂ (EquivGroup Unit 0 0) (ℂ × ℂ) where
  toFun h := LinearMap.prodMap ((h.2.2.2 : ℂ) • LinearMap.id) LinearMap.id
  map_one' := by ext <;> simp
  map_mul' g h := by ext <;> simp

/-- The factorization of zero on the line by the coordinate. -/
def lineKoszul : MixedFactorization line 0 :=
  EquivariantFactorization.ofStrict line _ lineRep
    (fun v => by
      have hμ : (fun h : EquivGroup Unit 0 0 => (h.2.2.2 : ℂ)) ∈
          equivGroupRing (⊤ : Subalgebra ℂ (Unit → ℂ)) 0 0 :=
        Algebra.subset_adjoin (Or.inr (by simp))
      convert add_mem (smul_vec_mem_regularMaps hμ ((v.1, 0) : ℂ × ℂ))
        (const_mem_regularMaps ((0, v.2) : ℂ × ℂ)) using 1
      funext h
      ext <;> simp [lineRep])
    (LinearMap.prodMap (-LinearMap.id) LinearMap.id) (fun v => by simp)
    (fun h v => by simp [lineRep])
    (fun z => LinearMap.prod 0 (coord z • LinearMap.fst ℂ ℂ ℂ))
    (fun v => by
      convert smul_vec_mem_regularMaps (R := line.ring)
        (show coord ∈ line.ring from Algebra.subset_adjoin (Set.mem_singleton id))
        ((0, v.1) : ℂ × ℂ)
        using 1
      funext z
      ext <;> simp)
    (fun z v => by simp)
    (fun s z v => by
      ext <;> simp [lineRep, coord_smul, strongIncl]
      ring)
    (fun a => a.copy.elim0)
    (fun z v => by simp)

/-- It is the Koszul stabilisation of the coordinate, whose generator has character `μ`. -/
theorem exists_koszul_line :
    ∃ X : MixedFactorization line 0, IsKoszulStabilisation
      (fun (_ : Fin 1) (z : ℂ) => z) (fun _ s => s.2.2.2) (fun _ => 1) 0 X := by
  let b : Fin 2 ≃ Finset (Fin 1) :=
    { toFun := ![{0}, ∅]
      invFun := fun A => if A = ∅ then 1 else 0
      left_inv := by decide
      right_inv := by decide }
  let e : Module.Basis (Finset (Fin 1)) ℂ (ℂ × ℂ) := (Module.Basis.finTwoProd ℂ).reindex b
  have hA : ∀ A : Finset (Fin 1), A = ∅ ∨ A = {0} := by decide
  have e0 : e ∅ = (0, 1) := by simp [e, b]
  have e1 : e {0} = (1, 0) := by simp [e, b]
  have key : ∀ s A, lineRep (strongIncl Unit 0 0 s) (e A) =
      (((1 : ℂˣ) * ∏ _a ∈ A, s.2.2.2 : ℂˣ) : ℂ) • e A := fun s A => by
    rcases hA A with rfl | rfl <;> simp [e0, e1, lineRep, strongIncl]
  have key' : ∀ A, (LinearMap.prodMap (-LinearMap.id) LinearMap.id : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) (e A) =
      (-1 : ℂ) ^ (0 + A.card) • e A := fun A => by
    rcases hA A with rfl | rfl <;> simp [e0, e1]
  refine ⟨lineKoszul, e, fun s A => key s A, fun A => key' A, fun z A A' h => ?_,
    fun T hT => absurd (Finset.eq_empty_of_isEmpty T) hT⟩
  rcases hA A with rfl | rfl <;> rcases hA A' with rfl | rfl <;> simp at h
  change e.repr (Forms.single ∅ (fun w => LinearMap.prod 0 (coord w • LinearMap.fst ℂ ℂ ℂ))
    (∅ : Finset (Root 0 0)) z (e {0})) ∅ = _
  rw [Forms.single_apply_self, e1]
  rw [show (LinearMap.prod 0 (coord z • LinearMap.fst ℂ ℂ ℂ) : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) (1, 0) =
    coord z • e ∅ by simp [e0], map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
    Finsupp.single_eq_same,
    smul_eq_mul, mul_one]
  simp [koszulCoeff, Forms.shuffle, coord]
  exact (one_mul _).symm

/-- The plane, on which `μ` scales the second coordinate by `μ²`. -/
def plane : BorelSpace Unit (⊤ : Subalgebra ℂ (Unit → ℂ)) 0 0 where
  Point := ℂ × ℂ
  action :=
    { smul := fun h z => (z.1, (h.2.2.2 : ℂ) ^ 2 * z.2)
      one_smul := fun z => Prod.ext rfl (by
        show ((1 : EquivGroup Unit 0 0).2.2.2 : ℂ) ^ 2 * z.2 = z.2
        simp)
      mul_smul := fun g h z => Prod.ext rfl (by
        show ((g * h).2.2.2 : ℂ) ^ 2 * z.2 = (g.2.2.2 : ℂ) ^ 2 * ((h.2.2.2 : ℂ) ^ 2 * z.2)
        simp; ring) }
  ring := Algebra.adjoin ℂ {Prod.fst, Prod.snd}
  variety := isCoordinateRing_adjoin (Subalgebra.fg_def.2 ⟨_, Set.toFinite _, rfl⟩)
    (fun _ _ h => Prod.ext (h Prod.fst (Or.inl rfl)) (h Prod.snd (Or.inr rfl))) fun χ =>
      ⟨(χ ⟨Prod.fst, Algebra.subset_adjoin (Or.inl rfl)⟩,
        χ ⟨Prod.snd, Algebra.subset_adjoin (Or.inr rfl)⟩), by rintro _ (rfl | rfl) <;> rfl⟩
  regular_inv _ _ := Algebra.mem_top
  regular_smul a ha := by
    induction ha using Algebra.adjoin_induction with
    | mem f hf =>
      rcases hf with rfl | rfl
      · exact snd_mem_prodRing (Algebra.subset_adjoin (Set.mem_insert _ _))
      · have hμ : (fun h : EquivGroup Unit 0 0 => (h.2.2.2 : ℂ)) ∈
            equivGroupRing (⊤ : Subalgebra ℂ (Unit → ℂ)) 0 0 :=
          Algebra.subset_adjoin (Or.inr (by simp))
        exact mul_mem (fst_mem_prodRing (pow_mem hμ 2))
          (snd_mem_prodRing (Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)))
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add f g _ _ hf hg => exact add_mem hf hg
    | mul f g _ _ hf hg => exact mul_mem hf hg

/-- The first coordinate of the plane. -/
def first (z : plane.Point) : ℂ := z.1

/-- The second coordinate of the plane. -/
def second (z : plane.Point) : ℂ := z.2

theorem first_smul (h : EquivGroup Unit 0 0) (z : plane.Point) : first (h • z) = first z :=
  rfl

theorem second_smul (h : EquivGroup Unit 0 0) (z : plane.Point) :
    second (h • z) = (h.2.2.2 : ℂ) ^ 2 * second z :=
  rfl

/-- The Koszul matrix factorization `(x, y)` of `x y` on the plane. -/
def planeKoszul : MixedFactorization plane (fun z => first z * second z) :=
  EquivariantFactorization.ofStrict plane _ lineRep
    (fun v => by
      have hμ : (fun h : EquivGroup Unit 0 0 => (h.2.2.2 : ℂ)) ∈
          equivGroupRing (⊤ : Subalgebra ℂ (Unit → ℂ)) 0 0 :=
        Algebra.subset_adjoin (Or.inr (by simp))
      convert add_mem (smul_vec_mem_regularMaps hμ ((v.1, 0) : ℂ × ℂ))
        (const_mem_regularMaps ((0, v.2) : ℂ × ℂ)) using 1
      funext h
      ext <;> simp [lineRep])
    (LinearMap.prodMap (-LinearMap.id) LinearMap.id) (fun v => by simp)
    (fun h v => by simp [lineRep])
    (fun z => LinearMap.prod (second z • LinearMap.snd ℂ ℂ ℂ) (first z • LinearMap.fst ℂ ℂ ℂ))
    (fun v => by
      convert add_mem (smul_vec_mem_regularMaps (R := plane.ring)
        (show second ∈ plane.ring from
          Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)) ((v.2, 0) : ℂ × ℂ))
        (smul_vec_mem_regularMaps (R := plane.ring)
          (show first ∈ plane.ring from Algebra.subset_adjoin (Set.mem_insert _ _))
          ((0, v.1) : ℂ × ℂ)) using 1
      funext z
      ext <;> simp)
    (fun z v => by ext <;> simp)
    (fun s z v => by
      ext <;> simp [lineRep, first_smul, second_smul, strongIncl] <;> ring)
    (fun a => a.copy.elim0)
    (fun z v => by ext <;> simp <;> ring)

/-- The Koszul matrix factorization of `x y` is a stabilisation of the coordinate `x`, and as
`x y` does not vanish on the line `y = 1` away from the origin it is none of the coordinate
`x - 1`. -/
theorem exists_koszul_plane :
    (∃ X : MixedFactorization plane (fun z => first z * second z), IsKoszulStabilisation
      (fun (_ : Fin 1) => first) (fun _ s => s.2.2.2) (fun _ => 1) 0 X) ∧
    (fun z => first z * second z : plane.Point → ℂ) ≠ 0 ∧
    ¬ ∃ (χ : Fin 1 → StrongGroup Unit 0 0 → ℂˣ) (χ₀ : StrongGroup Unit 0 0 → ℂˣ) (p₀ : ℕ)
      (X : MixedFactorization plane (fun z => first z * second z)),
      IsKoszulStabilisation (fun _ z => first z - 1) χ χ₀ p₀ X := by
  let b : Fin 2 ≃ Finset (Fin 1) :=
    { toFun := ![{0}, ∅]
      invFun := fun A => if A = ∅ then 1 else 0
      left_inv := by decide
      right_inv := by decide }
  let e : Module.Basis (Finset (Fin 1)) ℂ (ℂ × ℂ) := (Module.Basis.finTwoProd ℂ).reindex b
  have hA : ∀ A : Finset (Fin 1), A = ∅ ∨ A = {0} := by decide
  have e0 : e ∅ = (0, 1) := by simp [e, b]
  have e1 : e {0} = (1, 0) := by simp [e, b]
  have key : ∀ s A, lineRep (strongIncl Unit 0 0 s) (e A) =
      (((1 : ℂˣ) * ∏ _a ∈ A, s.2.2.2 : ℂˣ) : ℂ) • e A := fun s A => by
    rcases hA A with rfl | rfl <;> simp [e0, e1, lineRep, strongIncl]
  have key' : ∀ A, (LinearMap.prodMap (-LinearMap.id) LinearMap.id : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) (e A) =
      (-1 : ℂ) ^ (0 + A.card) • e A := fun A => by
    rcases hA A with rfl | rfl <;> simp [e0, e1]
  have one : first ((1, 1) : ℂ × ℂ) * second ((1, 1) : ℂ × ℂ) = 1 := one_mul (1 : ℂ)
  refine ⟨⟨planeKoszul, e, fun s A => key s A, fun A => key' A, fun z A A' h => ?_,
    fun T hT => absurd (Finset.eq_empty_of_isEmpty T) hT⟩,
    fun h0 => one_ne_zero (one.symm.trans (congrFun h0 ((1, 1) : ℂ × ℂ))),
    fun ⟨χ, χ₀, p₀, X, hX⟩ => one_ne_zero (one.symm.trans
      (potential_eq_zero_of_stabilisation hX (z := ((1, 1) : ℂ × ℂ)) fun _ => sub_self (1 : ℂ)))⟩
  rcases hA A with rfl | rfl <;> rcases hA A' with rfl | rfl <;> simp at h
  change e.repr (Forms.single ∅ (fun w => LinearMap.prod (second w • LinearMap.snd ℂ ℂ ℂ)
    (first w • LinearMap.fst ℂ ℂ ℂ)) (∅ : Finset (Root 0 0)) z (e {0})) ∅ = _
  rw [Forms.single_apply_self, e1]
  rw [show (LinearMap.prod (second z • LinearMap.snd ℂ ℂ ℂ) (first z • LinearMap.fst ℂ ℂ ℂ) :
      ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) (1, 0) = first z • e ∅ by simp [e0], map_smul, Module.Basis.repr_self,
    Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  simp [koszulCoeff, Forms.shuffle]

end Line

/-- The potential of rank one vanishes. -/
theorem potential_one : potential 1 = 0 := by
  funext z
  have h : ∀ k : Fin 2, z.Y k = 0 := fun k => by
    ext i j
    exact z.Y_strict k i j (Subsingleton.elim i j).ge
  simp [potential, h]

instance : IsEmpty (Root 1 2) :=
  ⟨fun a => a.row_lt_col.ne (Subsingleton.elim _ _)⟩

/-- The trivial factorization of rank one. -/
def trivialFactorization : MixedFactorization (configurationSpace 1 2) (potential 1) where
  carrier := ℂ
  rep := 1
  rational := isRationalRep_trivial
  sign := LinearMap.id
  sign_sign _ := rfl
  sign_rep _ _ := rfl
  diff := 0
  homogeneous := BorelSpace.isHomogeneous_zero _
  filtered := ⟨1, fun k => if k = 0 then ⊤ else ⊥, rfl, rfl,
    fun a b hab => by
      show (if b = 0 then (⊤ : Submodule ℂ ℂ) else ⊥) ≤ if a = 0 then ⊤ else ⊥
      split_ifs with hb ha <;> first | exact le_rfl | exact bot_le | omega,
    fun k h w hw => by simpa using hw, fun k w hw => by simpa using hw,
    fun T hT => absurd (Finset.eq_empty_of_isEmpty T) hT⟩
  total_total m _ := by
    funext T z
    simp [potential_one, BorelSpace.totalOp, BorelSpace.ce, BorelSpace.ceOn,
      BorelSpace.potentialMul]

/-- In rank one the trivial factorization is the unit. -/
theorem isUnitFactorization_trivial : IsUnitFactorization trivialFactorization := by
  have : Unique (Finset (Root 1 2)) := ⟨⟨∅⟩, Finset.eq_empty_of_isEmpty⟩
  refine ⟨Module.Basis.singleton (Finset (Root 1 2)) ℂ, fun s A => ?_, fun A => ?_,
    fun z A A' h => ?_, fun T hT => absurd (Finset.eq_empty_of_isEmpty T) hT⟩
  · obtain rfl := Finset.eq_empty_of_isEmpty A
    have : IsEmpty (Root 1 1) := ⟨fun a => a.row_lt_col.ne (Subsingleton.elim _ _)⟩
    simp [trivialFactorization, unitBottom, lowerCount]
    exact (one_smul ℂ _).symm
  · obtain rfl := Finset.eq_empty_of_isEmpty A
    simp [trivialFactorization, lowerCount]
    exact (one_smul ℂ _).symm
  · simp [Finset.eq_empty_of_isEmpty A] at h

/-- The zero factorization. -/
def zeroFactorization : MixedFactorization (configurationSpace 1 2) (potential 1) where
  carrier := PUnit
  rep := 1
  rational _ := by simpa using const_mem_regularMaps (0 : PUnit)
  sign := LinearMap.id
  sign_sign _ := rfl
  sign_rep _ _ := rfl
  diff := 0
  homogeneous := BorelSpace.isHomogeneous_zero _
  filtered := ⟨0, fun _ => ⊤, rfl, Subsingleton.elim _ _, antitone_const,
    fun _ _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩
  total_total _ _ := Subsingleton.elim _ _

/-- The zero factorization is not the unit. -/
theorem not_isUnitFactorization_zero : ¬ IsUnitFactorization zeroFactorization := fun h => by
  obtain ⟨w, hw, -⟩ := exists_bottom h
  exact hw (Subsingleton.elim (α := PUnit) w 0)

/-- The unit in rank two has rank four and an odd degree zero generator of this character. -/
theorem unit_two {X : MixedFactorization (configurationSpace 2 2) (potential 2)}
    (h : IsUnitFactorization X) :
    Module.finrank ℂ X.carrier = 4 ∧ ∃ w : X.carrier, w ≠ 0 ∧ X.sign w = -w ∧
      ∀ s, X.rep (strongIncl _ 2 2 s) w =
        ((s.2.1 0 1 * (s.2.1 0 0)⁻¹ * (s.2.2.1⁻¹ ^ 2 * s.2.2.2⁻¹) : ℂˣ) : ℂ) • w := by
  have hc : Fintype.card (Root 2 2) = 2 := by decide
  have hu : (Finset.univ : Finset (Root 2 1)) = {⟨0, 0, 1, by decide⟩} := by decide
  obtain ⟨w, hw, hs, hr⟩ := exists_bottom h
  refine ⟨(finrank_of_isKoszulStabilisation h).trans (by rw [hc]; rfl), w, hw,
    by simpa [lowerCount] using hs, fun s => (hr s).trans ?_⟩
  simp [unitBottom, lowerCount, hu]

/-- The characters of the degree zero generators in rank two. -/
theorem bottom_two (s : StrongGroup (GL (Fin 2) ℂ) 2 2) :
    unitBottom s = s.2.1 0 1 * (s.2.1 0 0)⁻¹ * (s.2.2.1⁻¹ ^ 2 * s.2.2.2⁻¹) ∧
      crossingBottom (0 : Fin 1) s = s.2.1 0 1 * (s.2.1 1 0)⁻¹ * (s.2.2.1⁻¹ ^ 3 * s.2.2.2⁻¹) ∧
      positiveBottom (0 : Fin 1) s = s.2.1 0 1 * (s.2.1 1 0)⁻¹ * (s.2.2.1⁻¹ ^ 3 * s.2.2.2⁻¹) *
        (s.2.1 0 0 * (s.2.1 1 1)⁻¹) := by
  have hu : (Finset.univ : Finset (Root 2 1)) = {⟨0, 0, 1, by decide⟩} := by decide
  have e : crossingBottom (0 : Fin 1) s =
      s.2.1 0 1 * (s.2.1 1 0)⁻¹ * (s.2.2.1⁻¹ ^ 3 * s.2.2.2⁻¹) := by
    refine Units.ext ?_
    simp [crossingBottom, unitBottom, lowerCount, hu, leftStrand]
    field_simp
  exact ⟨by simp [unitBottom, lowerCount, hu], e,
    by simp [positiveBottom, e, leftStrand, rightStrand]⟩

variable {n : ℕ}

/-- At `g₁ = g₂ = 1` the equations of the unit are the entries of `X` below the diagonal and
zero. -/
theorem unitRow_at_one (a : Root n 2) {z : ConfigPoint n 2} (hz : z.g = fun _ => 1) :
    unitRow a z = if a.copy = 0 then z.X a.col a.row else 0 := by
  by_cases h : a.copy = 0 <;> simp [unitRow, framedX, transition, hz, h,
    Matrix.one_apply_ne a.row_lt_col.ne']

/-- At `g₁ = g₂ = 1` the equation of a crossing is `x_ii - x_jj`. -/
theorem crossingRow_at_one (i : Fin (n - 1)) {z : ConfigPoint n 2} (hz : z.g = fun _ => 1) :
    crossingRow i (crossingRoot i) z =
      z.X (leftStrand i) (leftStrand i) - z.X (rightStrand i) (rightStrand i) := by
  have h : rightStrand i ≠ leftStrand i := fun e => by
    simpa [leftStrand, rightStrand] using congrArg Fin.val e
  simp [crossingRow, framedX, transition, hz, Matrix.one_apply_ne h]

variable (s : StrongGroup (GL (Fin n) ℂ) n 2) (z : ConfigPoint n 2)

/-- Under the torus the matrix `X̃` is conjugated by the first torus and scaled by `λ⁻²`. -/
theorem framedX_smul (p q : Fin n) :
    framedX (strongIncl _ n 2 s • z : ConfigPoint n 2) p q =
      ((s.2.2.1⁻¹ ^ 2 * s.2.1 0 p * (s.2.1 0 q)⁻¹ : ℂˣ) : ℂ) * framedX z p q := by
  have h : framedX (strongIncl _ n 2 s • z : ConfigPoint n 2) = ((s.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) •
      ((borelDiag (s.2.1 0) : GL (Fin n) ℂ).val * framedX z *
        ((borelDiag (s.2.1 0) : GL (Fin n) ℂ)⁻¹).val) := by
    simp only [framedX, smul_X, smul_g, strongIncl, MonoidHom.coe_mk, OneHom.coe_mk,
      _root_.mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, Units.inv_mul_cancel_left]
  rw [h, ← Subgroup.coe_inv, ← map_inv, coe_borelDiag, coe_borelDiag]
  simp [diagonal_mul, mul_diagonal]
  ring

/-- Under the tori `g₁⁻¹ g₂` is multiplied by one on each side. -/
theorem transition_smul (p q : Fin n) :
    transition (strongIncl _ n 2 s • z : ConfigPoint n 2) p q =
      ((s.2.1 0 p * (s.2.1 1 q)⁻¹ : ℂˣ) : ℂ) * transition z p q := by
  have h : transition (strongIncl _ n 2 s • z : ConfigPoint n 2) =
      (borelDiag (s.2.1 0) : GL (Fin n) ℂ).val * transition z *
        ((borelDiag (s.2.1 1) : GL (Fin n) ℂ)⁻¹).val := by
    simp only [transition, smul_g, strongIncl, MonoidHom.coe_mk, OneHom.coe_mk,
      _root_.mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_assoc, Units.inv_mul_cancel_left]
  rw [h, ← Subgroup.coe_inv, ← map_inv, coe_borelDiag, coe_borelDiag]
  simp [diagonal_mul, mul_diagonal]
  ring

/-- The equation and the generator of a root of the unit have characters with product `μ`. -/
theorem unitRowWeight_mul_row (a : Root n 2) :
    (unitRowWeight a s : ℂ) * unitRow a (strongIncl _ n 2 s • z : ConfigPoint n 2) =
      (s.2.2.2 : ℂ) * unitRow a z := by
  by_cases h : a.copy = 0 <;>
    simp [unitRow, unitRowWeight, h, framedX_smul, transition_smul] <;> field_simp

/-- The same holds for the equations of a crossing. -/
theorem crossingRowWeight_mul_row (i : Fin (n - 1)) (a : Root n 2) :
    (crossingRowWeight i a s : ℂ) * crossingRow i a (strongIncl _ n 2 s • z : ConfigPoint n 2) =
      (s.2.2.2 : ℂ) * crossingRow i a z := by
  by_cases h : a = crossingRoot i
  · simp [crossingRow, crossingRowWeight, h, framedX_smul, transition_smul]
    field_simp
  · simp only [crossingRow, crossingRowWeight, if_neg h]
    exact unitRowWeight_mul_row s z a

/-- A negative crossing of two strands is not a positive one. -/
theorem not_negative_and_positive
    (X : MixedFactorization (configurationSpace 2 2) (potential 2)) :
    ¬ (IsNegativeCrossing (0 : Fin 1) X ∧ IsPositiveCrossing (0 : Fin 1) X) := by
  rintro ⟨⟨e, he, -⟩, ⟨f, hf, -⟩⟩
  let t : StrongGroup (GL (Fin 2) ℂ) 2 2 :=
    (1, fun k j => if k = 1 ∧ j = 1 then Units.mk0 2 two_ne_zero else 1, 1)
  have hr : ∀ a : Root 2 2, crossingRowWeight (0 : Fin 1) a t = 1 := fun a => by
    obtain ⟨c, r, l, hrl⟩ := a
    fin_cases c <;> fin_cases r <;> fin_cases l <;> first
      | exact absurd hrl (by decide)
      | simp [crossingRowWeight, unitRowWeight, crossingRoot, leftStrand, rightStrand, t]
  have h0 : crossingBottom (0 : Fin 1) t = 1 := by
    simp [crossingBottom, unitBottom, leftStrand, t]
  have h1 : X.rep (strongIncl _ 2 2 t) = LinearMap.id := e.ext fun A => by
    simp [he, hr, h0]
  have h2 : (f ∅ : X.carrier) = (2⁻¹ : ℂ) • f ∅ := by
    have h := hf t ∅
    rw [h1] at h
    simpa [positiveBottom, h0, t, leftStrand, rightStrand] using h
  have h3 : (1 : ℂ) • f ∅ = (2⁻¹ : ℂ) • f ∅ := by rwa [one_smul]
  exact absurd (smul_left_injective ℂ (f.ne_zero ∅) h3) (by norm_num)

section Generators

/-- The unit and the two crossings of any two neighbouring strands exist. -/
theorem generators_exist (n : ℕ) :
    (∃ X : MixedFactorization (configurationSpace n 2) (potential n),
      IsUnitFactorization X) ∧
    ∀ i : Fin (n - 1),
      (∃ X : MixedFactorization (configurationSpace n 2) (potential n),
        IsNegativeCrossing i X) ∧
      ∃ X : MixedFactorization (configurationSpace n 2) (potential n),
        IsPositiveCrossing i X :=
  ⟨exists_isUnitFactorization n, fun i => ⟨exists_isNegativeCrossing i,
    exists_isPositiveCrossing i⟩⟩


/-- The free rest of the differentials is harmless: two units are isomorphic up to homotopy. -/
theorem unit_unique {n : ℕ} {X Y : MixedFactorization (configurationSpace n 2) (potential n)}
    (hX : IsUnitFactorization X) (hY : IsUnitFactorization Y) :
    Nonempty (((CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj X :
        LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false)) ≅
      (CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj Y) := by
  obtain ⟨l, hP⟩ := exists_isInvariantPresentation_unitRow n
  exact IsKoszulStabilisation.nonempty_iso (row := fun a => ⟨unitRow a, unitRow_mem a⟩)
    hX hY unitRowWeight_scalingElement
    (fun g => by simp [unitBottom])
    (fun a g => by simp [unitRowWeight])
    hP (potential_mem_leftInvariants n)

/-- Two negative crossings of the same strands are isomorphic up to homotopy. -/
theorem negative_unique {n : ℕ} (i : Fin (n - 1))
    {X Y : MixedFactorization (configurationSpace n 2) (potential n)}
    (hX : IsNegativeCrossing i X) (hY : IsNegativeCrossing i Y) :
    Nonempty (((CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj X :
        LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false)) ≅
      (CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj Y) := by
  obtain ⟨l, hP⟩ := exists_isInvariantPresentation_crossingRow i
  exact IsKoszulStabilisation.nonempty_iso (row := fun a => ⟨crossingRow i a, crossingRow_mem i a⟩)
    hX hY (crossingRowWeight_scalingElement i)
    (fun g => by simp [crossingBottom, unitBottom])
    (fun a g => by simp [crossingRowWeight, unitRowWeight])
    hP (potential_mem_leftInvariants n)

/-- Two positive crossings of the same strands are isomorphic up to homotopy. -/
theorem positive_unique {n : ℕ} (i : Fin (n - 1))
    {X Y : MixedFactorization (configurationSpace n 2) (potential n)}
    (hX : IsPositiveCrossing i X) (hY : IsPositiveCrossing i Y) :
    Nonempty (((CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj X :
        LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false)) ≅
      (CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj Y) := by
  obtain ⟨l, hP⟩ := exists_isInvariantPresentation_crossingRow i
  exact IsKoszulStabilisation.nonempty_iso (row := fun a => ⟨crossingRow i a, crossingRow_mem i a⟩)
    hX hY (crossingRowWeight_scalingElement i)
    (fun g => by simp [positiveBottom, crossingBottom, unitBottom])
    (fun a g => by simp [crossingRowWeight, unitRowWeight])
    hP (potential_mem_leftInvariants n)

/-- **The inverse.**  The negative crossing is the inverse of the positive one, on both sides. -/
theorem positive_negative_inverse {n : ℕ} {i : Fin (n - 1)}
    {U P N : MixedFactorization (configurationSpace n 2) (potential n)}
    (hU : IsUnitFactorization U) (hP : IsPositiveCrossing i P) (hN : IsNegativeCrossing i N) :
    Nonempty ((homotopyClass n).obj (convolutionObj P N) ≅ (homotopyClass n).obj U) ∧
      Nonempty ((homotopyClass n).obj (convolutionObj N P) ≅ (homotopyClass n).obj U) :=
  ⟨nonempty_iso_convolutionObj_positive_negative hU hP hN,
    nonempty_iso_convolutionObj_negative_positive hU hP hN⟩

/-- The twist of a positive crossing by `(-χ_i, χ_{i+1})` is a negative crossing. -/
theorem isNegativeCrossing_twist {n : ℕ} {i : Fin (n - 1)}
    {P : MixedFactorization (configurationSpace n 2) (potential n)}
    (hP : IsPositiveCrossing i P) :
    IsNegativeCrossing i (P.twist (FurtherTheory.twistCharacter
      ((copyEntry _ 0 (leftStrand i))⁻¹ * copyEntry _ 1 (rightStrand i))
      (mul_mem (copyEntry_inv_mem _ _) (copyEntry_mem _ _)))) := by
  have h := IsKoszulStabilisation.twist hP (FurtherTheory.twistCharacter
    ((copyEntry _ 0 (leftStrand i))⁻¹ * copyEntry _ 1 (rightStrand i))
    (mul_mem (copyEntry_inv_mem _ _) (copyEntry_mem _ _)))
  simp only [FurtherTheory.twistCharacter, MonoidHom.mul_apply, MonoidHom.inv_apply,
    copyEntry_strongIncl] at h
  have e : crossingBottom i = fun s : StrongGroup (GL (Fin n) ℂ) n 2 =>
      positiveBottom i s * ((s.2.1 0 (leftStrand i))⁻¹ * s.2.1 1 (rightStrand i)) := by
    funext s
    rw [positiveBottom, mul_assoc, mul_mul_mul_comm, mul_inv_cancel, inv_mul_cancel, one_mul,
      mul_one]
  unfold IsNegativeCrossing
  rw [e]
  exact h

/-- **The direction of the twist.**  On two strands the positive crossing, twisted by the inverse of
the character that gives the negative one, is not an inverse of the positive crossing. -/
theorem inverse_twist_not_inverse {i : Fin (2 - 1)}
    {U P : MixedFactorization (configurationSpace 2 2) (potential 2)}
    (hU : IsUnitFactorization U) (hP : IsPositiveCrossing i P) :
    Nonempty ((homotopyClass 2).obj (convolutionObj P (P.twist (FurtherTheory.twistCharacter
          ((copyEntry _ 0 (leftStrand i))⁻¹ * copyEntry _ 1 (rightStrand i))
          (mul_mem (copyEntry_inv_mem _ _) (copyEntry_mem _ _))))) ≅
        (homotopyClass 2).obj U) ∧
      IsEmpty ((homotopyClass 2).obj (convolutionObj P (P.twist (FurtherTheory.twistCharacter
          (copyEntry _ 0 (leftStrand i) * (copyEntry _ 1 (rightStrand i))⁻¹)
          (mul_mem (copyEntry_mem _ _) (copyEntry_inv_mem _ _))))) ≅
        (homotopyClass 2).obj U) := by
  refine ⟨(positive_negative_inverse hU hP (isNegativeCrossing_twist hP)).1,
    RefinedNotions.isEmpty_iso_convolutionObj_of_inverse_twist hP hU ?_⟩
  convert IsKoszulStabilisation.twist hP _ using 2 with s
  simp [FurtherTheory.twistCharacter, copyEntry_strongIncl, mul_comm]

/-- **The matrix of p. 67.**  Read by the rule of p. 14 it gives the crossings of the same
signs: a positive crossing is the `C_+` made from it, and a negative one its `C_-`. -/
theorem nonempty_iso_strandCrossing {n : ℕ} {i : Fin (n - 1)}
    {P N : MixedFactorization (configurationSpace n 2) (potential n)}
    (hP : IsPositiveCrossing i P) (hN : IsNegativeCrossing i N) :
    Nonempty ((homotopyClass n).obj P ≅
        (homotopyClass n).obj (FurtherTheory.strandCrossing i true)) ∧
      Nonempty ((homotopyClass n).obj N ≅
        (homotopyClass n).obj (FurtherTheory.strandCrossing i false)) := by
  obtain ⟨p⟩ := FurtherNotions.OblomkovRozansky.nonempty_strandCrossing_iso (i, true)
  obtain ⟨m⟩ := FurtherNotions.OblomkovRozansky.nonempty_strandCrossing_iso (i, false)
  obtain ⟨p'⟩ := positive_unique i hP (isPositiveCrossing_positiveCrossingFactorization i)
  obtain ⟨m'⟩ := negative_unique i hN (isNegativeCrossing_negativeCrossingFactorization i)
  exact ⟨⟨p' ≪≫ p.symm⟩, ⟨m' ≪≫ m.symm⟩⟩

/-- For two strands, `W = x̃₂₁ (y₁ - y₂ u₁₁² / Δ) + y₂ u₂₁ (u₁₁ (x̃₁₁ - x̃₂₂) + u₂₁ x̃₁₂) / Δ`
in the equations. -/
theorem potential_two (z : (configurationSpace 2 2).Point) :
    potential 2 z =
      unitRow ⟨0, 0, 1, by decide⟩ z *
          (z.Y 0 0 1 - z.Y 1 0 1 * transition z 0 0 ^ 2 / (transition z).det) +
        z.Y 1 0 1 * unitRow ⟨1, 0, 1, by decide⟩ z *
          crossingRow ⟨0, by decide⟩ ⟨1, 0, 1, by decide⟩ z / (transition z).det := by
  have hpot : potential 2 z = (framedX z * z.Y 0).trace -
      (framedX z * (transition z * z.Y 1 * (transition z)⁻¹)).trace := by
    have cyc : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
        (((z.g 0)⁻¹).val * M * (z.g 0).val).trace = M.trace := fun M => by
      rw [Matrix.trace_units_conj']
    have hu : (transition z)⁻¹ = ((z.g 1)⁻¹).val * (z.g 0).val := by
      rw [transition, ← Matrix.coe_units_inv, _root_.mul_inv_rev, inv_inv, Units.val_mul]
    rw [potential, mul_sub, Matrix.trace_sub, ← cyc (z.X * ((z.g 0).val * z.Y 0 * _)),
      ← cyc (z.X * ((z.g 1).val * z.Y 1 * _)), hu]
    simp only [framedX, transition, Units.val_mul, Matrix.mul_assoc, Units.inv_mul,
      Matrix.mul_one, Units.mul_inv_cancel_left]
  have hr : unitRow ⟨0, 0, 1, by decide⟩ z = framedX z 1 0 := if_pos rfl
  have hu : unitRow ⟨1, 0, 1, by decide⟩ z = transition z 1 0 := if_neg (by decide)
  have hc : crossingRow ⟨0, by decide⟩ ⟨1, 0, 1, by decide⟩ z =
      transition z 0 0 * (framedX z 0 0 - framedX z 1 1) + transition z 1 0 * framedX z 0 1 :=
    if_pos rfl
  have hY : ∀ k, z.Y k 0 0 = 0 ∧ z.Y k 1 0 = 0 ∧ z.Y k 1 1 = 0 := fun k =>
    ⟨z.Y_strict k 0 0 le_rfl, z.Y_strict k 1 0 (by decide), z.Y_strict k 1 1 le_rfl⟩
  rw [hpot, hr, hu, hc, Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hY 0, hY 1]
  ring

/-- The equations of a crossing of two strands with the sign of `x̃₁₁ - x̃₂₂` reversed. -/
def reversedRow (a : Root 2 2) (z : (configurationSpace 2 2).Point) : ℂ :=
  if a.copy = 0 then framedX z 1 0
  else transition z 0 0 * (framedX z 1 1 - framedX z 0 0) + transition z 1 0 * framedX z 0 1

/-- The matrix `1 + E₂₁` as a unit. -/
def lowerOne : GL (Fin 2) ℂ :=
  ⟨!![1, 0; 1, 1], !![1, 0; -1, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩

/-- With the wrong sign in the equation of a crossing there is no stabilisation. -/
theorem reversed_no_stabilisation (χ : Root 2 2 → StrongGroup (GL (Fin 2) ℂ) 2 2 → ℂˣ)
    (χ₀ : StrongGroup (GL (Fin 2) ℂ) 2 2 → ℂˣ) (p₀ : ℕ)
    (X : MixedFactorization (configurationSpace 2 2) (potential 2)) :
    ¬ IsKoszulStabilisation reversedRow χ χ₀ p₀ X := by
  intro h
  let z : (configurationSpace 2 2).Point :=
    ⟨!![1, 1; 0, 0], ![1, lowerOne], ![0, !![0, 1; 0, 0]], fun k i j hji => by
      revert hji
      fin_cases k <;> fin_cases i <;> fin_cases j <;> simp⟩
  have hf : framedX z = !![1, 1; 0, 0] := by
    simp [framedX, z]
  have ht : transition z = !![1, 0; 1, 1] := by
    simp [transition, z, lowerOne]
  have h0 := potential_eq_zero_of_stabilisation h (z := z) fun a => by
    unfold reversedRow
    split_ifs <;> simp [hf, ht]
  rw [potential_two] at h0
  have hu : unitRow ⟨1, 0, 1, by decide⟩ z = 1 := by
    rw [unitRow, if_neg (by decide), ht]
    rfl
  have hr : unitRow ⟨0, 0, 1, by decide⟩ z = 0 := by
    rw [unitRow, if_pos rfl, hf]
    rfl
  have hc : crossingRow ⟨0, by decide⟩ ⟨1, 0, 1, by decide⟩ z = 2 := by
    rw [crossingRow, if_pos (by decide)]
    simp [hf, ht, leftStrand, rightStrand]
    norm_num
  rw [hu, hr, hc, ht] at h0
  simp [z, Matrix.det_fin_two] at h0

variable {n : ℕ}

/-- There are `n (n - 1) / 2` roots in a copy. -/
theorem card_root (n : ℕ) : Fintype.card (Root n 1) = lowerCount n := by
  have e : Root n 1 ≃ Σ j : Fin n, Fin j :=
    { toFun := fun a => ⟨a.col, ⟨a.row, a.row_lt_col⟩⟩
      invFun := fun p => ⟨0, ⟨p.2, p.2.2.trans p.1.2⟩, p.1, p.2.2⟩
      left_inv := fun a => Root.ext (Subsingleton.elim _ _) rfl rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => j), Finset.sum_range_id]
  rfl

/-- The roots of the first copy. -/
def firstRoots (n : ℕ) : Finset (Root n 2) :=
  (Finset.univ : Finset (Root n 1)).map
    ⟨fun a => a.moveTo (0 : Fin 2), fun _ _ h => Root.ext (Subsingleton.elim _ _)
      ((Root.ext_iff.1 h).2.1) ((Root.ext_iff.1 h).2.2)⟩

/-- A product over the roots of the first copy. -/
theorem prod_firstRoots {M : Type*} [CommMonoid M] (f : Root n 2 → M) :
    ∏ a ∈ firstRoots n, f a = ∏ a : Root n 1, f (a.moveTo (0 : Fin 2)) :=
  Finset.prod_map _ _ _

/-- The product of the characters of the generators of `X̃` and of the bottom of the unit is
trivial. -/
theorem unit_reduced_weight (s : StrongGroup (GL (Fin n) ℂ) n 2) :
    unitBottom s * ∏ a ∈ firstRoots n, unitRowWeight a s = 1 := by
  rw [prod_firstRoots]
  simp only [unitRowWeight, if_true, mul_assoc,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_root, unitBottom,
    Finset.prod_inv_distrib, ← pow_mul]
  refine Units.ext ?_
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, inv_pow,
    Units.val_one]
  field_simp
  exact div_self (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))

/-- For a negative crossing and equal tori the same product is `λ⁻¹`, and for a positive one
`λ⁻¹ a_i a_{i+1}⁻¹`. -/
theorem crossing_reduced_weight (i : Fin (n - 1)) (s : StrongGroup (GL (Fin n) ℂ) n 2)
    (hs : s.2.1 0 = s.2.1 1) :
    crossingBottom i s * ∏ a ∈ firstRoots n, crossingRowWeight i a s = s.2.2.1⁻¹ ∧
      positiveBottom i s * ∏ a ∈ firstRoots n, crossingRowWeight i a s =
        s.2.2.1⁻¹ * (s.2.1 0 (leftStrand i) * (s.2.1 0 (rightStrand i))⁻¹) := by
  have hw : ∏ a ∈ firstRoots n, crossingRowWeight i a s =
      ∏ a ∈ firstRoots n, unitRowWeight a s := by
    rw [prod_firstRoots, prod_firstRoots]
    exact Finset.prod_congr rfl fun a _ => if_neg (by simp [crossingRoot, Root.ext_iff])
  have h : crossingBottom i s * ∏ a ∈ firstRoots n, crossingRowWeight i a s = s.2.2.1⁻¹ := by
    rw [crossingBottom, hw, mul_right_comm, unit_reduced_weight, hs]
    simp
  exact ⟨h, by rw [positiveBottom, mul_right_comm, h, ← hs]⟩

/-- The roots of one copy for two strands. -/
theorem prod_root (f : Root 2 1 → ℂˣ) : ∏ r, f r = f ⟨0, 0, 1, by decide⟩ := by
  refine Finset.prod_eq_single _ (fun r _ hr => absurd ?_ hr) (by simp)
  obtain ⟨k, i, j, hij⟩ := r
  fin_cases k; fin_cases i <;> fin_cases j <;>
    first
      | exact absurd hij (by decide)
      | simp

/-- The unit has an even vector of trivial weight. -/
theorem unit_reduced_vector
    {X : MixedFactorization (configurationSpace n 2) (potential n)}
    (hX : IsUnitFactorization X) :
    ∃ v : X.carrier, v ≠ 0 ∧ X.sign v = v ∧
      ∀ s, X.rep (strongIncl _ n 2 s) v = v := by
  obtain ⟨e, he, hs, -⟩ := hX
  refine ⟨e (firstRoots n), e.ne_zero _, ?_, fun s => ?_⟩
  · rw [hs, firstRoots, Finset.card_map, Finset.card_univ, card_root, ← two_mul, pow_mul]
    simp
  · rw [he, unit_reduced_weight]
    simp

/-- A negative crossing has an odd vector of weight `λ⁻¹` for equal tori, a positive one of weight
`λ⁻¹ a_i a_{i+1}⁻¹`. -/
theorem crossing_reduced_vector (i : Fin (n - 1))
    {X : MixedFactorization (configurationSpace n 2) (potential n)} :
    (IsNegativeCrossing i X → ∃ v : X.carrier, v ≠ 0 ∧ X.sign v = -v ∧
      ∀ s : StrongGroup (GL (Fin n) ℂ) n 2, s.2.1 0 = s.2.1 1 →
        X.rep (strongIncl _ n 2 s) v = (s.2.2.1 : ℂ)⁻¹ • v) ∧
    (IsPositiveCrossing i X → ∃ v : X.carrier, v ≠ 0 ∧ X.sign v = -v ∧
      ∀ s : StrongGroup (GL (Fin n) ℂ) n 2, s.2.1 0 = s.2.1 1 →
        X.rep (strongIncl _ n 2 s) v = ((s.2.2.1 : ℂ)⁻¹ *
          ((s.2.1 0 (leftStrand i) : ℂ) / s.2.1 0 (rightStrand i))) • v) := by
  have hcard : (-1 : ℂ) ^ (lowerCount n + 1 + (firstRoots n).card) = -1 := by
    rw [firstRoots, Finset.card_map, Finset.card_univ, card_root]
    exact Odd.neg_one_pow ⟨lowerCount n, by omega⟩
  constructor <;> rintro ⟨e, he, hsn, -⟩ <;>
    refine ⟨e (firstRoots n), e.ne_zero _, by rw [hsn, hcard, neg_one_smul], fun s hs => ?_⟩
  · rw [he, (crossing_reduced_weight i s hs).1]
    simp
  · rw [he, (crossing_reduced_weight i s hs).2]
    simp [div_eq_mul_inv]

/-- The sets of roots of two strands. -/
theorem finset_cases (A : Finset (Root 2 2)) :
    A = ∅ ∨ A = {⟨0, 0, 1, by decide⟩} ∨ A = {⟨1, 0, 1, by decide⟩} ∨
      A = {⟨0, 0, 1, by decide⟩, ⟨1, 0, 1, by decide⟩} := by
  revert A
  decide

/-- Neither crossing of two strands is a unit. -/
theorem crossing_ne_unit
    (X : MixedFactorization (configurationSpace 2 2) (potential 2))
    (hX : IsNegativeCrossing (n := 2) ⟨0, by decide⟩ X ∨
      IsPositiveCrossing (n := 2) ⟨0, by decide⟩ X) : ¬ IsUnitFactorization X := by
  rintro ⟨e, he, -⟩
  let s : StrongGroup (GL (Fin 2) ℂ) 2 2 := (1, 1, Units.mk0 2 two_ne_zero, 1)
  obtain ⟨v, hv, hv'⟩ : ∃ v, v ≠ 0 ∧ X.rep (strongIncl _ 2 2 s) v = (1 / 8 : ℂ) • v := by
    rcases hX with ⟨f, hf, -⟩ | ⟨f, hf, -⟩ <;> refine ⟨f ∅, f.ne_zero _, ?_⟩ <;> rw [hf] <;>
      congr 1 <;> simp [positiveBottom, crossingBottom, unitBottom, lowerCount, s] <;> norm_num
  obtain ⟨A, hA⟩ := exists_eq_of_eigen e (he s) hv hv'
  rcases finset_cases A with rfl | rfl | rfl | rfl <;>
    simp [unitBottom, unitRowWeight, lowerCount, s, Root.ext_iff] at hA <;> norm_num at hA

end Generators

end OblomkovRozansky.GeneratorsSanity

end
