/-
The tower of spin groups as a stabilization of a symmetry type in dimension one.
-/
import Canon.AlgebraicTopology.TQFT.SymmetryType.Stabilization
import Canon.Lemmas.SymmetryType.CentralLift
import Canon.Lemmas.SymmetryType.SignedPermutation
import Canon.Lemmas.SymmetryType.SpinCover.MatrixPinGroup

/-!
# The tower of spin groups

The group `Spin(1 + k)` in gamma matrices is the group of the lifted rotations of `ℝ^{1+k+3}`
that fix the first three coordinates.  These groups form a stabilization of a symmetry type
`({±1}, 1)` in dimension one, in which the internal symmetry `-1` is not trivial: the tower of
fermions.

## Main definitions

* `SymmetryType.SpinTower.stage k`: the group `Spin(1 + k)`, with its covering `stageRep k`.
* `SymmetryType.SpinTower.stabilization S hS`: the tower, as a stabilization of `S`.
-/

noncomputable section

open Matrix

namespace SymmetryType.SpinTower

/-- The block embedding `O(1 + k) → O(1 + k + 3)` in the last coordinates. -/
def pad (k : ℕ) : orthogonalGroup (Fin (1 + k)) ℝ →* orthogonalGroup (Fin (1 + k + 3)) ℝ :=
  (orthogonalGroup.succEmbedding _).comp
    ((orthogonalGroup.succEmbedding _).comp (orthogonalGroup.succEmbedding _))

theorem pad_succ (k : ℕ) (A : orthogonalGroup (Fin (1 + k)) ℝ) :
    orthogonalGroup.succEmbedding (1 + k + 3) (pad k A) =
      pad (k + 1) (orthogonalGroup.succEmbedding (1 + k) A) :=
  rfl

theorem pad_injective (k : ℕ) : Function.Injective (pad k) :=
  (orthogonalGroup.succEmbedding_injective _).comp
    ((orthogonalGroup.succEmbedding_injective _).comp (orthogonalGroup.succEmbedding_injective _))

theorem continuous_pad (k : ℕ) : Continuous (pad k) :=
  (orthogonalGroup.continuous_succEmbedding _).comp
    ((orthogonalGroup.continuous_succEmbedding _).comp (orthogonalGroup.continuous_succEmbedding _))

theorem det_pad (k : ℕ) (A : orthogonalGroup (Fin (1 + k)) ℝ) :
    (pad k A : Matrix (Fin (1 + k + 3)) (Fin (1 + k + 3)) ℝ).det =
      (A : Matrix (Fin (1 + k)) (Fin (1 + k)) ℝ).det :=
  (orthogonalGroup.det_succEmbedding _).trans
    ((orthogonalGroup.det_succEmbedding _).trans (orthogonalGroup.det_succEmbedding _))

theorem three_le (k : ℕ) : 3 ≤ 1 + k + 3 := by omega

/-- The group `Spin(1 + k)`, as lifted rotations of `ℝ^{1+k+3}` that fix the first three
coordinates. -/
def stage (k : ℕ) : Subgroup (gammaPairs (1 + k + 3)) :=
  (gammaTurnSystem (1 + k + 3)).turnGroup (three_le k) 0 ⊓
    (pad k).range.comap (gammaPairsHom (1 + k + 3))

theorem continuous_gammaPairsHom (m : ℕ) : Continuous (gammaPairsHom m) :=
  continuous_fst.comp continuous_subtype_val

theorem continuous_doubled (m : ℕ) : Continuous (doubled (m := m)) := by
  unfold doubled quadBlock
  fun_prop

/-- The doubling of pairs is continuous. -/
theorem continuous_doubledPair (m : ℕ) : Continuous (doubledPair m) :=
  continuous_induced_rng.2 (((orthogonalGroup.continuous_succEmbedding m).comp
    (continuous_fst.comp continuous_subtype_val)).prodMk (((continuous_doubled m).comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _))

theorem isCompact_stage (k : ℕ) : IsCompact (stage k : Set (gammaPairs (1 + k + 3))) := by
  have := compactSpace_orthogonalGroup (1 + k)
  exact ((gammaTurnSystem _).isCompact_turnGroup_zero (three_le k) continuous_gammaTurn).inter_right
    ((isCompact_range (continuous_pad k)).isClosed.preimage (continuous_gammaPairsHom _))

instance (k : ℕ) : CompactSpace (stage k) :=
  isCompact_iff_compactSpace.mp (isCompact_stage k)

/-- The covering `Spin(1 + k) → O(1 + k)`. -/
def stageRep (k : ℕ) : stage k →* orthogonalGroup (Fin (1 + k)) ℝ :=
  (MonoidHom.ofInjective (pad_injective k)).symm.toMonoidHom.comp
    (((gammaPairsHom _).comp (stage k).subtype).codRestrict (pad k).range fun g => g.2.2)

theorem pad_stageRep (k : ℕ) (g : stage k) :
    pad k (stageRep k g) = gammaPairsHom (1 + k + 3) g :=
  congrArg Subtype.val ((MonoidHom.ofInjective (pad_injective k)).apply_symm_apply _)

theorem continuous_stageRep (k : ℕ) : Continuous (stageRep k) := by
  have := compactSpace_orthogonalGroup (1 + k)
  rw [(Continuous.isClosedEmbedding (continuous_pad k) (pad_injective k)).isEmbedding.continuous_iff]
  exact (funext (pad_stageRep k) : pad k ∘ stageRep k = fun g : stage k => _) ▸
    (continuous_gammaPairsHom _).comp continuous_subtype_val

/-- The stabilization of a pair takes lifted rotations to lifted rotations. -/
theorem doubledPair_mem_stage (k : ℕ) {g : gammaPairs (1 + k + 3)} (hg : g ∈ stage k) :
    doubledPair (1 + k + 3) g ∈ stage (k + 1) := by
  refine ⟨mem_turnGroup_of_det (three_le (k + 1))
    (doubledPair_mem (turnGroup_le_pinMatrices (three_le k) hg.1)) ?_, ?_⟩
  · exact (orthogonalGroup.det_succEmbedding g.1.1).trans
      ((gammaTurnSystem _).det_mat_of_mem (three_le k) hg.1)
  · obtain ⟨A, hA⟩ := hg.2
    exact ⟨orthogonalGroup.succEmbedding _ A, (pad_succ k A).symm.trans
      (congrArg (orthogonalGroup.succEmbedding _) hA)⟩

/-- The inclusion `Spin(1 + k) → Spin(1 + k + 1)`. -/
def stageIncl (k : ℕ) : stage k →* stage (k + 1) :=
  ((doubledPair (1 + k + 3)).comp (stage k).subtype).codRestrict (stage (k + 1))
    fun g => doubledPair_mem_stage k g.2

theorem stageRep_stageIncl (k : ℕ) (g : stage k) :
    stageRep (k + 1) (stageIncl k g) = orthogonalGroup.succEmbedding (1 + k) (stageRep k g) := by
  refine pad_injective (k + 1) ((pad_stageRep (k + 1) _).trans ?_)
  rw [← pad_succ, pad_stageRep]
  rfl

/-- The doubling of pairs is injective. -/
theorem doubledPair_injective (m : ℕ) : Function.Injective (doubledPair m) := by
  intro g h e
  refine gammaPairs_ext (congrArg Subtype.val
    (orthogonalGroup.succEmbedding_injective m (congrArg (fun p => p.1.1) e))) ?_
  have e2 : doubled (gammaPart g) = doubled (gammaPart h) := congrArg gammaPart e
  ext i j
  have := congrFun (congrFun e2 (doublingEquiv m (Sum.inl i))) (doublingEquiv m (Sum.inl j))
  simpa [doubled, quadBlock] using this

theorem stageIncl_injective (k : ℕ) : Function.Injective (stageIncl k) :=
  fun _ _ e => Subtype.ext (doubledPair_injective _ (congrArg Subtype.val e))

theorem exists_stageRep_eq (k : ℕ) (A : orthogonalGroup (Fin (1 + k)) ℝ)
    (hA : (A : Matrix (Fin (1 + k)) (Fin (1 + k)) ℝ).det = 1) : ∃ g, stageRep k g = A := by
  obtain ⟨g, hg, e⟩ := (gammaTurnSystem _).exists_π_eq (three_le k) (A := pad k A)
    ((det_pad k A).trans hA)
  exact ⟨⟨g, hg, A, e.symm⟩, pad_injective k ((pad_stageRep k _).trans e)⟩

/-- The internal symmetry `-1` of the tower. -/
def negOne (k : ℕ) : stage k :=
  ⟨(gammaTurnSystem _).fullTurn (by omega), (gammaTurnSystem _).fullTurn_mem_turnGroup _ _,
    1, (map_one _).trans ((gammaTurnSystem _).π_fullTurn (three_le k)).symm⟩

theorem gammaPart_negOne (k : ℕ) : gammaPart (negOne k).1 = -1 :=
  gammaPart_fullTurn (three_le k)

theorem stageRep_negOne (k : ℕ) : stageRep k (negOne k) = 1 :=
  pad_injective k ((pad_stageRep k _).trans
    (((gammaTurnSystem _).π_fullTurn (three_le k)).trans (map_one _).symm))

theorem eq_one_or_eq_negOne (k : ℕ) (g : stage k) (hg : stageRep k g = 1) :
    g = 1 ∨ g = negOne k := by
  have h : gammaPairsHom (1 + k + 3) g = 1 := by rw [← pad_stageRep, hg, map_one]
  exact ((gammaTurnSystem _).eq_or_eq_of_π_eq_one (three_le k) g.2.1 h).imp Subtype.ext Subtype.ext

theorem negOne_ne_one (k : ℕ) : negOne k ≠ 1 := fun h => by
  have e := congrArg (fun g : stage k => gammaPart g.1 ⟨0, Nat.two_pow_pos _⟩
    ⟨0, Nat.two_pow_pos _⟩) h
  simp only [gammaPart_negOne] at e
  change (-1 : Matrix _ _ ℝ) _ _ = (1 : Matrix _ _ ℝ) _ _ at e
  norm_num at e

theorem commute_negOne (k : ℕ) (g : stage k) : Commute g (negOne k) :=
  Subtype.ext ((gammaTurnSystem _).commute_fullTurn (three_le k) g.1).eq

theorem stageIncl_negOne (k : ℕ) : stageIncl k (negOne k) = negOne (k + 1) := by
  refine Subtype.ext (gammaPairs_ext ?_ ?_)
  · exact congrArg Subtype.val ((congrArg (orthogonalGroup.succEmbedding _)
      ((gammaTurnSystem _).π_fullTurn (three_le k))).trans ((map_one _).trans
        ((gammaTurnSystem _).π_fullTurn (three_le (k + 1))).symm))
  · show doubled (gammaPart (negOne k).1) = _
    rw [gammaPart_negOne, doubled_neg_one]
    exact (gammaPart_negOne (k + 1)).symm

theorem negOne_mul_self (k : ℕ) : negOne k * negOne k = 1 :=
  Subtype.ext ((gammaTurnSystem _).fullTurn_mul_self (three_le k))

/-- The homomorphism from `{±1}` that takes `-1` to an involution. -/
def involutionHom {G : Type*} [Group G] (c : G) (hc : c * c = 1) : ℤˣ →* G where
  toFun u := if u = 1 then 1 else c
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      simp [show (-1 : ℤˣ) ≠ 1 by decide, hc]

theorem involutionHom_neg_one {G : Type*} [Group G] (c : G) (hc : c * c = 1) :
    involutionHom c hc (-1) = c :=
  if_neg (t := (1 : G)) (e := c) (show (-1 : ℤˣ) ≠ 1 by decide)

theorem involutionHom_injective {G : Type*} [Group G] {c : G} (hc : c * c = 1) (h : c ≠ 1) :
    Function.Injective (involutionHom c hc) := by
  intro a b e
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl
  · rfl
  · exact absurd (((involutionHom_neg_one c hc).symm.trans e.symm).trans (map_one _)) h
  · exact absurd (((involutionHom_neg_one c hc).symm.trans e).trans (map_one _)) h
  · rfl

theorem stageRep_zero (g : stage 0) : stageRep 0 g = 1 := by
  have hd : (stageRep 0 g : Matrix (Fin (1 + 0)) (Fin (1 + 0)) ℝ).det = 1 := by
    rw [← det_pad, pad_stageRep]
    exact (gammaTurnSystem _).det_mat_of_mem (three_le 0) g.2.1
  have : Subsingleton (Fin (1 + 0)) := inferInstanceAs (Subsingleton (Fin 1))
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  rw [det_eq_elem_of_subsingleton _ i] at hd
  rw [Subsingleton.elim j i, hd]
  exact (one_apply_eq i).symm

theorem unitsHom_bijective :
    Function.Bijective (involutionHom (negOne 0) (negOne_mul_self 0)) := by
  refine ⟨involutionHom_injective _ (negOne_ne_one 0), fun g => ?_⟩
  rcases eq_one_or_eq_negOne 0 g (stageRep_zero g) with rfl | rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨-1, involutionHom_neg_one _ _⟩

/-- The isomorphism `{±1} ≃ Spin(1)`. -/
def unitsEquiv : ℤˣ ≃* stage 0 :=
  MulEquiv.ofBijective _ unitsHom_bijective

theorem stageRep_mul_negOne (k : ℕ) (x : stage k) (A : orthogonalGroup (Fin (1 + k)) ℝ)
    (hx : stageRep k x = A) : stageRep k (x * negOne k) = A := by
  rw [MonoidHom.map_mul, stageRep_negOne, hx]
  exact mul_one A

theorem stageIncl_mul_negOne (k : ℕ) (x : stage k) (g : stage (k + 1))
    (e : (stageIncl k x)⁻¹ * g = negOne (k + 1)) : stageIncl k (x * negOne k) = g := by
  rw [MonoidHom.map_mul, stageIncl_negOne]
  exact (inv_mul_eq_iff_eq_mul.1 e).symm

theorem existsUnique_stageIncl_eq (k : ℕ) (g : stage (k + 1))
    (A : orthogonalGroup (Fin (1 + k)) ℝ)
    (h : stageRep (k + 1) g = orthogonalGroup.succEmbedding (1 + k) A) :
    ∃! x, stageIncl k x = g ∧ stageRep k x = A := by
  have hA : (A : Matrix (Fin (1 + k)) (Fin (1 + k)) ℝ).det = 1 := by
    have hd := (gammaTurnSystem _).det_mat_of_mem (three_le (k + 1)) g.2.1
    rw [TurnSystem.mat, show (gammaTurnSystem _).π g.1 = pad (k + 1) (stageRep (k + 1) g) from
      (pad_stageRep (k + 1) g).symm, h] at hd
    exact ((orthogonalGroup.det_succEmbedding A).symm.trans (det_pad (k + 1) _).symm).trans hd
  obtain ⟨h₀, hh₀⟩ := exists_stageRep_eq k A hA
  have he : stageRep (k + 1) ((stageIncl k h₀)⁻¹ * g) = 1 := by
    rw [map_mul, map_inv, stageRep_stageIncl, hh₀, h, inv_mul_cancel]
  have hex : ∃ x, stageIncl k x = g ∧ stageRep k x = A := by
    rcases eq_one_or_eq_negOne (k + 1) _ he with e | e
    · exact ⟨h₀, inv_mul_eq_one.1 e, hh₀⟩
    · exact ⟨h₀ * negOne k, stageIncl_mul_negOne k h₀ g e, stageRep_mul_negOne k h₀ A hh₀⟩
  obtain ⟨x, hx, hxA⟩ := hex
  exact ⟨x, ⟨hx, hxA⟩, fun y hy => stageIncl_injective k (hy.1.trans hx.symm)⟩

theorem exists_faithful_stage (k : ℕ) : ∃ (N : ℕ) (f : stage k →* GL (Fin N) ℂ),
    Continuous f ∧ Function.Injective f := by
  refine exists_injective_continuous_of_injective
    (((MonoidHom.snd _ _).comp (gammaPairs _).subtype).comp (stage k).subtype)
    ((continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val) ?_
  refine (injective_iff_map_eq_one _).2 fun g hg => Subtype.ext (gammaPairs_ext ?_ ?_)
  · have hx : gammaPart g.1 = 1 := congrArg Subtype.val hg
    have hd : ((gammaTurnSystem _).mat g.1).det = 1 :=
      (gammaTurnSystem _).det_mat_of_mem (three_le k) g.2.1
    refine Matrix.toLin'.injective (LinearMap.ext fun w => ?_)
    have e := g.1.2.1 w
    change gammaPart g.1 * gammaMatrix _ w * (gammaPart g.1)ᵀ =
      ((gammaTurnSystem _).mat g.1).det • gammaMatrix _ ((gammaTurnSystem _).mat g.1 *ᵥ w) at e
    rw [hx, hd, one_mul, transpose_one, mul_one, one_smul] at e
    have hz : gammaMatrix (1 + k + 3) ((gammaTurnSystem _).mat g.1 *ᵥ w - w) = 0 := by
      rw [gammaMatrix_sub, ← e, sub_self]
    have h0 := congrFun (congrFun ((gammaMatrix_mul_self _ _).symm.trans
      (by rw [hz, mul_zero])) ⟨0, Nat.two_pow_pos _⟩) ⟨0, Nat.two_pow_pos _⟩
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.zero_apply] at h0
    rw [toLin'_apply, toLin'_apply]
    exact (sub_eq_zero.1 (dotProduct_self_eq_zero.1 h0)).trans (one_mulVec w).symm
  · exact congrArg Subtype.val hg

instance (k : ℕ) : IsTopologicalGroup (stage k) :=
  inferInstance

/-- The spin tower stabilizes every symmetry type `({±1}, 1)` in dimension one. -/
def stabilization (S : SymmetryType 1 ℤˣ) (hS : S.ρ = 1) : S.Stabilization where
  group k := stage k
  ρ := stageRep
  equiv := unitsEquiv
  incl := stageIncl
  ρ_equiv u := by
    exact (stageRep_zero _).trans (by rw [hS]; rfl)
  ρ_incl := stageRep_stageIncl
  existsUnique_incl_eq := existsUnique_stageIncl_eq
  isTopologicalGroup k := inferInstance
  compactSpace k := inferInstance
  exists_faithful := exists_faithful_stage
  continuous_ρ := continuous_stageRep
  specialOrthogonal_le k A hA :=
    let ⟨g, hg⟩ := exists_stageRep_eq k ⟨A, (mem_specialOrthogonalGroup_iff.1 hA).1⟩
      (mem_specialOrthogonalGroup_iff.1 hA).2
    ⟨g, congrArg Subtype.val hg⟩
  continuous_equiv := continuous_of_discreteTopology
  continuous_incl k := ((continuous_doubledPair _).comp continuous_subtype_val).subtype_mk _

/-- The internal symmetries of the tower commute with all of its elements. -/
theorem centralisesKer (k : ℕ) (g : stage k) : (stageRep k).CentralisesKer g := fun z hz => by
  rcases eq_one_or_eq_negOne k z hz with rfl | rfl
  · exact Commute.one_right _
  · exact commute_negOne k g

/-- A vector of `ℝ^{1+k}` as a vector of `ℝ^{1+k+3}`. -/
def padVec (k : ℕ) (u : Fin (1 + k) → ℝ) : Fin (1 + k + 3) → ℝ :=
  Fin.cons 0 (Fin.cons 0 (Fin.cons 0 u))

theorem padVec_dotProduct (k : ℕ) (u v : Fin (1 + k) → ℝ) :
    padVec k u ⬝ᵥ padVec k v = u ⬝ᵥ v := by
  simp [padVec, dotProduct, Fin.sum_univ_succ]

theorem padVec_neg (k : ℕ) (u : Fin (1 + k) → ℝ) : padVec k (-u) = -padVec k u := by
  refine funext (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => ?_))) <;>
    simp only [padVec, Pi.neg_apply, Fin.cons_zero, Fin.cons_succ, neg_zero]

theorem pad_mulVec (k : ℕ) (A : orthogonalGroup (Fin (1 + k)) ℝ) (w : Fin (1 + k) → ℝ) :
    (pad k A : Matrix (Fin (1 + k + 3)) (Fin (1 + k + 3)) ℝ) *ᵥ padVec k w =
      padVec k ((A : Matrix (Fin (1 + k)) (Fin (1 + k)) ℝ) *ᵥ w) := by
  show succDiag (succDiag (succDiag _)) *ᵥ _ = _
  simp only [padVec, succDiag_mulVec, Fin.tail_cons, Fin.cons_zero]

theorem pad_reflectionIn (k : ℕ) {u : Fin (1 + k) → ℝ} (hu : u ⬝ᵥ u = 1) :
    pad k ⟨reflectionIn u, reflectionIn_mem hu⟩ = (reflectionPair (padVec k u)
      ((padVec_dotProduct k u u).trans hu)).1.1 :=
  Subtype.ext (by
    show succDiag (succDiag (succDiag (reflectionIn u))) = _
    simp only [succDiag_reflectionIn]
    rfl)

/-- The product of two unit vectors, an element of `Spin(1 + k)`. -/
def vectorPair (k : ℕ) (u v : Fin (1 + k) → ℝ) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) : stage k :=
  ⟨reflectionPair (padVec k u) ((padVec_dotProduct k u u).trans hu) *
      reflectionPair (padVec k v) ((padVec_dotProduct k v v).trans hv),
    reflectionPair_mul_mem (three_le k) _ _,
    ⟨reflectionIn u, reflectionIn_mem hu⟩ * ⟨reflectionIn v, reflectionIn_mem hv⟩,
    (map_mul (pad k) _ _).trans (congrArg₂ (· * ·) (pad_reflectionIn k hu) (pad_reflectionIn k hv))⟩

theorem stageRep_vectorPair (k : ℕ) (u v : Fin (1 + k) → ℝ) (hu : u ⬝ᵥ u = 1)
    (hv : v ⬝ᵥ v = 1) :
    (stageRep k (vectorPair k u v hu hv) : Matrix (Fin (1 + k)) (Fin (1 + k)) ℝ) =
      reflectionIn u * reflectionIn v :=
  congrArg Subtype.val (pad_injective k ((pad_stageRep k (vectorPair k u v hu hv)).trans
    ((map_mul (pad k) ⟨_, reflectionIn_mem hu⟩ ⟨_, reflectionIn_mem hv⟩).trans
      (congrArg₂ (· * ·) (pad_reflectionIn k hu) (pad_reflectionIn k hv))).symm))

theorem gammaPart_vectorPair (k : ℕ) (u v : Fin (1 + k) → ℝ) (hu : u ⬝ᵥ u = 1)
    (hv : v ⬝ᵥ v = 1) : gammaPart (vectorPair k u v hu hv).1 =
      gammaMatrix _ (padVec k u) * gammaMatrix _ (padVec k v) :=
  rfl

theorem gammaPart_conj_vectors (k : ℕ) (g : stage k) (a b : Fin (1 + k) → ℝ) :
    gammaPart g.1 * (gammaMatrix _ (padVec k a) * gammaMatrix _ (padVec k b)) * (gammaPart g.1)ᵀ =
      gammaMatrix _ (padVec k ((stageRep k g : Matrix (Fin (1 + k)) (Fin (1 + k)) ℝ) *ᵥ a)) *
        gammaMatrix _ (padVec k ((stageRep k g : Matrix (Fin (1 + k)) (Fin (1 + k)) ℝ) *ᵥ b)) := by
  rw [gammaPart_conj, ← pad_mulVec, ← pad_mulVec, pad_stageRep]
  rfl

variable (k : ℕ) (x y p : stage k) (e a₁ a₂ a₃ : Fin (1 + k) → ℝ)

/-- The commutator of a quarter turn `e ↦ a₁`, `a₁ ↦ -e` with `a₁ a₂` is `-e a₁`. -/
theorem gammaPart_commutator (h₂ : a₂ ⬝ᵥ a₂ = 1)
    (hy : gammaPart y.1 = gammaMatrix _ (padVec k a₁) * gammaMatrix _ (padVec k a₂))
    (hx₁ : (stageRep k x : Matrix (Fin (1 + k)) (Fin (1 + k)) ℝ) *ᵥ a₁ = -e)
    (hx₂ : (stageRep k x : Matrix (Fin (1 + k)) (Fin (1 + k)) ℝ) *ᵥ a₂ = a₂) :
    gammaPart (x * y * x⁻¹ * y⁻¹).1 =
      -(gammaMatrix _ (padVec k e) * gammaMatrix _ (padVec k a₁)) := by
  show gammaPart x.1 * gammaPart y.1 * (gammaPart x.1)ᵀ * (gammaPart y.1)ᵀ = _
  rw [hy, gammaPart_conj_vectors, hx₁, hx₂, padVec_neg, gammaMatrix_neg, transpose_mul,
    transpose_gammaMatrix, transpose_gammaMatrix]
  simp only [neg_mul, mul_assoc]
  rw [← mul_assoc (gammaMatrix _ (padVec k a₂)) (gammaMatrix _ (padVec k a₂)),
    gammaMatrix_mul_self, padVec_dotProduct, h₂, one_smul, one_mul]

/-- A rotation `e ↦ a₂`, `a₁ ↦ a₃` conjugates `-e a₁` to `-a₂ a₃`. -/
theorem gammaPart_conj_commutator (c : stage k)
    (hc : gammaPart c.1 = -(gammaMatrix _ (padVec k e) * gammaMatrix _ (padVec k a₁)))
    (hp₀ : (stageRep k p : Matrix (Fin (1 + k)) (Fin (1 + k)) ℝ) *ᵥ e = a₂)
    (hp₁ : (stageRep k p : Matrix (Fin (1 + k)) (Fin (1 + k)) ℝ) *ᵥ a₁ = a₃) :
    gammaPart (p * c * p⁻¹).1 =
      -(gammaMatrix _ (padVec k a₂) * gammaMatrix _ (padVec k a₃)) := by
  show gammaPart p.1 * gammaPart c.1 * (gammaPart p.1)ᵀ = _
  rw [hc, mul_neg, neg_mul, gammaPart_conj_vectors, hp₀, hp₁]

section Dimension

/-- A coordinate vector of `ℝ⁴`. -/
def axis (i : Fin 4) : Fin 4 → ℝ :=
  fun j => if j = i then 1 else 0

theorem axis_apply (i j : Fin 4) : axis i j = if j = i then 1 else 0 :=
  rfl

theorem axis_dotProduct_self (i : Fin 4) : axis i ⬝ᵥ axis i = 1 := by
  fin_cases i <;> simp [axis_apply, dotProduct]

/-- The bisector of `e` and `a₁`. -/
def bisector₁ : Fin 4 → ℝ := ![Real.sqrt 2 / 2, Real.sqrt 2 / 2, 0, 0]

/-- The bisector of `e` and `-a₂`. -/
def bisector₂ : Fin 4 → ℝ := ![Real.sqrt 2 / 2, 0, -(Real.sqrt 2 / 2), 0]

/-- The bisector of `a₁` and `-a₃`. -/
def bisector₃ : Fin 4 → ℝ := ![0, Real.sqrt 2 / 2, 0, -(Real.sqrt 2 / 2)]

theorem bisector_dotProduct_self : bisector₁ ⬝ᵥ bisector₁ = 1 ∧ bisector₂ ⬝ᵥ bisector₂ = 1 ∧
    bisector₃ ⬝ᵥ bisector₃ = 1 := by
  have hr : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [bisector₁, bisector₂, bisector₃, dotProduct, Fin.sum_univ_four] <;> linarith

/-- The lift of the quarter turn in the plane of the first two coordinates. -/
def spinTurn : stage 3 :=
  vectorPair 3 bisector₁ (axis 0) bisector_dotProduct_self.1 (axis_dotProduct_self 0)

/-- The lift of the half turn in the plane of the second and third coordinates. -/
def spinFlip : stage 3 :=
  vectorPair 3 (axis 1) (axis 2) (axis_dotProduct_self 1) (axis_dotProduct_self 2)

/-- The lift of the double transposition of the four coordinates. -/
def spinSwap : stage 3 :=
  vectorPair 3 bisector₂ bisector₃ bisector_dotProduct_self.2.1 bisector_dotProduct_self.2.2

theorem stageRep_spinTurn : (stageRep 3 spinTurn : Matrix (Fin (1 + 3)) (Fin (1 + 3)) ℝ) =
    !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
  have hr : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [spinTurn, stageRep_vectorPair]
  show reflectionIn (n := 4) bisector₁ * reflectionIn (axis 0) = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflectionIn, bisector₁, axis_apply, mul_apply, Fin.sum_univ_four, vecMulVec_apply, one_apply,
      -mul_eq_zero] <;>
    linarith

theorem stageRep_spinFlip : (stageRep 3 spinFlip : Matrix (Fin (1 + 3)) (Fin (1 + 3)) ℝ) =
    diagonal ![1, -1, -1, 1] := by
  rw [spinFlip, stageRep_vectorPair]
  show reflectionIn (n := 4) (axis 1) * reflectionIn (axis 2) = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflectionIn, axis_apply, mul_apply, Fin.sum_univ_four, vecMulVec_apply, one_apply,
      -mul_eq_zero] <;>
    norm_num

theorem stageRep_spinSwap : (stageRep 3 spinSwap : Matrix (Fin (1 + 3)) (Fin (1 + 3)) ℝ) =
    !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] := by
  have hr : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [spinSwap, stageRep_vectorPair]
  show reflectionIn (n := 4) bisector₂ * reflectionIn bisector₃ = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflectionIn, bisector₂, bisector₃, mul_apply, Fin.sum_univ_four, one_apply,
      -mul_eq_zero] <;>
    linarith

/-- The gamma matrix of the `i`-th coordinate vector of `ℝ⁴`. -/
def axisMatrix (i : Fin 4) : Matrix (Fin (2 ^ (1 + 3 + 3))) (Fin (2 ^ (1 + 3 + 3))) ℝ :=
  gammaMatrix _ (padVec 3 (axis i))

theorem gammaPart_spinCommutator :
    gammaPart (spinTurn * spinFlip * spinTurn⁻¹ * spinFlip⁻¹).1 =
      -(axisMatrix 0 * axisMatrix 1) := by
  refine gammaPart_commutator 3 _ _ (axis 0) (axis 1) (axis 2) (axis_dotProduct_self 2)
    (gammaPart_vectorPair 3 _ _ _ _) ?_ ?_ <;>
  · rw [stageRep_spinTurn]
    funext (i : Fin 4)
    fin_cases i <;> simp [axis_apply, mulVec, dotProduct]

theorem gammaPart_spinConjugate :
    gammaPart (spinSwap * (spinTurn * spinFlip * spinTurn⁻¹ * spinFlip⁻¹) * spinSwap⁻¹).1 =
      -(axisMatrix 2 * axisMatrix 3) := by
  refine gammaPart_conj_commutator 3 _ (axis 0) (axis 1) (axis 2) (axis 3) _
    gammaPart_spinCommutator ?_ ?_ <;>
  · rw [stageRep_spinSwap]
    funext i
    fin_cases i <;> simp [axis_apply, mulVec, dotProduct]

end Dimension

end SymmetryType.SpinTower

end
