/-
Representations of the fundamental group of the flat torus by quarter turns of the plane.
-/
import Canon.AlgebraicGeometry.CharacterVariety.InvariantFunction
import Canon.Lemmas.Goldman.Parabolic.FundamentalCycle
import Canon.Lemmas.Goldman.Representation.ConePoint
import Canon.Lemmas.StatementNotions.PairingForm.FlatTorus

/-!
# The torus and the quarter turns

In the group of the motions `z ↦ i ^ r z + b` of the complex plane send one coordinate loop of the
flat torus to a quarter turn and the other to the identity.  All these representations are
conjugate, and their first cohomology is zero, so a point is their smooth quotient.

## Main results

* `StatementNotions.QuarterTurn.eq_turnRep`: the representations.
* `StatementNotions.QuarterTurn.isSmoothQuotient_turns`: the quotient.
* `StatementNotions.QuarterTurn.cupPairing_eq_zero`: the pairing on the fundamental class.
-/

noncomputable section

namespace StatementNotions.QuarterTurn

open FlatTorusQuotient Goldman Goldman.ConePoint Goldman.TorusLog TopologicalSpace
open scoped Manifold ContDiff Topology

/-- The first coordinate loop goes to the quarter turn about the origin with translation part `z`,
the second to the identity. -/
def turnRep (z : ℂ) : LoopGroup →* Motion :=
  ((zpowersHom Motion (mk z rot)).comp (AddMonoidHom.toMultiplicative (AddMonoidHom.fst ℤ ℤ))).comp
    windings.toMonoidHom

theorem turnRep_loopA (z : ℂ) : turnRep z loopA = mk z rot := by
  simp [turnRep, loopA]

theorem turnRep_loopB (z : ℂ) : turnRep z loopB = 1 := by
  simp [turnRep, loopB]

/-- A homomorphism is determined by its values at the coordinate loops. -/
theorem hom_ext {Γ : Type*} [Group Γ] {φ ψ : LoopGroup →* Γ} (hA : φ loopA = ψ loopA)
    (hB : φ loopB = ψ loopB) : φ = ψ := by
  refine MonoidHom.ext fun γ => ?_
  have h := congrArg windings.symm (eq_zpow_mul_zpow (windings γ))
  rw [windings.symm_apply_apply, map_mul, map_zpow, map_zpow] at h
  have h1 (χ : LoopGroup →* Γ) :
      χ γ = χ loopA ^ (windings γ).toAdd.1 * χ loopB ^ (windings γ).toAdd.2 := by
    conv_lhs => rw [h]
    rw [map_mul, map_zpow, map_zpow]
    rfl
  rw [h1 φ, h1 ψ, hA, hB]

/-- The representations that turn the plane by a right angle along the first coordinate loop and do
not turn it along the second. -/
def turns : Set (LoopGroup →* Motion) := {φ | (φ loopA).2 = rot ∧ (φ loopB).2 = 1}

/-- The coordinate loops commute. -/
theorem loopA_mul_loopB : loopA * loopB = loopB * loopA :=
  (map_mul windings.symm genA genB).symm.trans
    ((congrArg windings.symm (mul_comm genA genB)).trans (map_mul windings.symm genB genA))

/-- The representations are given by the translation part of the first turn. -/
theorem eq_turnRep {φ : LoopGroup →* Motion} (h : φ ∈ turns) : φ = turnRep (φ loopA).1 := by
  refine hom_ext ?_ ?_
  · rw [turnRep_loopA]
    exact ext_parts rfl h.1
  · rw [turnRep_loopB]
    refine ext_parts ?_ h.2
    have h1 := congrArg Prod.fst (congrArg φ loopA_mul_loopB)
    rw [map_mul, map_mul] at h1
    have h2 : (φ loopA).1 + turn (φ loopA).2 * (φ loopB).1 =
      (φ loopB).1 + turn (φ loopB).2 * (φ loopA).1 := h1
    rw [h.1, h.2, turn_rot, map_one, one_mul, add_comm, add_left_inj] at h2
    show (φ loopB).1 = 0
    have h3 : (Complex.I - 1) * (φ loopB).1 = 0 := by linear_combination h2
    refine (mul_eq_zero.1 h3).resolve_left fun h4 => ?_
    have := congrArg Complex.im h4
    simp at this

/-- The translation part of the value at `γ` for the unit parameter. -/
def weight (γ : LoopGroup) : ℂ := (turnRep 1 γ).1

/-- The turn of the value at `γ`. -/
def rotation (γ : LoopGroup) : Rot := (turnRep 1 γ).2

/-- The translation parts at the first coordinate loop and at its square. -/
theorem weight_loopA : weight loopA = 1 ∧ weight (loopA * loopA) = 1 + Complex.I := by
  have h : turnRep 1 loopA = mk 1 rot := turnRep_loopA 1
  refine ⟨congrArg (fun g : Motion => g.1) h, ?_⟩
  rw [weight, map_mul, h]
  show 1 + turn rot * 1 = 1 + Complex.I
  rw [turn_rot, mul_one]

/-- The values of the representations. -/
theorem turnRep_apply (z : ℂ) (γ : LoopGroup) : turnRep z γ = mk (z * weight γ) (rotation γ) := by
  have h : turnRep z = (scale z).comp (turnRep 1) := hom_ext
    (by
      rw [MonoidHom.comp_apply, turnRep_loopA, turnRep_loopA]
      exact ext_parts (mul_one z).symm rfl)
    (by rw [MonoidHom.comp_apply, turnRep_loopB, turnRep_loopB, map_one])
  exact DFunLike.congr_fun h γ

/-- The quotient of two values is a translation. -/
theorem turnRep_mul_inv (z w : ℂ) (γ : LoopGroup) :
    turnRep z γ * (turnRep w γ)⁻¹ = mk ((z - w) * weight γ) 1 := by
  rw [turnRep_apply, turnRep_apply]
  refine ext_parts ?_ (mul_inv_cancel _)
  show z * weight γ + turn (rotation γ) * -(turn (rotation γ)⁻¹ * (w * weight γ)) =
    (z - w) * weight γ
  linear_combination (-(w * weight γ)) * turn_mul_inv (rotation γ)

/-- A cocycle is given by its value at the first coordinate loop. -/
theorem cocycle_eq {φ : LoopGroup →* Motion} (h : φ ∈ turns) {u : LoopGroup → lieAlgebra}
    (hu : ∀ γ δ, u (γ * δ) = u γ + LieGroup.adRepresentation model Motion (φ γ) (u δ))
    (γ : LoopGroup) : part (u γ) = part (u loopA) * weight γ := by
  let χ : LoopGroup →* Motion := MonoidHom.mk' (fun γ => mk (part (u γ)) (φ γ).2) fun a b => by
    have h2 : (φ (a * b)).2 = (φ a).2 * (φ b).2 := congrArg Prod.snd (map_mul φ a b)
    refine ext_parts ?_ h2
    show part (u (a * b)) = part (u a) + turn (φ a).2 * part (u b)
    rw [hu, part_add, part_ad]
  have hχ : χ ∈ turns := h
  have h1 := congrArg Prod.fst ((DFunLike.congr_fun (eq_turnRep hχ) γ).trans (turnRep_apply _ γ))
  exact h1

/-- The value of a representation at `γ` varies continuously. -/
theorem continuous_apply_snd (γ : LoopGroup) :
    Continuous[homTopology LoopGroup Motion, _] fun φ : LoopGroup →* Motion => (φ γ).2 := by
  let _ := homTopology LoopGroup Motion
  exact continuous_rotationPart.comp
    ((continuous_apply (A := fun _ : LoopGroup => Motion) γ).comp continuous_induced_dom)

/-- The representations by quarter turns form an open set. -/
theorem isOpen_turns : IsOpen[homTopology LoopGroup Motion] turns := by
  let _ := homTopology LoopGroup Motion
  exact ((isOpen_discrete {rot}).preimage (continuous_apply_snd loopA)).inter
    ((isOpen_discrete {(1 : Rot)}).preimage (continuous_apply_snd loopB))

/-- The representations by quarter turns as a family over the plane. -/
def planeTurns (q : (⊤ : Opens Space)) : LoopGroup →* Motion := turnRep (coord q.1)

theorem turnRep_mem (z : ℂ) : turnRep z ∈ turns :=
  ⟨congrArg (fun g : Motion => g.2) (turnRep_loopA z),
    congrArg (fun g : Motion => g.2) (turnRep_loopB z)⟩

/-- The derivative of a value of the family, divided by the value at the centre. -/
theorem mfderiv_planeTurns (q : (⊤ : Opens Space)) (v : Space) (γ : LoopGroup) :
    part (mfderiv (𝓡 2) model (fun y => planeTurns y γ * (planeTurns q γ)⁻¹) q v) =
      coord v * weight γ := by
  have h : (fun y => planeTurns y γ * (planeTurns q γ)⁻¹) =
      fun y : (⊤ : Opens Space) => mk ((coord y.1 - coord q.1) * weight γ) 1 := funext fun y =>
    turnRep_mul_inv _ _ γ
  let F : Space → ℂ := fun y => (coord y - coord q.1) * weight γ
  let D : Space →L[ℝ] ℂ :=
    ((ContinuousLinearMap.mul ℝ ℂ).flip (weight γ)).comp (coord : Space →L[ℝ] ℂ)
  have hF : HasFDerivAt F D q.1 :=
    ((ContinuousLinearMap.mul ℝ ℂ).flip (weight γ)).hasFDerivAt.comp q.1
      ((coord : Space →L[ℝ] ℂ).hasFDerivAt.sub_const (coord q.1))
  have hs : ContMDiff (𝓡 2) (𝓡 2) ∞ (Subtype.val : (⊤ : Opens Space) → Space) :=
    contMDiff_subtype_val
  have h1 := mfderiv_comp_apply (I' := 𝓡 2) (I'' := 𝓘(ℝ, ℂ)) q (g := F)
    (f := (Subtype.val : (⊤ : Opens Space) → _)) hF.differentiableAt.mdifferentiableAt
    (hs.mdifferentiable (by simp) q) v
  rw [Manifold.mfderiv_opens_subtype_val, mfderiv_eq_fderiv, hF.fderiv] at h1
  have h2 := mfderiv_mk (J := 𝓡 2) (f := F ∘ Subtype.val) (w := q) (1 : Rot)
    (hF.differentiableAt.mdifferentiableAt.comp q (hs.mdifferentiable (by simp) q)) v
  rw [h]
  exact (congrArg Prod.fst h2).trans h1

/-- The values of the family are smooth. -/
theorem contMDiff_planeTurns (γ : LoopGroup) : ContMDiff (𝓡 2) model ∞ fun q => planeTurns q γ := by
  have hs : ContMDiff (𝓡 2) (𝓡 2) ∞ (Subtype.val : (⊤ : Opens Space) → Space) :=
    contMDiff_subtype_val
  have h : (fun q => planeTurns q γ) =
      fun q : (⊤ : Opens Space) => mk (coord q.1 * weight γ) (rotation γ) :=
    funext fun q => turnRep_apply _ _
  rw [h]
  exact fun q => contMDiffAt_mk _ (((((ContinuousLinearMap.mul ℝ ℂ).flip (weight γ)).comp
    (coord : Space →L[ℝ] ℂ)).contMDiff.comp hs) q)

/-- The centre of the first turn depends continuously on the representation. -/
theorem continuous_centre : Continuous[homTopology LoopGroup Motion, _]
    fun φ : LoopGroup →* Motion => coord.symm (φ loopA).1 := by
  let _ := homTopology LoopGroup Motion
  have h : Continuous fun φ : LoopGroup →* Motion => φ loopA :=
    (continuous_apply (A := fun _ : LoopGroup => Motion) loopA).comp continuous_induced_dom
  exact coord.symm.continuous.comp (contMDiff_translationPart.continuous.comp h)

/-- The family depends continuously on the parameter. -/
theorem continuous_planeTurns : Continuous[_, homTopology LoopGroup Motion] planeTurns := by
  let _ := homTopology LoopGroup Motion
  refine continuous_induced_rng.2 (continuous_pi fun γ => ?_)
  exact (contMDiff_planeTurns γ).continuous

/-- The family is an embedding. -/
theorem isEmbedding_planeTurns :
    @Topology.IsEmbedding _ _ _ (homTopology LoopGroup Motion) planeTurns := by
  let _ := homTopology LoopGroup Motion
  have h : Function.LeftInverse
      (fun φ : LoopGroup →* Motion => (⟨coord.symm (φ loopA).1, trivial⟩ : (⊤ : Opens Space)))
        planeTurns := fun q => Subtype.ext ((congrArg (fun g : Motion => coord.symm g.1)
      (turnRep_loopA (coord q.1))).trans (coord.symm_apply_apply q.1))
  exact h.isEmbedding (continuous_centre.subtype_mk _) continuous_planeTurns

/-- The parameter of a representation. -/
theorem planeTurns_eq {φ : LoopGroup →* Motion} (h : φ ∈ turns) :
    planeTurns ⟨coord.symm (φ loopA).1, trivial⟩ = φ :=
  (congrArg turnRep (coord.apply_symm_apply _)).trans (eq_turnRep h).symm

/-- The family is a local parametrisation of the representations. -/
theorem isLocalParametrization_planeTurns : IsLocalParametrization model planeTurns := by
  refine ⟨isEmbedding_planeTurns, ?_, contMDiff_planeTurns, fun q v hv => ?_⟩
  · convert isOpen_turns
    ext φ
    exact ⟨fun ⟨q, hq⟩ => hq ▸ turnRep_mem _, fun h => ⟨_, planeTurns_eq h⟩⟩
  · have h := mfderiv_comp_apply (I' := model) (I'' := model) q
      (g := fun a : Motion => a * (planeTurns q loopA)⁻¹) (f := fun y => planeTurns y loopA)
      ((contMDiff_mul_right (I := model) (n := ∞)).mdifferentiable (by simp) _)
      ((contMDiff_planeTurns loopA).mdifferentiable (by simp) q) v
    have h1 := (mfderiv_planeTurns q v loopA).symm.trans
      (congrArg part (h.trans ((congrArg _ (hv loopA)).trans (map_zero _))))
    rw [weight_loopA.1, mul_one] at h1
    exact coord.map_eq_zero_iff.1 h1

/-- The representations are smooth points. -/
theorem isSmoothPoint_turns {φ : LoopGroup →* Motion} (h : φ ∈ turns) : IsSmoothPoint model φ := by
  refine ⟨2, ⊤, planeTurns, isLocalParametrization_planeTurns, ⟨coord.symm (φ loopA).1, trivial⟩,
    planeTurns_eq h, fun u hu => ⟨coord.symm (part (u loopA)), fun γ => part_injective ?_⟩⟩
  have h1 := mfderiv_planeTurns ⟨coord.symm (φ loopA).1, trivial⟩ (coord.symm (part (u loopA))) γ
  rw [planeTurns_eq h, coord.apply_symm_apply] at h1
  exact (cocycle_eq h hu γ).trans h1.symm

/-- Conjugation keeps the turns. -/
theorem conj_mem_turns (g : Motion) {φ : LoopGroup →* Motion} (h : φ ∈ turns) :
    (MulAut.conj g).toMonoidHom.comp φ ∈ turns :=
  ⟨(congrArg (fun a : Motion => a.2) (conj_eq g (φ loopA))).trans h.1,
    (congrArg (fun a : Motion => a.2) (conj_eq g (φ loopB))).trans h.2⟩

/-- The representations are conjugate. -/
theorem exists_conj {φ ψ : LoopGroup →* Motion} (hφ : φ ∈ turns) (hψ : ψ ∈ turns) :
    ∃ g : Motion, (MulAut.conj g).toMonoidHom.comp φ = ψ := by
  have hI : (1 - Complex.I) ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
  let t : ℂ := ((ψ loopA).1 - (φ loopA).1) / (1 - Complex.I)
  have ht : t * (1 - Complex.I) = (ψ loopA).1 - (φ loopA).1 := div_mul_cancel₀ _ hI
  have h1 : (mk t 1 * φ loopA * (mk t 1)⁻¹).1 = (ψ loopA).1 := by
    refine (congrArg (fun a : Motion => a.1) (conj_eq (mk t 1) (φ loopA))).trans ?_
    show t + turn 1 * (φ loopA).1 - turn (φ loopA).2 * t = (ψ loopA).1
    rw [map_one, hφ.1, turn_rot]
    linear_combination ht
  refine ⟨mk t 1, (eq_turnRep (conj_mem_turns _ hφ)).trans ?_⟩
  exact (congrArg turnRep h1).trans (eq_turnRep hψ).symm

/-- **The quotient.**  A point is the smooth quotient of the representations by quarter turns. -/
theorem isSmoothQuotient_turns :
    IsSmoothQuotient model (𝓡 0) turns fun _ => (0 : EuclideanSpace ℝ (Fin 0)) where
  isOpen := isOpen_turns
  conj_mem g _ h := conj_mem_turns g h
  isSmoothPoint _ h := isSmoothPoint_turns h
  surjective _ := ⟨⟨turnRep 0, turnRep_mem 0⟩, Subsingleton.elim _ _⟩
  eq_iff φ ψ := ⟨fun _ => exists_conj φ.2 ψ.2, fun _ => rfl⟩
  submersion _ _ _ _ := ⟨contMDiff_const, fun _ _ =>
    ⟨0, Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩⟩

/-- The translation part as a linear map. -/
def partLinear : lieAlgebra →ₗ[ℝ] ℂ where
  toFun := part
  map_add' := part_add
  map_smul' _ _ := rfl

/-- The inner product of the translation parts, which the turns preserve. -/
def planeForm : LieGroup.OrthogonalStructure model Motion where
  form := (innerₗ ℂ).compl₁₂ partLinear partLinear
  nondegenerate := by
    have h (X : lieAlgebra) (h : inner ℝ (part X) (part X) = 0) : X = 0 :=
      part_injective (inner_self_eq_zero.1 h)
    exact ⟨fun X hX => h X (hX X), fun X hX => h X (hX X)⟩
  isSymm := ⟨fun X Y => real_inner_comm (part Y) (part X)⟩
  adjoint_invariant g X Y := by
    show inner ℝ (part (LieGroup.adRepresentation model Motion g X))
      (part (LieGroup.adRepresentation model Motion g Y)) = inner ℝ (part X) (part Y)
    have ht : (starRingEnd ℂ) (turn g.2) * turn g.2 = 1 := by
      rw [Complex.conj_mul', norm_turn, Complex.ofReal_one, one_pow]
    rw [part_ad, part_ad, Complex.inner, Complex.inner, map_mul]
    exact congrArg Complex.re (by linear_combination (starRingEnd ℂ) (part X) * part Y * ht)

/-- **The pairing on the fundamental class.**  Every cocycle is a coboundary, so the cup product of
two cocycles is zero there. -/
theorem cupPairing_eq_zero (m : LieGroup.OrthogonalStructure model Motion) {φ : LoopGroup →* Motion}
    (h : φ ∈ turns) {c : LoopGroup × LoopGroup →₀ ℤ}
    (hc : IsFundamentalGroupCycle (Manifold.FlatTorus.orientation 2) 0 c)
    {u v : LoopGroup → lieAlgebra}
    (hu : ∀ γ δ, u (γ * δ) = u γ + LieGroup.adRepresentation model Motion (φ γ) (u δ))
    (hv : ∀ γ δ, v (γ * δ) = v γ + LieGroup.adRepresentation model Motion (φ γ) (v δ)) :
    cupPairing model m.form φ c u v = 0 := by
  have hI : 1 - Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
  let X : lieAlgebra := vector (part (u loopA) / (1 - Complex.I))
  have hb (γ : LoopGroup) : u γ = X - LieGroup.adRepresentation model Motion (φ γ) X := by
    refine part_injective ((cocycle_eq h hu γ).trans ((congrArg (· * weight γ) ?_).trans
      (cocycle_eq (u := fun γ => X - LieGroup.adRepresentation model Motion (φ γ) X) h
        (fun a b => ?_) γ).symm))
    · rw [part_sub, part_ad, h.1, turn_rot, part_vector, ← one_sub_mul, mul_div_cancel₀ _ hI]
    · rw [map_mul, map_mul, map_sub]
      show X - LieGroup.adRepresentation model Motion (φ a)
        (LieGroup.adRepresentation model Motion (φ b) X) = _
      abel
  rw [← hc.linearCombination_coboundary (Manifold.FlatTorus.orientation 2)
    Surface.flatTorusClosedOriented.isOfType fun γ => -m.form X (v γ), cupPairing,
    Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun ab _ => congrArg _ ?_
  have hm : m.form (LieGroup.adRepresentation model Motion (φ ab.1) X)
    (LieGroup.adRepresentation model Motion (φ ab.1) (v ab.2)) = m.form X (v ab.2) :=
      m.adjoint_invariant (φ ab.1) X (v ab.2)
  rw [hb, hv, map_sub, map_add, LinearMap.sub_apply]
  linear_combination -hm

/-- A function of pairs with one value on all fundamental cycles is a cocycle. -/
theorem cocycle_of_forall_cycle {r : ℝ} {f : LoopGroup × LoopGroup → ℝ}
    (h : ∀ c, IsFundamentalGroupCycle (Manifold.FlatTorus.orientation 2) 0 c →
      (c.sum fun ab n => n • f ab) = r) (a b k : LoopGroup) :
    f (b, k) + f (a, b * k) = f (a * b, k) + f (a, b) := by
  obtain ⟨c, hc⟩ := exists_cycle
  have h1 := h c hc
  obtain ⟨z, q, hz, hb⟩ := hc
  have h2 := h _ ⟨z, q, hz, (congrArg (· ∈ _) (add_sub_right_comm _ _ _)).mpr
    (Submodule.add_mem _ hb (mem_boundaries₂_triple a b k))⟩
  simp only [← Finsupp.linearCombination_apply, map_add, map_sub, Finsupp.linearCombination_single,
    one_smul] at h1 h2
  linear_combination h2 - h1

/-- A curve through the quarter turn about the origin with velocity `x` at the first coordinate
loop. -/
theorem exists_turnCurve (x : ℂ) : ∃ a : ℝ → turns, a 0 = ⟨turnRep 0, turnRep_mem 0⟩ ∧
    IsSmoothCurve model (fun t => (a t).1) ∧
      ∀ γ, part (velocity model (fun t => (a t).1) γ) = x * weight γ := by
  have hl (γ : LoopGroup) : HasDerivAt (fun t : ℝ => (t : ℂ) * x * weight γ) (x * weight γ) 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const x).mul_const (weight γ)
  have hs (γ : LoopGroup) : ContDiff ℝ ∞ fun t : ℝ => (t : ℂ) * x * weight γ :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).mul contDiff_const
  refine ⟨fun t => ⟨turnRep (t * x), turnRep_mem _⟩, by simp, ⟨Set.univ, Filter.univ_mem, fun γ =>
    ContMDiff.contMDiffOn fun t => ?_⟩, fun γ => ?_⟩
  · simp only [turnRep_apply]
    exact contMDiffAt_mk _ (hs γ).contMDiff.contMDiffAt
  · have h : (fun t : ℝ => turnRep (t * x) γ * (turnRep ((0 : ℝ) * x) γ)⁻¹) =
        fun t : ℝ => mk (t * x * weight γ) 1 := funext fun t => by
      rw [turnRep_mul_inv]
      simp
    have h1 := mfderiv_mk (J := 𝓘(ℝ, ℝ)) (1 : Rot) (hl γ).differentiableAt.mdifferentiableAt (1 : ℝ)
    rw [← h, mfderiv_eq_fderiv] at h1
    exact (congrArg Prod.fst h1).trans (hl γ).deriv

end StatementNotions.QuarterTurn

end
