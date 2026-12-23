/-
The vertices and edges of a cube model over two elements modulo a marked variable.
-/
import Canon.Lemmas.Dowlin.EdgeMap
import Canon.Lemmas.TopologicalTheories.KH.Endgame.CubeModel
import Canon.Lemmas.TopologicalTheories.KH.Endgame.EdgeElement
import Canon.Lemmas.TopologicalTheories.KH.Endgame.KillVariables

/-!
# Vertices and edges modulo a marked variable

Let the variable `X i` of a cube model go to the arc `p`.  Over a state the homology modulo it
maps isomorphically to the functions on the labels of the circles that are false at the circle of
`p`, by the coefficients of the square-free monomials; along an edge the image of the monomial of
a label is the monomial times an element that is standard up to higher terms.

## Main results

* `FarTopology.KH.CubeModel.exists_vertexHomology`.
* `FarTopology.KH.CubeModel.exists_edgeElement`.
* `FarTopology.KH.CubeModel.killedBlock_killVector`.
-/

open MvPolynomial Function Matrix KhovanovB.CubeCommutes

namespace FarTopology.KH.CubeModel

open Dowlin (squareIdeal mem_squareIdeal_of_X_mul_mem mem_sup_span_X_iff labelExp labelExp_injective
  monomial_labelExp)

section Blocks

variable {R α β : Type*} [CommRing R] [Fintype α] [Fintype β] {A : Matrix α α R}
  {F : Matrix α β R} {B : Matrix β β R} {u : α → R} {v : β → R} {z : R} {b : β → R}

/-- A chain map carries the multipliers of a class into those of its image. -/
theorem mul_smul_mem_range (hAF : A * F + F * B = 0) (hz : u ᵥ* F = z • v + b ᵥ* B) {a : R}
    (ha : a • u ∈ LinearMap.range A.vecMulLinear) :
    (a * z) • v ∈ LinearMap.range B.vecMulLinear := by
  obtain ⟨x, hx⟩ := ha
  rw [vecMulLinear_apply] at hx
  have h : (x ᵥ* A) ᵥ* F = -((x ᵥ* F) ᵥ* B) := by
    rw [vecMul_vecMul, eq_neg_of_add_eq_zero_left hAF, vecMul_neg, vecMul_vecMul]
  rw [hx, smul_vecMul, hz, smul_add, smul_smul] at h
  refine ⟨-(x ᵥ* F) - a • b, ?_⟩
  rw [vecMulLinear_apply, sub_vecMul, neg_vecMul, smul_vecMul, ← h, add_sub_cancel_right]

/-- A null-homotopy of a scalar makes the product of the two elements equal to the scalar. -/
theorem sub_mul_smul_mem_range {G : Matrix β α R} {a₁ : Matrix α α R} {ρ w : R} {b' : α → R}
    [DecidableEq α] (hGA : B * G + G * A = 0) (hs : A * a₁ + F * G + a₁ * A = ρ • 1)
    (hu : u ᵥ* A = 0) (hz : u ᵥ* F = z • v + b ᵥ* B) (hw : v ᵥ* G = w • u + b' ᵥ* A) :
    (ρ - z * w) • u ∈ LinearMap.range A.vecMulLinear := by
  have h : (u ᵥ* A) ᵥ* a₁ + (u ᵥ* F) ᵥ* G + (u ᵥ* a₁) ᵥ* A = ρ • u := by
    rw [vecMul_vecMul, vecMul_vecMul, vecMul_vecMul, ← vecMul_add, ← vecMul_add, hs, vecMul_smul,
      vecMul_one]
  have hbG : (b ᵥ* B) ᵥ* G = -((b ᵥ* G) ᵥ* A) := by
    rw [vecMul_vecMul, eq_neg_of_add_eq_zero_left hGA, vecMul_neg, vecMul_vecMul]
  rw [hu, zero_vecMul, zero_add, hz, add_vecMul, smul_vecMul, hw, hbG, smul_add, smul_smul] at h
  refine ⟨u ᵥ* a₁ + z • b' - b ᵥ* G, ?_⟩
  rw [vecMulLinear_apply, sub_vecMul, add_vecMul, smul_vecMul, sub_smul, ← h]
  abel

end Blocks

variable {D : Diagram.PD} {ι σ : Type} [Fintype σ] [DecidableEq σ] (M : CubeModel D ι σ) (i : ι)

/-- The coefficients at the labels of the circles of a state that are false at a marked arc. -/
noncomputable def circleCoeff (s : D.State) (p : D.Edge) :
    MvPolynomial D.Edge (ZMod 2) →ₗ[ZMod 2]
      ({ℓ : D.Circle s → Bool // ℓ (D.circleOf s p) = false} → ZMod 2) :=
  LinearMap.pi fun ℓ => lcoeff (ZMod 2) (labelExp ℓ.1) ∘ₗ (rename (D.circleOf s)).toLinearMap

/-- The value of `circleCoeff`. -/
theorem circleCoeff_apply (s : D.State) (p : D.Edge) (a : MvPolynomial D.Edge (ZMod 2))
    (ℓ : {ℓ : D.Circle s → Bool // ℓ (D.circleOf s p) = false}) :
    circleCoeff s p a ℓ = coeff (labelExp ℓ.1) (rename (D.circleOf s) a) := rfl

/-- The multiples of the variable `i` over a state. -/
noncomputable def markedRange (s : D.State) : Submodule (MvPolynomial ι (ZMod 2))
    ({x // M.vertex x = s} → MvPolynomial ι (ZMod 2)) :=
  LinearMap.range ((X i : MvPolynomial ι (ZMod 2)) • LinearMap.id)

/-- The differential of a state squares to zero. -/
theorem block_mul_block (s : D.State) : M.block s s * M.block s s = 0 := by
  ext x y : 1
  rw [Matrix.mul_apply, Matrix.zero_apply]
  simp only [block, Matrix.submatrix_apply]
  have h : ∑ z, M.matrix x.1 z * M.matrix z y.1 = 0 := by
    rw [← Matrix.mul_apply, M.matrix_mul_self, Matrix.zero_apply]
  rw [← h, ← Finset.sum_subtype (Finset.univ.filter fun z => M.vertex z = s) (fun z => by simp)
    fun z => M.matrix x.1 z * M.matrix z y.1]
  refine Finset.sum_filter_of_ne fun z _ hz => le_antisymm ?_ ?_
  · exact fun c hc => y.2 ▸ M.vertex_le z y.1 (right_ne_zero_of_mul hz) c hc
  · exact fun c hc => M.vertex_le x.1 z (left_ne_zero_of_mul hz) c (x.2.symm ▸ hc)

/-- A multiple of a generator is a boundary exactly when it vanishes in the circle algebra. -/
theorem smul_gen_mem_range_iff (s : D.State) (r : MvPolynomial ι (ZMod 2)) :
    r • M.gen s ∈ LinearMap.range (M.block s s).vecMulLinear ↔
      rename (D.circleOf s) (M.arcs r) ∈ squareIdeal (ZMod 2) (D.Circle s) := by
  have h := (M.cyclic s).smul_mem_iff r
  rw [sup_bot_eq] at h
  exact h

/-- The generator is a cycle. -/
theorem gen_vecMul (s : D.State) : M.gen s ᵥ* M.block s s = 0 := by
  have h := (M.cyclic s).map_mem
  rw [Submodule.mem_bot] at h
  exact h

/-- A cycle is a multiple of the generator up to a boundary. -/
theorem exists_eq_smul_add {s : D.State} {v : {x // M.vertex x = s} → MvPolynomial ι (ZMod 2)}
    (hv : v ᵥ* M.block s s = 0) :
    ∃ (r : MvPolynomial ι (ZMod 2)) (b : {x // M.vertex x = s} → MvPolynomial ι (ZMod 2)),
      v = r • M.gen s + b ᵥ* M.block s s := by
  obtain ⟨r, hr⟩ := (M.cyclic s).exists_smul v (by rw [Submodule.mem_bot]; exact hv)
  rw [sup_bot_eq] at hr
  obtain ⟨b, hb⟩ := hr
  exact ⟨r, b, by
    rw [show b ᵥ* M.block s s = v - r • M.gen s from hb, add_sub_cancel]⟩

variable [DecidableEq ι]

omit [DecidableEq ι] in
/-- The cycles modulo the variable are multiples of the generator up to boundaries and multiples
of the variable. -/
theorem exists_smul_sub_mem {p : D.Edge} (hp : M.arcs (X i) = X p) {s : D.State}
    {v : {x // M.vertex x = s} → MvPolynomial ι (ZMod 2)}
    (hv : v ᵥ* M.block s s ∈ M.markedRange i s) :
    ∃ r : MvPolynomial ι (ZMod 2), v - r • M.gen s ∈
      LinearMap.range (M.block s s).vecMulLinear ⊔ M.markedRange i s := by
  obtain ⟨w, hw⟩ := hv
  simp only [LinearMap.smul_apply, LinearMap.id_apply] at hw
  have hw0 : w ᵥ* M.block s s = 0 := by
    have h : (X i : MvPolynomial ι (ZMod 2)) • (w ᵥ* M.block s s) = 0 := by
      rw [← smul_vecMul, hw, vecMul_vecMul, M.block_mul_block, vecMul_zero]
    exact funext fun x => (mul_eq_zero.1 (congrFun h x :
      X i * (w ᵥ* M.block s s) x = 0)).resolve_left (X_ne_zero i)
  obtain ⟨r, b, hr⟩ := M.exists_eq_smul_add hw0
  have hr0 : rename (D.circleOf s) (M.arcs r) ∈ squareIdeal (ZMod 2) (D.Circle s) := by
    classical
    refine mem_squareIdeal_of_X_mul_mem (a := D.circleOf s p) ?_
    have h : ((X i : MvPolynomial ι (ZMod 2)) * r) • M.gen s ∈
        LinearMap.range (M.block s s).vecMulLinear := by
      refine ⟨v - (X i : MvPolynomial ι (ZMod 2)) • b, ?_⟩
      rw [vecMulLinear_apply, sub_vecMul, smul_vecMul, ← hw, hr, smul_add, add_sub_cancel_right,
        mul_smul]
    rwa [smul_gen_mem_range_iff, map_mul, map_mul, hp, rename_X] at h
  obtain ⟨b', hb'⟩ := (M.smul_gen_mem_range_iff s r).2 hr0
  rw [vecMulLinear_apply] at hb'
  obtain ⟨r', b'', h⟩ := M.exists_eq_smul_add (s := s)
    (v := v - (X i : MvPolynomial ι (ZMod 2)) • (b' + b)) (by
      rw [sub_vecMul, smul_vecMul, add_vecMul, hb', ← hr, hw, sub_self])
  refine ⟨r', Submodule.mem_sup.2 ⟨_, ⟨b'', rfl⟩, _, ⟨b' + b, rfl⟩, ?_⟩⟩
  rw [LinearMap.smul_apply, LinearMap.id_apply, vecMulLinear_apply]
  rw [sub_eq_iff_eq_add] at h
  conv_rhs => rw [h]
  abel

omit [DecidableEq ι] in
/-- The kernel on multiples of the generator: the circle algebra with the marked circle killed. -/
theorem smul_gen_mem_sup_iff {p : D.Edge} (hp : M.arcs (X i) = X p) (s : D.State)
    (r : MvPolynomial ι (ZMod 2)) :
    r • M.gen s ∈ LinearMap.range (M.block s s).vecMulLinear ⊔ M.markedRange i s ↔
      circleCoeff s p (M.arcs r) = 0 := by
  classical
  have hiff : circleCoeff s p (M.arcs r) = 0 ↔ rename (D.circleOf s) (M.arcs r) ∈
      squareIdeal (ZMod 2) (D.Circle s) ⊔ Ideal.span {X (D.circleOf s p)} := by
    rw [mem_sup_span_X_iff]
    exact ⟨fun h ℓ hℓ => congrFun h ⟨ℓ, hℓ⟩, fun h => funext fun ℓ => h ℓ.1 ℓ.2⟩
  rw [hiff]
  constructor
  · intro h
    obtain ⟨_, ⟨b, rfl⟩, _, ⟨w, rfl⟩, h⟩ := Submodule.mem_sup.1 h
    simp only [LinearMap.smul_apply, LinearMap.id_apply, vecMulLinear_apply] at h
    have hw0 : w ᵥ* M.block s s = 0 := by
      have h' := congrArg (fun u => u ᵥ* M.block s s) h
      simp only [add_vecMul, vecMul_vecMul, M.block_mul_block, vecMul_zero, zero_add, smul_vecMul,
        M.gen_vecMul, smul_zero] at h'
      exact funext fun x => (mul_eq_zero.1 (congrFun h' x :
        X i * (w ᵥ* M.block s s) x = 0)).resolve_left (X_ne_zero i)
    obtain ⟨r', b', hw⟩ := M.exists_eq_smul_add hw0
    have h1 : (r - X i * r') • M.gen s ∈ LinearMap.range (M.block s s).vecMulLinear := by
      refine ⟨b + (X i : MvPolynomial ι (ZMod 2)) • b', ?_⟩
      rw [vecMulLinear_apply, sub_smul, mul_smul, ← h, hw, add_vecMul, smul_vecMul, smul_add]
      abel
    rw [smul_gen_mem_range_iff, map_sub, map_sub, map_mul, map_mul, hp, rename_X] at h1
    rw [← sub_add_cancel (rename (D.circleOf s) (M.arcs r))
      (X (D.circleOf s p) * rename (D.circleOf s) (M.arcs r'))]
    exact add_mem (Ideal.mem_sup_left h1) (Ideal.mem_sup_right
      (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
  · intro h
    obtain ⟨a, ha, j, hj, haj⟩ := Submodule.mem_sup.1 h
    obtain ⟨w₀, rfl⟩ := Ideal.mem_span_singleton'.1 hj
    obtain ⟨w₁, rfl⟩ := rename_surjective _ (D.circleOf_surjective s) w₀
    obtain ⟨r', hr'⟩ := M.arcs_surjective w₁
    have h1 : (r - X i * r') • M.gen s ∈ LinearMap.range (M.block s s).vecMulLinear := by
      rw [smul_gen_mem_range_iff, map_sub, map_mul, hp, hr', map_sub, ← haj]
      convert ha using 1
      rw [mul_comm (X p), map_mul, rename_X, add_sub_cancel_right]
    refine Submodule.mem_sup.2 ⟨_, h1, _, ⟨r' • M.gen s, rfl⟩, ?_⟩
    rw [LinearMap.smul_apply, LinearMap.id_apply, sub_smul, mul_smul, sub_add_cancel]

/-- The block between two states with the variable put to zero. -/
noncomputable def killedBlock (s t : D.State) :
    freeVectors (ZMod 2) {x // M.vertex x = s} {i} →ₗ[ZMod 2]
      freeVectors (ZMod 2) {x // M.vertex x = t} {i} :=
  (((M.block s t).map (killHom {i})).vecMulLinear.restrictScalars (ZMod 2)).restrict
    fun v hv x => by
      simp only [LinearMap.restrictScalars_apply, Matrix.vecMulLinear_apply]
      rw [RingHom.map_vecMul, show killHom {i} ∘ v = v from funext hv]
      refine congrArg (fun N => Matrix.vecMul v N x) (Matrix.ext fun a b => ?_)
      simp only [Matrix.map_apply, killHom_killHom, Finset.union_idempotent]

/-- The value of `killedBlock`. -/
theorem coe_killedBlock (s t : D.State) (v : freeVectors (ZMod 2) {x // M.vertex x = s} {i}) :
    ((M.killedBlock i s t v : freeVectors (ZMod 2) {x // M.vertex x = t} {i}) : _ → _) =
      v.1 ᵥ* (M.block s t).map (killHom {i}) := rfl

/-- The part of a vector free of the variable. -/
noncomputable def killVector (s : D.State)
    (v : {x // M.vertex x = s} → MvPolynomial ι (ZMod 2)) :
    freeVectors (ZMod 2) {x // M.vertex x = s} {i} :=
  ⟨fun x => killHom {i} (v x), fun x => by rw [killHom_killHom, Finset.union_idempotent]⟩

omit [DecidableEq ι] in
/-- A vector is a multiple of the variable when all its entries are. -/
theorem mem_markedRange_of_dvd {s : D.State}
    {v : {x // M.vertex x = s} → MvPolynomial ι (ZMod 2)} (h : ∀ x, X i ∣ v x) :
    v ∈ M.markedRange i s := by
  choose w hw using h
  exact ⟨w, funext fun x => (hw x).symm⟩

/-- A vector differs from its free part by a multiple of the variable. -/
theorem killVector_sub_mem (s : D.State) (v : {x // M.vertex x = s} → MvPolynomial ι (ZMod 2)) :
    (M.killVector i s v).1 - v ∈ M.markedRange i s :=
  M.mem_markedRange_of_dvd i fun x => (killHom_singleton_eq_zero_iff i _).1 (by
    show killHom {i} (killHom {i} (v x) - v x) = 0
    rw [map_sub, killHom_killHom, Finset.union_idempotent, sub_self])

/-- The image under a killed block is the image up to a multiple of the variable. -/
theorem killedBlock_sub_mem (s t : D.State) (v : freeVectors (ZMod 2) {x // M.vertex x = s} {i}) :
    (M.killedBlock i s t v).1 - v.1 ᵥ* M.block s t ∈ M.markedRange i t :=
  M.mem_markedRange_of_dvd i fun x => (killHom_singleton_eq_zero_iff i _).1 (by
    rw [Pi.sub_apply, map_sub, coe_killedBlock, RingHom.map_vecMul, RingHom.map_vecMul, sub_eq_zero]
    refine congrArg (fun N => Matrix.vecMul _ N x) (Matrix.ext fun a b => ?_)
    simp only [Matrix.map_apply, killHom_killHom, Finset.union_idempotent])

omit [DecidableEq ι] in
/-- The blocks carry multiples of the variable to multiples. -/
theorem vecMul_mem_markedRange {s t : D.State}
    {v : {x // M.vertex x = s} → MvPolynomial ι (ZMod 2)} (hv : v ∈ M.markedRange i s) :
    v ᵥ* M.block s t ∈ M.markedRange i t := by
  obtain ⟨w, rfl⟩ := hv
  refine ⟨w ᵥ* M.block s t, ?_⟩
  simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_vecMul]

/-- **The homology of a vertex modulo the variable** is given by the coefficients at the labels
false at the marked circle. -/
theorem exists_vertexHomology {p : D.Edge} (hp : M.arcs (X i) = X p) :
    ∃ Ψ : ∀ s, LinearMap.ker (M.killedBlock i s s) →ₗ[ZMod 2]
        ({ℓ : D.Circle s → Bool // ℓ (D.circleOf s p) = false} → ZMod 2),
      (∀ s, Surjective (Ψ s)) ∧
      (∀ s v, Ψ s v = 0 ↔ v.1 ∈ LinearMap.range (M.killedBlock i s s)) ∧
      ∀ s (v : LinearMap.ker (M.killedBlock i s s)) (r : MvPolynomial ι (ZMod 2)),
        v.1.1 - r • M.gen s ∈
            LinearMap.range (M.block s s).vecMulLinear ⊔ M.markedRange i s →
          Ψ s v = circleCoeff s p (M.arcs r) := by
  classical
  have hcycle : ∀ s (v : LinearMap.ker (M.killedBlock i s s)),
      v.1.1 ᵥ* M.block s s ∈ M.markedRange i s := fun s v => by
    have h := M.killedBlock_sub_mem i s s v.1
    rwa [LinearMap.mem_ker.1 v.2, Submodule.coe_zero, zero_sub, Submodule.neg_mem_iff] at h
  choose R hR using fun s (v : LinearMap.ker (M.killedBlock i s s)) =>
    M.exists_smul_sub_mem i hp (hcycle s v)
  have hwd : ∀ s v r, v.1.1 - r • M.gen s ∈
      LinearMap.range (M.block s s).vecMulLinear ⊔ M.markedRange i s →
      circleCoeff s p (M.arcs (R s v)) = circleCoeff s p (M.arcs r) := by
    intro s v r h
    rw [← sub_eq_zero, ← map_sub, ← map_sub, ← M.smul_gen_mem_sup_iff i hp, sub_smul]
    have h' := sub_mem h (hR s v)
    rwa [sub_sub_sub_cancel_left] at h'
  let Ψ : ∀ s, LinearMap.ker (M.killedBlock i s s) →ₗ[ZMod 2]
      ({ℓ : D.Circle s → Bool // ℓ (D.circleOf s p) = false} → ZMod 2) := fun s =>
    { toFun := fun v => circleCoeff s p (M.arcs (R s v))
      map_add' := fun v w => by
        rw [← map_add, ← map_add]
        refine hwd s _ _ ?_
        rw [add_smul, Submodule.coe_add, Submodule.coe_add, add_sub_add_comm]
        exact add_mem (hR s v) (hR s w)
      map_smul' := fun a v => by
        rw [RingHom.id_apply, ← map_smul, ← map_smul]
        refine hwd s _ _ ?_
        rw [Submodule.coe_smul, Submodule.coe_smul, smul_assoc, ← smul_sub,
          ← algebraMap_smul (MvPolynomial ι (ZMod 2)) a]
        exact Submodule.smul_mem _ _ (hR s v) }
  refine ⟨Ψ, fun s f => ?_, fun s v => ⟨fun h => ?_, ?_⟩, fun s v r h => hwd s v r h⟩
  · obtain ⟨a, ha⟩ := rename_surjective (R := ZMod 2) (D.circleOf s) (D.circleOf_surjective s)
      (∑ ℓ : {ℓ : D.Circle s → Bool // ℓ (D.circleOf s p) = false}, monomial (labelExp ℓ.1) (f ℓ))
    obtain ⟨r, rfl⟩ := M.arcs_surjective a
    have hker : M.killedBlock i s s (M.killVector i s (r • M.gen s)) = 0 := by
      refine Subtype.ext (funext fun x => ?_)
      rw [coe_killedBlock]
      refine (RingHom.map_vecMul (killHom {i}) (M.block s s) (r • M.gen s) x).symm.trans ?_
      rw [smul_vecMul, M.gen_vecMul, smul_zero, Pi.zero_apply, map_zero]
      rfl
    let v₀ : LinearMap.ker (M.killedBlock i s s) := ⟨M.killVector i s (r • M.gen s), hker⟩
    have h₀ : circleCoeff s p (M.arcs (R s v₀)) = circleCoeff s p (M.arcs r) :=
      hwd s v₀ r (Submodule.mem_sup_right (M.killVector_sub_mem i s (r • M.gen s)))
    refine ⟨v₀, funext fun ℓ => ?_⟩
    show circleCoeff s p (M.arcs (R s v₀)) ℓ = _
    rw [h₀, circleCoeff_apply, ha,
      coeff_sum, Fintype.sum_eq_single ℓ]
    · rw [coeff_monomial, if_pos rfl]
    · intro ℓ₂ hne
      rw [coeff_monomial, if_neg fun h => hne (Subtype.ext (labelExp_injective h))]
  · have hmem := add_mem (hR s v) ((M.smul_gen_mem_sup_iff i hp s (R s v)).2 h)
    rw [sub_add_cancel] at hmem
    obtain ⟨_, ⟨b, rfl⟩, _, ⟨w, rfl⟩, hbw⟩ := Submodule.mem_sup.1 hmem
    refine ⟨M.killVector i s b, Subtype.ext (funext fun x => ?_)⟩
    have hv : killHom {i} (v.1.1 x) = v.1.1 x := v.1.2 x
    rw [coe_killedBlock, ← hv, ← hbw]
    refine (RingHom.map_vecMul (killHom {i}) (M.block s s) b x).symm.trans ?_
    simp [killHom]
  · rintro ⟨b, hb⟩
    refine (hwd s v 0 ?_).trans (by rw [map_zero, map_zero])
    rw [zero_smul, sub_zero, ← hb,
      ← sub_add_cancel (M.killedBlock i s s b).1 (b.1 ᵥ* M.block s s)]
    exact add_mem (Submodule.mem_sup_right (M.killedBlock_sub_mem i s s b))
      (Submodule.mem_sup_left ⟨_, rfl⟩)

omit [DecidableEq ι] in
/-- **The element of an edge**, standard up to higher terms by the null-homotopy. -/
theorem exists_edgeElement (s : D.State) (c : D.Crossing) (hc : s c = false) :
    ∃ z : MvPolynomial ι (ZMod 2),
      M.gen s ᵥ* M.block s (update s c true) - z • M.gen (update s c true) ∈
        LinearMap.range (M.block (update s c true) (update s c true)).vecMulLinear ∧
      IsEdgeStandard (D.circleOf s) (D.circleOf (update s c true)) (D.edgeOf (c, 0))
        (D.edgeOf (c, 2)) (M.arcs z) := by
  classical
  have key := M.edge_null s c hc
  have hMS := mergeOrSplit_of_forall D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) fun s c hs => D.isPlanar.circleOf_merge_or_split s c hs
  revert key
  generalize ht : update s c true = t
  rintro ⟨ρ, H, hρs, hρt, hH⟩
  change fromBlocks (M.block s s) (M.block s t) 0 (M.block t t) * H +
    H * fromBlocks (M.block s s) (M.block s t) 0 (M.block t t) = ρ • 1 at hH
  set A := M.block s s
  set F := M.block s t
  set B := M.block t t
  obtain ⟨a₁, a₀, g, a₂, rfl⟩ : ∃ a b c d, H = fromBlocks a b c d :=
    ⟨_, _, _, _, (fromBlocks_toBlocks H).symm⟩
  rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add,
    ← fromBlocks_one, fromBlocks_smul, fromBlocks_inj] at hH
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, smul_zero] at hH
  obtain ⟨hs, -, hts, htt⟩ := hH
  have hAF : A * F + F * B = 0 := by
    ext x y : 1
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.zero_apply]
    simp only [A, F, B, block, Matrix.submatrix_apply]
    have h : ∑ z, M.matrix x.1 z * M.matrix z y.1 = 0 := by
      rw [← Matrix.mul_apply, M.matrix_mul_self, Matrix.zero_apply]
    have hne : s ≠ t := fun e => by
      have := congrFun e c
      rw [← ht, update_self, hc] at this
      exact Bool.false_ne_true this
    rw [← h, ← Finset.sum_subtype (Finset.univ.filter fun z => M.vertex z = s) (fun z => by simp)
        fun z => M.matrix x.1 z * M.matrix z y.1,
      ← Finset.sum_subtype (Finset.univ.filter fun z => M.vertex z = t) (fun z => by simp)
        fun z => M.matrix x.1 z * M.matrix z y.1,
      ← Finset.sum_union (Finset.disjoint_filter.2 fun z _ h1 h2 => hne (h1.symm.trans h2))]
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
    by_contra h0
    refine hz (Finset.mem_union.2 ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : ∀ d, s d = true → M.vertex z d = true := fun d hd =>
      M.vertex_le x.1 z (left_ne_zero_of_mul h0) d (x.2.symm ▸ hd)
    have h2 : ∀ d, M.vertex z d = true → t d = true := fun d hd =>
      y.2 ▸ M.vertex_le z y.1 (right_ne_zero_of_mul h0) d hd
    have hoff : ∀ d, d ≠ c → M.vertex z d = s d := fun d hd => Bool.eq_iff_iff.2
      ⟨fun h => by simpa [← ht, update_of_ne hd] using h2 d h, h1 d⟩
    rcases hzc : M.vertex z c with _ | _
    · exact Or.inl (funext fun d => if hd : d = c then by rw [hd, hzc, hc] else hoff d hd)
    · refine Or.inr (funext fun d => ?_)
      rcases eq_or_ne d c with rfl | hd
      · rw [hzc, ← ht, update_self]
      · rw [hoff d hd, ← ht, update_of_ne hd]
  have hneg : A * F = -(F * B) := eq_neg_of_add_eq_zero_left hAF
  have hneg' : B * g = -(g * A) := eq_neg_of_add_eq_zero_left hts
  -- both blocks carry the cycles to multiples of the generators
  obtain ⟨z, b, hz⟩ := M.exists_eq_smul_add (s := t) (v := M.gen s ᵥ* F) (by
    rw [vecMul_vecMul, ← neg_eq_iff_eq_neg.2 hneg, vecMul_neg, ← vecMul_vecMul, M.gen_vecMul,
      zero_vecMul, neg_zero])
  obtain ⟨w, b', hw⟩ := M.exists_eq_smul_add (s := s) (v := M.gen t ᵥ* g) (by
    rw [vecMul_vecMul, ← neg_eq_iff_eq_neg.2 hneg', vecMul_neg, ← vecMul_vecMul, M.gen_vecMul,
      zero_vecMul, neg_zero])
  refine ⟨z, ⟨b, by rw [vecMulLinear_apply, hz, add_sub_cancel_left]⟩, ?_⟩
  have hs' : (ρ - z * w) • M.gen s ∈ LinearMap.range A.vecMulLinear :=
    sub_mul_smul_mem_range hts hs (M.gen_vecMul s) hz hw
  have ht' : (ρ - z * w) • M.gen t ∈ LinearMap.range B.vecMulLinear := by
    rw [mul_comm z w]
    exact sub_mul_smul_mem_range (a₁ := a₂) hAF (by rw [← htt, add_assoc]) (M.gen_vecMul t) hw hz
  refine isEdgeStandard_of_mul (hMS s t c hc ht.symm) (w := M.arcs w) (ρ := M.arcs ρ) hρs hρt
    ?_ ?_ ?_ ?_
  · rw [← map_mul M.arcs, ← map_sub M.arcs]
    exact (M.smul_gen_mem_range_iff s _).1 hs'
  · rw [← map_mul M.arcs, ← map_sub M.arcs]
    exact (M.smul_gen_mem_range_iff t _).1 ht'
  · intro r hr
    obtain ⟨a, rfl⟩ := M.arcs_surjective r
    rw [← map_mul M.arcs]
    exact (M.smul_gen_mem_range_iff t _).1
      (mul_smul_mem_range hAF hz ((M.smul_gen_mem_range_iff s a).2 hr))
  · intro r hr
    obtain ⟨a, rfl⟩ := M.arcs_surjective r
    rw [← map_mul M.arcs]
    exact (M.smul_gen_mem_range_iff s _).1
      (mul_smul_mem_range hts hw ((M.smul_gen_mem_range_iff t a).2 hr))

/-- **The image of a multiple of the generator along an edge** modulo the variable, on the
coefficients. -/
theorem killedBlock_killVector {p : D.Edge} {s t : D.State} {z : MvPolynomial ι (ZMod 2)}
    (hz : M.gen s ᵥ* M.block s t - z • M.gen t ∈ LinearMap.range (M.block t t).vecMulLinear)
    (Ψ : LinearMap.ker (M.killedBlock i t t) →ₗ[ZMod 2]
      ({ℓ : D.Circle t → Bool // ℓ (D.circleOf t p) = false} → ZMod 2))
    (hΨ : ∀ (v : LinearMap.ker (M.killedBlock i t t)) (r : MvPolynomial ι (ZMod 2)),
      v.1.1 - r • M.gen t ∈ LinearMap.range (M.block t t).vecMulLinear ⊔ M.markedRange i t →
        Ψ v = circleCoeff t p (M.arcs r))
    (r : MvPolynomial ι (ZMod 2)) (k : freeVectors (ZMod 2) {x // M.vertex x = s} {i})
    (hk : k.1 - r • M.gen s ∈ M.markedRange i s)
    (h : M.killedBlock i s t k ∈ LinearMap.ker (M.killedBlock i t t)) :
    Ψ ⟨M.killedBlock i s t k, h⟩ = circleCoeff t p (M.arcs r * M.arcs z) := by
  have h1 : (M.killedBlock i s t k).1 - (r * z) • M.gen t =
      ((M.killedBlock i s t k).1 - k.1 ᵥ* M.block s t) + (k.1 - r • M.gen s) ᵥ* M.block s t +
        r • (M.gen s ᵥ* M.block s t - z • M.gen t) := by
    rw [sub_vecMul, smul_vecMul, smul_sub, smul_smul]
    abel
  rw [← map_mul M.arcs]
  refine hΨ ⟨M.killedBlock i s t k, h⟩ (r * z) ?_
  show (M.killedBlock i s t k).1 - (r * z) • M.gen t ∈ _
  rw [h1]
  exact add_mem (add_mem (Submodule.mem_sup_right (M.killedBlock_sub_mem i s t k))
    (Submodule.mem_sup_right (M.vecMul_mem_markedRange i hk)))
    (Submodule.mem_sup_left (Submodule.smul_mem _ r hz))

end FarTopology.KH.CubeModel
