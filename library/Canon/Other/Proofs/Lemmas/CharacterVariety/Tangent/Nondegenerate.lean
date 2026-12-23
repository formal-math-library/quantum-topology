import Canon.Other.Proofs.Lemmas.CharacterVariety.SUTwo.Chart
import Canon.Other.Proofs.Lemmas.CharacterVariety.Tangent.CupValue
import Canon.Other.Proofs.Lemmas.CharacterVariety.Tangent.PointDerivation

/-!
# Goldman's pairing over `ℂ`

The pairing of two cocycles of a surface group in `sl₂(ℂ)` is the value of their cup product at
the relator. Its kernel on the left is the coboundaries, block by block of the relator, so every
linear form on cocycles that kills coboundaries is a pairing with a cocycle. Another system of
standard generators gives a multiple of the same pairing.

## Main results

* `goldmanPairing_eq_zero_iff`: the kernel;
* `exists_goldmanPairing_eq`: the range;
* `exists_goldmanPairing_eq_smul`: a second system of generators.
-/

noncomputable section

open Matrix
open scoped MatrixGroups commutatorElement

namespace Canon.CharacterVariety.Tangent

universe u

/-- A traceless matrix orthogonal to all traceless matrices is zero. -/
theorem eq_zero_of_forall_traceless {X : M₂} (hX : X.trace = 0)
    (h : ∀ Y : M₂, Y.trace = 0 → (X * Y).trace = 0) : X = 0 := by
  have hs := Relator.eq_smul_one_of_trace_mul_eq_zero h
  rw [hs, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat, mul_eq_zero,
    or_iff_left two_ne_zero] at hX
  rw [hs, hX, zero_smul]

variable {g : ℕ} {σ : FreeGroup (Fin g × Fin 2) →* SL(2, ℂ)}
  {u v : FreeGroup (Fin g × Fin 2) → M₂}

/-- The generators other than those of the `i`th pair. -/
def otherGenerators (i : Fin g) : Set (FreeGroup (Fin g × Fin 2)) :=
  FreeGroup.of '' {p | p.1 ≠ i}

/-- The commutator of the `i`th pair of generators. -/
def block (i : Fin g) : FreeGroup (Fin g × Fin 2) :=
  ⁅FreeGroup.of (i, (0 : Fin 2)), FreeGroup.of (i, (1 : Fin 2))⁆

/-- The relator is split at the `i`th block. -/
theorem exists_orientableWord_eq (i : Fin g) :
    ∃ P S, SurfaceWord.orientableWord g = P * block i * S ∧
      P ∈ Subgroup.closure (FreeGroup.of '' {p : Fin g × Fin 2 | p.1 < i}) ∧
      S ∈ Subgroup.closure (otherGenerators i) := by
  set L : List (FreeGroup (Fin g × Fin 2)) := List.ofFn block
  have hmem : ∀ (k : Fin g) (s : Set (Fin g × Fin 2)), (k, 0) ∈ s → (k, 1) ∈ s →
      block k ∈ Subgroup.closure (FreeGroup.of '' s) := fun k s h0 h1 => by
    have h0 := Subgroup.subset_closure (Set.mem_image_of_mem FreeGroup.of h0)
    have h1 := Subgroup.subset_closure (Set.mem_image_of_mem FreeGroup.of h1)
    rw [block, commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem h0 h1) (inv_mem h0)) (inv_mem h1)
  refine ⟨(L.take i).prod, (L.drop (i + 1)).prod, ?_, list_prod_mem fun z hz => ?_,
    list_prod_mem fun z hz => ?_⟩
  · have hi : (i : ℕ) < L.length := by simp [L]
    rw [show SurfaceWord.orientableWord g = L.prod from rfl]
    conv_lhs => rw [← List.take_append_drop (i : ℕ) L, List.drop_eq_getElem_cons hi]
    simp [L, mul_assoc]
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    simp only [List.length_take, L, List.length_ofFn] at hk
    simp only [L, List.getElem_take, List.getElem_ofFn]
    refine hmem _ _ ?_ ?_ <;> (show (⟨k, _⟩ : Fin g) < i; exact (lt_min_iff.1 hk).1)
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    simp only [List.length_drop, L, List.length_ofFn] at hk
    simp only [L, List.getElem_drop, List.getElem_ofFn]
    refine hmem _ _ ?_ ?_ <;>
      (intro e; have := congrArg Fin.val e; simp at this; omega)

/-- A right cocycle supported at the `i`th pair meets only the `i`th block, if the left one
vanishes before it. -/
theorem cupValue_supported (hu : u ∈ cocycles σ) (hv : v ∈ cocycles σ) (i : Fin g)
    (hu0 : ∀ p : Fin g × Fin 2, p.1 < i → u (FreeGroup.of p) = 0)
    (hv0 : ∀ p : Fin g × Fin 2, p.1 ≠ i → v (FreeGroup.of p) = 0) :
    cupValue σ u v (SurfaceWord.orientableWord g) = cupValue σ u v (block i) ∧
      (v (block i) = 0 → v (SurfaceWord.orientableWord g) = 0) := by
  obtain ⟨P, S, hR, hP, hS⟩ := exists_orientableWord_eq i
  let H : Subgroup (FreeGroup (Fin g × Fin 2)) :=
    { carrier := {z | v z = 0 ∧ cupValue σ u v z = 0}
      mul_mem' := fun {x y} hx hy => ⟨by simp [hv.2, hx.1, hy.1],
        by simp [cupValue_mul hu hv, hx.2, hy.1, hy.2]⟩
      one_mem' := ⟨map_one_of_mem hv, cupValue_one hu hv⟩
      inv_mem' := fun {x} hx => ⟨by simp [map_inv_of_mem hv, hx.1],
        by simp [cupValue_inv hu hv, hx.1, hx.2]⟩ }
  let K : Subgroup (FreeGroup (Fin g × Fin 2)) :=
    { carrier := {z | u z = 0}
      mul_mem' := fun {x y} (hx : u x = 0) (hy : u y = 0) => show u (x * y) = 0 by
        simp [hu.2, hx, hy]
      one_mem' := map_one_of_mem hu
      inv_mem' := fun {x} (hx : u x = 0) => show u x⁻¹ = 0 by simp [map_inv_of_mem hu, hx] }
  have hH : Subgroup.closure (otherGenerators i) ≤ H := (Subgroup.closure_le H).2 <| by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hv0 p hp, cupValue_of p⟩
  have hsub : {p : Fin g × Fin 2 | p.1 < i} ⊆ {p | p.1 ≠ i} := fun p (hp : p.1 < i) => ne_of_lt hp
  have hPH := hH (Subgroup.closure_mono (Set.image_mono hsub) hP)
  have hPK : u P = 0 := by
    refine (Subgroup.closure_le K).2 ?_ hP
    rintro _ ⟨p, hp, rfl⟩
    exact hu0 p hp
  have hSH := hH hS
  refine ⟨?_, fun hC => ?_⟩
  · rw [hR, mul_assoc, cupValue_mul hu hv, cupValue_mul hu hv, hPH.2, hPK, hSH.1, hSH.2]
    simp
  · simp [hR, mul_assoc, hv.2, hPH.1, hSH.1, hC]

/-- The cup product along a commutator. -/
theorem cupValue_block (hu : u ∈ cocycles σ) (hv : v ∈ cocycles σ) (i : Fin g) :
    cupValue σ u v (block i) =
      (u (FreeGroup.of (i, 0)) *
          adjointAction (σ (FreeGroup.of (i, 0))) (v (FreeGroup.of (i, 1)))).trace +
        (u (FreeGroup.of (i, 0)) * v (FreeGroup.of (i, 0))).trace -
        (u (FreeGroup.of (i, 0) * FreeGroup.of (i, 1)) *
          adjointAction (σ (FreeGroup.of (i, 0) * FreeGroup.of (i, 1) * (FreeGroup.of (i, 0))⁻¹))
            (v (FreeGroup.of (i, 0)))).trace +
        (u (FreeGroup.of (i, 1)) * v (FreeGroup.of (i, 1))).trace -
        (u (FreeGroup.of (i, 0) * FreeGroup.of (i, 1) * (FreeGroup.of (i, 0))⁻¹) *
          adjointAction (σ (block i)) (v (FreeGroup.of (i, 1)))).trace := by
  set x := FreeGroup.of (i, (0 : Fin 2)) with hx
  set y := FreeGroup.of (i, (1 : Fin 2)) with hy
  have hx0 : cupValue σ u v x = 0 := cupValue_of _
  have hy0 : cupValue σ u v y = 0 := cupValue_of _
  rw [block, commutatorElement_def, ← hx, ← hy, cupValue_mul hu hv, cupValue_mul hu hv (x * y),
    cupValue_mul hu hv x y, cupValue_inv hu hv, cupValue_inv hu hv, hx0, hy0,
    map_inv_of_mem hv x, map_inv_of_mem hv y, map_neg, map_neg, ← adjointAction_mul,
    ← adjointAction_mul, ← map_inv, ← map_inv, ← map_mul, ← map_mul, mul_neg, mul_neg, trace_neg,
    trace_neg]
  ring

/-- The pairing on a free group has no kernel on the left. -/
theorem eq_zero_of_cupValue_eq_zero (hu : u ∈ cocycles σ)
    (h : ∀ v ∈ cocycles σ, cupValue σ u v (SurfaceWord.orientableWord g) = 0) : u = 0 := by
  classical
  suffices hgen : ∀ i : Fin g, u (FreeGroup.of (i, 0)) = 0 ∧ u (FreeGroup.of (i, 1)) = 0 by
    refine cocycle_ext hu (cocycles σ).zero_mem fun p => ?_
    obtain ⟨i, j⟩ := p
    fin_cases j
    exacts [(hgen i).1, (hgen i).2]
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    set x := FreeGroup.of (i, (0 : Fin 2))
    set y := FreeGroup.of (i, (1 : Fin 2))
    set A := σ x
    set α := u x
    set β := u y
    have key : ∀ p q : M₂, p.trace = 0 → q.trace = 0 →
        (α * adjointAction A q).trace + (α * p).trace -
          (u (x * y) * adjointAction (σ (x * y * x⁻¹)) p).trace + (β * q).trace -
          (u (x * y * x⁻¹) * adjointAction (σ (block i)) q).trace = 0 := fun p q hp hq => by
      set v := freeCocycle σ fun m => if m.1 = i then ![p, q] m.2 else 0
      have hv : v ∈ cocycles σ := freeCocycle_mem fun m => by
        split_ifs
        · exact (Fin.forall_fin_two (p := fun j => (![p, q] j).trace = 0)).2 ⟨hp, hq⟩ m.2
        · simp
      have hval := (cupValue_supported hu hv i (fun m hm => by
        obtain ⟨k, j⟩ := m
        fin_cases j
        exacts [(ih k hm).1, (ih k hm).2]) fun m hm => by simp [v, hm]).1
      rw [cupValue_block hu hv i, h v hv] at hval
      have hvx : v x = p := by simp [v, x]
      have hvy : v y = q := by simp [v, y]
      rw [hvx, hvy] at hval
      exact hval.symm
    have hT : u (x * y * x⁻¹) = 0 := by
      have e : adjointAction (σ (x * y * x⁻¹))⁻¹ (u (x * y)) = α := by
        refine (sub_eq_zero.1 (eq_zero_of_forall_traceless ?_ fun p hp => ?_)).symm
        · rw [trace_sub, hu.1, trace_adjointAction, hu.1, sub_zero]
        · have := key p 0 hp (by simp)
          simp only [map_zero, mul_zero, trace_zero, zero_add, add_zero, sub_zero] at this
          rw [← trace_adjointAction_mul (σ (x * y * x⁻¹))⁻¹ (u (x * y)), adjointAction_inv_apply]
            at this
          rw [sub_mul, trace_sub, this]
      have e' := congrArg (adjointAction (σ (x * y * x⁻¹))) e
      rw [← adjointAction_mul, mul_inv_cancel, adjointAction_one] at e'
      rw [hu.2, map_inv_of_mem hu, map_neg, ← adjointAction_mul, ← map_inv, ← map_mul, e',
        add_neg_cancel]
    have hxy : u (x * y) = 0 := by
      have e : adjointAction A⁻¹ α + β = 0 := eq_zero_of_forall_traceless
        (by rw [trace_add, trace_adjointAction, hu.1, hu.1, add_zero]) fun q hq => by
          have := key 0 q (by simp) hq
          rw [hT] at this
          simp only [mul_zero, zero_mul, map_zero, trace_zero, add_zero, sub_zero] at this
          rw [← trace_adjointAction_mul A⁻¹ α, adjointAction_inv_apply] at this
          rwa [add_mul, trace_add]
      have e' := congrArg (adjointAction A) e
      rw [map_add, ← adjointAction_mul, mul_inv_cancel, adjointAction_one, map_zero] at e'
      rw [hu.2]
      exact e'
    have hα : α = 0 := by
      have h1 := hT
      rw [hu.2, hxy, zero_add, map_inv_of_mem hu, map_neg, neg_eq_zero, ← adjointAction_mul] at h1
      have h2 := congrArg (adjointAction (σ (x * y) * (σ x)⁻¹)⁻¹) h1
      rwa [map_zero, adjointAction_inv_apply] at h2
    refine ⟨hα, ?_⟩
    have h2 := hxy
    rw [hu.2, show u x = 0 from hα, zero_add] at h2
    simpa [← adjointAction_mul] using congrArg (adjointAction (σ x)⁻¹) h2

section Surface

variable {π : Type u} [Group π] {a b : Fin g → π} {ρ : π →* SL(2, ℂ)}

/-- A cocycle of the group, read on the free group of its generators. -/
theorem comp_generatorMap_mem {u : π → M₂} (hu : u ∈ cocycles ρ)
    (f : FreeGroup (Fin g × Fin 2) →* π) :
    u ∘ f ∈ cocycles (ρ.comp f) :=
  ⟨fun x => hu.1 _, fun x y => by simp [map_mul, hu.2]⟩

variable (a b ρ) in
/-- Goldman's pairing of two cocycles, the value of their cup product at the relator. -/
def goldmanPairing : cocycles ρ →ₗ[ℂ] Module.Dual ℂ (cocycles ρ) :=
  LinearMap.mk₂ ℂ
    (fun u v => cupValue (ρ.comp (generatorMap a b)) (u.1 ∘ generatorMap a b)
      (v.1 ∘ generatorMap a b) (SurfaceWord.orientableWord g))
    (fun u u' v => by
      have := cupValue_add_smul_left (comp_generatorMap_mem u.2 (generatorMap a b))
        (comp_generatorMap_mem v.2 _) (comp_generatorMap_mem u'.2 _) 1
        (SurfaceWord.orientableWord g)
      rw [one_smul, one_mul] at this
      exact this)
    (fun c u v => by
      have := cupValue_add_smul_left (cocycles _).zero_mem
        (comp_generatorMap_mem v.2 (generatorMap a b)) (comp_generatorMap_mem u.2 _) c
        (SurfaceWord.orientableWord g)
      have h0 := cupValue_add_smul_left (cocycles _).zero_mem
        (comp_generatorMap_mem v.2 (generatorMap a b)) (comp_generatorMap_mem u.2 _) 0
        (SurfaceWord.orientableWord g)
      have hz := cupValue_coboundary_left (σ := ρ.comp (generatorMap a b))
        (comp_generatorMap_mem v.2 _) 0
      rw [map_zero, zero_mul, trace_zero, neg_zero] at hz
      rw [zero_add, hz, zero_add] at this
      exact this)
    (fun u v v' => by
      have := cupValue_add_smul_right (comp_generatorMap_mem u.2 (generatorMap a b))
        (comp_generatorMap_mem v.2 _) (comp_generatorMap_mem v'.2 _) 1
        (SurfaceWord.orientableWord g)
      rw [one_smul, one_mul] at this
      exact this)
    (fun c u v => by
      have := cupValue_add_smul_right (comp_generatorMap_mem u.2 (generatorMap a b))
        (cocycles _).zero_mem (comp_generatorMap_mem v.2 _) c
        (SurfaceWord.orientableWord g)
      have hz := cupValue_coboundary_right (σ := ρ.comp (generatorMap a b))
        (comp_generatorMap_mem u.2 _) 0
      rw [map_zero, map_zero, mul_zero, trace_zero] at hz
      rw [zero_add, hz, zero_add] at this
      exact this)

theorem goldmanPairing_apply (u v : cocycles ρ) :
    goldmanPairing a b ρ u v = cupValue (ρ.comp (generatorMap a b)) (u.1 ∘ generatorMap a b)
      (v.1 ∘ generatorMap a b) (SurfaceWord.orientableWord g) :=
  rfl

theorem eval_generatorMap_relator (h : IsStandardSurfaceGenerators a b) :
    ρ.comp (generatorMap a b) (SurfaceWord.orientableWord g) = 1 := by
  rw [MonoidHom.comp_apply, h.generatorMap_relator, map_one]

/-- A free cocycle that vanishes at the relator descends to the group. -/
theorem exists_cocycle_descend (h : IsStandardSurfaceGenerators a b)
    {w : FreeGroup (Fin g × Fin 2) → M₂} (hw : w ∈ cocycles (ρ.comp (generatorMap a b)))
    (hR : w (SurfaceWord.orientableWord g) = 0) :
    ∃ u ∈ cocycles ρ, u ∘ generatorMap a b = w := by
  set f := generatorMap a b
  let N : Subgroup (FreeGroup (Fin g × Fin 2)) :=
    { carrier := {z | w z = 0 ∧ ρ (f z) = 1}
      mul_mem' := fun {x y} hx hy =>
        ⟨by simp [hw.2, hx.1, hy.1], by simp [hx.2, hy.2]⟩
      one_mem' := ⟨map_one_of_mem hw, by simp⟩
      inv_mem' := fun {x} hx => ⟨by simp [map_inv_of_mem hw, hx.1], by simp [hx.2]⟩ }
  have hker : Subgroup.normalClosure {SurfaceWord.orientableWord g} ≤ N := by
    have : N.Normal := ⟨fun z hz x => ⟨by
      simp [hw.2, hz.1, hz.2, map_inv_of_mem hw, ← adjointAction_mul], by simp [hz.2]⟩⟩
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ rfl
    exact ⟨hR, eval_generatorMap_relator h⟩
  have hwd : ∀ z z', f z = f z' → w z = w z' := fun z z' hz => by
    have hN := hker ((h.ker_eq ▸ MonoidHom.mem_ker.2 (by
      show f (z⁻¹ * z') = 1
      rw [map_mul, map_inv, hz, inv_mul_cancel])) : z⁻¹ * z' ∈ _)
    have e := hw.2 z (z⁻¹ * z')
    rw [mul_inv_cancel_left, hN.1, map_zero, add_zero] at e
    exact e.symm
  choose s hs using h.surjective_generatorMap
  refine ⟨fun x => w (s x), ⟨fun x => hw.1 _, fun x y => ?_⟩, funext fun z => hwd _ _ (hs _)⟩
  show w (s (x * y)) = _
  rw [hwd (s (x * y)) (s x * s y) (by rw [map_mul, hs, hs, hs]), hw.2]
  simp [f, hs x]

/-- Cocycles of a surface group are determined by their values at the generators. -/
theorem finiteDimensional_cocycles (h : IsStandardSurfaceGenerators a b) :
    FiniteDimensional ℂ (cocycles ρ) := by
  refine FiniteDimensional.of_injective
    ((LinearMap.funLeft ℂ M₂ fun p => generatorMap a b (FreeGroup.of p)).comp
      (cocycles ρ).subtype) fun u v huv => Subtype.ext (funext fun x => ?_)
  obtain ⟨z, rfl⟩ := h.surjective_generatorMap x
  exact congrFun (cocycle_ext (comp_generatorMap_mem u.2 _) (comp_generatorMap_mem v.2 _)
    fun p => congrFun huv p) z

/-- The pairing kills exactly the coboundaries. -/
theorem goldmanPairing_eq_zero_iff (h : IsStandardSurfaceGenerators a b) (u : cocycles ρ) :
    goldmanPairing a b ρ u = 0 ↔ ∃ X, u.1 = coboundary ρ X := by
  set f := generatorMap a b
  set σ := ρ.comp f
  have hcob : ∀ X, coboundary ρ X ∘ f = coboundary σ X := fun X => rfl
  constructor
  · intro hu
    let T : Submodule ℂ (FreeGroup (Fin g × Fin 2) → M₂) := cocycles σ
    let L : T →ₗ[ℂ] M₂ := (LinearMap.proj (SurfaceWord.orientableWord g)).comp T.subtype
    let lam : Module.Dual ℂ T :=
      { toFun := fun v => cupValue σ (u.1 ∘ f) v.1 (SurfaceWord.orientableWord g)
        map_add' := fun v w => by
          simpa using cupValue_add_smul_right (comp_generatorMap_mem u.2 f) v.2 w.2 1
            (SurfaceWord.orientableWord g)
        map_smul' := fun c v => by
          have := cupValue_add_smul_right (comp_generatorMap_mem u.2 f) T.zero_mem v.2 c
            (SurfaceWord.orientableWord g)
          have hz := cupValue_coboundary_right (σ := σ) (comp_generatorMap_mem u.2 f) 0
          rw [map_zero, map_zero, mul_zero, trace_zero] at hz
          rw [zero_add, hz, zero_add] at this
          exact this }
    have hlam : lam ∈ (LinearMap.ker L).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro v hv
      obtain ⟨v', hv', hv'v⟩ := exists_cocycle_descend h v.2 hv
      have := DFunLike.congr_fun hu ⟨v', hv'⟩
      rw [goldmanPairing_apply] at this
      show cupValue σ (u.1 ∘ f) v.1 _ = 0
      rw [← hv'v]
      exact this
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hlam
    obtain ⟨μ, hμ⟩ := hlam
    let X : M₂ := Matrix.of fun i j => μ (Matrix.single j i 1)
    have hμX : ∀ Y, μ Y = (X * Y).trace := fun Y => by
      conv_lhs => rw [Matrix.matrix_eq_sum_single Y]
      have e : ∀ i j, μ (Matrix.single i j (Y i j)) = Y i j * μ (Matrix.single i j 1) :=
        fun i j => by rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
      simp [e, X, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    have hzero : u.1 ∘ f + coboundary σ X = 0 := by
      refine eq_zero_of_cupValue_eq_zero
        (add_mem (comp_generatorMap_mem u.2 f) (coboundary_mem σ X)) fun v hv => ?_
      have := cupValue_add_smul_left (comp_generatorMap_mem u.2 f) hv (coboundary_mem σ X) 1
        (SurfaceWord.orientableWord g)
      rw [one_smul, one_mul, cupValue_coboundary_left hv] at this
      rw [this, show cupValue σ (u.1 ∘ f) v _ = lam ⟨v, hv⟩ from rfl, ← hμ]
      show μ (v _) + _ = 0
      rw [hμX, add_neg_cancel]
    refine ⟨-X, funext fun x => ?_⟩
    obtain ⟨z, rfl⟩ := h.surjective_generatorMap x
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left (congrFun hzero z)
  · rintro ⟨X, hX⟩
    refine LinearMap.ext fun v => ?_
    rw [goldmanPairing_apply, hX, hcob, cupValue_coboundary_left (comp_generatorMap_mem v.2 f),
      Function.comp_apply, h.generatorMap_relator, map_one_of_mem v.2]
    simp

/-- A linear form on cocycles that kills coboundaries is a pairing. -/
theorem exists_goldmanPairing_eq (h : IsStandardSurfaceGenerators a b)
    (lam : Module.Dual ℂ (cocycles ρ))
    (hlam : ∀ X, lam ⟨coboundary ρ X, coboundary_mem ρ X⟩ = 0) :
    ∃ u, goldmanPairing a b ρ u = lam := by
  have := finiteDimensional_cocycles (ρ := ρ) h
  let B : Submodule ℂ (cocycles ρ) :=
    LinearMap.range ((coboundary ρ).codRestrict (cocycles ρ) (coboundary_mem ρ))
  have hker : LinearMap.ker (goldmanPairing a b ρ) = B := by
    ext u
    rw [LinearMap.mem_ker, goldmanPairing_eq_zero_iff h]
    exact ⟨fun ⟨X, hX⟩ => ⟨X, Subtype.ext hX.symm⟩, fun ⟨X, hX⟩ => ⟨X, by rw [← hX]; rfl⟩⟩
  have hle : LinearMap.range (goldmanPairing a b ρ) ≤ B.dualAnnihilator := by
    rintro _ ⟨u, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨X, rfl⟩
    rw [goldmanPairing_apply]
    refine (cupValue_coboundary_right (σ := ρ.comp (generatorMap a b))
      (comp_generatorMap_mem u.2 _) X).trans ?_
    rw [Function.comp_apply, h.generatorMap_relator, map_one_of_mem u.2, zero_mul, trace_zero]
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by
    have h1 := LinearMap.finrank_range_add_finrank_ker (goldmanPairing a b ρ)
    have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq B
    rw [hker] at h1
    omega)
  have hmem : lam ∈ LinearMap.range (goldmanPairing a b ρ) := by
    rw [heq, Submodule.mem_dualAnnihilator]
    rintro _ ⟨X, rfl⟩
    exact hlam X
  exact hmem

/-- A second system of standard generators gives a multiple of the pairing. -/
theorem exists_goldmanPairing_eq_smul (h : IsStandardSurfaceGenerators a b) {a' b' : Fin g → π}
    (h' : IsStandardSurfaceGenerators a' b') :
    ∃ k : ℂ, goldmanPairing a' b' ρ = k • goldmanPairing a b ρ := by
  set f := generatorMap a b
  set σ := ρ.comp f
  set R := SurfaceWord.orientableWord g
  choose s hs using fun p => h.surjective_generatorMap (generatorMap a' b' (FreeGroup.of p))
  set φ := FreeGroup.lift s
  have hφ : f.comp φ = generatorMap a' b' := FreeGroup.ext_hom _ _ fun p => by simp [φ, hs, f]
  let N : Subgroup (FreeGroup (Fin g × Fin 2)) :=
    { carrier := {z | f z = 1 ∧ ∃ k : ℂ, ∀ u v : cocycles ρ,
        cupValue σ (u.1 ∘ f) (v.1 ∘ f) z = k * goldmanPairing a b ρ u v}
      mul_mem' := fun {x y} ⟨hx, k, hk⟩ ⟨hy, l, hl⟩ => ⟨by simp [hx, hy], k + l, fun u v => by
        rw [cupValue_mul (comp_generatorMap_mem u.2 f) (comp_generatorMap_mem v.2 f), hk, hl,
          Function.comp_apply, hx, map_one_of_mem u.2]
        simp [add_mul]⟩
      one_mem' := ⟨map_one f, 0, fun u v => by
        rw [cupValue_one (comp_generatorMap_mem u.2 f) (comp_generatorMap_mem v.2 f), zero_mul]⟩
      inv_mem' := fun {x} ⟨hx, k, hk⟩ => ⟨by simp [hx], -k, fun u v => by
        rw [cupValue_inv (comp_generatorMap_mem u.2 f) (comp_generatorMap_mem v.2 f), hk,
          Function.comp_apply, hx, map_one_of_mem u.2]
        simp⟩ }
  have : N.Normal := ⟨fun z ⟨hz, k, hk⟩ x => ⟨by simp [hz], k, fun u v => by
    rw [cupValue_conj (comp_generatorMap_mem u.2 f) (comp_generatorMap_mem v.2 f)
      (by simp [hz]) (by simp [hz, map_one_of_mem u.2]) (by simp [hz, map_one_of_mem v.2]), hk]⟩⟩
  have hmem : φ R ∈ N := by
    have hker : φ R ∈ Subgroup.normalClosure {R} := by
      rw [← h.ker_eq, MonoidHom.mem_ker]
      show (f.comp φ) R = 1
      rw [hφ, h'.generatorMap_relator]
    refine Subgroup.normalClosure_le_normal ?_ hker
    rintro _ rfl
    exact ⟨h.generatorMap_relator, 1, fun u v => (one_mul _).symm⟩
  obtain ⟨-, k, hk⟩ := hmem
  refine ⟨k, LinearMap.ext fun u => LinearMap.ext fun v => ?_⟩
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, ← hk,
    cupValue_comp φ (comp_generatorMap_mem u.2 f) (comp_generatorMap_mem v.2 f),
    additiveExtend_orientableWord, add_zero, goldmanPairing_apply, ← hφ]
  rfl

end Surface

end Canon.CharacterVariety.Tangent
