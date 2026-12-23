import Canon.Other.Proofs.FiniteType.CasimirTensor
import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.Nonzero
import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.RationalSplitting
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.Character
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.PairAction
import Mathlib.Algebra.Lie.Basic

/-!
# Evaluation on pairs of highest weight vectors

The quotient of the free algebra on the `f i` by the Serre elements is a representation of Serre's
algebra with a vector `v` of any highest weight `λ`, spanning a free summand; let `ev` be the
coefficient of `v`. A tensor of total weight zero in `U(g)^{⊗2}` maps `v ⊗ v` to a multiple of
itself, and this multiple, as a function of the two weights, is a swap character. It separates
invariant tensors in `g ⊗ g`: one that takes the value zero vanishes, as soon as `g` has a
non-degenerate invariant form with a Casimir tensor.

## Main definitions

* `Canon.FiniteType.HighestPair.value`, `Canon.FiniteType.HighestPair.character`

## Main statements

* `Canon.FiniteType.HighestPair.eq_zero_of_value_eq_zero`: the separation.
-/

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType.HighestPair

open EnvelopingPower Canon.SerreAlgebra

universe u

variable {I : Type} [DecidableEq I] (D : CartanDatum I) (k : Type u) [CommRing k]

/-- The module of every highest weight. -/
abbrev Carrier : Type u := FreeVerma.Quot D k

/-- Its highest weight vector. -/
def vac : Carrier D k := Submodule.Quotient.mk 1

/-- The coefficient of the highest weight vector. -/
def ev : Carrier D k →ₗ[k] k :=
  (FreeVerma.serreIdeal D k).liftQ
    (FreeAlgebra.algebraMapInv : FreeAlgebra k I →ₐ[k] k).toLinearMap
    fun _ hx ↦ LinearMap.mem_ker.2 (FreeVerma.algebraMapInv_eq_zero_of_mem_serreIdeal D k hx)

omit [DecidableEq I] in
theorem ev_vac : ev D k (vac D k) = 1 := by simp [ev, vac]

variable (a : I → k)

/-- The representation of highest weight `a`. -/
def rep : D.lieAlgebra k →ₗ⁅k⁆ Module.End k (Carrier D k) :=
  SerreAlgebra.lift (FreeVerma.isSerreFamily D k a)

theorem rep_genH (i : I) : rep D k a (genH k (Matrix.of D.a) i) = FreeVerma.quotH D k a i :=
  (lift_gen (FreeVerma.isSerreFamily D k a) i).1

theorem rep_genH_mk (i : I) (u : FreeAlgebra k I) :
    rep D k a (genH k (Matrix.of D.a) i) (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk (FreeVerma.opH D k a i u) := by
  rw [rep_genH, FreeVerma.quotH, Submodule.mapQ_apply]

theorem rep_genH_vac (i : I) :
    rep D k a (genH k (Matrix.of D.a) i) (vac D k) = a i • vac D k := by
  rw [vac, rep_genH_mk, (FreeVerma.op_one D k a i).1, Submodule.Quotient.mk_smul]

/-- The `h i` multiply the coefficient of the highest weight vector by the weight. -/
theorem ev_rep_genH (i : I) (w : Carrier D k) :
    ev D k (rep D k a (genH k (Matrix.of D.a) i) w) = a i * ev D k w := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  rw [rep_genH_mk]
  change FreeAlgebra.algebraMapInv (FreeVerma.opH D k a i u) = a i * FreeAlgebra.algebraMapInv u
  suffices H : ∀ x, (FreeAlgebra.algebraMapInv (FreeVerma.opH D k a i x) : k) =
      a i * FreeAlgebra.algebraMapInv x →
      (FreeAlgebra.algebraMapInv (FreeVerma.opH D k a i (u * x)) : k) =
        a i * FreeAlgebra.algebraMapInv (u * x) by
    simpa using H 1 (by simp [(FreeVerma.op_one D k a i).1])
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    intro x hx
    rw [← Algebra.smul_def, map_smul, map_smul, map_smul, hx, smul_eq_mul, smul_eq_mul]
    ring
  | grade1 d =>
    intro x hx
    rw [(FreeVerma.op_ι_mul D k a i d x).1]
    simp [FreeAlgebra.algebraMapInv]
  | mul p q hp hq => intro x hx; rw [mul_assoc]; exact hp _ (hq x hx)
  | add p q hp hq =>
    intro x hx
    simp only [add_mul, map_add, hp x hx, hq x hx, mul_add]

variable [Algebra ℚ k] (hD : D.IsFiniteType)

/-- The value of an element of `g` at the highest weight vector. -/
def weightValue : D.lieAlgebra k →ₗ[k] k :=
  ev D k ∘ₗ LinearMap.applyₗ (vac D k) ∘ₗ (rep D k a).toLinearMap

omit [Algebra ℚ k] in
theorem weightValue_apply (x : D.lieAlgebra k) :
    weightValue D k a x = ev D k (rep D k a x (vac D k)) :=
  rfl

omit [Algebra ℚ k] in
theorem weightValue_genH (i : I) : weightValue D k a (genH k (Matrix.of D.a) i) = a i := by
  rw [weightValue_apply, rep_genH_vac, map_smul, ev_vac, smul_eq_mul, mul_one]

omit [Algebra ℚ k] in
/-- An element of `U(g)` of unit weight has value zero. -/
theorem ev_lift_eq_zero {y : UniversalEnvelopingAlgebra k (D.lieAlgebra k)} {i : I} {c : k}
    (hc : IsUnit c)
    (h : UniversalEnvelopingAlgebra.ι k (genH k (Matrix.of D.a) i) * y -
      y * UniversalEnvelopingAlgebra.ι k (genH k (Matrix.of D.a) i) = c • y) :
    ev D k (UniversalEnvelopingAlgebra.lift k (rep D k a) y (vac D k)) = 0 := by
  have e := congrArg
    (fun z ↦ ev D k (UniversalEnvelopingAlgebra.lift k (rep D k a) z (vac D k))) h
  simp only [map_sub, map_mul, map_smul, UniversalEnvelopingAlgebra.lift_ι_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, ev_rep_genH, rep_genH_vac,
    smul_eq_mul, sub_self] at e
  exact (hc.mul_right_eq_zero).1 e.symm

omit [Algebra ℚ k] in
theorem weightValue_eq_zero {x : D.lieAlgebra k} (hx : x ∈ unitWeightVectors D k) :
    weightValue D k a x = 0 := by
  obtain ⟨c, hc, i, hi⟩ := hx
  rw [weightValue_apply, ← UniversalEnvelopingAlgebra.lift_ι_apply k (rep D k a) x]
  refine ev_lift_eq_zero D k a (i := i) hi ?_
  rw [← LieRing.of_associative_ring_bracket, ← LieHom.map_lie, hc, map_smul]

/-- A functional on `g` killing the unit weight vectors is determined on the `h i`. -/
theorem ext_of_genH {φ ψ : D.lieAlgebra k →ₗ[k] k} (hD : D.IsFiniteType)
    (hφ : ∀ x ∈ unitWeightVectors D k, φ x = 0) (hψ : ∀ x ∈ unitWeightVectors D k, ψ x = 0)
    (h : ∀ i, φ (genH k (Matrix.of D.a) i) = ψ (genH k (Matrix.of D.a) i)) : φ = ψ := by
  refine LinearMap.ext fun x ↦ ?_
  refine (sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 fun y hy ↦ ?_) :
    _ ≤ LinearMap.eqLocus φ ψ) (mem_span_genH_sup hD x)
  · rintro - ⟨i, rfl⟩; exact h i
  · exact (hφ y hy).trans (hψ y hy).symm

variable (b : I → k)

omit [Algebra ℚ k] in
theorem tensorAction_rep_leg_zero (x : D.lieAlgebra k) (v w : Carrier D k) :
    tensorAction (rep D k a) (rep D k b) (leg 0 x) (v ⊗ₜ w) = rep D k a x v ⊗ₜ w := by
  rw [tensorAction_leg_zero]
  rfl

omit [Algebra ℚ k] in
theorem tensorAction_rep_leg_one (x : D.lieAlgebra k) (v w : Carrier D k) :
    tensorAction (rep D k a) (rep D k b) (leg 1 x) (v ⊗ₜ w) = v ⊗ₜ rep D k b x w := by
  rw [tensorAction_leg_one]
  rfl

/-- The coefficient of the product of the highest weight vectors. -/
def evPair : Carrier D k ⊗[k] Carrier D k →ₗ[k] k :=
  LinearMap.mul' k k ∘ₗ TensorProduct.map (ev D k) (ev D k)

omit [Algebra ℚ k] [DecidableEq I] in
theorem evPair_tmul (v w : Carrier D k) : evPair D k (v ⊗ₜ w) = ev D k v * ev D k w := rfl

/-- The value of a tensor at the pair of highest weight vectors. -/
def value : EnvelopingPower k (D.lieAlgebra k) 2 →ₗ[k] k :=
  evPair D k ∘ₗ LinearMap.applyₗ (vac D k ⊗ₜ vac D k) ∘ₗ
    (tensorAction (rep D k a) (rep D k b)).toLinearMap

omit [Algebra ℚ k] in
theorem value_apply (u : EnvelopingPower k (D.lieAlgebra k) 2) :
    value D k a b u = evPair D k (tensorAction (rep D k a) (rep D k b) u (vac D k ⊗ₜ vac D k)) :=
  rfl

omit [Algebra ℚ k] in
theorem value_one : value D k a b 1 = 1 := by simp [value_apply, evPair_tmul, ev_vac]

omit [Algebra ℚ k] in
theorem value_placeTwo (s : D.lieAlgebra k ⊗[k] D.lieAlgebra k) :
    value D k a b (placeTwo 0 1 s) =
      LinearMap.mul' k k (TensorProduct.map (weightValue D k a) (weightValue D k b) s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [value_apply, placeTwo_tmul, map_mul, Module.End.mul_apply, tensorAction_rep_leg_one,
      tensorAction_rep_leg_zero, evPair_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
      weightValue_apply, weightValue_apply]
  | add p q hp hq => simp only [map_add, hp, hq]

/-- The eigenvectors of the total Cartan action in degrees below the highest one. -/
def lowerVectors : Set (Carrier D k ⊗[k] Carrier D k) :=
  {w | ∃ c : I → k,
    (∀ l, tensorAction (rep D k a) (rep D k b) (∑ i, leg (k := k) i (genH k (Matrix.of D.a) l)) w =
        c l • w) ∧
      ∃ l, IsUnit (a l + b l - c l)}

omit [Algebra ℚ k] in
/-- The Cartan eigenvalues of the monomials. -/
theorem opH_prod (i : I) : ∀ w : List I,
    FreeVerma.opH D k a i (w.map (FreeAlgebra.ι k)).prod =
      (a i - ((w.map (D.a i)).sum : ℤ)) • (w.map (FreeAlgebra.ι k)).prod
  | [] => by simp [(FreeVerma.op_one D k a i).1]
  | d :: w => by
    rw [List.map_cons, List.prod_cons, (FreeVerma.op_ι_mul D k a i d _).1, opH_prod i w,
      mul_smul_comm, ← Int.cast_smul_eq_zsmul k, ← sub_smul, List.map_cons, List.sum_cons]
    congr 1
    push_cast
    ring

/-- The tensor square is spanned by the highest vector and lower eigenvectors. -/
theorem mem_span_vac_sup (hD : D.IsFiniteType) (w : Carrier D k ⊗[k] Carrier D k) :
    w ∈ Submodule.span k {vac D k ⊗ₜ vac D k} ⊔ Submodule.span k (lowerVectors D k a b) := by
  let W := Submodule.span k
    (Set.range fun p : List I × List I ↦ (Submodule.Quotient.mk (p.1.map (FreeAlgebra.ι k)).prod :
      Carrier D k) ⊗ₜ[k] (Submodule.Quotient.mk (p.2.map (FreeAlgebra.ι k)).prod : Carrier D k))
  suffices h : w ∈ W by
    refine (Submodule.span_le.2 ?_ : W ≤ _) h
    rintro - ⟨⟨p, q⟩, rfl⟩
    rcases List.eq_nil_or_concat' (p ++ q) with h0 | ⟨_, _, hne⟩
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h0
      exact Submodule.mem_sup_left (Submodule.subset_span (by simp [vac]))
    refine Submodule.mem_sup_right (Submodule.subset_span
      ⟨fun l ↦ a l + b l - (((p ++ q).map (D.a l)).sum : ℤ), fun l ↦ ?_, ?_⟩)
    · rw [Fin.sum_univ_two, map_add, LinearMap.add_apply, tensorAction_rep_leg_zero,
        tensorAction_rep_leg_one,
        rep_genH_mk, rep_genH_mk, opH_prod, opH_prod, Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_smul, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
        ← TensorProduct.smul_tmul', ← add_smul]
      dsimp only
      rw [TensorProduct.smul_tmul']
      congr 2
      rw [List.map_append, List.sum_append]
      push_cast
      ring
    · let γ : I →₀ ℤ := ((p ++ q).map fun d ↦ Finsupp.single d 1).sum
      have hγ : ∀ l, D.rootLattice.coroot l γ = ((p ++ q).map (D.a l)).sum := fun l ↦ by
        simp [γ, map_list_sum, List.map_map, Function.comp_def, CartanDatum.rootLattice_coroot_single]
      have hγ0 : γ ≠ 0 := fun h0 ↦ by
        have e := eq_nil_of_content_eq_zero (l := p ++ q) h0
        rw [hne] at e
        simp at e
      obtain ⟨l, hl⟩ : ∃ l, D.rootLattice.coroot l γ ≠ 0 := by
        by_contra hc
        exact hγ0 (eq_of_coroot_eq hD fun l ↦ by simpa using not_not.1 fun h' ↦ hc ⟨l, h'⟩)
      refine ⟨l, ?_⟩
      rw [sub_sub_cancel, ← hγ, ← map_intCast (algebraMap ℚ k)]
      exact (IsUnit.mk0 _ (Int.cast_ne_zero.2 hl)).map _
  induction w using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add p q hp hq => exact add_mem hp hq
  | tmul x y =>
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    let words := Submodule.span k (Set.range fun p : List I ↦ (p.map (FreeAlgebra.ι k)).prod)
    have hw : ∀ u : FreeAlgebra k I, u ∈ words := fun u ↦ by
      induction u using FreeAlgebra.induction with
      | grade0 r =>
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], by simp⟩)
      | grade1 d => exact Submodule.subset_span ⟨[d], by simp⟩
      | mul p q hp hq =>
        refine (Submodule.span_mul_span k _ _).le.trans ?_ (Submodule.mul_mem_mul hp hq)
        refine Submodule.span_le.2 ?_
        rintro - ⟨-, ⟨p, rfl⟩, -, ⟨q, rfl⟩, rfl⟩
        exact Submodule.subset_span ⟨p ++ q, by simp⟩
      | add p q hp hq => exact add_mem hp hq
    have hx := hw x
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨p, rfl⟩ := h
      have hy := hw y
      induction hy using Submodule.span_induction with
      | mem _ h => obtain ⟨q, rfl⟩ := h; exact Submodule.subset_span ⟨(p, q), rfl⟩
      | zero => simp
      | add s t _ _ hs ht =>
        rw [Submodule.Quotient.mk_add, TensorProduct.tmul_add]; exact add_mem hs ht
      | smul r s _ hs =>
        rw [Submodule.Quotient.mk_smul, TensorProduct.tmul_smul]; exact Submodule.smul_mem _ _ hs
    | zero => simp
    | add s t _ _ hs ht =>
      rw [Submodule.Quotient.mk_add, TensorProduct.add_tmul]; exact add_mem hs ht
    | smul r s _ hs =>
      rw [Submodule.Quotient.mk_smul, ← TensorProduct.smul_tmul']; exact Submodule.smul_mem _ _ hs

omit [Algebra ℚ k] in
/-- The coefficient of the highest vector vanishes on the lower eigenvectors. -/
theorem evPair_eq_zero {w : Carrier D k ⊗[k] Carrier D k} (hw : w ∈ lowerVectors D k a b) :
    evPair D k w = 0 := by
  obtain ⟨c, hc, l, hl⟩ := hw
  have e : ∀ z, evPair D k
      (tensorAction (rep D k a) (rep D k b) (∑ i, leg (k := k) i (genH k (Matrix.of D.a) l)) z) =
        (a l + b l) * evPair D k z := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul v v' =>
      rw [Fin.sum_univ_two, map_add, LinearMap.add_apply, tensorAction_rep_leg_zero,
        tensorAction_rep_leg_one,
        map_add, evPair_tmul, evPair_tmul, evPair_tmul, ev_rep_genH, ev_rep_genH]
      ring
    | add p q hp hq => simp only [map_add, hp, hq, mul_add]
  have e' := e w
  rw [hc, map_smul, smul_eq_mul] at e'
  exact (hl.mul_right_eq_zero).1 (by rw [sub_mul, e', sub_self])

/-- The tensors of total weight zero. -/
def weightZero : Subalgebra k (EnvelopingPower k (D.lieAlgebra k) 2) :=
  Subalgebra.centralizer k
    (Set.range fun l ↦ ∑ i, leg (k := k) i (genH k (Matrix.of D.a) l))

omit [Algebra ℚ k] in
theorem mem_weightZero {u : EnvelopingPower k (D.lieAlgebra k) 2} :
    u ∈ weightZero D k ↔ ∀ l, Commute (∑ i, leg (k := k) i (genH k (Matrix.of D.a) l)) u := by
  simp [weightZero, Subalgebra.mem_centralizer_iff, commute_iff_eq]

variable {D k}

/-- A tensor of total weight zero acts on the highest vector by its value, and its coefficient of
that vector is the value times that of its argument. -/
theorem evPair_tensorAction (hD : D.IsFiniteType) {u : EnvelopingPower k (D.lieAlgebra k) 2}
    (hu : u ∈ weightZero D k) (w : Carrier D k ⊗[k] Carrier D k) :
    evPair D k (tensorAction (rep D k a) (rep D k b) u w) = value D k a b u * evPair D k w := by
  have hw := mem_span_vac_sup D k a b hD w
  refine (sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 fun s hs ↦ ?_) :
    _ ≤ LinearMap.eqLocus (evPair D k ∘ₗ tensorAction (rep D k a) (rep D k b) u)
      (value D k a b u • evPair D k)) hw
  · rintro - rfl
    simp [value_apply, evPair_tmul, ev_vac]
  · obtain ⟨c, hc, hl⟩ := hs
    have hus : tensorAction (rep D k a) (rep D k b) u s ∈ lowerVectors D k a b := ⟨c, fun l ↦ by
      rw [← Module.End.mul_apply, ← map_mul, ((mem_weightZero D k).1 hu l).eq, map_mul,
        Module.End.mul_apply, hc, map_smul], hl⟩
    simp [evPair_eq_zero D k a b hus, evPair_eq_zero D k a b ⟨c, hc, hl⟩]

/-- The value is multiplicative in a left factor of total weight zero. -/
theorem value_mul (hD : D.IsFiniteType) {u : EnvelopingPower k (D.lieAlgebra k) 2}
    (hu : u ∈ weightZero D k) (z : EnvelopingPower k (D.lieAlgebra k) 2) :
    value D k a b (u * z) = value D k a b u * value D k a b z := by
  rw [value_apply, map_mul, Module.End.mul_apply, evPair_tensorAction a b hD hu, ← value_apply]

omit [Algebra ℚ k] in
/-- Exchanging the legs exchanges the weights. -/
theorem value_swap (u : EnvelopingPower k (D.lieAlgebra k) 2) :
    value D k a b (legMap ![some 1, some 0] u) = value D k b a u := by
  have key : ∀ w, tensorAction (rep D k a) (rep D k b) (legMap ![some 1, some 0] u)
      (TensorProduct.comm k _ _ w) =
      TensorProduct.comm k _ _ (tensorAction (rep D k b) (rep D k a) u w) := by
    have hu : u ∈ Algebra.adjoin k
        (Set.range fun p : Fin 2 × D.lieAlgebra k ↦ leg (k := k) p.1 p.2) := by
      rw [BraidedPair.adjoin_leg]; trivial
    induction hu using Algebra.adjoin_induction with
    | mem _ hp =>
      obtain ⟨⟨i, x⟩, rfl⟩ := hp
      intro w
      dsimp only
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul v v' =>
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · rw [legMap_apply_leg, show Finset.univ.filter (fun j : Fin 2 ↦
            (![some 1, some 0] : Fin 2 → Option (Fin 2)) j = some 0) = {1} by decide,
            Finset.sum_singleton, tensorAction_rep_leg_zero, TensorProduct.comm_tmul,
            TensorProduct.comm_tmul, tensorAction_rep_leg_one]
        · rw [legMap_apply_leg, show Finset.univ.filter (fun j : Fin 2 ↦
            (![some 1, some 0] : Fin 2 → Option (Fin 2)) j = some 1) = {0} by decide,
            Finset.sum_singleton, tensorAction_rep_leg_one, TensorProduct.comm_tmul,
            TensorProduct.comm_tmul, tensorAction_rep_leg_zero]
      | add p q hp hq => simp only [map_add, hp, hq]
    | algebraMap r => intro w; simp [Algebra.algebraMap_eq_smul_one]
    | add p q _ _ hp hq => intro w; simp [hp, hq]
    | mul p q _ _ hp hq => intro w; simp [hp, hq]
  have hc : ∀ z, evPair D k (TensorProduct.comm k _ _ z) = evPair D k z := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul v v' => simp [evPair_tmul, mul_comm]
    | add p q hp hq => simp [hp, hq]
  rw [value_apply, value_apply, ← hc (tensorAction (rep D k b) (rep D k a) u _), ← key]
  rfl

variable (D k)

/-- The swap character of all pairs of highest weights. -/
def character : SwapCharacter k (D.lieAlgebra k) ((I → k) → (I → k) → k) where
  domain := weightZero D k
  toAlgHom :=
    AlgHom.ofLinearMap
      (LinearMap.pi fun a ↦ LinearMap.pi fun b ↦ value D k a b ∘ₗ (weightZero D k).val.toLinearMap)
      (funext fun a ↦ funext fun b ↦ value_one D k a b)
      fun u z ↦ funext fun a ↦ funext fun b ↦ value_mul a b hD u.2 z.1
  swap :=
    { toFun := fun F a b ↦ F b a
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  invariant_mem u hu := (mem_weightZero D k).2 fun l ↦ hu _
  swap_mem u hu := (mem_weightZero D k).2 fun l ↦ by
    have e := ((mem_weightZero D k).1 hu l).map (legMap ![some (1 : Fin 2), some 0])
    rwa [show legMap ![some (1 : Fin 2), some 0]
        (∑ i, leg (k := k) i (genH k (Matrix.of D.a) l)) =
          ∑ i, leg i (genH k (Matrix.of D.a) l) by
      simp [legMap_apply_leg, Finset.sum_filter, Fin.sum_univ_two, add_comm]] at e
  map_swap u hu := funext fun a ↦ funext fun b ↦ value_swap a b u

theorem character_apply {u : EnvelopingPower k (D.lieAlgebra k) 2}
    (hu : u ∈ (character D k hD).domain) (a b : I → k) :
    (character D k hD).toAlgHom ⟨u, hu⟩ a b = value D k a b u :=
  rfl

variable {D k}

include hD in
/-- The inclusion of `g ⊗ g` in the tensor square of `U(g)` is injective. -/
theorem placeTwo_injective :
    Function.Injective (placeTwo (k := k) (g := D.lieAlgebra k) (0 : Fin 2) 1) := by
  obtain ⟨r, hr⟩ := exists_ι_retraction (k := k) hD
  let L : EnvelopingPower k (D.lieAlgebra k) 2 →ₗ[k] D.lieAlgebra k ⊗[k] D.lieAlgebra k :=
    PiTensorProduct.lift
      (MultilinearMap.mk' (fun z ↦ r (z 0) ⊗ₜ[k] r (z 1))
        (fun m i x y ↦ by fin_cases i <;> simp [TensorProduct.add_tmul, TensorProduct.tmul_add])
        fun m i c x ↦ by fin_cases i <;> simp [TensorProduct.smul_tmul', TensorProduct.tmul_smul])
  refine Function.LeftInverse.injective (g := L) fun s ↦ ?_
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul x y =>
    rw [placeTwo_tmul, leg_apply, leg_apply, PiTensorProduct.tprod_mul_tprod]
    simp [L, hr, -UniversalEnvelopingAlgebra.ι_apply]

include hD in
/-- An invariant tensor in `g ⊗ g` with value zero at all pairs of highest weights vanishes, if
`g` has a non-degenerate invariant form with a Casimir tensor. -/
theorem eq_zero_of_value_eq_zero {B : D.lieAlgebra k →ₗ[k] D.lieAlgebra k →ₗ[k] k}
    (hinv : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) (hnd : Function.Injective B)
    {t : D.lieAlgebra k ⊗[k] D.lieAlgebra k} (ht : FiniteType.IsCasimirTensor B t)
    {s : D.lieAlgebra k ⊗[k] D.lieAlgebra k}
    (hs : IsInvariant (placeTwo (k := k) (0 : Fin 2) 1 s))
    (h : ∀ a b, value D k a b (placeTwo 0 1 s) = 0) : s = 0 := by
  let ad := LieAlgebra.ad k (D.lieAlgebra k)
  have hs' : ∀ x, TensorProduct.map (ad x) LinearMap.id s +
      TensorProduct.map LinearMap.id (ad x) s = 0 := fun x ↦ by
    refine placeTwo_injective hD ?_
    have key : ∀ u, placeTwo (k := k) (0 : Fin 2) 1
        (TensorProduct.map (ad x) LinearMap.id u + TensorProduct.map LinearMap.id (ad x) u) =
          (∑ i, leg (k := k) i x) * placeTwo 0 1 u - placeTwo 0 1 u * ∑ i, leg i x := fun u ↦ by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul p q =>
        simp only [ad, map_add, TensorProduct.map_tmul, placeTwo_tmul, LieAlgebra.ad_apply,
          LinearMap.id_apply, LieHom.map_lie, LieRing.of_associative_ring_bracket,
          Fin.sum_univ_two, sub_mul, mul_sub, add_mul, mul_add]
        have c₁ : Commute (leg (k := k) (1 : Fin 2) x) (leg 0 p) := commute_leg (by decide) _ _
        have c₂ : Commute (leg (k := k) (1 : Fin 2) q) (leg 0 x) := commute_leg (by decide) _ _
        simp only [mul_assoc]
        rw [← mul_assoc (leg (k := k) (1 : Fin 2) x), c₁.eq, c₂.eq]
        simp only [mul_assoc]
        abel
      | add p q hp hq =>
        simp only [map_add, add_mul, mul_add] at hp hq ⊢
        linear_combination (norm := module) hp + hq
    rw [key, (hs x).eq, sub_self, map_zero]
  -- the endomorphism `φ` of the tensor
  let φ : D.lieAlgebra k →ₗ[k] D.lieAlgebra k :=
    LinearMap.mk₂ k (fun y u ↦ TensorProduct.rid k _ (LinearMap.lTensor _ (B.flip y) u))
      (fun y y' u ↦ by simp [LinearMap.lTensor_add])
      (fun c y u ↦ by simp [LinearMap.lTensor_smul])
      (fun y u u' ↦ by simp) (fun c y u ↦ by simp) |>.flip s
  have hφ : ∀ y, φ y = TensorProduct.rid k _ (LinearMap.lTensor _ (B.flip y) s) := fun y ↦ rfl
  have hcomm : ∀ x y, φ ⁅x, y⁆ = ⁅x, φ y⁆ := fun x y ↦ by
    have key : ∀ u, TensorProduct.rid k _ (LinearMap.lTensor _ (B.flip y)
        (TensorProduct.map (ad x) LinearMap.id u + TensorProduct.map LinearMap.id (ad x) u)) =
        ⁅x, TensorProduct.rid k _ (LinearMap.lTensor _ (B.flip y) u)⁆ -
          TensorProduct.rid k _ (LinearMap.lTensor _ (B.flip ⁅x, y⁆) u) := fun u ↦ by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul p q =>
        have e : B ⁅x, q⁆ y = -B q ⁅x, y⁆ := by
          rw [← lie_skew x q, map_neg, LinearMap.neg_apply, hinv]
        simp [ad, e, lie_smul, sub_eq_add_neg]
      | add p q hp hq =>
        simp only [map_add, lie_add] at hp hq ⊢
        linear_combination (norm := module) hp + hq
    have e := key s
    rw [hs', map_zero, map_zero, eq_comm, sub_eq_zero] at e
    rw [hφ, hφ, e]
  -- it kills the Cartan part
  have hH : ∀ j, φ (genH k (Matrix.of D.a) j) = 0 := fun j ↦ by
    have hmem : φ (genH k (Matrix.of D.a) j) ∈
        Submodule.span k (Set.range (genH k (Matrix.of D.a))) :=
      mem_span_genH_of_lie_eq_zero hD fun i ↦ by
        rw [← hcomm, (isSerreFamily_gen (k := k) (A := Matrix.of D.a)).lie_H_H, map_zero]
    let b' : I → k := fun i ↦ B (genH k (Matrix.of D.a) i) (genH k (Matrix.of D.a) j)
    have hB : B.flip (genH k (Matrix.of D.a) j) = weightValue D k b' := by
      refine ext_of_genH D k hD (fun x hx ↦ ?_) (fun x hx ↦ weightValue_eq_zero D k b' hx)
        (fun i ↦ by rw [weightValue_genH]; rfl)
      obtain ⟨c, hc, i, hi⟩ := hx
      have e := congrArg (fun z ↦ B z (genH k (Matrix.of D.a) j)) (hc i)
      rw [← lie_skew, map_neg, LinearMap.neg_apply, hinv,
        (isSerreFamily_gen (k := k) (A := Matrix.of D.a)).lie_H_H, map_zero, neg_zero, map_smul,
        LinearMap.smul_apply, smul_eq_mul] at e
      exact (hi.mul_right_eq_zero).1 e.symm
    have hval : ∀ a : I → k, weightValue D k a (φ (genH k (Matrix.of D.a) j)) = 0 := fun a ↦ by
      have hab := h a b'
      rw [value_placeTwo] at hab
      rw [← hab, hφ, hB]
      generalize s = u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul p q => simp [mul_comm]
      | add p q hp hq => simp only [map_add, hp, hq]
    classical
    have : Finite I := hD.1
    have := Fintype.ofFinite I
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hmem
    rw [← hc]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have e := hval (Pi.single i 1)
    rw [← hc, map_sum, Finset.sum_eq_single i] at e
    · rw [map_smul, weightValue_genH, Pi.single_eq_same, smul_eq_mul, mul_one] at e
      rw [e, zero_smul]
    · intro l _ hl
      rw [map_smul, weightValue_genH, Pi.single_eq_of_ne hl, smul_zero]
    · simp
  have hgen : ∀ y, φ y = 0 := by
    let S : LieSubalgebra k (D.lieAlgebra k) :=
      { LinearMap.ker φ with
        lie_mem' := fun {x y} _ hy ↦ by
          change φ ⁅x, y⁆ = 0
          rw [hcomm, show φ y = 0 from hy, lie_zero] }
    have h2 : IsUnit (2 : k) := by
      simpa only [map_ofNat] using (IsUnit.mk0 (2 : ℚ) two_ne_zero).map (algebraMap ℚ k)
    have hs := isSerreFamily_gen (k := k) (A := Matrix.of D.a)
    refine eq_top_of_genE_genF_mem (Matrix.of D.a) S (fun i ↦ ?_) fun i ↦ ?_
    · have e := congrArg φ (hs.lie_H_E i i)
      rw [← lie_skew, map_neg, hcomm, hH, lie_zero, neg_zero, Matrix.of_apply, D.a_self,
        map_zsmul, ← Int.cast_smul_eq_zsmul k, Int.cast_ofNat] at e
      exact h2.smul_eq_zero.1 e.symm
    · have e := congrArg φ (hs.lie_H_F i i)
      rw [← lie_skew, map_neg, hcomm, hH, lie_zero, neg_zero, Matrix.of_apply, D.a_self,
        map_neg, map_zsmul, eq_comm, neg_eq_zero, ← Int.cast_smul_eq_zsmul k,
        Int.cast_ofNat] at e
      exact h2.smul_eq_zero.1 e
  -- a tensor is recovered from its endomorphism by the Casimir tensor
  let K : D.lieAlgebra k ⊗[k] D.lieAlgebra k →ₗ[k] D.lieAlgebra k →ₗ[k] D.lieAlgebra k :=
    TensorProduct.lift (LinearMap.mk₂ k (fun m m' ↦ (B.flip m).smulRight m')
      (fun m₁ m₂ m' ↦ by ext q; simp [add_smul]) (fun c m m' ↦ by ext q; simp [mul_smul])
      (fun m m₁ m₂ ↦ by ext q; simp) fun c m m' ↦ by ext q; simp [smul_comm c])
  have hK : ∀ m m' q, K (m ⊗ₜ m') q = B q m • m' := fun m m' q ↦ by simp [K]
  have hKt : K t = LinearMap.id := LinearMap.ext fun q ↦ hnd (LinearMap.ext fun y ↦ by
    refine Eq.trans ?_ (congrArg (B q) (ht y))
    generalize t = w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul m m' => simp [hK, mul_comm]
    | add m m' hm hm' => simp only [map_add, LinearMap.add_apply, hm, hm'])
  have key : ∀ w, TensorProduct.map φ LinearMap.id w = TensorProduct.map LinearMap.id (K w) s := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul m m' =>
      rw [TensorProduct.map_tmul, hφ]
      generalize s = z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul p q => simp [hK, TensorProduct.smul_tmul]
      | add p q hp hq => simp only [map_add, TensorProduct.add_tmul, hp, hq]
    | add m m' hm hm' =>
      simp only [map_add, TensorProduct.map_add_right, LinearMap.add_apply, hm, hm']
  have e := key t
  rw [hKt, TensorProduct.map_id, LinearMap.id_apply, show φ = 0 from LinearMap.ext hgen,
    TensorProduct.map_zero_left, LinearMap.zero_apply] at e
  exact e.symm

end Canon.FiniteType.HighestPair

end
