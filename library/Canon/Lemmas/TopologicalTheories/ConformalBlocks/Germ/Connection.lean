/-
The connection identity of the sewn series at two points of a pointed curve.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.Existence
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.Uniqueness

/-!
# The sewn series solves the connection in the sewing parameter

Let the orders `ℓ k` of a vector field on the plumbed curves lift `r t d/dt` at the two branches:
in the coordinates `ξ`, `η` they are `ξ a(ξ, t / ξ) d/dξ` and `η b(t / η, η) d/dη` with
`a + b = r`.  If their operators take a form `φ` to forms `ψ k`, for a vacuum of the normalised
curve multiples of it or its derivative, the coefficients of the sewn series of `φ` satisfy the
recursion of the equation of the connection, with the energies `Δ + D` times `r`.

## Main results

* `FarTopology.ConformalBlocks.IsSewingElements.sugawara`: `L n` moves across the two factors.
* `FarTopology.ConformalBlocks.apply_sum_insertPair_connection`: the recursion for two indices.
* `FarTopology.ConformalBlocks.apply_sum_sewingTensor_connection`: on the sewing tensors.
-/

noncomputable section

open scoped TensorProduct Manifold
open BordismB CFT CFT.Propagation LieAlgebra LieAlgebra.SpecialLinear ModularFunctor

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

section Abstract

variable {M M' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
  {L : ℤ → Module.End ℂ M} {L' : ℤ → Module.End ℂ M'} {γ : ℤ → M ⊗[ℂ] M'}

/-- An operator applied in the second factor is one applied in the first after the flip. -/
theorem lTensor_eq_comm_rTensor (f : Module.End ℂ M') (z : M ⊗[ℂ] M') :
    f.lTensor M z = TensorProduct.comm ℂ M' M (f.rTensor M (TensorProduct.comm ℂ M M' z)) := by
  induction z with
  | zero => simp
  | tmul v v' => rfl
  | add p q hp hq => simp only [map_add, hp, hq]

/-- The orders of a field which lifts `r q d/dq` at the branches multiply the sewing element of
degree `D` by `r` times its energy. -/
theorem sum_seriesOperator_sewing (hL : ∀ v, ∃ N : ℤ, ∀ n, N < n → L n v = 0)
    (hL' : ∀ v, ∃ N : ℤ, ∀ n, N < n → L' n v = 0) (hneg : ∀ d < 0, γ d = 0)
    (hsew : ∀ n d, (L n).rTensor M' (γ (d + n)) = (L' (-n)).lTensor M (γ d))
    {e : ℕ → ℂ} (he : ∀ d : ℕ, (L 0).rTensor M' (γ d) = e d • γ d) {r : ℂ}
    (a b : ℕ → ℕ → ℂ) (hab : ∀ i j, a i j + b i j = if i = 0 ∧ j = 0 then r else 0)
    (c c' : ℕ → LaurentSeries ℂ)
    (hc : ∀ i k : ℕ, (c k).coeff ((i : ℤ) - k) = a i k)
    (hc0 : ∀ k : ℕ, ∀ j < -(k : ℤ), (c k).coeff j = 0)
    (hc' : ∀ i k : ℕ, (c' k).coeff ((i : ℤ) - k) = b k i)
    (hc0' : ∀ k : ℕ, ∀ j < -(k : ℤ), (c' k).coeff j = 0) (D : ℕ) :
    ∑ k ∈ Finset.range (D + 1),
        ((LaurentSeries.seriesOperator hL (c k)).rTensor M' (γ ((D : ℤ) - k)) +
          (LaurentSeries.seriesOperator hL' (c' k)).lTensor M (γ ((D : ℤ) - k))) =
      (r * e D) • γ D := by
  have hr : ∀ {n d : ℤ}, d < n → (L n).rTensor M' (γ d) = 0 := fun {n d} h => by
    have h' := hsew n (d - n)
    rwa [sub_add_cancel, hneg (d - n) (by omega), map_zero] at h'
  have hl : ∀ {n d : ℤ}, d < n → (L' n).lTensor M (γ d) = 0 := fun {n d} h => by
    have h' := hsew (-n) d
    rw [neg_neg, ← sub_eq_add_neg, hneg (d - n) (by omega), map_zero] at h'
    exact h'.symm
  have hterm : ∀ k : ℕ,
      (LaurentSeries.seriesOperator hL (c k)).rTensor M' (γ ((D : ℤ) - k)) +
          (LaurentSeries.seriesOperator hL' (c' k)).lTensor M (γ ((D : ℤ) - k)) =
        ∑ i ∈ Finset.range (D + 1),
          (a i k • (L ((i : ℤ) - k)).rTensor M' (γ ((D : ℤ) - k)) +
            b k i • (L' ((i : ℤ) - k)).lTensor M (γ ((D : ℤ) - k))) := fun k => by
    have h1 := LaurentSeries.rTensor_seriesOperator_eq_sum hL (D := D)
      (z := γ ((D : ℤ) - k)) (fun j hj => hr hj) (fun i => hc i k) (hc0 k)
    have h2 := LaurentSeries.rTensor_seriesOperator_eq_sum hL' (D := D)
      (z := TensorProduct.comm ℂ M M' (γ ((D : ℤ) - k)))
      (fun j hj => (TensorProduct.comm ℂ M' M).injective
        (by rw [map_zero, ← lTensor_eq_comm_rTensor, hl hj]))
      (fun i => hc' i k) (hc0' k)
    rw [h1, lTensor_eq_comm_rTensor, h2, map_sum, Finset.sum_add_distrib]
    simp only [map_smul, ← lTensor_eq_comm_rTensor]
  rw [Finset.sum_congr rfl fun k _ => hterm k]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun k i =>
    b k i • (L' ((i : ℤ) - k)).lTensor M (γ ((D : ℤ) - k))), ← Finset.sum_add_distrib]
  have key : ∀ k i : ℕ, a i k • (L ((i : ℤ) - k)).rTensor M' (γ ((D : ℤ) - k)) +
      b i k • (L' ((k : ℤ) - i)).lTensor M (γ ((D : ℤ) - i)) =
      if i = 0 ∧ k = 0 then (r * e D) • γ D else 0 := fun k i => by
    have h := hsew ((i : ℤ) - k) ((D : ℤ) - i)
    rw [show (D : ℤ) - i + ((i : ℤ) - k) = (D : ℤ) - k by ring,
      show -((i : ℤ) - k) = (k : ℤ) - i by ring] at h
    rw [← h, ← add_smul, hab]
    split_ifs with h0
    · obtain ⟨rfl, rfl⟩ := h0
      simp [he, smul_smul]
    · rw [zero_smul]
  simp only [← Finset.sum_add_distrib, key]
  rw [Finset.sum_eq_single 0 (fun k _ hk => Finset.sum_eq_zero fun i _ => if_neg fun h => hk h.2)
      (by simp),
    Finset.sum_eq_single 0 (fun i _ hi => if_neg fun h => hi h.1) (by simp)]
  simp

variable {J : Type*} [Fintype J] [DecidableEq J] {H : J → Type*} [∀ k, AddCommGroup (H k)]
  [∀ k, Module ℂ (H k)] {i j : J}

/-- The sum of operators on the factors, on a tensor put at two indices. -/
theorem tupleOperator_insertPair (hij : i ≠ j) (A : ∀ k, Module.End ℂ (H k)) (u : ∀ k, H k)
    (z : H i ⊗[ℂ] H j) :
    tupleOperator H A (insertPair hij u z) =
      insertPair hij u ((A i).rTensor (H j) z) + insertPair hij u ((A j).lTensor (H i) z) +
        ∑ x ∈ Finset.univ \ {i, j}, insertPair hij (Function.update u x (A x (u x))) z := by
  induction z with
  | zero => simp
  | tmul v w =>
    have htprod : ∀ (u : ∀ k, H k) v w, insertPair hij u (v ⊗ₜ w) =
        PiTensorProduct.tprod ℂ (Function.update (Function.update u i v) j w) := fun _ _ _ => rfl
    simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, htprod, tupleOperator_apply,
      LinearMap.sum_apply, factorMap_tprod]
    rw [← Finset.sum_sdiff (Finset.subset_univ ({i, j} : Finset J)), Finset.sum_pair hij,
      add_comm]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (Finset.sum_congr rfl fun x hx => ?_)
    · rw [Function.update_of_ne hij, Function.update_self, Function.update_comm hij.symm,
        Function.update_idem]
    · rw [Function.update_self, Function.update_idem]
    · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hx
      rw [Function.update_of_ne hx.2, Function.update_of_ne hx.1, Function.update_comm (Ne.symm hx.2),
        Function.update_comm (Ne.symm hx.1)]
  | add p q hp hq => simp only [map_add, hp, hq, Finset.sum_add_distrib]; abel

/-- **The connection in the sewing parameter at two indices.**  The orders `c k` of the field take
the form `φ` to the forms `ψ k`; then the coefficients `φ (u ⊗ γ d)` of the sewn series satisfy
the recursion of the connection. -/
theorem apply_sum_insertPair_connection (hij : i ≠ j) {L : ∀ k, ℤ → Module.End ℂ (H k)}
    (hL : ∀ k v, ∃ N : ℤ, ∀ n, N < n → L k n v = 0) {γ : ℤ → H i ⊗[ℂ] H j}
    (hneg : ∀ d < 0, γ d = 0)
    (hsew : ∀ n d, (L i n).rTensor (H j) (γ (d + n)) = (L j (-n)).lTensor (H i) (γ d))
    {e : ℕ → ℂ} (he : ∀ d : ℕ, (L i 0).rTensor (H j) (γ d) = e d • γ d) {r : ℂ}
    (a b : ℕ → ℕ → ℂ) (hab : ∀ x y, a x y + b x y = if x = 0 ∧ y = 0 then r else 0)
    (c : ℕ → J → LaurentSeries ℂ)
    (hc : ∀ x k : ℕ, (c k i).coeff ((x : ℤ) - k) = a x k)
    (hc0 : ∀ k : ℕ, ∀ n < -(k : ℤ), (c k i).coeff n = 0)
    (hc' : ∀ x k : ℕ, (c k j).coeff ((x : ℤ) - k) = b k x)
    (hc0' : ∀ k : ℕ, ∀ n < -(k : ℤ), (c k j).coeff n = 0)
    (φ : Module.Dual ℂ (⨂[ℂ] k, H k)) (ψ : ℕ → Module.Dual ℂ (⨂[ℂ] k, H k))
    (hφ : ∀ k v,
      φ (tupleOperator H (fun x => LaurentSeries.seriesOperator (hL x) (c k x)) v) = ψ k v)
    (u : ∀ k, H k) (D : ℕ) :
    ∑ k ∈ Finset.range (D + 1), ∑ x ∈ Finset.univ \ {i, j},
        φ (insertPair hij (Function.update u x (LaurentSeries.seriesOperator (hL x) (c k x) (u x)))
          (γ ((D : ℤ) - k))) =
      (∑ k ∈ Finset.range (D + 1), ψ k (insertPair hij u (γ ((D : ℤ) - k)))) -
        r * e D * φ (insertPair hij u (γ D)) := by
  have hk : ∀ k, ∑ x ∈ Finset.univ \ {i, j},
      φ (insertPair hij (Function.update u x (LaurentSeries.seriesOperator (hL x) (c k x) (u x)))
        (γ ((D : ℤ) - k))) = ψ k (insertPair hij u (γ ((D : ℤ) - k))) -
        φ (insertPair hij u ((LaurentSeries.seriesOperator (hL i) (c k i)).rTensor (H j)
            (γ ((D : ℤ) - k)) +
          (LaurentSeries.seriesOperator (hL j) (c k j)).lTensor (H i) (γ ((D : ℤ) - k)))) :=
    fun k => by
      have h := hφ k (insertPair hij u (γ ((D : ℤ) - k)))
      rw [tupleOperator_insertPair, map_add, map_add, map_sum] at h
      rw [map_add, map_add]
      linear_combination h
  rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_sub_distrib, ← map_sum, ← map_sum,
    sum_seriesOperator_sewing (hL i) (hL j) hneg hsew he a b hab (fun k => c k i) (fun k => c k j)
      hc hc0 hc' hc0', map_smul, map_smul, smul_eq_mul]

end Abstract

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- **The Sugawara operators move across the sewing elements** of a label and its dual: `L n` on
the first factor is `L (-n)` on the second. -/
theorem IsSewingElements.sugawara {a : LevelLabel hN K}
    {γ : ℤ → slModule hN a.weight ⊗[ℂ] slModule hN (LabelSet.dual a).weight}
    (h : IsSewingElements hN a.weight (LabelSet.dual a).weight γ) (n d : ℤ) :
    (sugawaraOperator hN a.weight n).rTensor (slModule hN (LabelSet.dual a).weight) (γ (d + n)) =
      (sugawaraOperator hN (LabelSet.dual a).weight (-n)).lTensor (slModule hN a.weight) (γ d) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  suffices hex : ∃ δ, IsSewingElements hN a.weight (LabelSet.dual a).weight δ ∧ ∀ n d,
      (sugawaraOperator hN a.weight n).rTensor (slModule hN (LabelSet.dual a).weight) (δ (d + n)) =
        (sugawaraOperator hN (LabelSet.dual a).weight (-n)).lTensor (slModule hN a.weight)
          (δ d) by
    obtain ⟨δ, hδ, hδL⟩ := hex
    obtain ⟨r, -, hr⟩ := hδ.exists_eq_smul h
    rw [hr, hr, map_smul, map_smul, hδL n d]
  obtain ⟨b, hb⟩ := (labelEquiv M K).surjective a.weight
  have hd : (LabelSet.dual a).weight = labelEquiv M K b.rev :=
    Subtype.ext <| (congrArg dualWeight (congrArg Subtype.val hb)).symm.trans
      (labelEquiv_rev_coe b).symm
  rw [hd, ← hb]
  obtain ⟨δ, z, Δ, hneg, hsew, hz, hz0, -, hL, henergy, hv, -⟩ := exists_sewingElements_sugawara
    (Module.finBasis ℂ (sl (Fin (M + 2)) ℂ)) (fun _ _ => rfl) traceForm_nondegenerate
    (isIntegrableModule_slRep hN b)
    (isIntegrableModule_slRep hN b.rev) rfl
    (isSmoothModule_slRep hN _) (isSmoothModule_slRep hN _)
  refine ⟨δ, ⟨hneg, fun h0 => hz0 (topInclusion_injective _ _ (by rw [← hz, h0, map_zero])),
    fun e => ?_, fun k e x => hsew k e x⟩, fun k e => hL k e⟩
  have hw := sugawaraOperator_zero_slHighestVector hN (labelEquiv M K b)
  have hΔ : Δ = (conformalWeight (labelEquiv M K b) : ℂ) :=
    smul_left_injective ℂ (isIntegrableModule_slRep hN b).ne_zero
      (hv.symm.trans hw)
  rw [← hΔ]
  exact henergy e

/-- The transport of a sewing tensor to modules of equal weights keeps the properties of the
Sugawara operators. -/
theorem map_moduleCast_sugawara {w w' v v' : Weight N K} (hw : w = v) (hw' : w' = v')
    (z z' : slModule hN w ⊗[ℂ] slModule hN w') (n n' : ℤ)
    (h : (sugawaraOperator hN w n).rTensor (slModule hN w') z =
      (sugawaraOperator hN w' n').lTensor (slModule hN w) z') :
    (sugawaraOperator hN v n).rTensor (slModule hN v')
        (TensorProduct.map (moduleCast hN hw).toLinearMap (moduleCast hN hw').toLinearMap z) =
      (sugawaraOperator hN v' n').lTensor (slModule hN v)
        (TensorProduct.map (moduleCast hN hw).toLinearMap (moduleCast hN hw').toLinearMap z') := by
  subst hw hw'
  simpa [moduleCast] using h

/-- The transport of a sewing tensor keeps its energy. -/
theorem map_moduleCast_energy {w w' v v' : Weight N K} (hw : w = v) (hw' : w' = v')
    (z : slModule hN w ⊗[ℂ] slModule hN w') (e : ℂ)
    (h : (sugawaraOperator hN w 0).rTensor (slModule hN w') z = e • z) :
    (sugawaraOperator hN v 0).rTensor (slModule hN v')
        (TensorProduct.map (moduleCast hN hw).toLinearMap (moduleCast hN hw').toLinearMap z) =
      e • TensorProduct.map (moduleCast hN hw).toLinearMap (moduleCast hN hw').toLinearMap z := by
  subst hw hw'
  simpa [moduleCast] using h

variable {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {m : ℕ}

/-- Putting two vectors at two indices does not depend on the decision of equality of indices. -/
theorem insertPair_congr_decEq {J : Type*} (d d' : DecidableEq J) {H : J → Type*}
    [∀ k, AddCommGroup (H k)] [∀ k, Module ℂ (H k)] {i j : J} (hij : i ≠ j) (u : ∀ k, H k)
    (z : H i ⊗[ℂ] H j) : @insertPair J d H _ _ i j hij u z = @insertPair J d' H _ _ i j hij u z := by
  obtain rfl : d = d' := Subsingleton.elim d d'
  rfl

/-- The operator of a motion is the sum over the points of the operators on the factors. -/
theorem motionOperator_eq_tupleOperator [DecidableEq (PointIndex S m)] (l : S.points → Weight N K)
    (ℓ : PointIndex S m → LaurentSeries ℂ) :
    motionOperator hN l ℓ = tupleOperator (fun i => slModule hN (pointWeight hN l i))
      (fun i => fieldOperator hN (pointWeight hN l i) (ℓ i)) := by
  rw [motionOperator, tupleOperator_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, factorMap_tprod]
  refine congrArg _ (funext fun j => ?_)
  rcases eq_or_ne j i with rfl | hj
  · simp
  · rw [@Function.update_of_ne, @Function.update_of_ne] <;> first | exact hj | rfl

open scoped Classical in
/-- **The connection on the sewing tensors.**  The orders `ℓ k` of a field lifting `r t d/dt` at
`p` and `q` take the form `φ` to the forms `ψ k`; then the sums over the other points of their
operators, put into the sewn series of `φ`, give its coefficients multiplied by `r (Δ + D)`, and
those of the series of the `ψ k`. -/
theorem apply_sum_sewingTensor_connection (G : S.Glueing p q g S') (γ : SewingFamily hN K)
    (hγ : ∀ a, IsSewingElements hN a.weight (LabelSet.dual a).weight (γ a))
    (l : S'.points → LevelLabel hN K) (μ : LevelLabel hN K) {r : ℂ} (a b : ℕ → ℕ → ℂ)
    (hab : ∀ i j, a i j + b i j = if i = 0 ∧ j = 0 then r else 0)
    (ℓ : ℕ → PointIndex S m → LaurentSeries ℂ)
    (hp : ∀ i k : ℕ, (ℓ k (Sum.inl p)).coeff ((i : ℤ) - k + 1) = a i k)
    (hp0 : ∀ k : ℕ, ∀ n < 1 - (k : ℤ), (ℓ k (Sum.inl p)).coeff n = 0)
    (hq : ∀ i k : ℕ, (ℓ k (Sum.inl q)).coeff ((i : ℤ) - k + 1) = b k i)
    (hq0 : ∀ k : ℕ, ∀ n < 1 - (k : ℤ), (ℓ k (Sum.inl q)).coeff n = 0)
    (φ : Module.Dual ℂ
      (StateSpace hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) m))
    (ψ : ℕ → Module.Dual ℂ
      (StateSpace hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) m))
    (hφ : ∀ k v, φ (motionOperator hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ)))
      (ℓ k) v) = ψ k v)
    (u : ∀ i, slModule hN
      (pointWeight (m := m) hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) i))
    (D : ℕ) :
    ∑ k ∈ Finset.range (D + 1), ∑ i ∈ (Finset.univ \ {Sum.inl p, Sum.inl q} :
        Finset (PointIndex (MarkedSurface.Labeled.mk S (G.label l μ)).toMarkedSurface m)),
        φ (sewingTensor G γ l μ ((D : ℤ) - k) (Function.update u i
          (fieldOperator hN
            (pointWeight hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) i)
            (ℓ k i) (u i)))) =
      r * ((conformalWeight μ.weight : ℂ) + D) * φ (sewingTensor G γ l μ D u) +
        ∑ k ∈ Finset.range (D + 1), ψ k (sewingTensor G γ l μ ((D : ℤ) - k) u) := by
  let w := pointWeight (m := m) hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ)))
  set c : ℕ → PointIndex (MarkedSurface.Labeled.mk S (G.label l μ)).toMarkedSurface m →
      LaurentSeries ℂ := fun k i => -(HahnSeries.single (-1 : ℤ) (1 : ℂ) * ℓ k i) with hcdef
  have hcoef : ∀ k i (n : ℤ), (c k i).coeff n = -(ℓ k i).coeff (n + 1) := fun k i n => by
    simp [hcdef, HahnSeries.coeff_single_mul]
  have hop : ∀ k i, fieldOperator hN (w i) (ℓ k i) =
      LaurentSeries.seriesOperator (exists_sugawaraOperator_apply_eq_zero hN (w i)) (c k i) :=
    fun k i => (map_neg _ _).symm
  have h0 := apply_sum_insertPair_connection (H := fun i => slModule hN (w i))
    (fun h => G.isGlueingMap.1 (Sum.inl_injective h))
    (L := fun i => sugawaraOperator hN (w i))
    (fun i => exists_sugawaraOperator_apply_eq_zero hN (w i))
    (γ := fun d => TensorProduct.map
      (moduleCast hN (w' := w (Sum.inl p))
        (congrArg LevelLabel.weight (G.label_left l μ).symm)).toLinearMap
      (moduleCast hN (w' := w (Sum.inl q))
        (congrArg LevelLabel.weight (G.label_right l μ).symm)).toLinearMap (γ μ d))
    (fun d hd => by rw [(hγ μ).1 d hd, map_zero]; rfl)
    (fun n d => map_moduleCast_sugawara _ _ _ _ _ _ ((hγ μ).sugawara n d))
    (e := fun d => (conformalWeight μ.weight : ℂ) + d)
    (fun d => map_moduleCast_energy _ _ _ _ (by simpa using (hγ μ).2.2.1 d))
    (r := -r) (fun i k => -a i k) (fun i k => -b i k)
    (fun i k => by rw [← neg_add, hab]; split_ifs <;> simp)
    c (fun i k => (hcoef _ _ _).trans (congrArg Neg.neg (hp i k)))
    (fun k n hn => (hcoef _ _ _).trans (neg_eq_zero.2 (hp0 k (n + 1) (by omega))))
    (fun i k => (hcoef _ _ _).trans (congrArg Neg.neg (hq i k)))
    (fun k n hn => (hcoef _ _ _).trans (neg_eq_zero.2 (hq0 k (n + 1) (by omega))))
    φ ψ (fun k v => ?_) u D
  · refine Eq.trans (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_)
      (h0.trans ?_)
    · rw [hop]
      exact congrArg φ (insertPair_congr_decEq _ _ _ _ _)
    · rw [neg_mul, neg_mul, sub_neg_eq_add, add_comm]
      exact congrArg₂ (· + ·)
        (congrArg (_ * ·) (congrArg φ (insertPair_congr_decEq _ _ _ _ _)))
        (Finset.sum_congr rfl fun k _ => congrArg (ψ k) (insertPair_congr_decEq _ _ _ _ _))
  · refine Eq.trans ?_ (hφ k v)
    refine congrArg φ ((LinearMap.congr_fun ?_ v).trans (LinearMap.congr_fun
      (motionOperator_eq_tupleOperator (hN := hN) _ (ℓ k)).symm v))
    exact congrArg _ (funext fun i => (hop k i).symm)

end FarTopology.ConformalBlocks

end
