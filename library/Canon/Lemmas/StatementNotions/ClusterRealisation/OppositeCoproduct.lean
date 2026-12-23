/-
The universal R-matrix of `U_q(sl_(n+1))` carries the coproduct to the opposite one.
-/
import Canon.Lemmas.StatementNotions.ClusterRealisation.CartanConjugation
import Canon.Lemmas.StatementNotions.ClusterRealisation.CoproductIdentity

/-!
# The universal R-matrix and the coproduct

The universal R-matrix `R` is invertible and `R Δ(x) = Δᵒᵖ(x) R` for the coproduct `Δ` of `D_q(𝔟)`:
the Cartan factor carries `Δ` to maps between the two that the quasi R-matrix intertwines.

## Main results

* `StatementNotions.ClusterRealisation.universalR_mul_comul`: the equation.
* `StatementNotions.ClusterRealisation.isUnit_universalR`: the universal R-matrix is invertible.
-/

namespace StatementNotions.ClusterRealisation

open QuantumGroup QuantumGroup.ClusterRealisation Matrix TensorProduct QuasiRFactorisation

section Cartan

variable (k : Type*) [Field k] (q : kˣ) {n : ℕ}

/-- The Cartan factor without rounding: the exponent is an integer at all points of the root
lattice, the value of the invariant form. -/
theorem cartanR_eq : cartanR k q n = HahnSeries.single 0 (LogExtension.ofFun q _ _ fun h =>
    ((q ^ (CartanMatrix.A n *ᵥ h.1 ⬝ᵥ h.2) : kˣ) : k)) := by
  simp only [cartanR, sum_inverseCartan, Int.floor_intCast, HahnSeries.C_apply]

/-- The Cartan factor multiplies the generators by the `K`s in the other factor:
`𝒦 (E j ⊗ 1) = (E j ⊗ K' j) 𝒦`, `𝒦 (K j ⊗ E j) = (1 ⊗ E j) 𝒦`, `𝒦 (F j ⊗ K' j) = (F j ⊗ 1) 𝒦` and
`𝒦 (1 ⊗ F j) = (K j ⊗ F j) 𝒦`. -/
theorem cartanR_mul_gen (j : Fin n) :
    (cartanR k q n * ofTensorSquare k q n (BorelDouble.E k q n j ⊗ₜ 1) =
      ofTensorSquare k q n (BorelDouble.E k q n j ⊗ₜ BorelDouble.K' k q n j) * cartanR k q n ∧
    cartanR k q n * ofTensorSquare k q n (BorelDouble.K k q n j ⊗ₜ BorelDouble.E k q n j) =
      ofTensorSquare k q n (1 ⊗ₜ BorelDouble.E k q n j) * cartanR k q n) ∧
    cartanR k q n * ofTensorSquare k q n (BorelDouble.F k q n j ⊗ₜ BorelDouble.K' k q n j) =
      ofTensorSquare k q n (BorelDouble.F k q n j ⊗ₜ 1) * cartanR k q n ∧
    cartanR k q n * ofTensorSquare k q n (1 ⊗ₜ BorelDouble.F k q n j) =
      ofTensorSquare k q n (BorelDouble.K k q n j ⊗ₜ BorelDouble.F k q n j) * cartanR k q n := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ofFun_cartanFunction_mul_gen k q j
  have key (d : ℤ) {x y : LogExtension q (fun i : Fin n => BorelDouble.K k q n i ⊗ₜ[k]
      (1 : BorelDouble k q n)) fun i => 1 ⊗ₜ BorelDouble.K' k q n i} {u v : TensorCompletion k q n}
      (hu : u = HahnSeries.single d x) (hv : v = HahnSeries.single d y)
      (h : LogExtension.ofFun q _ _ (cartanFunction q) * x =
        y * LogExtension.ofFun q _ _ (cartanFunction q)) :
      cartanR k q n * u = v * cartanR k q n := by
    rw [hu, hv, cartanR_eq, HahnSeries.single_mul_single, HahnSeries.single_mul_single, add_comm]
    exact congrArg _ h
  have hg (a b : BorelDouble.Gen n) {d : ℤ} (hd : genHeight a - genHeight b = d) :
      ofTensorSquare k q n (BorelDouble.mk k q n (FreeAlgebra.ι k a) ⊗ₜ
        BorelDouble.mk k q n (FreeAlgebra.ι k b)) = HahnSeries.single d (LogExtension.of q _ _
          (BorelDouble.mk k q n (FreeAlgebra.ι k a) ⊗ₜ BorelDouble.mk k q n (FreeAlgebra.ι k b))) :=
    hd ▸ (ofTensorSquare_gen_tmul_gen a b).trans (congrArg _ (by simp [← map_mul]))
  exact ⟨⟨key 1 (ofTensorSquare_gen_tmul_one (.E j)) (hg (.E j) (.K' j) rfl) h1,
    key (-1) (hg (.K j) (.E j) rfl) (ofTensorSquare_one_tmul_gen (.E j)) h2⟩,
    key (-1) (hg (.F j) (.K' j) rfl) (ofTensorSquare_gen_tmul_one (.F j)) h3,
    key 1 (ofTensorSquare_one_tmul_gen (.F j)) (hg (.K j) (.F j) rfl) h4⟩

end Cartan

variable {k : Type*} [Field k] {q : kˣ} {n : ℕ}

/-- The universal R-matrix commutes with `κ ⊗ κ` for a Cartan generator `κ`. -/
theorem commute_universalR {a : BorelDouble.Gen n} {c : Fin n → kˣ}
    (hE : ∀ l, BorelDouble.mk k q n (FreeAlgebra.ι k a) * BorelDouble.E k q n l =
      (c l : k) • (BorelDouble.E k q n l * BorelDouble.mk k q n (FreeAlgebra.ι k a)))
    (hF : ∀ l, BorelDouble.mk k q n (FreeAlgebra.ι k a) * BorelDouble.F k q n l =
      (((c l)⁻¹ : kˣ) : k) • (BorelDouble.F k q n l * BorelDouble.mk k q n (FreeAlgebra.ι k a)))
    (hK : ∀ l, BorelDouble.K k q n l * BorelDouble.mk k q n (FreeAlgebra.ι k a) =
      BorelDouble.mk k q n (FreeAlgebra.ι k a) * BorelDouble.K k q n l)
    (hK' : ∀ l, BorelDouble.K' k q n l * BorelDouble.mk k q n (FreeAlgebra.ι k a) =
      BorelDouble.mk k q n (FreeAlgebra.ι k a) * BorelDouble.K' k q n l) :
    Commute (universalR k q n) (ofTensorSquare k q n (BorelDouble.mk k q n (FreeAlgebra.ι k a) ⊗ₜ
      BorelDouble.mk k q n (FreeAlgebra.ι k a))) := by
  refine (commute_quasiR hE hF).symm.mul_left ?_
  have h := (map_mul _ _ _).symm.trans ((RingQuot.mkAlgHom_rel k (LogRel.shift (q := q)
    (K := fun i => BorelDouble.K k q n i ⊗ₜ[k] (1 : BorelDouble k q n))
    (K' := fun i => 1 ⊗ₜ BorelDouble.K' k q n i) (cartanFunction q)
    (BorelDouble.mk k q n (FreeAlgebra.ι k a) ⊗ₜ BorelDouble.mk k q n (FreeAlgebra.ι k a)) 0
    (fun i => by simp [hK i]) fun i => by simp [hK' i])).trans (map_mul _ _ _))
  simp only [add_zero] at h
  rw [ofTensorSquare_gen_tmul_gen, sub_self, cartanR_eq, Commute, SemiconjBy,
    HahnSeries.single_mul_single, HahnSeries.single_mul_single]
  have hx : leftFactor k q n (BorelDouble.mk k q n (FreeAlgebra.ι k a)) *
      rightFactor k q n (BorelDouble.mk k q n (FreeAlgebra.ι k a)) = LogExtension.of q _ _
        (BorelDouble.mk k q n (FreeAlgebra.ι k a) ⊗ₜ BorelDouble.mk k q n (FreeAlgebra.ι k a)) := by
    simp [← map_mul]
  rw [hx]
  exact congrArg _ h

/-- The coproduct of a generator. -/
theorem comul_gen (a : BorelDouble.Gen n) :
    BorelDouble.comul k q n (BorelDouble.mk k q n (FreeAlgebra.ι k a)) =
      BorelDouble.comulGen k q n a :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ a)

/-- The universal R-matrix is invertible. -/
theorem isUnit_universalR (hq : ∀ j : ℕ, 0 < j → (q : k) ^ j ≠ 1) :
    IsUnit (universalR k q n) := by
  have hq' : IsGeneric (q : k) := ⟨q.ne_zero, fun m hm => hq _ (by omega)⟩
  refine IsUnit.mul ?_ ?_
  · rw [quasiR_eq_ofPowerSeries k q n hq']
    refine (isUnit_of_constantCoeff_eq_one ?_).map (HahnSeries.ofPowerSeries ℤ _)
    rw [rootSeries, map_list_prod, List.map_map]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
    exact NoncommutativeDilog.constantCoeff_dilog _
  · exact IsUnit.map HahnSeries.C (IsUnit.map (LogExtension.ofFun q _ _)
      (Pi.isUnit_iff.2 fun h => Units.isUnit _))

/-- **The universal R-matrix and the coproduct.** The universal R-matrix carries the coproduct `Δ`
of `D_q(𝔟)` to the opposite one, `R Δ(x) = Δᵒᵖ(x) R`. -/
theorem universalR_mul_comul (hq : ∀ j : ℕ, 0 < j → (q : k) ^ j ≠ 1) (x : BorelDouble k q n) :
    universalR k q n * ofTensorSquare k q n (BorelDouble.comul k q n x) =
      ofTensorSquare k q n (Algebra.TensorProduct.comm k _ _ (BorelDouble.comul k q n x)) *
        universalR k q n := by
  have hq' : IsGeneric (q : k) := ⟨q.ne_zero, fun m hm => hq _ (by omega)⟩
  have rel {a b} (h : BorelDouble.Rel k q n a b) := BorelDouble.mk_rel k q n h
  obtain ⟨R, hR⟩ := isUnit_universalR (n := n) hq
  -- conjugation by `R` carries `Δ` to an algebra map, which is `Δᵒᵖ` at the generators
  let Φ := (MulSemiringAction.toAlgHom k (TensorCompletion k q n) (ConjAct.toConjAct R)).comp
    ((ofTensorSquare k q n).comp (BorelDouble.comul k q n))
  let Ψ := (ofTensorSquare k q n).comp ((Algebra.TensorProduct.comm k _ _).toAlgHom.comp
    (BorelDouble.comul k q n))
  have hΦ (x y) : Φ x = y ↔ universalR k q n * ofTensorSquare k q n (BorelDouble.comul k q n x) =
      y * universalR k q n := by
    rw [← hR]
    exact Units.mul_inv_eq_iff_eq_mul R
  refine (hΦ x (Ψ x)).1 (DFunLike.congr_fun ?_ x)
  refine RingQuot.ringQuot_ext' k _ _ (FreeAlgebra.hom_ext (funext fun a => ?_))
  change Φ (BorelDouble.mk k q n (FreeAlgebra.ι k a)) = Ψ (BorelDouble.mk k q n (FreeAlgebra.ι k a))
  have hinv {x y : BorelDouble k q n} (h : Φ x = Ψ x) (hxy : x * y = 1) (hyx : y * x = 1) :
      Φ y = Ψ y :=
    left_inv_eq_right_inv (a := Φ x) (by rw [← map_mul, hyx, map_one])
      (by rw [h, ← map_mul, hxy, map_one])
  have hgen (a : BorelDouble.Gen n) (h : universalR k q n * ofTensorSquare k q n
      (BorelDouble.comulGen k q n a) = ofTensorSquare k q n (Algebra.TensorProduct.comm k _ _
        (BorelDouble.comulGen k q n a)) * universalR k q n) :
      Φ (BorelDouble.mk k q n (FreeAlgebra.ι k a)) =
        Ψ (BorelDouble.mk k q n (FreeAlgebra.ι k a)) := by
    rw [← comul_gen] at h
    exact (hΦ _ _).2 h
  have hK (i : Fin n) : Φ (BorelDouble.K k q n i) = Ψ (BorelDouble.K k q n i) :=
    hgen (.K i) <| Commute.eq <| commute_universalR (c := fun l => q ^ CartanMatrix.A n i l)
      (fun l => by simpa only [BorelDouble.E, map_mul, map_smul] using rel (.K_E i l))
      (fun l => by simpa only [BorelDouble.F, map_mul, map_smul, zpow_neg] using rel (.K_F i l))
      (fun l => by simpa only [BorelDouble.K, map_mul] using rel (.K_K l i))
      fun l => by simpa only [BorelDouble.K', map_mul] using (rel (.K_K' i l)).symm
  have hK' (i : Fin n) : Φ (BorelDouble.K' k q n i) = Ψ (BorelDouble.K' k q n i) :=
    hgen (.K' i) <| Commute.eq <| commute_universalR (c := fun l => q ^ (-CartanMatrix.A n i l))
      (fun l => by simpa only [BorelDouble.E, map_mul, map_smul] using rel (.K'_E i l))
      (fun l => by
        simpa only [BorelDouble.F, map_mul, map_smul, zpow_neg, inv_inv] using rel (.K'_F i l))
      (fun l => by simpa only [BorelDouble.K, map_mul] using rel (.K_K' l i))
      fun l => by simpa only [BorelDouble.K', map_mul] using rel (.K'_K' l i)
  cases a with
  | E i =>
    obtain ⟨⟨h1, h2⟩, -⟩ := cartanR_mul_gen k q i
    refine hgen _ ?_
    rw [BorelDouble.comulGen, map_add (Algebra.TensorProduct.comm k _ _),
      Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul, universalR, ← mul_assoc,
      ← quasiR_mul_E hq', mul_assoc, mul_assoc, map_add, map_add, mul_add, h1, h2, ← add_mul,
      add_comm]
  | F i =>
    obtain ⟨-, h1, h2⟩ := cartanR_mul_gen k q i
    refine hgen _ ?_
    rw [BorelDouble.comulGen, map_add (Algebra.TensorProduct.comm k _ _),
      Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul, add_comm (_ ⊗ₜ _) (_ ⊗ₜ 1),
      universalR, ← mul_assoc, ← quasiR_mul_F hq', mul_assoc, mul_assoc, map_add, map_add, mul_add,
      h1, h2, ← add_mul]
  | K i => exact hK i
  | K' i => exact hK' i
  | Kinv i =>
    exact hinv (hK i) (by simpa [BorelDouble.K] using rel (.K_Kinv i))
      (by simpa [BorelDouble.K] using rel (.Kinv_K i))
  | K'inv i =>
    exact hinv (hK' i) (by simpa [BorelDouble.K'] using rel (.K'_K'inv i))
      (by simpa [BorelDouble.K'] using rel (.K'inv_K' i))

end StatementNotions.ClusterRealisation
