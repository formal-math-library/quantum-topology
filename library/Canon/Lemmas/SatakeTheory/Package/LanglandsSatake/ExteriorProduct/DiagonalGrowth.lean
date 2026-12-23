import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DifferentialFrame.DiagonalKoszul
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DifferentialFrame.DiagonalPairs

/-!
# The tensor product over the functions of two modules of small characteristic variety

Let `D` carry a frame with coordinates over `A`. A quotient of `M ⊗ N` over the field on which the
functions act alike through both factors and the derivations by the Leibniz rule is a quotient of
the restriction of `M ⊗ N` to the diagonal, so it has small characteristic variety if `M` and `N`
do. Of the Koszul complex of the differences of the coordinates only the last term is used.

## Main results

* `LanglandsSatake.hasGrowth_of_surjective_of_hasFibreGrowth`
* `LanglandsSatake.hasCharDimLE_of_diagonalQuotient`
-/

noncomputable section

open CategoryTheory TensorProduct Module DifferentialFrame SatakePackage.DifferentialFrame

namespace SatakePackage.LanglandsSatake

open SatakePackage

universe u

variable {k A D : Type u} [Field k] [CommRing A] [Algebra k A] [Ring D] [Algebra k D] {n : ℕ}
  {Φ : DifferentialFrame A D n} {σ : Type} {g : σ → A}

omit [Algebra k A] in
/-- A quotient killed by `d` derivations of a module of fibre growth has growth `n`. -/
theorem hasGrowth_of_surjective_of_hasFibreGrowth [CharZero k] {Q : Type u} [AddCommGroup Q]
    [Module k Q] [Module D Q] [IsScalarTower k D Q] {d : ℕ} {M : Type u} [AddCommGroup M]
    [Module k M] [Module D M] [IsScalarTower k D M] {X T : Fin d → (M →ₗ[D] M)}
    (hTT : ∀ a b m, T a (T b m) = T b (T a m))
    (hTX : ∀ a b m, T a (X b m) = X b (T a m) + if a = b then m else 0)
    (hM : Φ.HasFibreGrowth k g X T) (π : M →ₗ[D] Q) (hπ : Function.Surjective π)
    (hker : ∀ l m, π (T l m) = 0) : Φ.HasGrowth k g Q n := by
  induction d generalizing M with
  | zero =>
    obtain ⟨F, c, hF, -, -, hc⟩ := hM
    refine ⟨fun j => (F j).map (π.restrictScalars k), c,
      ⟨fun a b hab => Submodule.map_mono (hF.mono hab),
        fun j => have := hF.finite j; inferInstance, ?_, ?_, fun m => ?_⟩, fun j => ?_⟩
    · rintro s j _ ⟨m, hm, rfl⟩
      exact ⟨_, hF.coeff_mem s j m hm, π.map_smul _ m⟩
    · rintro i j _ ⟨m, hm, rfl⟩
      exact ⟨_, hF.op_mem i j m hm, π.map_smul _ m⟩
    · obtain ⟨m, rfl⟩ := hπ m
      exact (hF.exhaustive m).imp fun j hj => ⟨m, hj, rfl⟩
    · have := hF.finite j
      exact (Submodule.finrank_map_le _ _).trans (hc j)
  | succ d ih =>
    let t := T (Fin.last d)
    let I := LinearMap.range t
    have htX : ∀ (l : Fin d) m, t (X l.castSucc m) = X l.castSucc (t m) := fun l m =>
      (hTX _ _ m).trans (by rw [if_neg (Fin.castSucc_lt_last l).ne', add_zero])
    have hI : ∀ (f : M →ₗ[D] M), (∀ m, t (f m) = f (t m)) → I ≤ I.comap f := by
      rintro f hf _ ⟨m, rfl⟩
      exact ⟨f m, hf m⟩
    let XQ := fun l : Fin d => I.mapQ I (X l.castSucc) (hI _ (htX l))
    let TQ := fun l : Fin d => I.mapQ I (T l.castSucc) (hI _ fun m => hTT _ _ m)
    have hgQ : Φ.HasFibreGrowth k g XQ TQ :=
      hM.of_surjective (fun m => (hTX _ _ m).trans (by rw [if_pos rfl])) I.mkQ I.mkQ_surjective
        (fun m => (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self t m))
        (fun _ _ => rfl) fun _ _ => rfl
    have hle : I ≤ LinearMap.ker π := by
      rintro _ ⟨m, rfl⟩
      exact hker _ m
    refine ih (fun a b m => ?_) (fun a b m => ?_) hgQ (I.liftQ π hle)
      (fun q => (hπ q).imp' I.mkQ fun m hm => hm) fun l m => ?_
    · obtain ⟨m, rfl⟩ := I.mkQ_surjective m
      exact congrArg I.mkQ (hTT _ _ m)
    · obtain ⟨m, rfl⟩ := I.mkQ_surjective m
      refine (congrArg I.mkQ (hTX a.castSucc b.castSucc m)).trans ?_
      simp only [Fin.castSucc_inj]
      rw [map_add, apply_ite I.mkQ, map_zero]
      rfl
    · obtain ⟨m, rfl⟩ := I.mkQ_surjective m
      exact hker _ m

variable (hk : ∀ c, Φ.coeff (algebraMap k A c) = algebraMap k D c) (x : Fin n → A)
  (hx : ∀ i j, Φ.der i (x j) = if i = j then 1 else 0)
  {M N Q : Type u} [AddCommGroup M] [Module k M] [Module D M] [IsScalarTower k D M]
  [AddCommGroup N] [Module k N] [Module D N] [IsScalarTower k D N]
  [AddCommGroup Q] [Module k Q] [Module D Q] [IsScalarTower k D Q]

include hk hx in
/-- **A quotient of `M ⊗ N` along the diagonal has small characteristic variety** when `M` and `N`
have. -/
theorem hasCharDimLE_of_diagonalQuotient [CharZero k] [Finite σ]
    (hg : Algebra.adjoin k (Set.range g) = ⊤) (hM : Φ.HasCharDimLE M n) (hN : Φ.HasCharDimLE N n)
    (π : M ⊗[k] N →ₗ[k] Q) (hπ : Function.Surjective π)
    (hl : ∀ f a b, π ((Φ.coeff f • a) ⊗ₜ b) = Φ.coeff f • π (a ⊗ₜ b))
    (hr : ∀ f a b, π (a ⊗ₜ (Φ.coeff f • b)) = Φ.coeff f • π (a ⊗ₜ b))
    (hop : ∀ i a b, Φ.op i • π (a ⊗ₜ b) = π ((Φ.op i • a) ⊗ₜ b) + π (a ⊗ₜ (Φ.op i • b))) :
    Φ.HasCharDimLE Q n := by
  let _ := externalModule k D D M N
  have := externalModule_isScalarTower k D D M N
  let φ : D →+* D ⊗[k] D := (Φ.pairsFst hk).comp (Φ.diagonalLift hk)
  let P := (ModuleCat.restrictScalars.{u} φ).obj (ModuleCat.of (D ⊗[k] D) (M ⊗[k] N))
  let _ : Module k P := (TensorProduct.instModule : Module k (M ⊗[k] N))
  let μ : M ⊗[k] N ≃ₗ[k] P := LinearEquiv.refl k (M ⊗[k] N)
  have hμ : ∀ (r : D) z, r • μ z = μ (φ r • z) := fun _ _ => rfl
  have hφ : ∀ f, φ (Φ.coeff f) = Φ.coeff f ⊗ₜ[k] 1 := fun f => by
    rw [RingHom.comp_apply, diagonalLift_coeff, pairsFst_diagonalFunctions, prodCoeff_tmul,
      map_one]
  have hφop : ∀ i, φ (Φ.op i) = Φ.biOp i := fun i => by
    rw [RingHom.comp_apply, diagonalLift_op]
    rfl
  have : IsScalarTower k D P := IsScalarTower.of_algebraMap_smul fun r p => by
    obtain ⟨z, rfl⟩ := μ.surjective p
    rw [hμ, ← hk, hφ, hk, ← Algebra.TensorProduct.algebraMap_apply, algebraMap_smul, map_smul]
  have hc : ∀ f (a : M) (b : N), Φ.coeff f • μ (a ⊗ₜ b) = μ ((Φ.coeff f • a) ⊗ₜ b) :=
    fun f a b => by rw [hμ, hφ, externalModule_tmul_smul, one_smul]
  have ho : ∀ i (a : M) (b : N), Φ.op i • μ (a ⊗ₜ b) =
      μ ((Φ.op i • a) ⊗ₜ b) + μ (a ⊗ₜ (Φ.op i • b)) := fun i a b => by
    rw [hμ, hφop, biOp, add_smul, externalModule_tmul_smul, externalModule_tmul_smul, one_smul,
      one_smul, map_add]
  let left (w : D ⊗[k] D) (hw : ∀ r, Commute w (φ r)) : P →ₗ[D] P :=
    { toFun := fun p => μ (w • μ.symm p)
      map_add' := fun p q => by rw [map_add, smul_add, map_add]
      map_smul' := fun r p => by
        obtain ⟨z, rfl⟩ := μ.surjective p
        rw [RingHom.id_apply, hμ, μ.symm_apply_apply, μ.symm_apply_apply, hμ, ← mul_smul,
          (hw r).eq, mul_smul] }
  have hcomm : ∀ l r, Commute (prodCoeff hk hk (coordDifference x l)) (φ r) := fun l r => by
    have h := congrArg (Φ.pairsFst hk)
      (Subring.mem_center_iff.1 (Φ.diagonalScalar hk x hx l).2 (Φ.diagonalLift hk r))
    rw [map_mul, map_mul] at h
    exact h.symm
  let T : Fin n → (P →ₗ[D] P) := fun l => left _ (hcomm l)
  let X : Fin n → (P →ₗ[D] P) := fun l => left _ (Φ.commute_one_tmul_op hk l)
  have hT : ∀ l (a : M) (b : N), T l (μ (a ⊗ₜ b)) =
      μ ((Φ.coeff (x l) • a) ⊗ₜ b) - μ (a ⊗ₜ (Φ.coeff (x l) • b)) := fun l a b => by
    change μ (prodCoeff hk hk (coordDifference x l) • μ.symm (μ (a ⊗ₜ b))) = _
    rw [μ.symm_apply_apply, coordDifference, map_sub, prodCoeff_tmul, prodCoeff_tmul, map_one,
      sub_smul, externalModule_tmul_smul, externalModule_tmul_smul, one_smul, one_smul, map_sub]
  have hX : ∀ l (a : M) (b : N), X l (μ (a ⊗ₜ b)) = μ (a ⊗ₜ (Φ.op l • b)) := fun l a b => by
    change μ (((1 : D) ⊗ₜ[k] Φ.op l) • μ.symm (μ (a ⊗ₜ b))) = _
    rw [μ.symm_apply_apply, externalModule_tmul_smul, one_smul]
  have hTT : ∀ a b p, T a (T b p) = T b (T a p) := fun a b p => by
    change μ (prodCoeff hk hk (coordDifference x a) •
        μ.symm (μ (prodCoeff hk hk (coordDifference x b) • μ.symm p))) =
      μ (prodCoeff hk hk (coordDifference x b) •
        μ.symm (μ (prodCoeff hk hk (coordDifference x a) • μ.symm p)))
    rw [μ.symm_apply_apply, μ.symm_apply_apply, ← mul_smul, ← mul_smul, ← map_mul, ← map_mul,
      mul_comm]
  have hTX : ∀ a b p, T a (X b p) = X b (T a p) + if a = b then p else 0 := fun a b p => by
    obtain ⟨z, rfl⟩ := μ.surjective p
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      simp only [hX, hT, map_sub]
      rw [← mul_smul (Φ.op b) (Φ.coeff (x a)) q, Φ.op_coeff, hx, add_smul, mul_smul, tmul_add,
        map_add]
      rcases eq_or_ne a b with rfl | hab
      · rw [if_pos rfl, if_pos rfl, map_one, one_smul, sub_add_eq_sub_sub, sub_add_cancel]
      · rw [if_neg (Ne.symm hab), if_neg hab, map_zero, zero_smul, tmul_zero, map_zero]; abel
    | add u v hu hv => simp only [map_add, hu, hv]; split_ifs <;> abel
  have hlin : ∀ (r : D) (p : P), π (μ.symm (r • p)) = r • π (μ.symm p) := fun r => by
    obtain ⟨s, rfl⟩ := Φ.nf.surjective r
    induction s using MvPolynomial.induction_on with
    | C f =>
      intro p
      obtain ⟨z, rfl⟩ := μ.surjective p
      rw [nf_C]
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => rw [hc, μ.symm_apply_apply, μ.symm_apply_apply, hl]
      | add u v hu hv => simp only [smul_add, map_add, hu, hv]
    | add a b ha hb => exact fun p => by rw [map_add, add_smul, map_add, map_add, ha, hb, add_smul]
    | mul_X q i hq =>
      intro p
      rw [nf_mul_X, mul_smul, mul_smul, hq]
      congr 1
      obtain ⟨z, rfl⟩ := μ.surjective p
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        rw [ho, map_add, μ.symm_apply_apply, μ.symm_apply_apply, μ.symm_apply_apply, map_add, hop]
      | add u v hu hv => simp only [smul_add, map_add, hu, hv]
  have hgrowth : Φ.HasFibreGrowth k g X T :=
    hasFibreGrowth_diagonal (P := P) hk x hg μ hc ho hX hT hM hN
  let π' : P →ₗ[D] Q :=
    { toFun := fun p => π (μ.symm p), map_add' := fun p q => by rw [map_add, map_add],
      map_smul' := hlin }
  refine HasGrowth.hasCharDimLE hk x hx hg (hasGrowth_of_surjective_of_hasFibreGrowth hTT hTX
    hgrowth π' (fun q => (hπ q).imp' μ fun z hz => ?_) fun l p => ?_)
  · change π (μ.symm (μ z)) = q
    rwa [μ.symm_apply_apply]
  · change π (μ.symm (T l p)) = 0
    obtain ⟨z, rfl⟩ := μ.surjective p
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [hT, map_sub, μ.symm_apply_apply, μ.symm_apply_apply, map_sub, hl, hr, sub_self]
    | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv, add_zero]

end SatakePackage.LanglandsSatake

end
