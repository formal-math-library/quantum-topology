import Canon.Lemmas.MainEquivalence.PrincipalSteps.JetFrames
import Canon.Lemmas.MainEquivalence.Reduced.Evaluation

/-!
# Values of rows near a point

A section of a torsor on a curve near a point turns the rows of an associated bundle into tuples of
functions. All tuples occur, and rows whose values are multiples of powers of the coordinate are
multiples of these powers.

## Main results

* `HopfAlgebra.AffineTorsor.mem_smul_of_comp_eq_zero`: rows that vanish at a point.
* `ClassicalLanglands.BunG.TwoChartTorsor.JetFrame.exists_row`
* `ClassicalLanglands.BunG.TwoChartTorsor.JetFrame.exists_row_of_dvd`
-/

noncomputable section

universe u

open TensorProduct HopfAlgebra
open ClassicalLanglands.Picard (TwoChartCurve)

namespace HopfAlgebra.AffineTorsor

variable {k H B S : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing S] [Algebra k S] {n : ℕ} {c : Fin n → Fin n → H} (P : AffineTorsor k H B)

/-- The entries of a row can be multiplied by functions that agree on the blocks. -/
theorem smul_mem_rows {b : Fin n → B} (hb : ∀ i j, b i ≠ b j → c i j = 0) {q : Fin n → P.A}
    (hq : q ∈ P.rows c) : (fun j ↦ b j • q j) ∈ P.rows c := by
  refine (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦ ?_
  have h := (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 hq j
  refine ((P.isAlgebraCoaction.relAlgHom P.isTorsor.isInvariantOver).toLinearMap.map_smul
    (b j) (q j)).trans ?_
  refine (congrArg (b j • ·) h).trans ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hij : b i = b j
  · rw [← hij, TensorProduct.smul_tmul']
  · rw [hb i j hij, tmul_zero, tmul_zero, smul_zero]

variable {P}

/-- A row that vanishes at a point is a combination of rows whose coefficients vanish there. -/
theorem mem_smul_of_comp_eq_zero {y : P.A →ₐ[k] S}
    (hy : Function.Surjective (y.toRingHom.comp (algebraMap B P.A)))
    (hc : FDComod.IsComatrix (k := k) c) {r : P.rows c} (hr : ∀ j, y ((r : Fin n → P.A) j) = 0) :
    r ∈ RingHom.ker (y.toRingHom.comp (algebraMap B P.A)) • (⊤ : Submodule B (P.rows c)) := by
  let _ : Algebra P.A S := y.toRingHom.toAlgebra
  let _ : Algebra B S := (y.toRingHom.comp (algebraMap B P.A)).toAlgebra
  have : IsScalarTower B P.A S := .of_algebraMap_eq fun _ ↦ rfl
  let e : S ⊗[B] P.rows c ≃ₗ[S] Fin n → S :=
    (AlgebraTensorModule.cancelBaseChange B P.A S S (P.rows c)).symm ≪≫ₗ
      AlgebraTensorModule.congr (.refl S S) (.ofBijective _ (P.isTorsor.bijective_rowsMap hc)) ≪≫ₗ
        TensorProduct.piScalarRight P.A S S (Fin n)
  have he : e (1 ⊗ₜ r) = 0 := by
    ext j
    simp only [e, LinearEquiv.trans_apply, AlgebraTensorModule.cancelBaseChange_symm_tmul,
      AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply, piScalarRight_apply,
      piScalarRightHom_tmul, Pi.zero_apply]
    refine (congrArg (fun v : Fin n → P.A ↦ v j • (1 : S)) (P.isTorsor.rowsMap_tmul 1 r)).trans ?_
    rw [one_smul, Algebra.smul_def, mul_one]
    exact hr j
  let f := Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId B S) hy
  rw [← LinearMap.ker_tensorProductMk, LinearMap.mem_ker]
  refine (f.toLinearEquiv.rTensor (P.rows c)).injective (.trans ?_ (map_zero _).symm)
  refine .trans ?_ (e.injective (he.trans (map_zero e).symm))
  exact congrArg (· ⊗ₜ r) (map_one f)

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG.TwoChartTorsor.JetFrame

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {C : TwoChartCurve k} {T : TwoChartTorsor H C R} {e n : ℕ} {c : Fin n → Fin n → H}
  (f : T.JetFrame e)

/-- Every function near the point extends. -/
theorem surjective :
    Function.Surjective (f.eval.toRingHom.comp (algebraMap (R ⊗[k] C.A₁) T.P₁)) :=
  fun x ↦ (LinearMap.lTensor_surjective R (g := (Ideal.Quotient.mkₐ k _).toLinearMap)
    (Ideal.Quotient.mkₐ_surjective k _) x).imp fun b hb ↦ (f.eval_algebraMap b).trans hb

/-- The functions that vanish near the point. -/
theorem ker_eq : RingHom.ker (f.eval.toRingHom.comp (algebraMap (R ⊗[k] C.A₁) T.P₁)) =
    Ideal.span {(1 ⊗ₜ C.s) ^ e} := by
  have h := Algebra.TensorProduct.lTensor_ker (A := R)
    (Ideal.Quotient.mkₐ k (Ideal.span {C.s ^ e})) (Ideal.Quotient.mkₐ_surjective k _)
  rw [show RingHom.ker (Ideal.Quotient.mkₐ k (Ideal.span {C.s ^ e})) = Ideal.span {C.s ^ e} from
    Ideal.Quotient.mkₐ_ker k _, Ideal.map_span, Set.image_singleton, map_pow] at h
  exact (Ideal.ext fun b ↦ Eq.congr_left (f.eval_algebraMap b)).trans h

variable (hc : FDComod.IsComatrix (k := k) c)

include hc

/-- Every tuple of functions near the point consists of the values of a row. -/
theorem exists_row (x : Fin n → R ⊗[k] C.Jets e) :
    ∃ q : T.P₁.rows c, ∀ j, f.eval ((q : Fin n → T.P₁) j) = x j := by
  have hx := T.P₁.span_range_comp_rows f.eval hc ▸ Submodule.mem_top (x := x)
  induction hx using Submodule.span_induction with
  | zero => exact ⟨0, fun j ↦ map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨q, hq⟩ := hx
    obtain ⟨r, hr⟩ := hy
    exact ⟨q + r, fun j ↦ (map_add _ _ _).trans (congrArg₂ _ (hq j) (hr j))⟩
  | mem x hx => exact ⟨hx.choose, congrFun hx.choose_spec⟩
  | smul a x _ hx =>
    obtain ⟨q, hq⟩ := hx
    obtain ⟨b, rfl⟩ := f.surjective a
    refine ⟨b • q, fun j ↦ ?_⟩
    rw [SetLike.val_smul, Pi.smul_apply, Algebra.smul_def, map_mul, hq]
    rfl

/-- Rows whose values are multiples of powers of the coordinate. -/
theorem exists_row_of_dvd {d : Fin n → ℕ} (hd : ∀ i, d i ≤ e) (hdc : ∀ i j, d i ≠ d j → c i j = 0)
    {q : T.P₁.rows c} (hq : ∀ j, (1 : R) ⊗ₜ[k] Ideal.Quotient.mk (Ideal.span {C.s ^ e})
      (C.s ^ d j) ∣ f.eval ((q : Fin n → T.P₁) j)) :
    ∃ r : T.P₁.rows c, ∀ j, (q : Fin n → T.P₁) j =
      ((1 : R) ⊗ₜ[k] C.s) ^ d j • (r : Fin n → T.P₁) j := by
  let s : R ⊗[k] C.A₁ := 1 ⊗ₜ C.s
  have hs (d' : ℕ → ℕ) (i j) (hij : s ^ d' (d i) ≠ s ^ d' (d j)) : c i j = 0 :=
    hdc i j fun h ↦ hij (by rw [h])
  choose x hx using hq
  obtain ⟨r, hr⟩ := f.exists_row hc x
  let r₁ : T.P₁.rows c := ⟨_, T.P₁.smul_mem_rows (hs id) r.2⟩
  have h := AffineTorsor.mem_smul_of_comp_eq_zero f.surjective hc (r := q - r₁) fun j ↦ by
    change f.eval ((q : Fin n → T.P₁) j - s ^ d j • (r : Fin n → T.P₁) j) = 0
    rw [map_sub, hx, Algebra.smul_def, map_mul, hr, f.eval_algebraMap, map_pow, sub_eq_zero]
    simp [s]
  rw [f.ker_eq, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at h
  obtain ⟨r', -, hr'⟩ := h
  refine ⟨r + ⟨_, T.P₁.smul_mem_rows (hs fun d ↦ e - d) r'.2⟩, fun j ↦ ?_⟩
  have h1 := congrFun (congrArg Subtype.val (sub_eq_iff_eq_add'.1 hr'.symm)) j
  rw [h1]
  change s ^ d j • (r : Fin n → T.P₁) j + s ^ e • (r' : Fin n → T.P₁) j =
    s ^ d j • ((r : Fin n → T.P₁) j + s ^ (e - d j) • (r' : Fin n → T.P₁) j)
  rw [smul_add, smul_smul, ← pow_add, Nat.add_sub_cancel' (hd j)]

end ClassicalLanglands.BunG.TwoChartTorsor.JetFrame

end
