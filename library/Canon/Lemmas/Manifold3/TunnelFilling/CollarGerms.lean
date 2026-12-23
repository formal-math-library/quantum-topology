/-
Germs of embeddings at points of the torus are standardised by moves of the collar.
-/
import Canon.Lemmas.Manifold3.TunnelFilling.CollarMove
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Standardising germs on a collar of the torus

A finite family of points of the torus with germs of charts at them, positively oriented and
carrying the plane and the inner side to the plane and the inner side, is carried by a collar
move to any family of distinct points with the translations as germs.

## Main results

* `Manifold3.TunnelFilling.exists_isCollarMove_points`: a family of distinct points of the torus
  is carried to any other.
* `Manifold3.TunnelFilling.realises_of_det_pos`: every positively oriented germ which preserves
  the plane and the inner side is realised.
* `Manifold3.TunnelFilling.exists_isCollarMove_forall_germ`: the standardisation of a family of
  germs.
-/

open scoped ContDiff Topology Matrix
open Set Filter Function

noncomputable section

namespace Manifold3.TunnelFilling

/-! ### Points -/

/-- Congruence of a difference, in both orders. -/
theorem wrap_sub_ne_zero_comm {p q : E3} (h : wrap (p - q) ≠ 0) : wrap (q - p) ≠ 0 := by
  contrapose! h
  obtain ⟨m, n, h⟩ := wrap_eq_zero_iff.1 h
  refine wrap_eq_zero_iff.2 ⟨-m, -n, ?_⟩
  rw [← neg_sub, h, neg_eq_iff_add_eq_zero, latticeVec_add]
  simp

/-- The points of the plane congruent to none of a finite set. -/
def freePoints (F : Finset E3) : Set E3 := {p | p 2 = 0 ∧ ∀ f ∈ F, wrap (f - p) ≠ 0}

/-- The free points of the plane form a connected set. -/
theorem isPathConnected_freePoints (F : Finset E3) : IsPathConnected (freePoints F) := by
  let j : EuclideanSpace ℝ (Fin 2) → E3 := fun y => WithLp.toLp 2 ![y 0, y 1, 0]
  have hjc : Continuous j := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  let S : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ f ∈ F.filter (fun f => f 2 = 0),
    range fun mn : ℤ × ℤ =>
    WithLp.toLp 2 ![(f - latticeVec mn.1 mn.2) 0, (f - latticeVec mn.1 mn.2) 1]
  have hS : S.Countable :=
    Set.Countable.biUnion (Finset.countable_toSet _) fun f _ => countable_range _
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have h : freePoints F = j '' Sᶜ := by
    ext p
    constructor
    · rintro ⟨hp, hF⟩
      refine ⟨WithLp.toLp 2 ![p 0, p 1], fun hm => ?_, ?_⟩
      · simp only [S, mem_iUnion, mem_range] at hm
        obtain ⟨f, hf, ⟨m, n⟩, hmn⟩ := hm
        rw [Finset.mem_filter] at hf
        refine hF f hf.1 (wrap_eq_zero_iff.2 ⟨m, n, ?_⟩)
        have h0 := congrArg (· 0) hmn
        have h1 := congrArg (· 1) hmn
        simp at h0 h1
        ext i
        fin_cases i <;> simp [hp, hf.2] <;> linarith
      · ext i
        fin_cases i <;> simp [j, hp]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨by simp [j], fun f hf h => hy ?_⟩
      obtain ⟨m, n, hmn⟩ := wrap_eq_zero_iff.1 h
      simp only [S, mem_iUnion, mem_range]
      have hf2 : f 2 = 0 := by simpa [j] using congrArg (· 2) hmn
      refine ⟨f, Finset.mem_filter.2 ⟨hf, hf2⟩, ⟨m, n⟩, ?_⟩
      have h0 := congrArg (· 0) hmn
      have h1 := congrArg (· 1) hmn
      simp [j] at h0 h1
      ext i
      fin_cases i <;> simp <;> linarith
  rw [h]
  exact (hS.isPathConnected_compl_of_one_lt_rank hrank).image hjc

/-- A free point is carried to any other by a collar move which is the identity near the given
points. -/
theorem exists_isCollarMove_point {F : Finset E3} {p p' : E3} (hp : p ∈ freePoints F)
    (hp' : p' ∈ freePoints F) :
    ∃ D, IsCollarMove D ∧ D p = p' ∧ ∀ f ∈ F, ∀ᶠ q in 𝓝 f, D q = q := by
  set R : E3 → E3 → Prop := fun a b =>
    ∃ D, IsCollarMove D ∧ D a = b ∧ ∀ f ∈ F, ∀ᶠ q in 𝓝 f, D q = q
  have symm : ∀ {a b}, R a b → R b a := fun {a b} ⟨D, hD, hab, hF⟩ => by
    obtain ⟨K, hK, l, -⟩ := hD.exists_symm
    refine ⟨K, hK, by rw [← hab, l], fun f hf => ?_⟩
    filter_upwards [hF f hf] with q hq
    conv_lhs => rw [← hq]
    exact l q
  have trans : ∀ {a b c}, R a b → R b c → R a c :=
    fun {a b c} ⟨D, hD, hab, hF⟩ ⟨D', hD', hbc, hF'⟩ =>
    ⟨D' ∘ D, hD'.comp hD, by rw [comp_apply, hab, hbc], fun f hf => by
      filter_upwards [hF f hf, hF' f hf] with q hq hq'
      rw [comp_apply, hq, hq']⟩
  have hopen : ∀ a ∈ freePoints F, ∀ᶠ b in 𝓝[freePoints F] a, R a b := fun a ha => by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [exists_isCollarMove_apply_eq ha.1 ha.2] with b hb hb'
    exact hb hb'.1
  exact (isPathConnected_freePoints F).isConnected.isPreconnected.induction₂ R hopen
    (fun _ _ _ _ _ _ => trans) (fun _ _ _ _ => symm) hp hp'

/-- **A family of distinct points of the torus is carried to any other.** -/
theorem exists_isCollarMove_points {m : ℕ} (Q P : Fin m → E3) (F : Finset E3)
    (hQ : ∀ i, Q i ∈ freePoints F) (hP : ∀ i, P i ∈ freePoints F)
    (hQQ : Pairwise fun i j => wrap (Q i - Q j) ≠ 0)
    (hPP : Pairwise fun i j => wrap (P i - P j) ≠ 0) :
    ∃ D, IsCollarMove D ∧ (∀ i, D (Q i) = P i) ∧ ∀ f ∈ F, ∀ᶠ q in 𝓝 f, D q = q := by
  classical
  induction m generalizing F with
  | zero => exact ⟨id, .id, fun i => i.elim0, fun _ _ => Eventually.of_forall fun _ => rfl⟩
  | succ m ih =>
    set Qs := Finset.univ.image (Q ∘ Fin.castSucc)
    set Ps := Finset.univ.image (P ∘ Fin.castSucc)
    obtain ⟨R, hR⟩ := (isPathConnected_freePoints (F ∪ Qs ∪ Ps)).nonempty
    have hRQ : ∀ i : Fin m, wrap (Q i.castSucc - R) ≠ 0 := fun i =>
      hR.2 _ (by simp [Qs])
    have hRP : ∀ i : Fin m, wrap (P i.castSucc - R) ≠ 0 := fun i =>
      hR.2 _ (by simp [Ps])
    have hRF : R ∈ freePoints F := ⟨hR.1, fun f hf => hR.2 f (by simp [hf])⟩
    obtain ⟨D₁, hD₁, h₁, h₁F⟩ := exists_isCollarMove_point (F := F ∪ Qs) (p := Q (Fin.last m))
      (p' := R) ⟨(hQ _).1, by
        simp only [Finset.mem_union, Qs, Finset.mem_image, Finset.mem_univ, true_and, comp_apply]
        rintro f (hf | ⟨i, rfl⟩)
        · exact (hQ _).2 f hf
        · exact hQQ (Fin.castSucc_ne_last i)⟩
      ⟨hR.1, fun f hf => hR.2 f (Finset.mem_union_left _ hf)⟩
    obtain ⟨D₂, hD₂, h₂, h₂F⟩ := ih (Q ∘ Fin.castSucc) (P ∘ Fin.castSucc) (insert R F)
      (fun i => ⟨(hQ _).1, by
        simp only [Finset.mem_insert, comp_apply]
        rintro f (rfl | hf)
        · exact wrap_sub_ne_zero_comm (hRQ i)
        · exact (hQ _).2 f hf⟩)
      (fun i => ⟨(hP _).1, by
        simp only [Finset.mem_insert, comp_apply]
        rintro f (rfl | hf)
        · exact wrap_sub_ne_zero_comm (hRP i)
        · exact (hP _).2 f hf⟩)
      (fun i j hij => hQQ (fun h => hij (Fin.castSucc_injective _ h)))
      (fun i j hij => hPP (fun h => hij (Fin.castSucc_injective _ h)))
    obtain ⟨D₃, hD₃, h₃, h₃F⟩ := exists_isCollarMove_point (F := F ∪ Ps) (p := R)
      (p' := P (Fin.last m)) ⟨hR.1, fun f hf => hR.2 f (by
        simp only [Finset.mem_union] at hf ⊢
        exact hf.imp_left Or.inl)⟩
      ⟨(hP _).1, by
        simp only [Finset.mem_union, Ps, Finset.mem_image, Finset.mem_univ, true_and, comp_apply]
        rintro f (hf | ⟨i, rfl⟩)
        · exact (hP _).2 f hf
        · exact hPP (Fin.castSucc_ne_last i)⟩
    refine ⟨D₃ ∘ D₂ ∘ D₁, hD₃.comp (hD₂.comp hD₁), fun i => ?_, fun f hf => ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · have h : D₂ R = R := (h₂F R (by simp)).self_of_nhds
        simp [h₁, h, h₃]
      · have h := (h₁F _ (by simp [Qs] : Q i.castSucc ∈ F ∪ Qs)).self_of_nhds
        have h' := h₂ i
        simp only [comp_apply] at h' ⊢
        rw [h, h']
        exact (h₃F _ (by simp [Ps] : P i.castSucc ∈ F ∪ Ps)).self_of_nhds
    · filter_upwards [h₁F f (by simp [hf]), h₂F f (by simp [hf]), h₃F f (by simp [hf])]
        with q q₁ q₂ q₃
      simp only [comp_apply, q₁, q₂, q₃]

/-! ### Linear germs -/

/-- The linear map of a `3 × 3` matrix. -/
abbrev lin : Matrix (Fin 3) (Fin 3) ℝ ≃⋆ₐ[ℝ] (E3 →L[ℝ] E3) :=
  Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)

/-- The third coordinate of the image of a point under a matrix with last row `(0, 0, d)`. -/
theorem lin_apply_two {A : Matrix (Fin 3) (Fin 3) ℝ} (h0 : A 2 0 = 0) (h1 : A 2 1 = 0) (x : E3) :
    lin A x 2 = A 2 2 * x 2 := by
  simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h1]

/-- The matrices realised as germs at a point are closed under products. -/
theorem realises_lin_mul {p : E3} {F : Finset E3} {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : Realises p F (lin A)) (hB : Realises p F (lin B)) : Realises p F (lin (A * B)) := by
  rw [map_mul]
  exact hA.comp hB ((lin B).continuous.tendsto' 0 0 (map_zero _))

/-- The members of a one-parameter group of matrices preserving the plane are realised. -/
theorem realises_lin_of_oneParameter {p : E3} {F : Finset E3} (hp : p 2 = 0)
    (hF : ∀ f ∈ F, wrap (f - p) ≠ 0) {γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hc : Continuous γ)
    (h0 : γ 0 = 1) (hadd : ∀ s t, γ (s + t) = γ s * γ t)
    (hγ : ∀ s, γ s 2 0 = 0 ∧ γ s 2 1 = 0) (s : ℝ) : Realises p F (lin (γ s)) := by
  obtain ⟨c₀, hc₀, hreal⟩ := exists_forall_realises_of_norm_sub_id_lt
  have hlin : Continuous (lin : Matrix (Fin 3) (Fin 3) ℝ → E3 →L[ℝ] E3) :=
    LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).toAlgEquiv.toLinearMap
  have hnear : ∀ᶠ u in 𝓝 (0 : ℝ), ‖lin (γ u) - ContinuousLinearMap.id ℝ E3‖ < c₀ := by
    refine (((hlin.comp hc).sub continuous_const).norm.tendsto' 0 0 ?_).eventually
      (eventually_lt_nhds hc₀)
    simp [h0, ContinuousLinearMap.one_def]
  have hsmall : ∀ᶠ u in 𝓝 (0 : ℝ), Realises p F (lin (γ u)) := by
    filter_upwards [hnear] with u hu
    refine hreal _ univ isOpen_univ trivial (lin (γ u)).contDiff.contDiffOn (map_zero _)
      (fun x _ hx => ?_) ?_ p F hp hF
    · rw [lin_apply_two (hγ u).1 (hγ u).2, hx, mul_zero]
    · rw [(lin (γ u)).fderiv]
      exact hu
  obtain ⟨k, hk⟩ := (((tendsto_const_div_atTop_nhds_zero_nat s).eventually hsmall).and
    (eventually_gt_atTop 0)).exists
  have hpow : ∀ j : ℕ, Realises p F (lin (γ (j * (s / k)))) := by
    intro j
    induction j with
    | zero =>
      refine (Realises.id p F).congr (Eventually.of_forall fun x => ?_)
      simp [h0]
    | succ j hj =>
      rw [Nat.cast_succ, add_mul, one_mul, hadd]
      exact realises_lin_mul hj hk.1
  have h := hpow k
  rwa [mul_div_cancel₀ _ (by exact_mod_cast hk.2.ne')] at h

/-- Shears preserving the plane are realised. -/
theorem realises_lin_transvection {p : E3} {F : Finset E3} (hp : p 2 = 0)
    (hF : ∀ f ∈ F, wrap (f - p) ≠ 0) {i j : Fin 3} (hij : i ≠ j) (hi : i ≠ 2) (s : ℝ) :
    Realises p F (lin (Matrix.transvection i j s)) := by
  refine realises_lin_of_oneParameter hp hF (γ := Matrix.transvection i j) ?_
    (Matrix.transvection_zero i j)
    (fun s t => (Matrix.transvection_mul_transvection_same i j hij s t).symm) (fun s => ?_) s
  · refine continuous_matrix fun a b => ?_
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
    split_ifs <;> fun_prop
  · simp [Matrix.transvection, hi]

/-- Positive scalings of one coordinate are realised. -/
theorem realises_lin_diagonal {p : E3} {F : Finset E3} (hp : p 2 = 0)
    (hF : ∀ f ∈ F, wrap (f - p) ≠ 0) (i : Fin 3) {a : ℝ} (ha : 0 < a) :
    Realises p F (lin (Matrix.diagonal (Function.update 1 i a))) := by
  have h := realises_lin_of_oneParameter hp hF
    (γ := fun s => Matrix.diagonal (Function.update 1 i (Real.exp s))) ?_ ?_ (fun s t => ?_)
    (fun s => ⟨Matrix.diagonal_apply_ne _ (by decide), Matrix.diagonal_apply_ne _ (by decide)⟩)
    (Real.log a)
  · rwa [Real.exp_log ha] at h
  · exact (Continuous.update continuous_const i Real.continuous_exp).matrix_diagonal
  · simp
  · rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    rcases eq_or_ne k i with rfl | hk <;> simp [Real.exp_add, *]

/-- A matrix with last row `(0, 0, d)`, positive `d` and a positive first minor is realised, if
its first entry is positive. -/
theorem realises_lin_of_pos {p : E3} {F : Finset E3} (hp : p 2 = 0)
    (hF : ∀ f ∈ F, wrap (f - p) ≠ 0) {A : Matrix (Fin 3) (Fin 3) ℝ} (h20 : A 2 0 = 0)
    (h21 : A 2 1 = 0) (h22 : 0 < A 2 2) (hdet : 0 < A 0 0 * A 1 1 - A 0 1 * A 1 0)
    (h00 : 0 < A 0 0) : Realises p F (lin A) := by
  set d := A 0 0 * A 1 1 - A 0 1 * A 1 0 with hd
  have key : A = Matrix.transvection 1 0 (A 1 0 / A 0 0) *
      (Matrix.diagonal (Function.update 1 0 (A 0 0)) *
      (Matrix.diagonal (Function.update 1 1 (d / A 0 0)) *
      (Matrix.diagonal (Function.update 1 2 (A 2 2)) *
      (Matrix.transvection 0 2 (A 0 2 / A 0 0) *
      (Matrix.transvection 1 2 ((A 1 2 - A 1 0 * A 0 2 / A 0 0) / (d / A 0 0)) *
      Matrix.transvection 0 1 (A 0 1 / A 0 0)))))) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply,
        Matrix.diagonal, h20, h21] <;>
      field_simp <;> (try simp only [hd]) <;> ring
  rw [key]
  exact realises_lin_mul (realises_lin_transvection hp hF (by decide) (by decide) _)
    (realises_lin_mul (realises_lin_diagonal hp hF 0 h00)
    (realises_lin_mul (realises_lin_diagonal hp hF 1 (div_pos hdet h00))
    (realises_lin_mul (realises_lin_diagonal hp hF 2 h22)
    (realises_lin_mul (realises_lin_transvection hp hF (by decide) (by decide) _)
    (realises_lin_mul (realises_lin_transvection hp hF (by decide) (by decide) _)
      (realises_lin_transvection hp hF (by decide) (by decide) _))))))

/-- **Positively oriented linear maps preserving the plane and its sides are realised.** -/
theorem realises_lin {p : E3} {F : Finset E3} (hp : p 2 = 0)
    (hF : ∀ f ∈ F, wrap (f - p) ≠ 0) {A : Matrix (Fin 3) (Fin 3) ℝ} (h20 : A 2 0 = 0)
    (h21 : A 2 1 = 0) (h22 : 0 < A 2 2) (hdet : 0 < A.det) : Realises p F (lin A) := by
  have hdet' : A.det = A 2 2 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by
    rw [Matrix.det_fin_three, h20, h21]
    ring
  rw [hdet'] at hdet
  have hd : 0 < A 0 0 * A 1 1 - A 0 1 * A 1 0 := pos_of_mul_pos_right hdet h22.le
  have step : ∀ B : Matrix (Fin 3) (Fin 3) ℝ, B 2 0 = 0 → B 2 1 = 0 → 0 < B 2 2 →
      0 < B 0 0 * B 1 1 - B 0 1 * B 1 0 → B 1 0 ≠ 0 → Realises p F (lin B) := by
    intro B b20 b21 b22 bd b10
    set s := (1 - B 0 0) / B 1 0 with hs
    have hB : B = Matrix.transvection 0 1 (-s) * (Matrix.transvection 0 1 s * B) := by
      rw [← mul_assoc, Matrix.transvection_mul_transvection_same _ _ (by decide), neg_add_cancel,
        Matrix.transvection_zero, one_mul]
    rw [hB]
    refine realises_lin_mul (realises_lin_transvection hp hF (by decide) (by decide) _)
      (realises_lin_of_pos hp hF ?_ ?_ ?_ ?_ ?_)
    · simp [b20]
    · simp [b21]
    · simp [b22]
    · simp
      linear_combination bd
    · have : s * B 1 0 = 1 - B 0 0 := div_mul_cancel₀ _ b10
      simp
      linarith
  rcases lt_or_ge 0 (A 0 0) with h00 | h00
  · exact realises_lin_of_pos hp hF h20 h21 h22 hd h00
  rcases ne_or_eq (A 1 0) 0 with h10 | h10
  · exact step A h20 h21 h22 hd h10
  have hA : A = Matrix.transvection 1 0 (-1 : ℝ) * (Matrix.transvection 1 0 (1 : ℝ) * A) := by
    rw [← mul_assoc, Matrix.transvection_mul_transvection_same _ _ (by decide), neg_add_cancel,
      Matrix.transvection_zero, one_mul]
  rw [hA]
  refine realises_lin_mul (realises_lin_transvection hp hF (by decide) (by decide) _)
    (step _ ?_ ?_ ?_ ?_ ?_)
  · simp [h20]
  · simp [h21]
  · simp [h22]
  · simp
    linear_combination hd
  · simp [h10]
    intro h
    rw [h, h10] at hd
    simp at hd

/-! ### Germs -/

/-- **Positively oriented germs preserving the plane and the inner side are realised.** -/
theorem realises_of_det_pos {p : E3} {F : Finset E3} (hp : p 2 = 0)
    (hF : ∀ f ∈ F, wrap (f - p) ≠ 0) {θ : E3 → E3}
    (hθ : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ θ x) (h0 : θ 0 = 0)
    (hplane : ∀ᶠ x in 𝓝 0, x 2 = 0 → θ x 2 = 0)
    (hside : ∀ᶠ x in 𝓝 0, 0 ≤ x 2 → 0 ≤ θ x 2) (hdet : 0 < (fderiv ℝ θ 0).det) :
    Realises p F θ := by
  set L := fderiv ℝ θ 0
  set A : Matrix (Fin 3) (Fin 3) ℝ := (lin).symm L
  have hLA : lin A = L := (lin).apply_symm_apply L
  have hcoord : ∀ i j, A i j = L (EuclideanSpace.single j 1) i := fun i j => by
    rw [← hLA]
    simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  have hlineD : ∀ v : E3,
      HasDerivAt (fun t : ℝ => θ (t • v) 2) (L v 2) 0 := fun v => by
    have h1 : HasFDerivAt θ L ((0 : ℝ) • v) := by
      rw [zero_smul]
      exact (hθ.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h2 := h1.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const v)
    rw [one_smul] at h2
    exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 h2
  have htend : ∀ v : E3, Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := fun v =>
    (continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ v)
  have hzero : ∀ v : E3, v 2 = 0 → L v 2 = 0 := fun v hv => by
    refine (hlineD v).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [(htend v).eventually hplane] with t ht
    exact ht (by simp [hv])
  have h20 : A 2 0 = 0 := by rw [hcoord]; exact hzero _ (by simp)
  have h21 : A 2 1 = 0 := by rw [hcoord]; exact hzero _ (by simp)
  have hdetA : 0 < A.det := by
    rw [← hLA] at hdet
    simpa [ContinuousLinearMap.det, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using hdet
  have h22 : 0 < A 2 2 := by
    refine lt_of_le_of_ne ?_ fun h => ?_
    · rw [hcoord]
      refine ge_of_tendsto (hlineD (EuclideanSpace.single 2 1)).tendsto_slope_zero_right ?_
      filter_upwards [nhdsWithin_le_nhds ((htend _).eventually hside), self_mem_nhdsWithin]
        with t ht (ht0 : 0 < t)
      simp only [zero_add, zero_smul, h0, smul_eq_mul]
      have : 0 ≤ θ (t • EuclideanSpace.single 2 1) 2 := ht (by simp [ht0.le])
      have h0' : (0 : E3) 2 = 0 := rfl
      rw [h0', sub_zero]
      positivity
    · rw [Matrix.det_fin_three, h20, h21, ← h] at hdetA
      simp at hdetA
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hdetA.ne'
  have hinv : ∀ x, lin A (lin A⁻¹ x) = x := fun x => by
    rw [← mul_apply_eq_comp, ← map_mul, Matrix.mul_nonsing_inv A hu, map_one,
      one_apply_eq_self]
  obtain ⟨c₀, hc₀, hreal⟩ := exists_forall_realises_of_norm_sub_id_lt
  obtain ⟨V, hVU, hV, h0V⟩ := mem_nhds_iff.1 (inter_mem hθ hplane)
  have hd1 : fderiv ℝ (lin A⁻¹ ∘ θ) 0 = ContinuousLinearMap.id ℝ E3 := by
    rw [((lin A⁻¹).hasFDerivAt.comp (0 : E3) 
      (hθ.self_of_nhds.differentiableAt (by simp)).hasFDerivAt).fderiv]
    show (lin A⁻¹).comp L = _
    rw [← hLA, ← ContinuousLinearMap.mul_def, ← map_mul, Matrix.nonsing_inv_mul A hu, map_one]
    rfl
  have hθ1 : Realises p F (lin A⁻¹ ∘ θ) := by
    refine hreal _ V hV h0V ((lin A⁻¹).contDiff.comp_contDiffOn fun x hx =>
      (show ContDiffAt ℝ ∞ θ x from (hVU hx).1).contDiffWithinAt)
      (by simp [h0]) (fun x hx hx2 => ?_) (by rw [hd1]; simpa using hc₀) p F hp hF
    have h1 := hinv (θ x)
    have h2 : lin A (lin A⁻¹ (θ x)) 2 = θ x 2 := by rw [h1]
    rw [lin_apply_two h20 h21, (hVU hx).2 hx2, mul_eq_zero] at h2
    exact h2.resolve_left h22.ne'
  refine ((realises_lin hp hF h20 h21 h22 hdetA).comp hθ1 ?_).congr
    (Eventually.of_forall fun x => hinv (θ x))
  exact ((lin A⁻¹).continuous.continuousAt.comp hθ.self_of_nhds.continuousAt).tendsto.trans
    (by simp [h0])

/-- A collar move preserves orientation. -/
theorem IsCollarMove.det_fderiv_pos {D : E3 → E3} (h : IsCollarMove D) (q : E3) :
    0 < (fderiv ℝ D q).det := by
  obtain ⟨K, hK, l, -⟩ := h.exists_inverse
  have hne : ∀ x, (fderiv ℝ D x).det ≠ 0 := fun x h0 => by
    have h1 : fderiv ℝ (K ∘ D) x = ContinuousLinearMap.id ℝ E3 := by
      rw [show K ∘ D = _root_.id from funext l, fderiv_id]
    rw [fderiv_comp x ((hK.differentiable (by simp)) _)
      ((h.contDiff.differentiable (by simp)) _)] at h1
    have h2 := congrArg ContinuousLinearMap.det h1
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      ContinuousLinearMap.coe_id, LinearMap.det_comp, LinearMap.det_id] at h2
    simp only [ContinuousLinearMap.det] at h0
    rw [h0, mul_zero] at h2
    exact zero_ne_one h2
  set q₁ : E3 := EuclideanSpace.single 2 1
  have h1 : fderiv ℝ D q₁ = ContinuousLinearMap.id ℝ E3 := by
    rw [Filter.EventuallyEq.fderiv_eq (f := _root_.id), fderiv_id]
    filter_upwards [(isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).mem_nhds
      (show (1 / 2 : ℝ) < q₁ 2 by simp [q₁]; norm_num)] with x hx
    exact h.eq_self x (le_trans (le_of_lt hx) (le_abs_self _))
  have hc : Continuous fun x => (fderiv ℝ D x).det :=
    ContinuousLinearMap.continuous_det.comp (h.contDiff.continuous_fderiv (by simp))
  by_contra hq
  obtain ⟨x, hx⟩ := intermediate_value_univ q q₁ hc
    (show (0 : ℝ) ∈ Icc (fderiv ℝ D q).det (fderiv ℝ D q₁).det from
      ⟨not_lt.1 hq, by simp [h1, ContinuousLinearMap.det]⟩)
  exact hne x hx

/-- **Standardisation of germs.**  Positively oriented germs at distinct points of the torus,
carrying the plane and the inner side to the plane and the inner side, are carried by a collar
move to translations at any distinct points. -/
theorem exists_isCollarMove_forall_germ {m : ℕ} (ψ : Fin m → E3 → E3) (P : Fin m → E3)
    (hψ : ∀ i, ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ (ψ i) x) (hψ0 : ∀ i, ψ i 0 2 = 0)
    (hplane : ∀ i, ∀ᶠ x in 𝓝 0, x 2 = 0 → ψ i x 2 = 0)
    (hside : ∀ i, ∀ᶠ x in 𝓝 0, 0 ≤ x 2 → 0 ≤ ψ i x 2)
    (hdet : ∀ i, 0 < (fderiv ℝ (ψ i) 0).det)
    (hψψ : Pairwise fun i j => wrap (ψ i 0 - ψ j 0) ≠ 0)
    (hP : ∀ i, P i 2 = 0) (hPP : Pairwise fun i j => wrap (P i - P j) ≠ 0) :
    ∃ D, IsCollarMove D ∧ ∀ i, ∀ᶠ x in 𝓝 0, D (ψ i x) = P i + x := by
  classical
  obtain ⟨E₀, hE₀, hE₀P, -⟩ := exists_isCollarMove_points (fun i => ψ i 0) P ∅
    (fun i => ⟨hψ0 i, by simp⟩) (fun i => ⟨hP i, by simp⟩) hψψ hPP
  set χ : Fin m → E3 → E3 := fun i x => E₀ (ψ i x)
  have hχ0 : ∀ i, χ i 0 = P i := hE₀P
  have hχ : ∀ i, ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ (χ i) x := fun i =>
    (hψ i).mono fun x hx => hE₀.contDiff.contDiffAt.comp x hx
  have hχdet : ∀ i, 0 < (fderiv ℝ (χ i) 0).det := fun i => by
    rw [show χ i = E₀ ∘ ψ i from rfl, 
      fderiv_comp (0 : E3) ((hE₀.contDiff.differentiable (by simp)) _)
      ((hψ i).self_of_nhds.differentiableAt (by simp))]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (hE₀.det_fderiv_pos _) (hdet i)
  have hgerm : ∀ S : Finset (Fin m), ∃ D, IsCollarMove D ∧
      (∀ i ∈ S, ∀ᶠ x in 𝓝 0, D (χ i x) = P i + x) ∧
      ∀ i ∉ S, ∀ᶠ x in 𝓝 0, D (χ i x) = χ i x := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨id, .id, by simp, fun i _ => Eventually.of_forall fun _ => rfl⟩
    | insert a S ha ih =>
      obtain ⟨D, hD, hin, hout⟩ := ih
      set F := (Finset.univ.erase a).image P
      have hF : ∀ f ∈ F, wrap (f - P a) ≠ 0 := by
        simp only [F, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        rintro f ⟨i, hi, rfl⟩
        exact hPP hi
      have hθ : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ (fun x => χ a x - P a) x :=
        (hχ a).mono fun x hx => hx.sub contDiffAt_const
      obtain ⟨E, hE, hEp, hEF⟩ := realises_of_det_pos (hP a) hF hθ (sub_eq_zero.2 (hχ0 a))
        ((hplane a).mono fun x hx h => by simp [(hE₀.eq_zero_iff _).2 (hx h), χ, hP a])
        ((hside a).mono fun x hx h => by simpa [χ, hP a] using (hE₀.nonneg_iff _).2 (hx h))
        (by simpa only [fderiv_sub_const] using hχdet a)
      obtain ⟨K, hK, l, -⟩ := hE.exists_symm
      have hKF : ∀ f ∈ F, ∀ᶠ q in 𝓝 f, K q = q := fun f hf => by
        filter_upwards [hEF f hf] with q hq
        conv_lhs => rw [← hq]
        exact l q
      refine ⟨K ∘ D, hK.comp hD, fun i hi => ?_, fun i hi => ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hiS
        · filter_upwards [hout i ha, hEp] with x hx hx'
          rw [comp_apply, hx]
          have h := l (P i + x)
          rwa [hx', add_sub_cancel] at h
        · have hia : i ≠ a := fun h => ha (h ▸ hiS)
          have ht : Tendsto (fun x : E3 => P i + x) (𝓝 0) (𝓝 (P i)) :=
            (continuous_const.add continuous_id).tendsto' _ _ (add_zero _)
          filter_upwards [hin i hiS, ht.eventually (hKF _ (Finset.mem_image.2
            ⟨i, Finset.mem_erase.2 ⟨hia, Finset.mem_univ _⟩, rfl⟩))] with x hx hx'
          rw [comp_apply, hx, hx']
      · rw [Finset.mem_insert, not_or] at hi
        have ht : Tendsto (χ i) (𝓝 0) (𝓝 (P i)) := hχ0 i ▸ (hχ i).self_of_nhds.continuousAt.tendsto
        filter_upwards [hout i hi.2, ht.eventually (hKF _
          (Finset.mem_image.2 ⟨i, Finset.mem_erase.2 ⟨hi.1, Finset.mem_univ _⟩, rfl⟩))]
          with x hx hx'
        rw [comp_apply, hx, hx']
  obtain ⟨D, hD, hin, -⟩ := hgerm Finset.univ
  exact ⟨D ∘ E₀, hD.comp hE₀, fun i => hin i (Finset.mem_univ i)⟩

end Manifold3.TunnelFilling
