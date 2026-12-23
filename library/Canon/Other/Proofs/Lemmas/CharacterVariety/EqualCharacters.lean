/-
Representations in SL(2) with equal characters.
-/
import Canon.Other.Proofs.Lemmas.CharacterVariety.ConjugationInvariance
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Representations in `SL₂` with equal characters

Two representations of a group in `SL(2, K)` with the same character, `K` algebraically closed
over `ℂ`, agree on every invariant element of the representation algebra. If one of them spans
all matrices, so does the other and they are conjugate; otherwise both have an invariant line,
and an invariant element takes the same value at a triangular representation and at its diagonal.
-/

open Matrix
open scoped MatrixGroups

namespace Canon.CharacterVariety

universe u v

variable {G : Type u} [Group G] {K : Type v} [Field K]

/-- Four entries with `a * d - b * c = 1` form an element of `SL(2, K)`. -/
private lemma exists_coe_eq {a b c d : K} (h : a * d - b * c = 1) :
    ∃ P : SL(2, K), P.1 = !![a, b; c, d] :=
  ⟨⟨!![a, b; c, d], by simpa [Matrix.det_fin_two] using h⟩, rfl⟩

/-- A vector of the plane is a multiple of a non-zero one when their determinant vanishes. -/
lemma exists_eq_smul_of_cross_eq_zero {v u : Fin 2 → K} (hv : v ≠ 0)
    (h : v 0 * u 1 - v 1 * u 0 = 0) : ∃ c : K, u = c • v := by
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => hv (funext fun i => by fin_cases i <;> simp [h0, h1])
    have hu : u 0 = 0 := by simpa [h0, h1] using h
    refine ⟨u 1 / v 1, funext fun i => ?_⟩
    fin_cases i <;> simp [h0, hu, h1]
  · refine ⟨u 0 / v 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h0]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination h

/-- A subspace of the plane that contains a non-zero vector and is preserved by a family of maps
is everything, unless the vector is a common eigenvector. -/
private lemma forall_exists_smul_or_eq_top {ι : Type*} (T : ι → (Fin 2 → K) → (Fin 2 → K))
    {W : Submodule K (Fin 2 → K)} {w : Fin 2 → K} (hw : w ≠ 0) (hwW : w ∈ W)
    (hT : ∀ i, T i w ∈ W) : (∀ i, ∃ c : K, T i w = c • w) ∨ W = ⊤ := by
  by_cases h : ∀ i, w 0 * T i w 1 - w 1 * T i w 0 = 0
  · exact Or.inl fun i => exists_eq_smul_of_cross_eq_zero hw (h i)
  · push Not at h
    obtain ⟨i, hi⟩ := h
    refine Or.inr (eq_top_iff.mpr fun x _ => ?_)
    set u := T i w
    set D := w 0 * u 1 - w 1 * u 0
    have hx : x = ((x 0 * u 1 - x 1 * u 0) / D) • w + ((w 0 * x 1 - w 1 * x 0) / D) • u := by
      funext k
      fin_cases k <;>
        simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
        field_simp <;> simp only [D] <;> ring
    rw [hx]
    exact add_mem (W.smul_mem _ hwW) (W.smul_mem _ (hT i))

/-- A two-by-two matrix of vanishing determinant is an outer product. -/
private lemma exists_eq_vecMulVec {R : Matrix (Fin 2) (Fin 2) K} (hR : R ≠ 0) (hdet : R.det = 0) :
    ∃ w φ : Fin 2 → K, w ≠ 0 ∧ φ ≠ 0 ∧ R = vecMulVec w φ := by
  obtain ⟨i₀, j₀, h⟩ : ∃ i j, R i j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hR (Matrix.ext hcon)
  refine ⟨fun i => R i j₀, fun j => R i₀ j / R i₀ j₀, fun hw => h (congrFun hw i₀),
    fun hφ => one_ne_zero (α := K) ?_, Matrix.ext fun i j => ?_⟩
  · simpa [h] using congrFun hφ j₀
  · rw [Matrix.det_fin_two] at hdet
    rw [vecMulVec_apply, mul_div_assoc', eq_div_iff h]
    fin_cases i <;> fin_cases j <;> fin_cases i₀ <;> fin_cases j₀ <;>
      simp only [Fin.zero_eta, Fin.mk_one] <;>
      first | ring1 | linear_combination hdet | linear_combination -hdet

/-- Burnside's theorem in size two: a representation without invariant line spans all matrices. -/
lemma span_range_eq_top_of_isIrreducible [IsAlgClosed K] [NeZero (2 : K)]
    {ρ : G →* SL(2, K)} (hρ : IsIrreducible ρ) :
    Submodule.span K (Set.range fun g => (ρ g : Matrix (Fin 2) (Fin 2) K)) = ⊤ := by
  set S := Submodule.span K (Set.range fun g => (ρ g : Matrix (Fin 2) (Fin 2) K))
  have hmem : ∀ g, (ρ g : Matrix (Fin 2) (Fin 2) K) ∈ S := fun g => Submodule.subset_span ⟨g, rfl⟩
  have hone : (1 : Matrix (Fin 2) (Fin 2) K) ∈ S := by simpa using hmem 1
  have hmul : ∀ g, ∀ x ∈ S,
      (ρ g : Matrix (Fin 2) (Fin 2) K) * x ∈ S ∧ x * (ρ g : Matrix (Fin 2) (Fin 2) K) ∈ S := by
    intro g x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, rfl⟩ := hx
      exact ⟨by simpa using hmem (g * h), by simpa using hmem (h * g)⟩
    | zero => simp
    | add x y _ _ hx hy =>
      exact ⟨by simpa [mul_add] using add_mem hx.1 hy.1,
        by simpa [add_mul] using add_mem hx.2 hy.2⟩
    | smul c x _ hx =>
      exact ⟨by simpa using S.smul_mem c hx.1, by simpa using S.smul_mem c hx.2⟩
  obtain ⟨g₀, hg₀⟩ : ∃ g, ∀ c : K, (ρ g : Matrix (Fin 2) (Fin 2) K) ≠ c • 1 := by
    by_contra hcon
    push Not at hcon
    refine hρ ⟨Pi.single 0 1, by simp, fun g => ?_⟩
    obtain ⟨c, hc⟩ := hcon g
    exact ⟨c, by rw [hc, Matrix.smul_mulVec, Matrix.one_mulVec]⟩
  set X := (ρ g₀ : Matrix (Fin 2) (Fin 2) K)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self
    ((X 0 0 + X 1 1) * (X 0 0 + X 1 1) - 4 * X.det)
  set l := (X 0 0 + X 1 1 + s) / 2 with hl
  set R := X - l • (1 : Matrix (Fin 2) (Fin 2) K)
  have hR0 : R ≠ 0 := fun h => hg₀ l (sub_eq_zero.mp h)
  have hRdet : R.det = 0 := by
    rw [Matrix.det_fin_two] at hs
    have h2 : l * 2 = X 0 0 + X 1 1 + s := div_mul_cancel₀ _ (NeZero.ne 2)
    have h4 : (4 : K) ≠ 0 := by
      have := mul_ne_zero (NeZero.ne (2 : K)) (NeZero.ne (2 : K))
      norm_num at this ⊢
      exact this
    have : 4 * R.det = 0 := by
      simp only [R, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
      simp only [if_true, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, if_false,
        smul_eq_mul, mul_one, mul_zero, sub_zero]
      linear_combination (2 * l - X 0 0 - X 1 1 + s) * h2 - hs
    exact (mul_eq_zero.mp this).resolve_left h4
  obtain ⟨w, φ, hw, hφ, hfac⟩ := exists_eq_vecMulVec hR0 hRdet
  have hwφ : vecMulVec w φ ∈ S := hfac ▸ sub_mem (hmem g₀) (S.smul_mem l hone)
  let W : Submodule K (Fin 2 → K) :=
    { carrier := {x | vecMulVec x φ ∈ S}
      add_mem' := fun {x y} hx hy => by simpa [add_vecMulVec] using add_mem hx hy
      zero_mem' := by simp
      smul_mem' := fun c x hx => by simpa [smul_vecMulVec] using S.smul_mem c hx }
  have hW : W = ⊤ := by
    refine (forall_exists_smul_or_eq_top
      (fun g x => (ρ g : Matrix (Fin 2) (Fin 2) K) *ᵥ x) hw hwφ fun g => ?_).resolve_left
        fun h => hρ ⟨w, hw, h⟩
    show vecMulVec _ φ ∈ S
    rw [← Matrix.mul_vecMulVec]
    exact (hmul g _ hwφ).1
  let Φ : Submodule K (Fin 2 → K) :=
    { carrier := {ψ | ∀ x, vecMulVec x ψ ∈ S}
      add_mem' := fun {a b} ha hb x => by simpa [vecMulVec_add] using add_mem (ha x) (hb x)
      zero_mem' := fun x => by simp
      smul_mem' := fun c a ha x => by simpa [vecMulVec_smul] using S.smul_mem c (ha x) }
  have hφΦ : φ ∈ Φ := fun x => show x ∈ W from hW ▸ Submodule.mem_top
  have hΦ : Φ = ⊤ := by
    refine (forall_exists_smul_or_eq_top
      (fun g x => x ᵥ* (ρ g : Matrix (Fin 2) (Fin 2) K)) hφ hφΦ fun g => ?_).resolve_left
        fun h => hρ ⟨![-φ 1, φ 0], ?_, fun g => ?_⟩
    · intro x
      rw [← Matrix.vecMulVec_mul]
      exact (hmul g _ (hφΦ x)).2
    · intro h0
      exact hφ (funext fun i => by
        fin_cases i
        · simpa using congrFun h0 1
        · simpa using congrFun h0 0)
    · obtain ⟨c, hc⟩ := h g
      refine exists_eq_smul_of_cross_eq_zero (fun h0 => hφ (funext fun i => ?_)) ?_
      · fin_cases i
        · simpa using congrFun h0 1
        · simpa using congrFun h0 0
      · have hc0 := congrFun hc 0
        have hc1 := congrFun hc 1
        simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at hc0 hc1
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        linear_combination φ 1 * hc0 - φ 0 * hc1
  refine eq_top_iff.mpr fun M _ => ?_
  have hM : M = vecMulVec (fun i => M i 0) (Pi.single 0 1) +
      vecMulVec (fun i => M i 1) (Pi.single 1 1) := by
    refine Matrix.ext fun i j => ?_
    fin_cases j <;> simp [vecMulVec_apply]
  rw [hM]
  exact add_mem ((hΦ ▸ Submodule.mem_top : Pi.single 0 1 ∈ Φ) _)
    ((hΦ ▸ Submodule.mem_top : Pi.single 1 1 ∈ Φ) _)

/-- A representation with full span is conjugate to every representation with the same character
that also has full span; and full span passes to every representation with the same character. -/
lemma exists_conj_eq_of_character_eq [IsAlgClosed K] {ρ ρ' : G →* SL(2, K)}
    (h : ∀ g, (ρ g : Matrix (Fin 2) (Fin 2) K).trace = (ρ' g : Matrix (Fin 2) (Fin 2) K).trace)
    (hρ' : Submodule.span K (Set.range fun g => (ρ' g : Matrix (Fin 2) (Fin 2) K)) = ⊤) :
    ∃ P : SL(2, K), (MulAut.conj P).toMonoidHom.comp ρ = ρ' := by
  set Φ : (G →₀ K) →ₗ[K] Matrix (Fin 2) (Fin 2) K :=
    Finsupp.linearCombination K fun g => (ρ g : Matrix (Fin 2) (Fin 2) K) with hΦdef
  set Φ' : (G →₀ K) →ₗ[K] Matrix (Fin 2) (Fin 2) K :=
    Finsupp.linearCombination K fun g => (ρ' g : Matrix (Fin 2) (Fin 2) K) with hΦ'def
  have hΦ' : Function.Surjective Φ' :=
    LinearMap.range_eq_top.mp (by rw [hΦ'def, Finsupp.range_linearCombination, hρ'])
  have htr : ∀ c k, (Φ c * (ρ k : Matrix (Fin 2) (Fin 2) K)).trace =
      (Φ' c * (ρ' k : Matrix (Fin 2) (Fin 2) K)).trace := by
    intro c k
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [map_add, add_mul, Matrix.trace_add, ha, hb]
    | single g x =>
      have hgk := h (g * k)
      simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul] at hgk
      simp [hΦdef, hΦ'def, Finsupp.linearCombination_single, Matrix.trace_smul, hgk]
  have hker : ∀ c, Φ c = 0 → Φ' c = 0 := by
    intro c hc
    have hall : ∀ M, (Φ' c * M).trace = 0 := by
      intro M
      have hM : M ∈ Submodule.span K (Set.range fun g => (ρ' g : Matrix (Fin 2) (Fin 2) K)) :=
        hρ' ▸ Submodule.mem_top
      induction hM using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        simp [← htr c k, hc]
      | zero => simp
      | add x y _ _ hx hy => simp [mul_add, Matrix.trace_add, hx, hy]
      | smul a x _ hx => simp [Matrix.trace_smul, hx]
    refine Matrix.ext fun i j => ?_
    simpa [Matrix.trace_mul_single] using hall (Matrix.single j i 1)
  obtain ⟨sec, hsec⟩ :=
    Φ.rangeRestrict.exists_rightInverse_of_surjective Φ.range_rangeRestrict
  have hΦsec : ∀ y, Φ (sec y) = y := fun y => congrArg Subtype.val (LinearMap.congr_fun hsec y)
  have hfac : ∀ c, Φ' (sec (Φ.rangeRestrict c)) = Φ' c := by
    intro c
    refine sub_eq_zero.mp ?_
    rw [← map_sub]
    refine hker _ ?_
    rw [map_sub, hΦsec]
    exact sub_self _
  have hψsurj : Function.Surjective (Φ'.comp sec) := fun M => by
    obtain ⟨c, rfl⟩ := hΦ' M
    exact ⟨Φ.rangeRestrict c, hfac c⟩
  have hrange : Φ.range = ⊤ :=
    Submodule.eq_top_of_finrank_eq <| le_antisymm (Submodule.finrank_le _) <| by
      have := LinearMap.finrank_range_le (Φ'.comp sec)
      rwa [LinearMap.range_eq_top.mpr hψsurj, finrank_top] at this
  set ψ : Matrix (Fin 2) (Fin 2) K →ₗ[K] Matrix (Fin 2) (Fin 2) K :=
    (Φ'.comp sec).comp (LinearEquiv.ofTop _ hrange).symm.toLinearMap with hψ
  have hψρ : ∀ g, ψ (ρ g : Matrix (Fin 2) (Fin 2) K) = (ρ' g : Matrix (Fin 2) (Fin 2) K) := by
    intro g
    have hval : (LinearEquiv.ofTop _ hrange).symm (ρ g : Matrix (Fin 2) (Fin 2) K) =
        Φ.rangeRestrict (Finsupp.single g 1) :=
      Subtype.ext (by simp [hΦdef, Finsupp.linearCombination_single])
    simp only [hψ, LinearMap.comp_apply, LinearEquiv.coe_coe, hval, hfac]
    simp [hΦ'def, Finsupp.linearCombination_single]
  have hspan : ∀ M : Matrix (Fin 2) (Fin 2) K,
      M ∈ Submodule.span K (Set.range fun g => (ρ g : Matrix (Fin 2) (Fin 2) K)) := fun M => by
    rw [← Finsupp.range_linearCombination, ← hΦdef, hrange]
    exact Submodule.mem_top
  have hψmul : ∀ x y, ψ (x * y) = ψ x * ψ y := by
    intro x y
    induction hspan x using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      induction hspan y using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨k, rfl⟩ := hy
        simp only [hψρ]
        rw [← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, hψρ, map_mul,
          Matrix.SpecialLinearGroup.coe_mul]
      | zero => simp
      | add a b _ _ ha hb => simp [mul_add, map_add, ha, hb]
      | smul c a _ ha => simp [map_smul, ha]
    | zero => simp
    | add a b _ _ ha hb => simp [add_mul, map_add, ha, hb]
    | smul c a _ ha => simp [map_smul, ha]
  have hψbij : Function.Surjective ψ := hψsurj.comp (LinearEquiv.ofTop _ hrange).symm.surjective
  have hψinj : Function.Injective ψ := LinearMap.injective_iff_surjective.mpr hψbij
  obtain ⟨i₀, c₀, hne⟩ : ∃ i c, ψ (Matrix.single 0 0 1) i c ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) K) = 0 :=
      hψinj ((Matrix.ext hcon).trans (map_zero ψ).symm)
    simpa using congr_fun₂ this 0 0
  set L : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j => ψ (Matrix.single j 0 1) i c₀ with hL
  have hconj : ∀ X, ψ X * L = L * X := by
    intro X
    refine Matrix.ext fun i j => ?_
    have hX : X * Matrix.single j 0 1 =
        X 0 j • Matrix.single 0 0 1 + X 1 j • Matrix.single 1 0 1 := by
      refine Matrix.ext fun k l => ?_
      fin_cases k <;> fin_cases l <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.single_apply]
    have := congr_fun₂ ((hψmul X (Matrix.single j 0 1)).symm.trans (congrArg ψ hX)) i c₀
    simp only [Matrix.mul_apply, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul] at this ⊢
    simp only [hL, Matrix.of_apply, this, Fin.sum_univ_two]
    ring
  have hLdet : L.det ≠ 0 := by
    intro h0
    obtain ⟨w, hw, hLw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hw
    set E : Matrix (Fin 2) (Fin 2) K := Matrix.single 0 k (w k)⁻¹
    have : L *ᵥ (E *ᵥ w) = 0 := by
      rw [Matrix.mulVec_mulVec, ← hconj, ← Matrix.mulVec_mulVec, hLw, Matrix.mulVec_zero]
    have he : E *ᵥ w = Pi.single (0 : Fin 2) 1 := by
      funext i
      fin_cases k <;> fin_cases i <;>
        simp [E, Matrix.mulVec, dotProduct, Matrix.single_apply] <;>
        exact inv_mul_cancel₀ hk
    rw [he, Matrix.mulVec_single_one] at this
    exact hne (congrFun this i₀)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self L.det⁻¹
  have hdet : (s • L).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, pow_two, ← hs, inv_mul_cancel₀ hLdet]
  set P : SL(2, K) := ⟨s • L, hdet⟩
  refine ⟨P, MonoidHom.ext fun g => ?_⟩
  · rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
    refine Subtype.ext ?_
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    simp only [P, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    rw [← hconj, hψρ]

/-- A representation with an invariant line is conjugate to an upper triangular one. -/
lemma exists_conj_upperTriangular {ρ : G →* SL(2, K)} (hρ : IsReducible ρ) :
    ∃ P : SL(2, K), ∀ g, ((MulAut.conj P).toMonoidHom.comp ρ g).1 1 0 = 0 := by
  obtain ⟨v, hv, h⟩ := hρ
  obtain ⟨u, hu⟩ : ∃ u : Fin 2 → K, v 0 * u 1 - v 1 * u 0 = 1 := by
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h1 => hv (funext fun i => by fin_cases i <;> simp [h0, h1])
      exact ⟨![-(v 1)⁻¹, 0], by simp [h0, h1]⟩
    · exact ⟨![0, (v 0)⁻¹], by simp [h0]⟩
  obtain ⟨Q, hQ⟩ := exists_coe_eq (a := v 0) (b := u 0) (c := v 1) (d := u 1)
    (by linear_combination hu)
  refine ⟨Q⁻¹, fun g => ?_⟩
  obtain ⟨c, hc⟩ := h g
  have hc0 := congrFun hc 0
  have hc1 := congrFun hc 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hc0 hc1
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, hQ, Matrix.vecMul,
    dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination v 0 * hc1 - v 1 * hc0

section Diagonal

variable [Algebra ℂ K]

/-- The diagonal representation of a multiplicative character. -/
private noncomputable def diagonalRep (χ : G →* Kˣ) : G →* SL(2, K) where
  toFun g := ⟨!![(χ g : K), 0; 0, ((χ g)⁻¹ : Kˣ)], by simp [Matrix.det_fin_two]⟩
  map_one' := Subtype.ext (by simp [Matrix.one_fin_two])
  map_mul' g k := Subtype.ext (by
    show !![(χ (g * k) : K), 0; 0, ((χ (g * k))⁻¹ : Kˣ)] =
      !![(χ g : K), 0; 0, ((χ g)⁻¹ : Kˣ)] * !![(χ k : K), 0; 0, ((χ k)⁻¹ : Kˣ)]
    simp [mul_comm])

omit [Algebra ℂ K] in
private lemma coe_diagonalRep (χ : G →* Kˣ) (g : G) :
    (diagonalRep (K := K) χ g).1 = !![(χ g : K), 0; 0, ((χ g)⁻¹ : Kˣ)] :=
  rfl

private lemma evalRepresentation_diagonalRep_inv {f : representationRing G}
    (hf : f ∈ characterRing G) (χ : G →* Kˣ) :
    evalRepresentation (diagonalRep χ⁻¹) f = evalRepresentation (diagonalRep χ) f := by
  obtain ⟨W, hW⟩ := exists_coe_eq (K := K) (a := 0) (b := 1) (c := -1) (d := 0) (by ring)
  rw [← evalRepresentation_conj_eq hf W (diagonalRep χ)]
  congr 2
  refine MonoidHom.ext fun g => Subtype.ext ?_
  simp [coe_diagonalRep, MulAut.conj_apply, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, hW]

/-- An invariant element takes the same value at an upper triangular representation and at its
diagonal. -/
private lemma exists_evalRepresentation_eq_diagonalRep [IsAlgClosed K]
    {τ : G →* SL(2, K)} (hτ : ∀ g, (τ g).1 1 0 = 0) :
    ∃ χ : G →* Kˣ, (∀ g, (τ g).1.trace = (χ g : K) + ((χ g)⁻¹ : Kˣ)) ∧
      ∀ f ∈ characterRing G, evalRepresentation τ f = evalRepresentation (diagonalRep χ) f := by
  have hdet : ∀ g, (τ g).1 0 0 * (τ g).1 1 1 = 1 := by
    intro g
    have := (τ g).2
    rw [Matrix.det_fin_two] at this
    simpa [hτ g] using this
  have hmul00 : ∀ g k, (τ (g * k)).1 0 0 = (τ g).1 0 0 * (τ k).1 0 0 := fun g k => by
    simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two, hτ]
  have hmul11 : ∀ g k, (τ (g * k)).1 1 1 = (τ g).1 1 1 * (τ k).1 1 1 := fun g k => by
    simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two, hτ]
  let χ : G →* Kˣ :=
    { toFun := fun g => ⟨(τ g).1 0 0, (τ g).1 1 1, hdet g, by rw [mul_comm]; exact hdet g⟩
      map_one' := Units.ext (by simp)
      map_mul' := fun g k => Units.ext (hmul00 g k) }
  refine ⟨χ, fun g => by rw [Matrix.trace_fin_two]; rfl, fun f hf => ?_⟩
  let τX : G →* SL(2, Polynomial K) :=
    { toFun := fun g => ⟨!![Polynomial.C ((τ g).1 0 0),
          Polynomial.X * Polynomial.C ((τ g).1 0 1); 0, Polynomial.C ((τ g).1 1 1)], by
        simp [Matrix.det_fin_two, ← Polynomial.C_mul, hdet g]⟩
      map_one' := Subtype.ext (by simp [Matrix.one_fin_two])
      map_mul' := fun g k => Subtype.ext (by
        show !![_, _; _, _] = (!![_, _; _, _] : Matrix (Fin 2) (Fin 2) (Polynomial K)) * !![_, _; _,
            _]
        simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul]
        refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hτ]
        ring) }
  have hspec : ∀ t : K, ∀ σ : G →* SL(2, K),
      (∀ g, (σ g).1 = !![(τ g).1 0 0, t * (τ g).1 0 1; 0, (τ g).1 1 1]) →
      (evalRepresentation τX f).eval t = evalRepresentation σ f := by
    intro t σ hσ
    have h := DFunLike.congr_fun
      (comp_evalRepresentation ((Polynomial.aeval t).restrictScalars ℂ) τX) f
    rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval] at h
    rw [h]
    congr 2
    refine MonoidHom.ext fun g => Subtype.ext ?_
    rw [hσ g]
    have hτX : (τX g).1 = !![Polynomial.C ((τ g).1 0 0),
        Polynomial.X * Polynomial.C ((τ g).1 0 1); 0, Polynomial.C ((τ g).1 1 1)] := rfl
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [hτX]
    exact mul_comm _ _
  have hne : ∀ t : K, t ≠ 0 →
      (evalRepresentation τX f).eval t = evalRepresentation τ f := by
    intro t ht
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self t
    have hs0 : s ≠ 0 := fun h => ht (by simp [hs, h])
    obtain ⟨D, hD⟩ := exists_coe_eq (a := s) (b := 0) (c := 0) (d := s⁻¹) (by simp [hs0])
    rw [← evalRepresentation_conj_eq hf D τ]
    refine hspec t _ fun g => Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, hD, Matrix.vecMul,
        dotProduct, Matrix.mul_apply, Fin.sum_univ_two, hτ g, hs] <;> field_simp
  have hpoly : evalRepresentation τX f = Polynomial.C (evalRepresentation τ f) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (((Set.finite_singleton 0).infinite_compl).mono ?_)
    intro t ht
    simpa using hne t ht
  have h0 := hspec 0 (diagonalRep χ) fun g => by
    rw [coe_diagonalRep]
    simp [χ]
  rw [hpoly, Polynomial.eval_C] at h0
  exact h0

/-- Representations with the same character agree on every invariant element of the
representation algebra. -/
theorem evalRepresentation_eq_of_character_eq [IsAlgClosed K] {ρ ρ' : G →* SL(2, K)}
    (h : ∀ g, (ρ g : Matrix (Fin 2) (Fin 2) K).trace = (ρ' g : Matrix (Fin 2) (Fin 2) K).trace)
    {f : representationRing G} (hf : f ∈ characterRing G) :
    evalRepresentation ρ f = evalRepresentation ρ' f := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  by_cases hρ' : IsReducible ρ'
  · by_cases hρ : IsReducible ρ
    · obtain ⟨P, hP⟩ := exists_conj_upperTriangular hρ
      obtain ⟨P', hP'⟩ := exists_conj_upperTriangular hρ'
      obtain ⟨χ, htr, hval⟩ := exists_evalRepresentation_eq_diagonalRep hP
      obtain ⟨χ', htr', hval'⟩ := exists_evalRepresentation_eq_diagonalRep hP'
      rw [← evalRepresentation_conj_eq hf P ρ, ← evalRepresentation_conj_eq hf P' ρ',
        hval f hf, hval' f hf]
      have htrace : ∀ (Q : SL(2, K)) (σ : G →* SL(2, K)) (g : G),
          ((MulAut.conj Q).toMonoidHom.comp σ g).1.trace = (σ g).1.trace := by
        intro Q σ g
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          Matrix.SpecialLinearGroup.coe_mul]
        rw [Matrix.trace_mul_comm, ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
          inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, one_mul]
      have hor : ∀ g, χ' g = χ g ∨ χ' g = χ⁻¹ g := by
        intro g
        have he := (htr g).symm.trans ((htrace P ρ g).trans ((h g).trans
          ((htrace P' ρ' g).symm.trans (htr' g))))
        set a : K := ↑(χ g)
        set b : K := ↑(χ' g)
        have ha : a ≠ 0 := Units.ne_zero _
        have hb : b ≠ 0 := Units.ne_zero _
        rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val] at he
        have : (b - a) * (a * b - 1) = 0 := by
          field_simp at he
          linear_combination -he
        rcases mul_eq_zero.mp this with h1 | h1
        · exact Or.inl (Units.ext (sub_eq_zero.mp h1))
        · refine Or.inr (Units.ext ?_)
          rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
          exact eq_inv_of_mul_eq_one_left (by linear_combination h1)
      have hglobal : χ' = χ ∨ χ' = χ⁻¹ := by
        by_contra hcon
        rw [not_or, MonoidHom.ext_iff, MonoidHom.ext_iff] at hcon
        push Not at hcon
        obtain ⟨⟨x, hx⟩, y, hy⟩ := hcon
        have hx' := (hor x).resolve_left hx
        have hy' := (hor y).resolve_right hy
        rcases hor (x * y) with hxy | hxy
        · rw [map_mul, map_mul, hy', mul_left_inj] at hxy
          exact hx hxy
        · rw [map_mul, map_mul, hx', mul_right_inj] at hxy
          exact hy hxy
      rcases hglobal with rfl | rfl
      · rfl
      · exact (evalRepresentation_diagonalRep_inv hf χ).symm
    · obtain ⟨P, rfl⟩ := exists_conj_eq_of_character_eq (fun g => (h g).symm)
        (span_range_eq_top_of_isIrreducible hρ)
      rw [evalRepresentation_conj_eq hf]
  · obtain ⟨P, rfl⟩ := exists_conj_eq_of_character_eq h
      (span_range_eq_top_of_isIrreducible hρ')
    rw [evalRepresentation_conj_eq hf]

end Diagonal

end Canon.CharacterVariety
