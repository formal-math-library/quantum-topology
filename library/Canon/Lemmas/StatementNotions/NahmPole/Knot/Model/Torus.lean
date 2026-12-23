/-
The centraliser of the first element of a principal triple.
-/
import Canon.Lemmas.Gauge.NahmPole.Frobenius
import Canon.Lemmas.Analysis.NahmPole.CasimirRegular

/-!
# The torus of a principal triple

The rotation `exp ((π/2) t₁)` of a triple carries `t₀ + i t₁` to `i (t₁ + i t₂)`, so for a principal
triple the element `t₀` has the least centraliser in `𝔤`, and that centraliser is commutative.

## Main results

* `KapustinWitten.exp_mul_mul_exp_neg`: conjugation by an exponential on an eigenvector.
* `KapustinWitten.commute_of_commute_first`: the centraliser of `t₀` is commutative.
-/

open Matrix Module
open scoped Matrix.Norms.Frobenius RealInnerProductSpace

noncomputable section

namespace KapustinWitten

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- An exponential multiplies an eigenvector of the commutator by the exponential. -/
theorem exp_mul_mul_exp_neg {A e : Matrix n n ℂ} {c : ℂ} (h : A * e - e * A = c • e) :
    NormedSpace.exp A * e * NormedSpace.exp (-A) = Complex.exp c • e := by
  have hs : SemiconjBy e (A + c • 1) A := by
    simp only [SemiconjBy, mul_add, mul_smul_comm, mul_one, ← h]; abel
  have he : NormedSpace.exp (c • (1 : Matrix n n ℂ)) = Complex.exp c • 1 := by
    rw [Matrix.smul_one_eq_diagonal, Matrix.exp_diagonal, Matrix.smul_one_eq_diagonal,
      Complex.exp_eq_exp_ℂ]
    congr 1
    funext i
    simp
  have hcomm : Commute A (c • 1) := (Commute.one_right A).smul_right c
  have hx : e * (NormedSpace.exp A * NormedSpace.exp (c • (1 : Matrix n n ℂ))) =
      NormedSpace.exp A * e := by
    rw [← Matrix.exp_add_of_commute A (c • 1) hcomm]
    exact hs.exp_right
  rw [he, mul_smul_comm, mul_one, mul_smul_comm] at hx
  rw [← hx, smul_mul_assoc, mul_assoc, ← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right,
    add_neg_cancel, NormedSpace.exp_zero, mul_one]

/-- The square of a subspace has twice its dimension. -/
theorem finrank_prod_self {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (p : Submodule ℝ V) : finrank ℝ (p.prod p) = 2 * finrank ℝ p := by
  let e : p.prod p ≃ₗ[ℝ] p × p :=
    { toFun := fun z => (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
      invFun := fun z => ⟨(z.1, z.2), z.1.2, z.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_prod, two_mul]

variable {G : Submonoid (Matrix n n ℂ)}

/-- Conjugation by the exponential of an element of the Lie algebra preserves the Lie algebra. -/
theorem exp_conj_mem_lieAlgebra {A X : Matrix n n ℂ} (hA : A ∈ Gauge.lieAlgebra G)
    (hX : X ∈ Gauge.lieAlgebra G) :
    NormedSpace.exp A * X * NormedSpace.exp (-A) ∈ Gauge.lieAlgebra G := fun s => by
  set g := NormedSpace.exp A with hg
  set g' := NormedSpace.exp (-A) with hg'
  have h1 : g' * g = 1 := by
    rw [hg, hg', ← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]
  have h2 : g * g' = 1 := by
    rw [hg, hg', ← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  have hs : SemiconjBy g (s • X) (s • (g * X * g')) := by
    simp only [SemiconjBy, mul_smul_comm, smul_mul_assoc, mul_assoc, h1, mul_one]
  have h3 : g * NormedSpace.exp (s • X) = NormedSpace.exp (s • (g * X * g')) * g := hs.exp_right
  have he : NormedSpace.exp (s • (g * X * g')) = g * NormedSpace.exp (s • X) * g' := by
    rw [h3, mul_assoc _ g g', h2, mul_one]
  erw [he]
  refine mul_mem (mul_mem ?_ (hX s)) ?_
  · have := hA 1; erw [one_smul] at this; exact this
  · have := hA (-1); erw [neg_one_smul] at this; exact this

/-- The rotation by a quarter turn about `t₁` carries `t₂` to `t₀` and `t₀` to `-t₂`. -/
theorem exp_quarter_conj {t : Fin 3 → Matrix n n ℂ} (h0 : t 0 * t 1 - t 1 * t 0 = t 2)
    (h1 : t 1 * t 2 - t 2 * t 1 = t 0) :
    let g := NormedSpace.exp ((Real.pi / 2) • t 1)
    let g' := NormedSpace.exp (-((Real.pi / 2) • t 1))
    g * t 2 * g' = t 0 ∧ g * t 0 * g' = -t 2 ∧ g * t 1 * g' = t 1 := by
  intro g g'
  have key : ∀ s : ℂ, s * s = 1 → g * (t 2 + (s * Complex.I) • t 0) * g' =
      Complex.exp (-(s * Complex.I) * ((Real.pi / 2 : ℝ) : ℂ)) • (t 2 + (s * Complex.I) • t 0) := by
    intro s hs
    refine exp_mul_mul_exp_neg ?_
    have e : ((Real.pi / 2) • t 1) * (t 2 + (s * Complex.I) • t 0) -
        (t 2 + (s * Complex.I) • t 0) * ((Real.pi / 2) • t 1) =
        ((Real.pi / 2 : ℝ) : ℂ) • ((t 1 * t 2 - t 2 * t 1) -
          (s * Complex.I) • (t 0 * t 1 - t 1 * t 0)) := by
      simp only [← Complex.coe_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      module
    have hI : -(s * Complex.I) * (s * Complex.I) = 1 := by
      linear_combination -Complex.I_mul_I * (s * s) + hs
    rw [e, h0, h1]
    linear_combination (norm := module) -((((Real.pi / 2 : ℝ) : ℂ) * hI)) • (t 0)
  have v : Complex.exp (-(1 * Complex.I) * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I ∧
      Complex.exp (-(-1 * Complex.I) * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    constructor <;>
      simp [Complex.ext_iff, Complex.exp_re, Complex.exp_im]
  have kp := key 1 (one_mul 1)
  have km := key (-1) (by norm_num)
  rw [v.1, one_mul] at kp
  rw [v.2] at km
  have ht1 : g * t 1 * g' = t 1 := by
    have := exp_mul_mul_exp_neg (A := (Real.pi / 2) • t 1) (e := t 1) (c := 0)
      (by simp)
    simpa using this
  set a := g * t 2 * g'
  set b := g * t 0 * g'
  have kp' : a + Complex.I • b = -Complex.I • t 2 + t 0 := by
    have : a + Complex.I • b = g * (t 2 + Complex.I • t 0) * g' := by
      simp only [a, b, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    rw [this, kp, smul_add, smul_smul]; simp
  have km' : a - Complex.I • b = Complex.I • t 2 + t 0 := by
    have : a - Complex.I • b = g * (t 2 + (-1 * Complex.I) • t 0) * g' := by
      simp only [a, b, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]; module
    rw [this, km, smul_add, smul_smul]; simp
  refine ⟨?_, ?_, ht1⟩
  · linear_combination (norm := module) (1 / 2 : ℂ) • kp' + (1 / 2 : ℂ) • km'
  · apply smul_right_injective _ Complex.I_ne_zero
    dsimp only
    linear_combination (norm := module) (1 / 2 : ℂ) • kp' - (1 / 2 : ℂ) • km'

/-- **The torus.**  Two elements of the Lie algebra that commute with `t₀` commute, for a
principal triple. -/
theorem commute_of_commute_first (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    {t : Fin 3 → Matrix n n ℂ} (ht : Gauge.IsPrincipalTriple G t) {X Y : Matrix n n ℂ}
    (hX : X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hY : Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) (hX0 : X * t 0 = t 0 * X)
    (hY0 : Y * t 0 = t 0 * Y) : X * Y = Y * X := by
  let _ := Gauge.frobeniusInner n
  set S := Submodule.span ℝ (Gauge.lieAlgebra G)
  have hSm : ∀ {Z}, Z ∈ S ↔ Z ∈ Gauge.lieAlgebra G := Gauge.mem_span_lieAlgebra_iff hG.isClosed
  obtain ⟨hm, ⟨r0, r1, r2⟩, hmin⟩ := ht
  let T : Fin 3 → S := fun a => ⟨t a, Submodule.subset_span (hm a)⟩
  let β : S →ₗ[ℝ] S →ₗ[ℝ] S :=
    { toFun := Gauge.lieAd hG.isClosed
      map_add' := fun A B => LinearMap.ext fun C => Subtype.ext <| by
        simp [add_mul, mul_add]; abel
      map_smul' := fun r A => LinearMap.ext fun C => Subtype.ext <| by simp [smul_sub] }
  have hskew : ∀ A P Q : S, ⟪β A P, Q⟫ = -⟪P, β A Q⟫ := Gauge.lieAd_skew hG
  have hcoe : ∀ A B : S, (β A B : Matrix n n ℂ) = A * B - B * A := fun _ _ => rfl
  have hjac : ∀ A B C : S, β A (β B C) = β (β A B) C + β B (β A C) := fun A B C =>
    Subtype.ext <| by simp only [hcoe, Submodule.coe_add]; noncomm_ring
  -- the shifted triple
  have hb : NahmPole.IsTriple fun a => β (T (a + 1)) :=
    Gauge.isTriple_lieAd hG.isClosed (fun a => hm (a + 1)) ⟨r1, r2, r0⟩
  -- the rotation carries one raising operator to the other
  set g := NormedSpace.exp ((Real.pi / 2) • t 1) with hg
  set g' := NormedSpace.exp (-((Real.pi / 2) • t 1)) with hg'
  have hA : (Real.pi / 2) • t 1 ∈ Gauge.lieAlgebra G := hSm.1 (S.smul_mem _ (T 1).2)
  have hgg : g' * g = 1 ∧ g * g' = 1 := by
    constructor
    · rw [hg, hg', ← Matrix.exp_add_of_commute _ _ (Commute.refl ((Real.pi / 2) • t 1)).neg_left,
        neg_add_cancel, NormedSpace.exp_zero]
    · rw [hg, hg', ← Matrix.exp_add_of_commute _ _ (Commute.refl ((Real.pi / 2) • t 1)).neg_right,
        add_neg_cancel, NormedSpace.exp_zero]
  let rot : S →ₗ[ℝ] S :=
    { toFun := fun Z => ⟨g * Z * g', hSm.2 (exp_conj_mem_lieAlgebra hA (hSm.1 Z.2))⟩
      map_add' := fun A B => Subtype.ext <| by simp [mul_add, add_mul]
      map_smul' := fun r A => Subtype.ext <| by simp }
  have hrot : Function.Injective rot := fun A B h => Subtype.ext <| by
    have := congrArg (fun M : S => g' * (M : Matrix n n ℂ) * g) h
    simp only [rot, LinearMap.coe_mk, AddHom.coe_mk] at this
    simpa [mul_assoc, hgg.1, ← mul_assoc g' g] using this
  obtain ⟨q2, q0, q1⟩ := exp_quarter_conj r0 r1
  have hint : ∀ (a : Fin 3) (Z : S), rot (β (T a) Z) = β (rot (T a)) (rot Z) := fun a Z =>
    Subtype.ext <| by
      simp only [rot, hcoe, LinearMap.coe_mk, AddHom.coe_mk, mul_sub, sub_mul]
      simp only [← mul_assoc]
      simp only [mul_assoc _ g' g, hgg.1, mul_one]
  have e0 : rot (T 0) = -T 2 := Subtype.ext q0
  have e1 : rot (T 1) = T 1 := Subtype.ext q1
  have e2 : rot (T 2) = T 0 := Subtype.ext q2
  set R := NahmPole.raisePair fun a => β (T a)
  set R' := NahmPole.raisePair fun a => β (T (a + 1))
  have hle : finrank ℝ (LinearMap.ker R') ≤ finrank ℝ (LinearMap.ker R) := by
    have hsurj : Function.Surjective (rot.prodMap rot) :=
      LinearMap.injective_iff_surjective.1 (by
        rw [LinearMap.coe_prodMap]; exact hrot.prodMap hrot)
    let f : LinearMap.ker R →ₗ[ℝ] LinearMap.ker R' :=
      ((rot.prodMap rot).domRestrict (LinearMap.ker R)).codRestrict _ fun z => by
        obtain ⟨za, zb⟩ := Prod.ext_iff.1 (LinearMap.mem_ker.1 z.2)
        have h1 := congrArg rot za
        have h2 := congrArg rot zb
        simp [R, NahmPole.raisePair, hint, e0, e1] at h1 h2
        rw [LinearMap.mem_ker]
        simp only [R', NahmPole.raisePair, LinearMap.prod_apply, Function.prod_apply,
          LinearMap.sub_apply, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.domRestrict_apply,
          LinearMap.prodMap_apply, show (0 : Fin 3) + 1 = 1 from rfl,
          show (1 : Fin 3) + 1 = 2 from rfl]
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_zero]; linear_combination (norm := module) h2
        · simp only [Prod.snd_zero]; linear_combination (norm := module) -h1
    refine LinearMap.finrank_le_finrank_of_surjective (f := f) fun w => ?_
    obtain ⟨z, hz⟩ := hsurj w.1
    refine ⟨⟨z, LinearMap.mem_ker.2 ?_⟩, Subtype.ext hz⟩
    have hw := LinearMap.mem_ker.1 w.2
    rw [← hz] at hw
    obtain ⟨wa, wb⟩ := Prod.ext_iff.1 hw
    simp [R', NahmPole.raisePair] at wa wb
    refine Prod.ext (hrot ?_) (hrot ?_) <;> simp [R, NahmPole.raisePair, hint, e0, e1]
    · linear_combination (norm := module) -wb
    · linear_combination (norm := module) wa
  -- centralisers in the complex span
  obtain ⟨e, he⟩ := Gauge.exists_pairEquiv S fun Z hZ =>
    Gauge.conjTranspose_eq_neg_of_mem_lieAlgebra hG.mem_unitaryGroup (hSm.1 hZ)
  have hspan : Submodule.span ℂ (S : Set (Matrix n n ℂ)) =
      Submodule.span ℂ (Gauge.lieAlgebra G) :=
    congrArg (Submodule.span ℂ) (Set.ext fun Z => hSm)
  have hker : ∀ A B : S, finrank ℝ (LinearMap.ker
      ((β A ∘ₗ LinearMap.fst ℝ S S - β B ∘ₗ LinearMap.snd ℝ S S).prod
        (β A ∘ₗ LinearMap.snd ℝ S S + β B ∘ₗ LinearMap.fst ℝ S S))) =
      2 * finrank ℂ (Gauge.complexCentralizer G
        ((A : Matrix n n ℂ) + Complex.I • (B : Matrix n n ℂ))) := by
    intro A B
    set x := (A : Matrix n n ℂ) + Complex.I • (B : Matrix n n ℂ)
    set M := (β A ∘ₗ LinearMap.fst ℝ S S - β B ∘ₗ LinearMap.snd ℝ S S).prod
      (β A ∘ₗ LinearMap.snd ℝ S S + β B ∘ₗ LinearMap.fst ℝ S S)
    have key : ∀ z, (e (M z) : Matrix n n ℂ) = x * e z - e z * x := fun z => by
      simp [he, M, hcoe, x, mul_add, add_mul, smul_sub, smul_smul]
      module
    rw [← finrank_real_of_complex]
    refine LinearEquiv.finrank_eq (LinearEquiv.ofBijective
      ({ toFun := fun z => ⟨e z.1, hspan ▸ (e z.1).2, by
          show (LinearMap.mulLeft ℂ x - LinearMap.mulRight ℂ x) (e z.1 : Matrix n n ℂ) = 0
          simp [← key, LinearMap.mem_ker.1 z.2]⟩
         map_add' := fun z w => Subtype.ext <| by simp
         map_smul' := fun r z => Subtype.ext <| by simp } :
        LinearMap.ker M →ₗ[ℝ] (Gauge.complexCentralizer G x).restrictScalars ℝ) ⟨?_, ?_⟩)
    · exact fun z w h => Subtype.ext (e.injective (Subtype.ext (congrArg Subtype.val h :)))
    · rintro ⟨Z, hZ, hZ'⟩
      rw [← hspan] at hZ
      refine ⟨⟨e.symm ⟨Z, hZ⟩, e.injective (Subtype.ext ?_)⟩, Subtype.ext ?_⟩
      · rw [key, map_zero, e.apply_symm_apply]; simpa using hZ'
      · exact (congrArg Subtype.val (e.apply_symm_apply ⟨Z, hZ⟩) :)
  have hprinc : ∀ W : S, finrank ℝ (LinearMap.ker (β (T 0))) ≤ finrank ℝ (LinearMap.ker (β W)) := by
    intro W
    have h1 : 2 * finrank ℝ (LinearMap.ker (β (T 0))) ≤ finrank ℝ (LinearMap.ker R) :=
      (NahmPole.finrank_ker_le hb).trans hle
    have h2 : finrank ℝ (LinearMap.ker R) =
        2 * finrank ℂ (Gauge.complexCentralizer G (t 0 + Complex.I • t 1)) := hker (T 0) (T 1)
    have h3 := hker W 0
    have h4 := hmin (W : Matrix n n ℂ) (Submodule.subset_span (hSm.1 W.2))
    rw [show (W : Matrix n n ℂ) + Complex.I • ((0 : S) : Matrix n n ℂ) = W by simp] at h3
    have h5 : LinearMap.ker ((β W ∘ₗ LinearMap.fst ℝ S S - β 0 ∘ₗ LinearMap.snd ℝ S S).prod
        (β W ∘ₗ LinearMap.snd ℝ S S + β 0 ∘ₗ LinearMap.fst ℝ S S)) =
        (LinearMap.ker (β W)).prod (LinearMap.ker (β W)) := by
      ext z; simp
    rw [h5, finrank_prod_self] at h3
    omega
  have hc := NahmPole.commutator_eq_zero_of_regular hskew hjac hprinc
    (x := ⟨X, hX⟩) (y := ⟨Y, hY⟩) (Subtype.ext (sub_eq_zero.2 hX0.symm))
    (Subtype.ext (sub_eq_zero.2 hY0.symm))
  exact sub_eq_zero.1 (congrArg Subtype.val hc)

end KapustinWitten

end
