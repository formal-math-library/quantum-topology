/-
Framings that split off the kernel and the cokernel of a linear map, and the orientations of the
determinant line that they give.
-/
import Canon.Lemmas.Supplements.DeterminantLine.Orientations

/-!
# Framings that split off the kernel and the cokernel

The equations of a framing of a linear map `L` separate the kernel, and its vectors span the
cokernel.  So some of them split off the kernel and the cokernel: the equations are the coordinates
on the kernel for a basis `k`, and the vectors represent a basis `c` of the cokernel.  Such a
framing gives the orientation `k₁ ∧ ⋯ ∧ kₚ ⊗ (c₁ ∧ ⋯ ∧ c_q)^*` of the determinant line
`det (ker L) ⊗ (det (coker L))^*`.

## Main results

* `Supplements.DeterminantLine.exists_splits`: framings that split off kernel and cokernel.
* `Supplements.DeterminantLine.Splits.relSign_eq`: their relative signs.
* `Supplements.DeterminantLine.existsUnique_equiv_ray`: **two classes of framings** are the
  orientations of the determinant line.
-/

open SingularInstanton Module
open FloerAnalysis.Orientation (relSign_trans relSign_eq_sign_compMatrix)
open FurtherNotions.OrientationTransport (gen exists_smul_gen_eq gen_eq_smul finrank_eq_of_basis wedge
  wedgeDual wedgeDual_wedge exists_smul_wedge_eq)
open scoped TensorProduct

noncomputable section

namespace Supplements.DeterminantLine

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {D : U → T} {U0 : Submodule ℝ U} {hD : IsLinearMap ℝ fun u : U0 => D u} {T0 : Submodule ℝ T}
  {Q0 : Set (U → ℝ)} {p q : ℕ}

/-- The functions `Q` are on the kernel the coordinates for the basis `k`, and the vectors `ψ`
represent the basis `c` of the cokernel. -/
structure Splits (k : Basis (Fin p) ℝ (kernel hD)) (c : Basis (Fin q) ℝ (T0 ⧸ image hD T0))
    (ψ : Fin q → T) (Q : U → Fin p → ℝ) : Prop where
  apply_eq (i : Fin p) : Q (k i : U0) = Pi.single i 1
  exists_mk_eq (j : Fin q) : ∃ h : ψ j ∈ T0, Submodule.Quotient.mk ⟨ψ j, h⟩ = c j

variable {k k' : Basis (Fin p) ℝ (kernel hD)} {c c' : Basis (Fin q) ℝ (T0 ⧸ image hD T0)}
  {ψ ψ' : Fin q → T} {Q Q' : U → Fin p → ℝ} {N N' : Matrix (Fin p) (Fin q) ℝ}

/-- The equations of a framing are linear on the admitted unknowns, so they agree there with linear
equations. -/
private theorem Splits.exists_isSplit (h : Splits k c ψ Q)
    (hadd : ∀ u ∈ U0, ∀ v ∈ U0, Q (u + v) = Q u + Q v)
    (hsmul : ∀ r : ℝ, ∀ u ∈ U0, Q (r • u) = r • Q u) :
    ∃ (hψ : ∀ j, ψ j ∈ T0) (Q₁ : U →ₗ[ℝ] Fin p → ℝ), (∀ u ∈ U0, Q₁ u = Q u) ∧
      IsSplit k c (fun j => ⟨ψ j, hψ j⟩) Q₁ := by
  choose hψ hc using h.exists_mk_eq
  let Q₂ : U0 →ₗ[ℝ] Fin p → ℝ :=
    { toFun := fun u => Q u
      map_add' := fun u v => hadd u u.2 v v.2
      map_smul' := fun c u => hsmul c u u.2 }
  obtain ⟨Q₁, h₁⟩ := LinearMap.exists_extend Q₂
  have hQ : ∀ u ∈ U0, Q₁ u = Q u := fun u hu => LinearMap.congr_fun h₁ ⟨u, hu⟩
  exact ⟨hψ, Q₁, hQ, hc, fun i => by rw [hQ _ (k i : U0).2, h.apply_eq]⟩

/-- **A border that splits off the kernel and the cokernel** is a framing. -/
theorem Splits.isFraming (h : Splits k c ψ Q) (hQ : ∀ i, (fun u => Q u i) ∈ Q0)
    (hadd : ∀ u ∈ U0, ∀ v ∈ U0, Q (u + v) = Q u + Q v)
    (hsmul : ∀ r : ℝ, ∀ u ∈ U0, Q (r • u) = r • Q u) :
    Border.IsFraming (⟨q, p, ψ, Q, 0⟩ : Border U T) D U0 T0 Q0 := by
  obtain ⟨hψ, Q₁, h₁, hs⟩ := h.exists_isSplit hadd hsmul
  refine (Border.isFraming_mk_iff _ _ _).2 ⟨hψ, hQ, hadd, hsmul, fun f hf y => ?_⟩
  refine (existsUnique_congr fun x => and_congr_right fun hx => ?_).1
    ((isFraming_split hs).2.2.2.2 f hf y)
  have h2 : Border.extend D ψ Q₁ 0 x = Border.extend D ψ Q 0 x := by
    rw [Border.extend, Border.extend, h₁ _ hx]
  exact Eq.congr_left h2

/-- A framing that splits off the kernel and the cokernel has the relative sign one to one with
linear equations and the matrix zero. -/
private theorem Splits.exists_relSign_eq_one (h : Splits k c ψ Q)
    (hf : Border.IsFraming (⟨q, p, ψ, Q, N⟩ : Border U T) D U0 T0 Q0) :
    ∃ (ψ₁ : Fin q → T0) (Q₁ : U →ₗ[ℝ] Fin p → ℝ), IsSplit k c ψ₁ Q₁ ∧
      relSign D U0 T0 Set.univ ⟨q, p, ψ, Q, N⟩ (border ψ₁ Q₁) = 1 := by
  obtain ⟨hψ, Q₁, hQ, hs⟩ := h.exists_isSplit hf.2.2.1 hf.2.2.2.1
  refine ⟨_, Q₁, hs, ?_⟩
  have hu : Border.IsFraming (⟨q, p, ψ, Q, N⟩ : Border U T) D U0 T0 Set.univ :=
    ⟨hf.1, fun _ => trivial, hf.2.2⟩
  rw [relSign_eq_sign_compMatrix hD hu (isFraming_split hs)]
  have hu := (isFraming_split hs).2.2.2.2
  have e1 : ∀ u ∈ U0, D u = 0 → Border.solve D (U0 : Set U) ψ Q₁ 0 (0, Q₁ u) = (u, 0) :=
    fun u hu' h1 => Border.solve_eq (hu 0 T0.zero_mem _) ⟨hu', by
      have e2 : Border.extend D ψ Q₁ 0 (u, 0) = (0, Q₁ u) := by simp [Border.extend, h1]
      exact e2⟩
  have e2 := e1 0 U0.zero_mem hD.map_zero
  have e3 := fun i => e1 _ (k i : U0).2 (LinearMap.mem_ker.1 (k i).2)
  simp only [map_zero, hs.apply_eq] at e2 e3
  have e4 : Border.compMatrix D (U0 : Set U) ψ ψ Q Q₁ N 0 = 1 := by
    ext l i
    rcases i with j | i
    · simp [Border.compMatrix, e2, hQ 0 U0.zero_mem]
    · simp [Border.compMatrix, e3, hQ _ (k i : U0).2]
  rw [e4]
  simp

/-- **The relative sign** of two framings that split off the kernel and the cokernel is that of the
generators of the determinant line. -/
theorem Splits.relSign_eq (h : Splits k c ψ Q) (h' : Splits k' c' ψ' Q')
    (hf : Border.IsFraming (⟨q, p, ψ, Q, N⟩ : Border U T) D U0 T0 Q0)
    (hf' : Border.IsFraming (⟨q, p, ψ', Q', N'⟩ : Border U T) D U0 T0 Q0) :
    relSign D U0 T0 Q0 (⟨q, p, ψ, Q, N⟩ : Border U T) ⟨q, p, ψ', Q', N'⟩ =
      (SignType.sign (k.det k' * c'.det c) : ℤ) := by
  obtain ⟨ψ₁, Q₁, h₁, e₁⟩ := h.exists_relSign_eq_one hf
  obtain ⟨ψ₂, Q₂, h₂, e₂⟩ := h'.exists_relSign_eq_one hf'
  have hu : Border.IsFraming (⟨q, p, ψ, Q, N⟩ : Border U T) D U0 T0 Set.univ :=
    ⟨hf.1, fun _ => trivial, hf.2.2⟩
  have hu' : Border.IsFraming (⟨q, p, ψ', Q', N'⟩ : Border U T) D U0 T0 Set.univ :=
    ⟨hf'.1, fun _ => trivial, hf'.2.2⟩
  have e₃ := (relSign_comm hD).trans e₂
  rw [FarFloer.Taubes.relSign_eq_univ hf hf', ← relSign_trans hD hu (isFraming_split h₁) hu', e₁,
    ← relSign_trans hD (isFraming_split h₁) (isFraming_split h₂) hu', relSign_split h₁ h₂, e₃,
    one_mul, mul_one]

/-- The vectors of a framing span the cokernel, so some of them represent a basis. -/
private theorem exists_vectors {f : Border U T} (hf : f.IsFraming D U0 T0 Q0) :
    ∃ (q : ℕ) (c : Basis (Fin q) ℝ (T0 ⧸ image hD T0)) (s : Fin q → Fin f.m),
      ∀ j, Submodule.Quotient.mk ⟨f.ψ (s j), hf.1 (s j)⟩ = c j := by
  let v : Fin f.m → T0 ⧸ image hD T0 := fun j => Submodule.Quotient.mk ⟨f.ψ j, hf.1 j⟩
  have hv : Submodule.span ℝ (Set.range v) = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨⟨u, x⟩, ⟨hu, hx⟩, -⟩ := hf.2.2.2.2 t t.2 0
    have h1 : D u + ∑ j, x j • f.ψ j = t := congrArg Prod.fst hx
    have h2 : (Submodule.Quotient.mk t : T0 ⧸ image hD T0) = ∑ j, x j • v j := by
      have h3 : ∑ j, x j • v j = Submodule.Quotient.mk (∑ j, x j • ⟨f.ψ j, hf.1 j⟩) :=
        (map_sum (image hD T0).mkQ _ _).symm
      rw [h3, Submodule.Quotient.eq]
      exact ⟨⟨u, hu⟩, by simp [← h1]⟩
    rw [h2]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨κ, a, ha, hs, hl⟩ := exists_linearIndependent' ℝ v
  have := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  let b := Basis.mk hl (hs.trans hv).ge
  refine ⟨_, b.reindex (Fintype.equivFin κ), a ∘ (Fintype.equivFin κ).symm, fun j => ?_⟩
  simp [b, v]

/-- The equations of a framing separate the kernel, so some of them are coordinates. -/
private theorem exists_equations {f : Border U T} (hf : f.IsFraming D U0 T0 Q0) :
    ∃ (p : ℕ) (k : Basis (Fin p) ℝ (kernel hD)) (t : Fin p → Fin f.n),
      ∀ i, f.Q (k i : U0) ∘ t = Pi.single i 1 := by
  have := finite_kernel (hD := hD) hf
  let w : Fin f.n → Dual ℝ (kernel hD) := fun i =>
    { toFun := fun x => f.Q (x : U0) i
      map_add' := fun x y => congrFun (hf.2.2.1 _ (x : U0).2 _ (y : U0).2) i
      map_smul' := fun r x => congrFun (hf.2.2.2.1 r _ (x : U0).2) i }
  have hw : Submodule.span ℝ (Set.range w) = ⊤ := by
    refine Submodule.span_eq_top_of_ne_zero fun x hx => ?_
    by_contra! h
    have hx0 : D ((x : U0) : U) = 0 := LinearMap.mem_ker.1 x.2
    have h0 : D 0 = 0 := hD.map_zero
    have hQ : f.Q ((x : U0) : U) = 0 := funext fun i => h (w i) ⟨i, rfl⟩
    have h1 := (hf.2.2.2.2 0 T0.zero_mem 0).unique (y₁ := (((x : U0) : U), 0)) (y₂ := (0, 0))
      ⟨(x : U0).2, by simp [Border.extend, hx0, hQ]⟩
      ⟨U0.zero_mem, by simp [Border.extend, h0, hf.Q_zero U0.zero_mem]⟩
    exact hx (Subtype.ext (Subtype.ext (congrArg Prod.fst h1)))
  obtain ⟨κ, a, ha, hs, hl⟩ := exists_linearIndependent' ℝ w
  have := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  let b := (Basis.mk hl (hs.trans hw).ge).reindex (Fintype.equivFin κ)
  refine ⟨_, b.dualBasis.map (evalEquiv ℝ (kernel hD)).symm, a ∘ (Fintype.equivFin κ).symm,
    fun i => funext fun j => ?_⟩
  have h1 : b j = w (a ((Fintype.equivFin κ).symm j)) := by simp [b]
  have h2 : b j (b.dualBasis.map (evalEquiv ℝ (kernel hD)).symm i) = if j = i then 1 else 0 := by
    rw [Basis.map_apply, apply_evalEquiv_symm_apply, Basis.dualBasis_apply_self]
  rw [h1] at h2
  exact h2.trans (Pi.single_apply i 1 j).symm

/-- **Some of the equations and vectors of a framing** split off the kernel and the cokernel. -/
theorem exists_splits {f : Border U T} (hf : f.IsFraming D U0 T0 Q0) :
    ∃ (p q : ℕ) (k : Basis (Fin p) ℝ (kernel hD)) (c : Basis (Fin q) ℝ (T0 ⧸ image hD T0))
      (s : Fin q → Fin f.m) (t : Fin p → Fin f.n), Splits k c (f.ψ ∘ s) fun u => f.Q u ∘ t := by
  obtain ⟨q, c, s, hs⟩ := exists_vectors (hD := hD) hf
  obtain ⟨p, k, t, ht⟩ := exists_equations (hD := hD) hf
  exact ⟨p, q, k, c, s, t, ht, fun j => ⟨hf.1 _, hs j⟩⟩

/-- There is one bijection between two sets of two elements with a given value. -/
private theorem existsUnique_equiv {X Y : Type*} (hX : Nat.card X = 2) (hY : Nat.card Y = 2)
    (x : X) (y : Y) : ∃! e : X ≃ Y, e x = y := by
  classical
  have := Nat.finite_of_card_ne_zero (hX.trans_ne two_ne_zero)
  have := Nat.finite_of_card_ne_zero (hY.trans_ne two_ne_zero)
  obtain ⟨e₀⟩ := Finite.card_eq.1 (hX.trans hY.symm)
  refine ⟨e₀.trans (Equiv.swap (e₀ x) y), by simp, fun e he => Equiv.ext fun x' => ?_⟩
  have h1 : (e₀.trans (Equiv.swap (e₀ x) y)) x = y := by simp
  obtain ⟨y', -, h2⟩ := (Nat.card_eq_two_iff' y).1 hY
  rcases eq_or_ne x' x with rfl | h
  · rw [he, h1]
  · have h3 {e : X ≃ Y} (he : e x = y) : e x' = y' :=
      h2 _ fun h3 => h (e.injective (h3.trans he.symm))
    rw [h3 he, h3 h1]

private theorem gen_ne_zero (k : Basis (Fin p) ℝ (kernel hD))
    (c : Basis (Fin q) ℝ (T0 ⧸ image hD T0)) : gen k c ≠ 0 :=
  one_smul ℝ (gen k c) ▸ smul_gen_ne_zero k c one_ne_zero

/-- The determinant line has two orientations. -/
private theorem card_ray (k : Basis (Fin p) ℝ (kernel hD))
    (c : Basis (Fin q) ℝ (T0 ⧸ image hD T0)) : Nat.card (Ray ℝ (Line hD T0)) = 2 := by
  have h := gen_ne_zero k c
  refine (Nat.card_eq_two_iff' (rayOfNeZero ℝ _ h)).2
    ⟨_, (Module.Ray.ne_neg_self _).symm, fun x hx => ?_⟩
  induction x using Module.Ray.ind with | _ v hv
  obtain ⟨t, rfl⟩ := exists_smul_gen_eq k c v
  have ht : t ≠ 0 := fun h => hv (by rw [h, zero_smul])
  rw [Ne, ray_eq_iff, sameRay_smul_left_iff_of_ne h ht, not_lt] at hx
  exact (ray_eq_iff _ _).2 ((sameRay_neg_smul_left_iff_of_ne h ht).2 (hx.lt_of_ne ht))

/-- The classes of framings of relative sign one are the orientations of the determinant line. -/
private theorem existsUnique_equiv_line {Ω : Type*} (hΩ : Nat.card Ω = 2)
    {B : Ω → Set (Border U T)} (hf : ∀ o, ∀ b ∈ B o, b.IsFraming D U0 T0 Q0)
    (hB : ∀ {o o' b b'}, b ∈ B o → b' ∈ B o' → (relSign D U0 T0 Q0 b b' = 1 ↔ o = o'))
    {o₁ : Ω} {k : Basis (Fin p) ℝ (kernel hD)} {c : Basis (Fin q) ℝ (T0 ⧸ image hD T0)}
    {ψ : Fin q → T} {Q : U → Fin p → ℝ} {N : Matrix (Fin p) (Fin q) ℝ} (hs : Splits k c ψ Q)
    (hb : (⟨q, p, ψ, Q, N⟩ : Border U T) ∈ B o₁) :
    ∃! e : Ω ≃ Ray ℝ (Line hD T0), ∀ o (k : Basis (Fin p) ℝ (kernel hD))
      (c : Basis (Fin q) ℝ (T0 ⧸ image hD T0)) ψ Q N, Splits k c ψ Q →
        (⟨q, p, ψ, Q, N⟩ : Border U T) ∈ B o → e o = rayOfNeZero ℝ _ (gen_ne_zero k c) := by
  have hR := card_ray k c
  refine (existsUnique_congr fun e => ⟨fun he o k' c' ψ' Q' N' h' hb' => ?_,
    fun he => he o₁ k c ψ Q N hs hb⟩).1
      (existsUnique_equiv hΩ hR o₁ (rayOfNeZero ℝ _ (gen_ne_zero k c)))
  have h1 := hB hb' hb
  rw [h'.relSign_eq hs (hf _ _ hb') (hf _ _ hb)] at h1
  have h2 : rayOfNeZero ℝ _ (gen_ne_zero k c) = rayOfNeZero ℝ _ (gen_ne_zero k' c') ↔ o = o₁ := by
    have h3 : ∀ s : SignType, (s : ℤ) = 1 ↔ s = 1 := by decide
    have h4 := gen_eq_smul k' k c' c
    rw [← h1, ray_eq_iff, h4, h3, sign_eq_one_iff]
    exact sameRay_smul_left_iff_of_ne (gen_ne_zero k' c') fun h5 =>
      gen_ne_zero k c (by rw [h4, h5, zero_smul])
  by_cases ho : o = o₁
  · rw [ho, he, h2.2 ho]
  · obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (rayOfNeZero ℝ _ (gen_ne_zero k c))).1 hR
    rw [hy (e o) fun h3 => ho (e.injective (h3.trans he.symm)), hy _ fun h3 => ho (h2.1 h3.symm)]

/-- **Two classes of framings of relative sign one** are the orientations of the determinant line
`det (ker L) ⊗ (det (coker L))^*` of a linear map `L`.  There is one bijection to the rays of the
line that takes a class `o` to the ray of `k₁ ∧ ⋯ ∧ kₚ ⊗ (c₁ ∧ ⋯ ∧ c_q)^*` if a framing in `B o`
splits off the kernel and the cokernel for the bases `k` and `c`. -/
theorem existsUnique_equiv_ray {Ω : Type*} (hΩ : Nat.card Ω = 2) {B : Ω → Set (Border U T)}
    {L : U0 →ₗ[ℝ] T0} (hL : ∀ u, (L u : T) = D u) (hf : ∀ o, ∀ b ∈ B o, b.IsFraming D U0 T0 Q0)
    (hB : ∀ {o o' b b'}, b ∈ B o → b' ∈ B o' → (relSign D U0 T0 Q0 b b' = 1 ↔ o = o'))
    (hs : ∃ (o : Ω) (p q : ℕ) (k : Basis (Fin p) ℝ (kernel hD))
      (c : Basis (Fin q) ℝ (T0 ⧸ image hD T0)) (ψ : Fin q → T) (Q : U → Fin p → ℝ)
      (N : Matrix (Fin p) (Fin q) ℝ), Splits k c ψ Q ∧ (⟨q, p, ψ, Q, N⟩ : Border U T) ∈ B o) :
    ∃! e : Ω ≃ Ray ℝ (detLine ℝ L.ker ⊗[ℝ] Dual ℝ (detLine ℝ (T0 ⧸ L.range))),
      ∀ o (k : Basis (Fin (finrank ℝ L.ker)) ℝ L.ker)
        (c : Basis (Fin (finrank ℝ (T0 ⧸ L.range))) ℝ (T0 ⧸ L.range)) ψ Q N,
        (⟨_, _, ψ, Q, N⟩ : Border U T) ∈ B o → (∀ i, Q (k i : U0) = Pi.single i 1) →
        (∀ j, ∃ h, Submodule.Quotient.mk ⟨ψ j, h⟩ = c j) →
        ∀ (x : detLine ℝ L.ker) (φ : Dual ℝ (detLine ℝ (T0 ⧸ L.range))),
          x = exteriorPower.ιMulti ℝ _ k → φ (exteriorPower.ιMulti ℝ _ c) = 1 →
            ∃ h, e o = rayOfNeZero ℝ (x ⊗ₜ φ) h := by
  have h1 : kernel hD = L.ker := by
    ext u
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← Subtype.coe_inj, hL]
    rfl
  have h2 : image hD T0 = L.range := by
    ext t
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, Subtype.ext ((hL u).trans hu)⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, (hL u).symm⟩
  rw [← h1, ← h2]
  obtain ⟨o, p, q, k, c, ψ, Q, N, hs, hb⟩ := hs
  obtain rfl := finrank_eq_of_basis k
  obtain rfl := finrank_eq_of_basis c
  have h3 (k : Basis (Fin (finrank ℝ (kernel hD))) ℝ (kernel hD)) :
      wedge k = exteriorPower.ιMulti ℝ _ k := rfl
  have h4 (c : Basis (Fin (finrank ℝ (T0 ⧸ image hD T0))) ℝ (T0 ⧸ image hD T0))
      (φ : Dual ℝ (detLine ℝ (T0 ⧸ image hD T0))) (h : φ (exteriorPower.ιMulti ℝ _ c) = 1) :
      φ = wedgeDual c := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨r, rfl⟩ := exists_smul_wedge_eq c y
    rw [map_smul, map_smul, wedgeDual_wedge, Basis.det_self]
    exact congrArg (r • ·) h
  refine (existsUnique_congr fun e => ⟨fun he o k c ψ Q N hb hk hc x φ hx hφ => ?_,
    fun he o k c ψ Q N h hb => ?_⟩).1 (existsUnique_equiv_line hΩ hf hB hs hb)
  · obtain rfl := hx
    obtain rfl := h4 c φ hφ
    exact ⟨_, he o k c ψ Q N ⟨hk, hc⟩ hb⟩
  · exact (he o k c ψ Q N hb h.1 h.2 (wedge k) (wedgeDual c) rfl
      ((wedgeDual_wedge c c).trans c.det_self)).2

end Supplements.DeterminantLine
