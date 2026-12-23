import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.InvariantForm
import Canon.Other.Proofs.Lemmas.Algebra.Lie.CompleteReducibility
import Canon.Other.Proofs.Lemmas.QuantumGroup.DrinfeldCategory.LieAction
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.BaseChange
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylDenominator

/-!
# Operators on weight representations are determined by the highest weight vectors

In finite type, an endomorphism of a weight representation at parameter one over formal power
series that commutes with every `E i` and `F i` and kills the weight vectors killed by every
`E i` is zero: over the field of fractions its kernel is a submodule of a module of Serre's Lie
algebra, so it has a complement, and the `E i` are nilpotent on it.

## Main results

* `Canon.WeightRepresentation.eq_zero_of_highest`
-/

noncomputable section

open scoped TensorProduct

namespace Canon

attribute [local instance 100] LieRing.ofAssociativeRing

namespace SerreAlgebra

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k] {A : Matrix I I ℤ}

omit [DecidableEq I] in
/-- A homomorphism of rings carries a Serre family to one. -/
theorem IsSerreFamily.map_ringHom {L M : Type*} [Ring L] [Ring M] (f : L →+* M)
    {H E F : I → L} (h : IsSerreFamily A L H E F) :
    IsSerreFamily A M (fun i => f (H i)) (fun i => f (E i)) (fun i => f (F i)) := by
  have hb : ∀ a b, ⁅f a, f b⁆ = f ⁅a, b⁆ := fun a b => by
    simp [LieRing.of_associative_ring_bracket]
  have hit : ∀ (a b : L) (n : ℕ),
      (fun z => ⁅f a, z⁆)^[n] (f b) = f ((fun z => ⁅a, z⁆)^[n] b) := fun a b n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hb]
  exact ⟨fun i j => by rw [hb, h.lie_H_H, map_zero], fun i => by rw [hb, h.lie_E_F_self],
    fun i j hij => by rw [hb, h.lie_E_F_ne i j hij, map_zero],
    fun i j => by rw [hb, h.lie_H_E, map_zsmul], fun i j => by rw [hb, h.lie_H_F, map_neg,
      map_zsmul],
    fun i j => by rw [hb, hit, h.serre_E, map_zero],
    fun i j => by rw [hb, hit, h.serre_F, map_zero]⟩

/-- A subspace stable under a module of Serre's Lie algebra in finite type is the image of an
equivariant projection. -/
theorem exists_equivariant_projection {D : CartanDatum I} {K : Type*} [Field K] [CharZero K]
    (hD : D.IsFiniteType) {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (π : D.lieAlgebra K →ₗ⁅K⁆ Module.End K M) (W : Submodule K M)
    (hW : ∀ x, ∀ v ∈ W, π x v ∈ W) :
    ∃ p : Module.End K M, (∀ x, p * π x = π x * p) ∧ (∀ v, p v ∈ W) ∧ ∀ v ∈ W, p v = v := by
  have := finiteDimensional (k := K) hD
  have := isKilling (k := K) hD
  obtain ⟨C, hWC, hC⟩ := Whitehead.exists_isCompl_invariant π W hW
  refine ⟨W.projection C hWC, fun x => LinearMap.ext fun v => ?_, fun v => ?_, fun v hv => ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1
      (hWC.sup_eq_top ▸ Submodule.mem_top : v ∈ W ⊔ C)
    have h : ∀ a ∈ W, ∀ b ∈ C, W.projection C hWC (a + b) = a := fun a ha b hb => by
      rw [map_add, Submodule.projection_apply_of_mem_left hWC ha,
        Submodule.projection_apply_of_mem_right hWC hb, add_zero]
    simp only [Module.End.mul_apply, map_add (π x), h _ (hW x a ha) _ (hC x b hb), h a ha b hb]
  · exact Submodule.projection_apply_mem _ v
  · exact Submodule.projection_apply_of_mem_left hWC hv

end SerreAlgebra

namespace WeightRepresentation


universe u v w

variable {k : Type u} [Field k] [CharZero k] {I : Type w} {D : CartanDatum I} {X : Type v}
  [AddCommGroup X] {R : RootDatum D X} (V : WeightRepresentation R (1 : (PowerSeries k)ˣ))

omit [CharZero k] in
/-- Long products of the `E i` vanish in finite type. -/
theorem exists_nilpotent_E (hD : D.IsFiniteType) :
    ∃ N : ℕ, ∀ l : List I, l.length = N → (l.map V.E).prod = 0 := by
  classical
  obtain ⟨s, hs⟩ := V.exists_weights
  refine ⟨s.card, fun l hl => V.ext_weight fun μ v hv => ?_⟩
  let wt : List I → I →₀ ℤ := fun l => (l.map fun i => Finsupp.single i (1 : ℤ)).sum
  have hmem : ∀ l : List I, (l.map V.E).prod v ∈ V.weightSpace (μ + R.rootHom (wt l)) := fun l => by
    induction l with
    | nil => simpa [wt] using hv
    | cons i l ih =>
      simp only [wt, List.map_cons, List.prod_cons, List.sum_cons, map_add, R.rootHom_single,
        one_smul, Module.End.mul_apply]
      rw [add_comm (R.root i), ← add_assoc]
      exact V.E_mem i _ _ ih
  have hheight : ∀ l : List I, (wt l).sum (fun _ n => n) = l.length := fun l => by
    induction l with
    | nil => simp [wt]
    | cons i l ih =>
      simp only [wt, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ih,
        Finsupp.sum_single_index rfl]
      push_cast
      ring
  have key : ∀ l : List I, (l.map V.E).prod v ≠ 0 → ∃ T : Finset X, T ⊆ s ∧
      T.card = l.length + 1 ∧ ∀ ν ∈ T, ∃ l' : List I, l'.length ≤ l.length ∧
        ν = μ + R.rootHom (wt l') := fun l => by
    induction l with
    | nil =>
      intro h
      refine ⟨{μ}, Finset.singleton_subset_iff.2 (by_contra fun hc => h ?_), rfl,
        fun ν hν => ⟨[], le_rfl, by simpa [wt] using hν⟩⟩
      have : v = 0 := (Submodule.mem_bot _).1 (hs μ hc ▸ hv)
      simp [this]
    | cons i l ih =>
      intro h
      obtain ⟨T, hT, hc, hν⟩ := ih fun h0 => h (by simp [h0])
      refine ⟨insert (μ + R.rootHom (wt (i :: l))) T,
        Finset.insert_subset (by_contra fun hn => h ?_) hT, ?_, ?_⟩
      · exact (Submodule.mem_bot _).1 (hs _ hn ▸ hmem (i :: l))
      · rw [Finset.card_insert_of_notMem, hc, List.length_cons]
        intro hin
        obtain ⟨l', hl', e⟩ := hν _ hin
        have he : wt (i :: l) = wt l' := SerreAlgebra.eq_of_coroot_eq hD fun j => by
          have := congrArg (R.coroot j) (add_left_cancel e)
          rwa [R.coroot_rootHom, R.coroot_rootHom] at this
        have := congrArg (fun γ : I →₀ ℤ => γ.sum fun _ n => n) he
        simp only [hheight, List.length_cons] at this
        omega
      · intro ν hν'
        rcases Finset.mem_insert.1 hν' with rfl | h'
        · exact ⟨i :: l, le_rfl, rfl⟩
        · obtain ⟨l', hl', e⟩ := hν ν h'
          exact ⟨l', by simp only [List.length_cons]; omega, e⟩
  by_contra h
  obtain ⟨T, hT, hc, -⟩ := key l h
  have := Finset.card_le_card hT
  omega

variable [DecidableEq I]

variable (k) in
/-- The field of fractions of the formal power series. -/
abbrev SeriesFractions : Type u := FractionRing (PowerSeries k)

omit [CharZero k] [DecidableEq I] in
/-- Every vector of the extension to the fractions has a denominator. -/
theorem exists_denominator (x : (SeriesFractions k) ⊗[PowerSeries k] V.space) :
    ∃ (s : PowerSeries k) (y : V.space), s ≠ 0 ∧
      algebraMap (PowerSeries k) (SeriesFractions k) s • x = 1 ⊗ₜ y := by
  induction x with
  | zero => exact ⟨1, 0, one_ne_zero, by simp⟩
  | tmul a v =>
    obtain ⟨⟨r, s⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (PowerSeries k)) a
    refine ⟨s, r • v, nonZeroDivisors.ne_zero s.2, ?_⟩
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm, e, ← TensorProduct.smul_tmul,
      Algebra.smul_def, mul_one]
  | add x x' hx hx' =>
    obtain ⟨s, y, hs, e⟩ := hx
    obtain ⟨s', y', hs', e'⟩ := hx'
    refine ⟨s * s', s' • y + s • y', mul_ne_zero hs hs', ?_⟩
    rw [smul_add, TensorProduct.tmul_add, map_mul, mul_smul, mul_smul, e', smul_comm, e]
    simp [algebraMap_smul, TensorProduct.tmul_smul]

/-- An endomorphism that commutes with every `E i` and `F i` and kills the weight vectors killed
by every `E i` is zero. -/
theorem eq_zero_of_highest (hD : D.IsFiniteType) (φ : Module.End (PowerSeries k) V.space)
    (hE : ∀ i, φ * V.E i = V.E i * φ) (hF : ∀ i, φ * V.F i = V.F i * φ)
    (h : ∀ μ, ∀ v ∈ V.weightSpace μ, (∀ i, V.E i v = 0) → φ v = 0) : φ = 0 := by
  classical
  have : CharZero (SeriesFractions k) :=
    charZero_of_injective_ringHom (f := (algebraMap (PowerSeries k) (SeriesFractions k)).comp
      (PowerSeries.C : k →+* PowerSeries k))
      ((IsFractionRing.injective (PowerSeries k) (SeriesFractions k)).comp PowerSeries.C_injective)
  let β := Module.End.baseChangeHom (PowerSeries k) (SeriesFractions k) V.space
  have hfam := (isSerreFamily V).map_ringHom (M := Module.End (SeriesFractions k)
    ((SeriesFractions k) ⊗[PowerSeries k] V.space))
    β.toRingHom
  let π : D.lieAlgebra (SeriesFractions k) →ₗ⁅SeriesFractions k⁆
      Module.End (SeriesFractions k) ((SeriesFractions k) ⊗[PowerSeries k] V.space) :=
      SerreAlgebra.lift hfam
  have hgen := fun i => SerreAlgebra.lift_gen (k := SeriesFractions k) hfam i
  have hπ : ∀ i, π (SerreAlgebra.genE (SeriesFractions k) (Matrix.of D.a) i) = β (V.E i) :=
    fun i => (hgen i).2.1
  have hβ : ∀ (f : Module.End (PowerSeries k) V.space) (v : V.space), β f (1 ⊗ₜ v) = 1 ⊗ₜ f v :=
    fun f v => LinearMap.baseChange_tmul f 1 v
  let Φ : Module.End (SeriesFractions k) ((SeriesFractions k) ⊗[PowerSeries k] V.space) := β φ
  have hcomm : ∀ x, Φ * π x = π x * Φ := fun x => by
    let S : LieSubalgebra (SeriesFractions k) (D.lieAlgebra (SeriesFractions k)) :=
      { carrier := {y | Φ ∘ₗ π y = π y ∘ₗ Φ}
        add_mem' := fun {a c} ha hc => by
          simp only [Set.mem_ofPred_eq] at ha hc ⊢
          rw [map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hc]
        zero_mem' := by simp
        smul_mem' := fun c a ha => by
          simp only [Set.mem_ofPred_eq] at ha ⊢
          rw [map_smul, LinearMap.comp_smul, LinearMap.smul_comp, ha]
        lie_mem' := fun {a c} ha hc => by
          simp only [Set.mem_ofPred_eq, LieHom.map_lie, LieRing.of_associative_ring_bracket,
            Module.End.mul_eq_comp, LinearMap.comp_sub, LinearMap.sub_comp] at ha hc ⊢
          rw [← LinearMap.comp_assoc (π c) (π a), ← LinearMap.comp_assoc (π a) (π c), ha, hc,
            LinearMap.comp_assoc, LinearMap.comp_assoc, ha, hc]
          simp only [LinearMap.comp_assoc] }
    refine SerreAlgebra.eq_top_of_genE_genF_mem (Matrix.of D.a) S (fun i => ?_) (fun i => ?_) x
    · change Φ ∘ₗ π _ = π _ ∘ₗ Φ
      rw [(hgen i).2.1]
      exact (Commute.map (show Commute φ (V.E i) from hE i) β).eq
    · change Φ ∘ₗ π _ = π _ ∘ₗ Φ
      rw [(hgen i).2.2]
      exact (Commute.map (show Commute φ (V.F i) from hF i) β).eq
  obtain ⟨p, hp, hpW, hpid⟩ := SerreAlgebra.exists_equivariant_projection hD π (LinearMap.ker Φ)
    fun x v hv => by
      rw [LinearMap.mem_ker] at hv ⊢
      rw [← Module.End.mul_apply, hcomm, Module.End.mul_apply, hv, map_zero]
  have hhigh : ∀ x : (SeriesFractions k) ⊗[PowerSeries k] V.space, (∀ i, β (V.E i) x = 0) →
    Φ x = 0 := by
    intro x hx
    obtain ⟨s, y, hs, e⟩ := V.exists_denominator x
    have hy : ∀ i, V.E i y = 0 := fun i => tmul_one_injective (K := SeriesFractions k) (V := V) (by
      have := congrArg (β (V.E i)) e
      rw [map_smul, hx, smul_zero] at this
      rw [hβ] at this
      simpa using this.symm)
    obtain ⟨t, ht⟩ := V.exists_weights
    have hφy : φ y = 0 := by
      have hsum := LinearMap.congr_fun (V.sum_weightProj ht) y
      simp only [LinearMap.sum_apply, Module.End.one_apply] at hsum
      rw [← hsum, map_sum]
      refine Finset.sum_eq_zero fun μ _ => h μ _ (V.weightProj_mem μ y) fun i => ?_
      have hPE : V.E i ∘ₗ V.weightProj μ = V.weightProj (μ + R.root i) ∘ₗ V.E i :=
        V.ext_weight fun ν z hz => by
          rcases eq_or_ne ν μ with rfl | hν
          · simp [V.weightProj_self hz, V.weightProj_self (V.E_mem i ν z hz)]
          · simp [V.weightProj_ne hν hz, V.weightProj_ne (μ := μ + R.root i)
              (fun e => hν (add_right_cancel e)) (V.E_mem i ν z hz)]
      rw [← LinearMap.comp_apply, hPE, LinearMap.comp_apply, hy, map_zero]
    have hs' : algebraMap (PowerSeries k) (SeriesFractions k) s ≠ 0 := by
      simpa using (IsFractionRing.injective (PowerSeries k) (SeriesFractions k)).ne hs
    refine (smul_eq_zero.1 ?_).resolve_left hs'
    rw [← map_smul, e]
    simp [Φ, hβ, hφy]
  have hker : ∀ x, p x = 0 → x = 0 := by
    obtain ⟨N, hN⟩ := V.exists_nilpotent_E hD
    have hstable : ∀ i x, p x = 0 → p (β (V.E i) x) = 0 := fun i x hx => by
      rw [← hπ, ← Module.End.mul_apply, hp, Module.End.mul_apply, hx, map_zero]
    have hclaim : ∀ (n : ℕ) (x), p x = 0 →
        (∀ l : List I, l.length = n → β (l.map V.E).prod x = 0) → x = 0 := fun n => by
      induction n with
      | zero =>
        intro x _ hl
        have h1 := hl [] rfl
        rwa [List.map_nil, List.prod_nil, map_one] at h1
      | succ n ih =>
        intro x hx hl
        refine ih x hx fun l hln => ?_
        have hpy : p (β (l.map V.E).prod x) = 0 := by
          clear hl hln
          induction l with
          | nil => rwa [List.map_nil, List.prod_nil, map_one]
          | cons i l ihl =>
            rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply]
            exact hstable i _ ihl
        have h0 : Φ (β (l.map V.E).prod x) = 0 := hhigh _ fun i => by
          rw [← Module.End.mul_apply, ← map_mul, ← List.prod_cons, ← List.map_cons]
          exact hl (i :: l) (by simp [hln])
        exact (hpid _ h0).symm.trans hpy
    exact fun x hx => hclaim N x hx fun l hl => by rw [hN l hl, map_zero, LinearMap.zero_apply]
  have hΦ : ∀ x, Φ x = 0 := fun x => by
    have h0 := hker (x - p x) (by rw [map_sub, hpid _ (hpW x), sub_self])
    rw [sub_eq_zero] at h0
    rw [h0]
    exact hpW x
  refine LinearMap.ext fun v => tmul_one_injective (K := SeriesFractions k) (V := V) ?_
  simpa [Φ, hβ] using hΦ (1 ⊗ₜ v)

end WeightRepresentation

end Canon
