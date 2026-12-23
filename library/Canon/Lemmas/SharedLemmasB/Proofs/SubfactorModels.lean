import Canon.Bridge.Proofs.Subfactor.FiniteDepth.Classification

/-!
# Inclusions of II₁ factors and their space-free models

A space-free model of an inclusion `N ≤ M` of von Neumann algebras is a subfactor `P` of a II₁
factor `M'` and a star-isomorphism `θ` of `M'` onto `M` that carries `P` onto `N` and the trace of
`M'` to that of `M`. The inclusion and its model have the same relative commutant, two inclusions
are conjugate exactly when their models are, an inclusion of finite index is extremal exactly when
its model is, and a tracial standard λ-lattice is a standard invariant of the inclusion exactly
when it is one of the model.

## Main results

* `SharedLemmasB.SubfactorModels.mem_relativeCommutant_iff`
* `SharedLemmasB.SubfactorModels.areConjugate_iff`
* `SharedLemmasB.SubfactorModels.isExtremal_iff`
* `SharedLemmasB.SubfactorModels.isStandardInvariant_iff`
-/

namespace SharedLemmasB.SubfactorModels

open Canon.FiniteVonNeumannAlgebra (tr)
open Subfactor (IsJonesTower relativeCommutant)

universe u v w

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {M' : Type v} [CStarAlgebra M'] [Canon.FiniteVonNeumannAlgebra M']
  [Canon.IIOneFactor M'] {P : Canon.Subfactor M'}

/-! ### The relative commutant and conjugacy -/

/-- The isomorphism of a model carries the relative commutant of the subfactor onto that of the
inclusion. -/
theorem mem_relativeCommutant_iff (hle : N ≤ M) (θ : M' ≃⋆ₐ[ℂ] M.toStarSubalgebra)
    (hP : ∀ x, (θ x : H →L[ℂ] H) ∈ N ↔ x ∈ P) (x : M') :
    x ∈ P.relativeCommutant ↔
      (θ x : H →L[ℂ] H) ∈ relativeCommutant N.toStarSubalgebra M.toStarSubalgebra := by
  rw [Subfactor.Tower.mem_relativeCommutant_iff, Canon.Subfactor.relativeCommutant,
    StarSubalgebra.mem_centralizer_iff]
  refine ⟨fun h => ⟨(θ x).2, fun s hs => ?_⟩, fun h a ha => ?_⟩
  · have h1 := (h (θ.symm ⟨s, hle hs⟩) ((hP _).1 (by rwa [θ.apply_symm_apply]))).1
    simpa using congrArg (fun y => (θ y : H →L[ℂ] H)) h1
  · have key : ∀ a ∈ P, a * x = x * a := fun a ha =>
      EquivLike.injective θ (Subtype.ext (by simpa using h.2 _ ((hP a).2 ha)))
    exact ⟨key a ha, key _ (star_mem ha)⟩

/-- Two inclusions are conjugate exactly when their models are. -/
theorem areConjugate_iff {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {R Q : VonNeumannAlgebra K} {Q' : Type*} [CStarAlgebra Q']
    [Canon.FiniteVonNeumannAlgebra Q'] [Canon.IIOneFactor Q'] {S : Canon.Subfactor Q'}
    (θ : M' ≃⋆ₐ[ℂ] M.toStarSubalgebra) (hP : ∀ x, (θ x : H →L[ℂ] H) ∈ N ↔ x ∈ P)
    (η : Q' ≃⋆ₐ[ℂ] Q.toStarSubalgebra) (hS : ∀ x, (η x : K →L[ℂ] K) ∈ R ↔ x ∈ S) :
    P.AreConjugate S ↔ Subfactor.AreConjugate N M R Q := by
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨(θ.symm.trans α).trans η, fun x => ?_⟩
    rw [StarAlgEquiv.trans_apply, StarAlgEquiv.trans_apply, hS, ← SetLike.mem_coe, ← hα,
      (EquivLike.injective α).mem_set_image, SetLike.mem_coe, ← hP, θ.apply_symm_apply]
  · rintro ⟨α, hα⟩
    refine ⟨(θ.trans α).trans η.symm, Set.ext fun y => ⟨?_, fun hy => ?_⟩⟩
    · rintro ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, ← hS, StarAlgEquiv.trans_apply, η.apply_symm_apply,
        StarAlgEquiv.trans_apply, hα, hP]
      exact hx
    · refine ⟨θ.symm (α.symm (η y)), ?_, by simp⟩
      rw [SetLike.mem_coe, ← hP, θ.apply_symm_apply, ← hα, α.apply_symm_apply, hS]
      exact hy

/-! ### Extremality -/

/-- The conditional expectation of a model is the trace-preserving one of the inclusion. -/
theorem coe_condExp (hle : N ≤ M) {τ : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ)
    (θ : M' ≃⋆ₐ[ℂ] M.toStarSubalgebra) (hθ : ∀ x, tr x = τ (θ x))
    (hP : ∀ x, (θ x : H →L[ℂ] H) ∈ N ↔ x ∈ P) (y : M') :
    (θ (P.condExp y : M') : H →L[ℂ] H) = VonNeumannAlgebra.traceExpectation N τ (θ y) := by
  refine (hτ.traceExpectation_eq hle (θ y).2 ((hP _).2 (P.condExp y).2) fun a ha => ?_).symm
  have h := P.trace_mul_condExp ⟨θ.symm ⟨a, hle ha⟩, (hP _).1 (by rwa [θ.apply_symm_apply])⟩ y
  rw [Canon.FiniteVonNeumannAlgebra.tr_mul_comm, Canon.FiniteVonNeumannAlgebra.tr_mul_comm _ y,
    hθ, hθ, map_mul, map_mul, θ.apply_symm_apply] at h
  exact h

/-- An inclusion of factors of type II₁ of finite index is extremal exactly when its model is. -/
theorem isExtremal_iff (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hle : N ≤ M)
    {τ : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ) (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤)
    (θ : M' ≃⋆ₐ[ℂ] M.toStarSubalgebra) (hθ : ∀ x, tr x = τ (θ x))
    (hP : ∀ x, (θ x : H →L[ℂ] H) ∈ N ↔ x ∈ P) :
    P.IsExtremal ↔ Subfactor.IsExtremal N M := by
  have hPfin : P.HasFiniteIndex :=
    Subfactor.hasFiniteIndex_other_of_starAlgEquiv hM.1 hle hτ hfin θ hθ P hP
  constructor
  · intro hext
    obtain ⟨T'⟩ := P.nonempty_jonesTower hPfin
    obtain ⟨U, e', hU, he', hJ'⟩ :=
      Subfactor.exists_isJonesTower_union hN hM hle hτ hfin θ hθ P hP T'
    refine Subfactor.Tower.isExtremal_of_tr_e_one_mul_eq hJ' fun z hz => ?_
    obtain ⟨Z, rfl⟩ := (hU 2 z).1 (Subfactor.Tower.mem_of_mem_relativeCommutant hz)
    have hZ := (Subfactor.mem_higherRelativeCommutant_iff_toUnion T' hU one_le_two Z).2 hz
    have h1 := T'.tr_mul_proj_mul_of_isExtremal hext (j := 0) (k := 2) le_rfl 1 hZ
    have h2 := T'.tr_incl_mul_proj 0 1
    rw [map_one, map_one, one_mul, T'.inclLE_self, Canon.FiniteVonNeumannAlgebra.tr_one,
      one_mul] at h1
    rw [map_one, one_mul, Canon.FiniteVonNeumannAlgebra.tr_one, mul_one] at h2
    rw [he' 0, ← map_mul, T'.unionTr_toUnion, T'.unionTr_toUnion, T'.unionTr_toUnion]
    exact h1.trans (by rw [h2])
  · rintro ⟨-, -, -, -, hagree⟩
    obtain ⟨B, hB⟩ := P.exists_isPimsnerPopaBasis hPfin
    have hexp := (P.isPimsnerPopaBasis_iff B).1 hB
    let b : Fin B.card → H →L[ℂ] H := fun i => θ (B.equivFin.symm i : M')
    have hsum : ∀ f : M' → M', ((θ (∑ c ∈ B, f c) : M.toStarSubalgebra) : H →L[ℂ] H) =
        ∑ i, (θ (f (B.equivFin.symm i)) : H →L[ℂ] H) := fun f => by
      rw [map_sum, AddSubmonoidClass.coe_finsetSum, ← Finset.sum_coe_sort,
        ← Equiv.sum_comp B.equivFin.symm]
    have hb : Subfactor.IsQuasiBasis M (VonNeumannAlgebra.traceExpectation N τ) b := by
      refine ⟨fun i => (θ _).2, fun x hx => ?_⟩
      have h := hsum fun c => c * (P.condExp (star c * θ.symm ⟨x, hx⟩) : M')
      rw [hexp, θ.apply_symm_apply] at h
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h.symm
      rw [map_mul, MulMemClass.coe_mul, coe_condExp hle hτ θ hθ hP, map_mul, map_star,
        θ.apply_symm_apply]
      rfl
    refine Canon.Subfactor.isExtremal_of_sum_tr_eq hB fun x hx => ?_
    have hx' := (mem_relativeCommutant_iff hle θ hP x).1 hx
    rw [Subfactor.Tower.mem_relativeCommutant_iff] at hx'
    have h := hagree τ _ _ b hτ
      ((hτ.isExpectation_traceExpectation hle).isConditionalExpectation hτ
        fun x hx => hτ.traceExpectation_trace hle hx) hb (θ x) (θ x).2
      (VonNeumannAlgebra.mem_commutant_iff.2 hx'.2)
    have h1 : ∑ c ∈ B, c * x * star c = tr x • ∑ c ∈ B, c * star c := by
      refine EquivLike.injective θ (Subtype.ext ?_)
      rw [hsum, map_smul, SetLike.val_smul, hsum, hθ]
      simpa [b, map_star] using h
    have h2 : tr (∑ c ∈ B, c * star c) = (P.index.toReal : ℂ) := by
      rw [hB.index_eq, ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top, map_sum,
        Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have h3 := Canon.FiniteVonNeumannAlgebra.tr_star_mul_self_nonneg (star c)
      rw [star_star] at h3
      rw [ENNReal.toReal_ofReal (Complex.nonneg_iff.1 h3).1]
      exact Complex.ext rfl (by simp [← (Complex.nonneg_iff.1 h3).2])
    rw [← map_sum, h1, map_smul, h2, smul_eq_mul, mul_comm]

/-! ### The standard invariant -/

section Invariant

variable {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- Compatible homomorphisms of the algebras `A 0 n` of a λ-lattice come from its union. -/
theorem exists_starAlgHom {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    (F : ∀ n, L.alg 0 n →⋆ₐ[ℂ] R)
    (hF : ∀ n (x : L.alg 0 n) (hx : (x : 𝔄) ∈ L.alg 0 (n + 1)), F (n + 1) ⟨x, hx⟩ = F n x) :
    ∃ Φ : 𝔄 →⋆ₐ[ℂ] R, ∀ n (x : L.alg 0 n), Φ x = F n x := by
  have hmono : ∀ {j k : ℕ}, j ≤ k → ∀ {x : 𝔄}, x ∈ L.alg 0 j → x ∈ L.alg 0 k :=
    fun h _ hx => L.alg_mono 0 _ 0 _ le_rfl h hx
  have hle : ∀ {j k : ℕ} (h : j ≤ k) (x : L.alg 0 j), F k ⟨x, hmono h x.2⟩ = F j x := by
    intro j k h x
    induction k, h using Nat.le_induction with
    | base => rfl
    | succ k h ih => rw [← ih]; exact hF k ⟨x, hmono h x.2⟩ _
  choose n hn using L.exists_mem_alg
  have key : ∀ j (x : L.alg 0 j), F (n x) ⟨x, hn x⟩ = F j x := fun j x => by
    rw [← hle (le_max_left j (n x)) x, ← hle (le_max_right j (n x)) ⟨x, hn x⟩]
  have hmax : ∀ x y : 𝔄, ∃ k, x ∈ L.alg 0 k ∧ y ∈ L.alg 0 k := fun x y =>
    ⟨max (n x) (n y), hmono (le_max_left _ _) (hn x), hmono (le_max_right _ _) (hn y)⟩
  exact ⟨{ toFun := fun x => F (n x) ⟨x, hn x⟩
           map_one' := (key 0 1).trans (map_one _)
           map_zero' := (key 0 0).trans (map_zero _)
           map_mul' := fun x y => by
            obtain ⟨k, hx, hy⟩ := hmax x y
            rw [key k ⟨x, hx⟩, key k ⟨y, hy⟩, ← map_mul]
            exact key k (⟨x, hx⟩ * ⟨y, hy⟩)
           map_add' := fun x y => by
            obtain ⟨k, hx, hy⟩ := hmax x y
            rw [key k ⟨x, hx⟩, key k ⟨y, hy⟩, ← map_add]
            exact key k (⟨x, hx⟩ + ⟨y, hy⟩)
           commutes' := fun c => (key 0 (algebraMap ℂ _ c)).trans (AlgHomClass.commutes _ c)
           map_star' := fun x => (key (n x) (star ⟨x, hn x⟩)).trans (map_star _ _) }, key⟩

variable {M₁ : Type u} [CStarAlgebra M₁] [Canon.FiniteVonNeumannAlgebra M₁]
  [Canon.IIOneFactor M₁] {P₁ : Canon.Subfactor M₁}

/-- A standard invariant read off a tower of the model is one of the inclusion, when the levels of
that tower form a Jones tower of the inclusion. -/
theorem isStandardInvariant_of_tower (T' : P₁.JonesTower) {U : ℕ → StarSubalgebra ℂ T'.Union}
    {e' : ℕ → T'.Union} (hU : ∀ j x, x ∈ U j ↔ ∃ X, T'.toUnion j X = x)
    (he' : ∀ n, e' (n + 1) = T'.toUnion (n + 2) (T'.proj n))
    (hJ' : IsJonesTower N M U e' T'.unionTr) (hL : L.IsStandard)
    (h : T'.IsStandardInvariant (L.toOther hL)) :
    Subfactor.IsStandardInvariant N M L.toCommutingSquareLattice := by
  obtain ⟨-, g, hg, himg, hproj, htr⟩ := h
  obtain ⟨Φ, hΦ⟩ := exists_starAlgHom L (fun n => (T'.toUnion n).comp (g n)) fun n x hx =>
    (congrArg (T'.toUnion (n + 1)) (hg n x)).trans (T'.toUnion_incl n _)
  have hΦtr : ∀ x, L.tr x = T'.unionTr (Φ x) := fun x => by
    obtain ⟨n, hn⟩ := L.exists_mem_alg x
    rw [hΦ n ⟨x, hn⟩]
    exact (htr n ⟨x, hn⟩).symm
  have hinj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun x hx => by
    by_contra h0
    obtain ⟨r, hr, hxr⟩ := L.tr_star_mul_self_pos x h0
    rw [hΦtr, map_mul, hx, mul_zero, map_zero] at hxr
    exact hr.ne (by exact_mod_cast hxr)
  have hpre : ∀ {i j : ℕ}, i ≤ j → ∀ y ∈ relativeCommutant (U i) (U j), ∃ x ∈ L.alg i j,
      Φ x = y := fun {i j} hij y hy => by
    obtain ⟨X, rfl⟩ := (hU j y).1 (Subfactor.Tower.mem_of_mem_relativeCommutant hy)
    obtain ⟨x, hx, rfl⟩ := (himg i j hij).symm.subset
      ((Subfactor.mem_higherRelativeCommutant_iff_toUnion T' hU hij X).2 hy)
    exact ⟨x, hx, hΦ j x⟩
  have hscalar : ∀ c : ℂ, Φ (c • 1) = c • 1 := fun c => by rw [map_smul, map_one]
  have hmem : ∀ i j x, x ∈ L.alg i j ↔ Φ x ∈ relativeCommutant (U i) (U j) := fun i j x => by
    rcases le_total i j with hij | hji
    · refine ⟨fun hx => ?_, fun hx => ?_⟩
      · have hx0 : x ∈ L.alg 0 j := L.alg_mono i j 0 j (Nat.zero_le i) le_rfl hx
        rw [hΦ j ⟨x, hx0⟩]
        exact (Subfactor.mem_higherRelativeCommutant_iff_toUnion T' hU hij _).1
          ((himg i j hij).subset ⟨⟨x, hx0⟩, hx, rfl⟩)
      · obtain ⟨y, hy, hyx⟩ := hpre hij _ hx
        exact hinj hyx ▸ hy
    · refine ⟨fun hx => ?_, fun hx => ?_⟩
      · rw [L.alg_eq_bot i j hji, StarSubalgebra.mem_bot] at hx
        obtain ⟨c, rfl⟩ := hx
        rw [Algebra.algebraMap_eq_smul_one, hscalar]
        exact (relativeCommutant (U i) (U j)).smul_mem (one_mem _) c
      · obtain ⟨c, hc⟩ :=
          Subfactor.Tower.exists_eq_smul_one_of_mem_relativeCommutant hJ' hji hx
        rw [hinj (hc.trans (hscalar c).symm)]
        exact (L.alg i j).smul_mem (one_mem _) c
  let V : StarSubalgebra ℂ T'.Union := ⨆ j, relativeCommutant (U 0) (U j)
  have hV : ∀ x, Φ x ∈ V := fun x => by
    obtain ⟨n, hn⟩ := L.exists_mem_alg x
    exact le_iSup (fun j => relativeCommutant (U 0) (U j)) n ((hmem 0 n x).1 hn)
  have hrange : V ≤ Φ.range := iSup_le fun j y hy => by
    obtain ⟨x, -, hx⟩ := hpre (Nat.zero_le j) y hy
    exact ⟨x, hx⟩
  let φ : 𝔄 ≃⋆ₐ[ℂ] V := StarAlgEquiv.ofBijective (Φ.codRestrict V hV)
    ⟨fun x y hxy => hinj (congrArg Subtype.val hxy), fun y => by
      obtain ⟨x, hx⟩ := hrange y.2
      exact ⟨x, Subtype.ext hx⟩⟩
  have he : ∀ j, (φ (L.e j) : T'.Union) = e' j := fun j => by
    cases j with
    | zero => rw [L.e_zero, map_zero, hJ'.isAlgebraic.e_zero]; rfl
    | succ n =>
      exact (hΦ (n + 2) ⟨L.e (n + 1), _⟩).trans ((congrArg _ (hproj n)).trans (he' n).symm)
  exact ⟨hL, T'.Union, _, _, _, _, U, e', T'.unionTr, hJ', φ, hmem, he,
    Subfactor.Tower.realises_toCommutingSquareLattice_of_matching hJ' φ hmem he hΦtr⟩

/-- **A tracial standard λ-lattice is a standard invariant of an inclusion of factors of type II₁
of finite index exactly when it is one of its model.** -/
theorem isStandardInvariant_iff (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hle : N ≤ M)
    {τ : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ) (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤)
    (θ : M₁ ≃⋆ₐ[ℂ] M.toStarSubalgebra) (hθ : ∀ x, tr x = τ (θ x))
    (hP : ∀ x, (θ x : H →L[ℂ] H) ∈ N ↔ x ∈ P₁) (hL : L.IsStandard) :
    P₁.IsStandardInvariant (L.toOther hL) ↔
      Subfactor.IsStandardInvariant N M L.toCommutingSquareLattice := by
  constructor
  · rintro ⟨T', h⟩
    obtain ⟨U, e', hU, he', hJ'⟩ :=
      Subfactor.exists_isJonesTower_union hN hM hle hτ hfin θ hθ P₁ hP T'
    exact isStandardInvariant_of_tower L T' hU he' hJ' hL h
  · intro h
    obtain ⟨T'⟩ := P₁.nonempty_jonesTower
      (Subfactor.hasFiniteIndex_other_of_starAlgEquiv hM.1 hle hτ hfin θ hθ P₁ hP)
    obtain ⟨U, e', hU, he', hJ'⟩ :=
      Subfactor.exists_isJonesTower_union hN hM hle hτ hfin θ hθ P₁ hP T'
    exact ⟨T', Subfactor.isStandardInvariant_other_of_isJonesTower T' U e' hU he' hJ' L h hL⟩

end Invariant

end SharedLemmasB.SubfactorModels
