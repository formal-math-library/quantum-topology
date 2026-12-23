/-
Uniqueness of the standard braiding at a root of unity.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.StandardBraiding

/-!
# Uniqueness of the standard braiding

The standard data of the braiding of `Rep_q(G)` fix a form on the weights through a product
decomposition of `G` into general linear and simple groups.  Neither the decomposition nor the
denominator of the form matters: any two standard data differ by an automorphism of `G` that fixes
the simple roots and coroots.

The simple roots of the factors are the components of the Dynkin diagram, a general linear factor
with roots is never isomorphic to a simple one, and the factors `GL₁` are counted by the rank.

## Main results

* `ShortProofs.exists_isStandardBraiding_iff`: standard data exist exactly for the pairs that
  satisfy the standing assumption.
* `ShortProofs.IsStandardBraiding.exists_addEquiv`: standard data are unique up to automorphisms.
-/

open QuantumGroup ChainFactorization

namespace ShortProofs

/-- A permutation of `0, …, k - 1` that takes neighbours to neighbours is the identity or the
reversal. -/
theorem perm_eq_self_or_eq_rev {k : ℕ} (σ : Equiv.Perm (Fin k))
    (h : ∀ i j : Fin k, (i : ℕ) + 1 = j → (σ i : ℕ) + 1 = σ j ∨ (σ j : ℕ) + 1 = σ i) :
    (∀ i, σ i = i) ∨ ∀ i, σ i = i.rev := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · exact Or.inl fun i => Fin.ext (by omega)
  have hstep (i : ℕ) (hi : i + 2 < k) : (σ ⟨i + 2, hi⟩ : ℕ) ≠ σ ⟨i, by omega⟩ ∧
      ((σ ⟨i + 1, by omega⟩ : ℕ) + 1 = σ ⟨i + 2, hi⟩ ∨
        (σ ⟨i + 2, hi⟩ : ℕ) + 1 = σ ⟨i + 1, by omega⟩) :=
    ⟨fun e => by simpa using congrArg Fin.val (σ.injective (Fin.ext e)), h _ _ rfl⟩
  rcases h ⟨0, by omega⟩ ⟨1, by omega⟩ rfl with h0 | h0
  · have key (i : ℕ) : ∀ hi : i < k, (σ ⟨i, hi⟩ : ℕ) = σ ⟨0, by omega⟩ + i := by
      induction i using Nat.twoStepInduction with
      | zero => exact fun _ => rfl
      | one => exact fun _ => h0.symm
      | more i h1 h2 =>
        intro hi
        have := h1 (by omega)
        have := h2 (by omega)
        have := hstep i hi
        omega
    refine Or.inl fun i => Fin.ext ?_
    have h1 : (σ i : ℕ) = _ := key i i.2
    have h2 := key (k - 1) (by omega)
    omega
  · have key (i : ℕ) : ∀ hi : i < k, (σ ⟨i, hi⟩ : ℕ) + i = σ ⟨0, by omega⟩ := by
      induction i using Nat.twoStepInduction with
      | zero => exact fun _ => rfl
      | one => exact fun _ => h0
      | more i h1 h2 =>
        intro hi
        have := h1 (by omega)
        have := h2 (by omega)
        have := hstep i hi
        omega
    refine Or.inr fun i => Fin.ext ?_
    have h1 : (σ i : ℕ) + i = _ := key i i.2
    have h2 := key (k - 1) (by omega)
    rw [Fin.val_rev]
    omega

/-- Isomorphisms between the summands of two decompositions of a module give an automorphism of the
module. -/
theorem exists_linearEquiv_of_isInternal {R M ι κ : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [DecidableEq ι] [DecidableEq κ] {P : ι → Submodule R M} {P' : κ → Submodule R M}
    (hP : DirectSum.IsInternal P) (hP' : DirectSum.IsInternal P') (σ : ι ≃ κ)
    (f : ∀ t, P t ≃ₗ[R] P' (σ t)) : ∃ φ : M ≃ₗ[R] M, ∀ t (x : P t), φ x = f t x := by
  have hQ : DirectSum.IsInternal fun t => P' (σ t) := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hP' ⊢
    exact ⟨hP'.1.comp σ.injective, (σ.iSup_comp (g := P')).trans hP'.2⟩
  let Φ : (DirectSum ι fun t => P t) ≃ₗ[R] M :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap P) hP
  let Ψ : (DirectSum ι fun t => P' (σ t)) ≃ₗ[R] M :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap fun t => P' (σ t)) hQ
  refine ⟨Φ.symm.trans ((DFinsupp.mapRange.linearEquiv f).trans Ψ), fun t x => ?_⟩
  have h1 : Φ.symm x = DirectSum.lof R ι (fun t => P t) t x :=
    Φ.symm_apply_eq.2 (DirectSum.coeLinearMap_lof P t x).symm
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, h1]
  exact (congrArg Ψ (DFinsupp.mapRange_single (hf := fun t => (f t).map_zero))).trans
    (DirectSum.coeLinearMap_lof (fun t => P' (σ t)) t (f t x))

/-- Each summand of a decomposition is the image of a projection. -/
theorem exists_projection_of_isInternal {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [DecidableEq ι] {P : ι → Submodule R M} (hP : DirectSum.IsInternal P) (t : ι) :
    ∃ π : M →ₗ[R] P t, (∀ x : P t, π x = x) ∧ ∀ s ≠ t, ∀ x ∈ P s, π x = 0 := by
  let Φ : (DirectSum ι fun t => P t) ≃ₗ[R] M :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap P) hP
  have h1 (s) (x : P s) : Φ.symm x = DirectSum.lof R ι (fun t => P t) s x :=
    Φ.symm_apply_eq.2 (DirectSum.coeLinearMap_lof P s x).symm
  refine ⟨DirectSum.component R ι (fun t => P t) t ∘ₗ Φ.symm.toLinearMap, fun x => ?_,
    fun s hs x hx => ?_⟩
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, h1, DirectSum.component.lof_self]
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, h1 s ⟨x, hx⟩, DirectSum.component.of,
      dif_neg hs]

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D D' : RibbonDatum G ℂ q}

/-- In a general linear factor two simple roots are neighbours exactly when their Cartan integer is
`-1`. -/
theorem coroot_root_eq_neg_one_iff {n : ℕ} {P : Submodule ℤ Λ} {S : Set I}
    (ε : Module.Basis (Fin n) ℤ P) (e : Fin (n - 1) ≃ S)
    (he : ∀ p : Fin (n - 1), G.root (e p) = (ε ⟨p, by omega⟩ : Λ) - ε ⟨p + 1, by omega⟩ ∧
      ∀ a, G.coroot (e p) (ε a) = (if a = ⟨p, by omega⟩ then 1 else 0) -
        if a = ⟨p + 1, by omega⟩ then 1 else 0) (p r : Fin (n - 1)) :
    G.coroot (e p) (G.root (e r)) = -1 ↔ (p : ℕ) + 1 = r ∨ (r : ℕ) + 1 = p := by
  rw [(he r).1, map_sub, (he p).2, (he p).2]
  simp only [Fin.mk.injEq]
  split_ifs <;> omega

/-- A linear map between summands respects the forms of the two data, up to their denominators, if
it does so on a basis. -/
theorem form_eq_of_basis {n : ℕ} {P P' : Submodule ℤ Λ} (ε : Module.Basis (Fin n) ℤ P)
    (f : P →ₗ[ℤ] P')
    (h : ∀ a b, D.denom * D'.form (f (ε a)) (f (ε b)) = D'.denom * D.form (ε a) (ε b)) (x y : P) :
    D.denom * D'.form (f x) (f y) = D'.denom * D.form x y := by
  induction ε.mem_span x using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    induction ε.mem_span y using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, rfl⟩ := hy
      exact h a b
    | zero => simp
    | add y y' _ _ hy hy' => simp [mul_add, hy, hy']
    | smul k y _ hy => simp [mul_left_comm _ k, hy]
  | zero => simp
  | add x x' _ _ hx hx' => simp [mul_add, hx, hx']
  | smul k x _ hx => simp [mul_left_comm _ k, hx]

/-- Two general linear factors with the same simple roots are isomorphic, with their roots, coroots
and forms. -/
theorem exists_equiv_of_isStandardGLFactor {P P' : Submodule ℤ Λ} {S : Set I} (hP : P ≠ ⊥)
    (hP' : P' ≠ ⊥) (h : IsStandardGLFactor D P S) (h' : IsStandardGLFactor D' P' S) :
    ∃ f : P ≃ₗ[ℤ] P', (∀ i ∈ S, ∀ x : P, (x : Λ) = G.root i → (f x : Λ) = G.root i) ∧
      (∀ i ∈ S, ∀ x, G.coroot i (f x) = G.coroot i x) ∧
      ∀ x y, D.denom * D'.form (f x) (f y) = D'.denom * D.form x y := by
  obtain ⟨n, ε, e, he, hε⟩ := h
  obtain ⟨n', ε', e', he', hε'⟩ := h'
  have hn : n - 1 = n' - 1 := by simpa using Fintype.card_congr (e.trans e'.symm)
  have h0 : n ≠ 0 := by
    rintro rfl
    have := ε.repr.toEquiv.subsingleton
    exact hP Submodule.eq_bot_of_subsingleton
  have h0' : n' ≠ 0 := by
    rintro rfl
    have := ε'.repr.toEquiv.subsingleton
    exact hP' Submodule.eq_bot_of_subsingleton
  obtain rfl : n = n' := by omega
  have hσ := perm_eq_self_or_eq_rev (e.trans e'.symm) fun p r hpr => by
    rw [← coroot_root_eq_neg_one_iff ε' e' he']
    simpa using (coroot_root_eq_neg_one_iff ε e he p r).2 (Or.inl hpr)
  have key : ∃ f : P ≃ₗ[ℤ] P',
      (∀ p : Fin (n - 1), (f (ε ⟨p, by omega⟩) : Λ) - f (ε ⟨p + 1, by omega⟩) = G.root (e p)) ∧
      (∀ p a, G.coroot (e p) (f (ε a)) = G.coroot (e p) (ε a)) ∧
      ∀ a b, D.denom * D'.form (f (ε a)) (f (ε b)) = D'.denom * D.form (ε a) (ε b) := by
    rcases hσ with hσ | hσ
    · have hσ' (p) : e p = e' p := e'.symm_apply_eq.1 (hσ p)
      refine ⟨ε.equiv ε' (Equiv.refl _), fun p => ?_, fun p a => ?_, fun a b => ?_⟩
      · rw [ε.equiv_apply, ε.equiv_apply, hσ', (he' p).1]
        rfl
      · rw [ε.equiv_apply, (he p).2, hσ', (he' p).2]
        rfl
      · rw [ε.equiv_apply, ε.equiv_apply, hε, hε', Equiv.refl_apply, Equiv.refl_apply]
        split_ifs <;> ring
    · have hσ' (p) : e p = e' p.rev := e'.symm_apply_eq.1 (hσ p)
      have hf (a) : (((ε.equiv ε' Fin.revPerm).trans (LinearEquiv.neg ℤ) (ε a) : P') : Λ) =
          -ε' a.rev := by simp
      refine ⟨(ε.equiv ε' Fin.revPerm).trans (LinearEquiv.neg ℤ), fun p => ?_, fun p a => ?_,
        fun a b => ?_⟩
      · rw [hf, hf, hσ', (he' _).1, sub_neg_eq_add, neg_add_eq_sub]
        congr 4 <;> ext <;> simp <;> omega
      · rw [hf, map_neg, (he p).2, hσ', (he' _).2]
        simp only [Fin.ext_iff, Fin.val_rev]
        split_ifs <;> omega
      · rw [hf, hf, map_neg, map_neg, AddMonoidHom.neg_apply, neg_neg, hε, hε']
        simp only [Fin.rev_inj]
        split_ifs <;> ring
  obtain ⟨f, h1, h2, h3⟩ := key
  refine ⟨f, fun i hi x hx => ?_, fun i hi x => ?_, form_eq_of_basis ε f.toLinearMap h3⟩
  · obtain ⟨p, hp⟩ := e.surjective ⟨i, hi⟩
    obtain rfl : (e p : I) = i := congrArg Subtype.val hp
    rw [← h1, ← Submodule.coe_sub, ← map_sub]
    exact congrArg (fun x => (f x : Λ)) (Subtype.ext (hx.trans (he p).1))
  · obtain ⟨p, hp⟩ := e.surjective ⟨i, hi⟩
    obtain rfl : (e p : I) = i := congrArg Subtype.val hp
    have h4 : (G.coroot (e p)).toIntLinearMap ∘ₗ P'.subtype ∘ₗ f.toLinearMap =
        (G.coroot (e p)).toIntLinearMap ∘ₗ P.subtype := ε.ext fun a => h2 p a
    exact LinearMap.congr_fun h4 x

/-- In a simple factor some multiple of each weight is a sum of roots. -/
theorem exists_smul_mem_span_root {ℓ : ℕ} (hℓ : ℓ ≠ 1) {P : Submodule ℤ Λ} {S : Set I}
    (hr : ∀ i ∈ S, G.root i ∈ P) (h : IsSimpleFactor G ℓ P S) (y : P) :
    ∃ N : ℤ, N ≠ 0 ∧ N • (y : Λ) ∈ Submodule.span ℤ (G.root '' S) := by
  classical
  obtain ⟨-, -, hsep, hdet⟩ := h
  obtain ⟨T, rfl⟩ : ∃ T : Finset I, ↑T = S := ⟨S.toFinset, Set.coe_toFinset S⟩
  set A : Matrix T T ℤ := G.cartan.cartan.submatrix (↑) (↑) with hA
  let m : T → ℤ := fun i => G.coroot i y
  have hw : A.det • (y : Λ) = ∑ j : T, (A.adjugate.mulVec m) j • G.root j := by
    refine sub_eq_zero.1 (hsep _ (sub_mem (P.smul_mem _ y.2)
      (sum_mem fun j _ => P.smul_mem _ (hr j j.2))) fun i hi => ?_)
    have h2 := congrFun (show A.mulVec (A.adjugate.mulVec m) = A.det • m by
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec])
      ⟨i, hi⟩
    rw [map_sub, map_zsmul, map_sum, sub_eq_zero]
    simp only [map_zsmul, G.coroot_root, smul_eq_mul]
    refine h2.symm.trans (Finset.sum_congr rfl fun j _ => mul_comm _ _)
  refine ⟨A.det, fun h0 => hℓ ?_, hw ▸ sum_mem fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, j.2, rfl⟩)⟩
  have h1 := hdet T rfl
  rw [← hA, h0] at h1
  simpa using h1

/-- Two simple factors with the same simple roots are isomorphic, with their roots, coroots and
forms. -/
theorem exists_equiv_of_isSimpleFactor {ℓ : ℕ} (hℓ : ℓ ≠ 1) {P P' : Submodule ℤ Λ} {S : Set I}
    {π : Λ →ₗ[ℤ] P} {π' : Λ →ₗ[ℤ] P'} (hπ : ∀ i ∈ S, ∀ x, G.coroot i (π x) = G.coroot i x)
    (hπ' : ∀ i ∈ S, ∀ x, G.coroot i (π' x) = G.coroot i x) (hP' : ∀ x : P', π' x = x)
    (hr : ∀ i ∈ S, G.root i ∈ P) (hr' : ∀ i ∈ S, G.root i ∈ P') (h : IsSimpleFactor G ℓ P S)
    (h' : IsSimpleFactor G ℓ P' S) :
    ∃ f : P ≃ₗ[ℤ] P', (∀ i ∈ S, ∀ x : P, (x : Λ) = G.root i → (f x : Λ) = G.root i) ∧
      (∀ i ∈ S, ∀ x, G.coroot i (f x) = G.coroot i x) ∧
      ∀ x y, D.denom * D'.form (f x) (f y) = D'.denom * D.form x y := by
  have hsep {x y : P} (hxy : ∀ i ∈ S, G.coroot i x = G.coroot i y) : x = y :=
    Subtype.ext (sub_eq_zero.1 (h.2.2.1 _ (sub_mem x.2 y.2) fun i hi => by
      rw [map_sub, hxy i hi, sub_self]))
  have hsep' {x y : P'} (hxy : ∀ i ∈ S, G.coroot i x = G.coroot i y) : x = y :=
    Subtype.ext (sub_eq_zero.1 (h'.2.2.1 _ (sub_mem x.2 y.2) fun i hi => by
      rw [map_sub, hxy i hi, sub_self]))
  let f : P ≃ₗ[ℤ] P' := LinearEquiv.ofLinearMap (π' ∘ₗ P.subtype) (π ∘ₗ P'.subtype)
    (LinearMap.ext fun x => hsep' fun i hi => (hπ' i hi _).trans (hπ i hi _))
    (LinearMap.ext fun x => hsep fun i hi => (hπ i hi _).trans (hπ' i hi _))
  have hspan : Submodule.span ℤ (G.root '' S) ≤ P' := by
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact hr' i hi
  have hf {z : P} (hz : (z : Λ) ∈ Submodule.span ℤ (G.root '' S)) : (f z : Λ) = z :=
    congrArg Subtype.val (hP' ⟨z, hspan hz⟩)
  refine ⟨f, fun i hi x hx => (hf (hx ▸ Submodule.subset_span ⟨i, hi, rfl⟩)).trans hx,
    fun i hi x => hπ' i hi x, fun x y => ?_⟩
  obtain ⟨N, hN, hy⟩ := exists_smul_mem_span_root hℓ hr h y
  have key {z : Λ} (hz : z ∈ Submodule.span ℤ (G.root '' S)) :
      D.denom * D'.form (f x) z = D'.denom * D.form x z := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, hi, rfl⟩ := hz
      rw [D.form_root, D'.form_root, ReductiveDatum.rootPairing, AddMonoidHom.smul_apply,
        AddMonoidHom.smul_apply, show G.coroot i (f x) = G.coroot i x from hπ' i hi x]
      ring
    | zero => simp
    | add z z' _ _ hz hz' => rw [map_add, map_add, mul_add, mul_add, hz, hz']
    | smul k z _ hz => rw [map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, mul_left_comm, hz,
        mul_left_comm]
  have h1 := key hy
  have h2 : N • (y : Λ) = N • (f y : Λ) :=
    (hf (z := N • y) hy).symm.trans (congrArg Subtype.val (map_zsmul f N y))
  rw [map_zsmul (D.form x)] at h1
  rw [h2, map_zsmul, smul_eq_mul, smul_eq_mul, mul_left_comm, mul_left_comm _ N] at h1
  exact mul_left_cancel₀ hN h1

/-- The simple roots of a general linear factor are connected in the Dynkin diagram. -/
theorem exists_cartan_ne_zero_of_isGLFactor {P : Submodule ℤ Λ} {S : Set I} (h : IsGLFactor G P S)
    (A : Set I) (hA : A ⊆ S) (hA₀ : A.Nonempty) (hA₁ : A ≠ S) :
    ∃ i ∈ A, ∃ j ∈ S \ A, G.cartan.cartan i j ≠ 0 := by
  obtain ⟨n, ε, e, he⟩ := h
  by_contra! H
  have hstep (p r : Fin (n - 1)) (hpr : (p : ℕ) + 1 = r ∨ (r : ℕ) + 1 = p)
      (hp : (e p : I) ∈ A) : (e r : I) ∈ A := by
    by_contra hr
    have h1 := (coroot_root_eq_neg_one_iff ε e he p r).2 hpr
    rw [G.coroot_root, H _ hp _ ⟨(e r).2, hr⟩] at h1
    omega
  have key (p : ℕ) (hp : p < n - 1) : (e ⟨p, hp⟩ : I) ∈ A ↔ (e ⟨0, by omega⟩ : I) ∈ A := by
    induction p with
    | zero => rfl
    | succ p ih =>
      rw [← ih (by omega)]
      exact ⟨hstep _ _ (Or.inr rfl), hstep _ _ (Or.inl rfl)⟩
  obtain ⟨i, hi⟩ := hA₀
  obtain ⟨p, hp⟩ := e.surjective ⟨i, hA hi⟩
  refine hA₁ (hA.antisymm fun j hj => ?_)
  obtain ⟨r, hr⟩ := e.surjective ⟨j, hj⟩
  have h1 : (e r : I) ∈ A := (key r r.2).2 ((key p p.2).1 (by
    rw [show (e ⟨p, p.2⟩ : I) = i from congrArg Subtype.val hp]
    exact hi))
  rwa [hr] at h1

/-- A general linear factor with simple roots is no simple factor, for any other choice of the
factors. -/
theorem not_isSimpleFactor_of_isGLFactor {ℓ : ℕ} {P P' : Submodule ℤ Λ} {S : Set I}
    {π : Λ →ₗ[ℤ] P} {π' : Λ →ₗ[ℤ] P'} (hP : ∀ x : P, π x = x)
    (hπ' : ∀ i ∈ S, ∀ x, G.coroot i (π' x) = G.coroot i x) (hr' : ∀ i ∈ S, G.root i ∈ P')
    (h : IsGLFactor G P S) : ¬ IsSimpleFactor G ℓ P' S := by
  intro h'
  obtain ⟨n, ε, e, he⟩ := h
  obtain ⟨i, hi⟩ := h'.1
  have hn : 2 ≤ n := by
    have := (e.symm ⟨i, hi⟩).2
    omega
  have hmem (a : ℕ) : ∀ ha : a < n, (ε ⟨0, by omega⟩ : Λ) - ε ⟨a, ha⟩ ∈ P' := by
    induction a with
    | zero => exact fun _ => by simp
    | succ a ih =>
      intro ha
      have h1 := (he ⟨a, by omega⟩).1 ▸ hr' _ (e ⟨a, by omega⟩).2
      simpa using add_mem (ih (by omega)) h1
  let r : P := ∑ a, (ε ⟨0, by omega⟩ - ε a)
  have hr : (r : Λ) ∈ P' := by
    rw [Submodule.coe_sum]
    exact sum_mem fun a _ => hmem a a.2
  have hy : n • (π' (ε ⟨0, by omega⟩) : Λ) = r := by
    refine sub_eq_zero.1 (h'.2.2.1 _ (sub_mem (nsmul_mem (π' _).2 n) hr) fun j hj => ?_)
    obtain ⟨p, hp⟩ := e.surjective ⟨j, hj⟩
    obtain rfl : (e p : I) = j := congrArg Subtype.val hp
    rw [map_sub, map_nsmul, hπ' _ hj, Submodule.coe_sum, map_sum]
    simp only [Submodule.coe_sub, map_sub, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, sub_sub_cancel]
    rw [Finset.sum_congr rfl fun a _ => (he p).2 a]
    simp
  have h1 : r = n • π (π' (ε ⟨0, by omega⟩)) := by
    rw [← map_nsmul, hy, hP]
  have h2 := congrArg (fun x => ε.repr x ⟨1, by omega⟩) h1
  have h3 : ε.repr r ⟨1, by omega⟩ = -1 := by
    simp [r, Finsupp.single_apply]
  rw [h3] at h2
  have h4 : (n : ℤ) ∣ 1 := ⟨-ε.repr (π (π' (ε ⟨0, by omega⟩))) ⟨1, by omega⟩, by
    rw [mul_neg, ← nsmul_eq_mul, ← Finsupp.smul_apply, ← map_nsmul, ← h2, neg_neg]⟩
  have h5 := Int.le_of_dvd one_pos h4
  omega

/-- Two partitions of the simple roots into connected parts that are orthogonal to each other are
equal. -/
theorem eq_of_eq_of_connected {α β : Type*} {c : I → α} {c' : I → β}
    (hc : ∀ t (A : Set I), A ⊆ {i | c i = t} → A.Nonempty → A ≠ {i | c i = t} →
      ∃ i ∈ A, ∃ j ∈ {i | c i = t} \ A, G.cartan.cartan i j ≠ 0)
    (hc' : ∀ i j, c' i ≠ c' j → G.cartan.cartan i j = 0) {i j : I} (hij : c i = c j) :
    c' i = c' j := by
  by_contra hne
  obtain ⟨k, hk, l, hl, hkl⟩ := hc (c i) {k | c k = c i ∧ c' k = c' i} (fun k hk => hk.1)
    ⟨i, rfl, rfl⟩ fun h => hne (h.symm.subset (show c j = c i from hij.symm)).2.symm
  exact hkl (hc' k l fun h => hl.2 ⟨hl.1, h.symm.trans hk.2⟩)

/-- A standard general linear factor is a general linear factor. -/
theorem IsStandardGLFactor.isGLFactor {P : Submodule ℤ Λ} {S : Set I}
    (h : IsStandardGLFactor D P S) : IsGLFactor G P S :=
  let ⟨n, ε, e, he, _⟩ := h
  ⟨n, ε, e, he⟩

/-- The data of the braiding enter through the form and the order of the root only. -/
theorem bicharacter_eq_of_form_eq (hG : G.IsFrobeniusOrder q) (hr : D.qRoot ^ orderOf q = 1)
    (hr' : D'.qRoot ^ orderOf q = 1) {x y x' y' : Λ}
    (h : D.denom * D'.form x' y' = D'.denom * D.form x y) :
    D'.bicharacter x' y' = D.bicharacter x y := by
  obtain ⟨s, t, hst⟩ := (isCoprime_denom hG hr).mul_right (isCoprime_denom hG hr')
  have h1 {v : ℂˣ} (hv : v ^ orderOf q = 1) (k : ℤ) :
      v ^ k = (v ^ k) ^ (t * (D.denom * D'.denom)) := by
    conv_lhs => rw [← mul_one k, ← hst, mul_add, zpow_add, mul_left_comm, ← mul_assoc, mul_comm _
      (orderOf q : ℤ), zpow_mul, zpow_natCast, hv, one_zpow, one_mul, zpow_mul]
  have h2 (E : RibbonDatum G ℂ q) (k : ℤ) : E.qRoot ^ (E.denom * k) = q ^ k := by
    rw [zpow_mul, E.qRoot_zpow]
  rw [RibbonDatum.bicharacter, RibbonDatum.bicharacter, h1 hr, h1 hr', ← zpow_mul, ← zpow_mul,
    show D'.form x' y' * (t * (D.denom * D'.denom)) = D'.denom * (t * (D.denom * D'.form x' y')) by
      ring,
    show D.form x y * (t * (D.denom * D'.denom)) = D.denom * (t * (D'.denom * D.form x y)) by ring,
    h, h2, h2]

/-- The projection to a factor keeps the values of its coroots. -/
theorem exists_projection_of_factors {m : ℕ} {c : I → Fin m} {P : Fin m → Submodule ℤ Λ}
    (hP : DirectSum.IsInternal P) (hc : ∀ i t, t ≠ c i → ∀ x ∈ P t, G.coroot i x = 0) (t : Fin m) :
    ∃ π : Λ →ₗ[ℤ] P t, (∀ x : P t, π x = x) ∧
      ∀ i ∈ {i | c i = t}, ∀ x, G.coroot i (π x) = G.coroot i x := by
  obtain ⟨π, h1, h2⟩ := exists_projection_of_isInternal hP t
  refine ⟨π, h1, fun i hi x => Submodule.iSup_induction P (motive := fun x =>
    G.coroot i (π x) = G.coroot i x) (hP.submodule_iSup_eq_top ▸ Submodule.mem_top)
    (fun s x hx => ?_) (by simp) fun x y hx hy => ?_⟩
  · rcases eq_or_ne s t with rfl | hs
    · rw [h1 ⟨x, hx⟩]
    · rw [h2 s hs x hx, hc i s (fun h => hs (h.trans hi)) x hx, Submodule.coe_zero, map_zero]
  · rw [map_add, Submodule.coe_add, map_add, map_add, hx, hy]

/-- A general linear factor without roots has rank one. -/
theorem finrank_eq_one_of_isStandardGLFactor {P : Submodule ℤ Λ} (hP : P ≠ ⊥)
    (h : IsStandardGLFactor D P ∅) : Module.finrank ℤ P = 1 := by
  obtain ⟨n, ε, e, -⟩ := h
  have h1 : n - 1 = 0 := by simpa using Fintype.card_congr e
  rcases n with _ | n
  · have := ε.repr.toEquiv.subsingleton
    exact absurd Submodule.eq_bot_of_subsingleton hP
  · rw [Module.finrank_eq_card_basis ε, Fintype.card_fin]
    omega

/-- **Standard data are unique up to automorphisms of the group**: for two standard data there is an
automorphism of the weights that fixes the simple roots and coroots and takes one braiding to the
other. -/
theorem IsStandardBraiding.exists_addEquiv (hD : IsStandardBraiding D)
    (hD' : IsStandardBraiding D') :
    ∃ φ : Λ ≃+ Λ, (∀ i, φ (G.root i) = G.root i) ∧ (∀ i x, G.coroot i (φ x) = G.coroot i x) ∧
      ∀ x y, D'.bicharacter (φ x) (φ y) = D.bicharacter x y := by
  classical
  have hG := hD.isFrobeniusOrder
  obtain ⟨m, c, P, hP, hr, hc, hf, ho⟩ := hD.exists_orthogonal_factors
  obtain ⟨m', c', P', hP', hr', hc', hf', ho'⟩ := hD'.exists_orthogonal_factors
  -- the parts of both partitions of the simple roots are the components of the Dynkin diagram
  have hker (i j) : c i = c j ↔ c' i = c' j :=
    ⟨eq_of_eq_of_connected (fun t A => (hf t).elim
        (fun h => exists_cartan_ne_zero_of_isGLFactor h.isGLFactor A) fun h => h.2.1 A)
        fun i j h => (G.coroot_root i j).symm.trans (hc' i _ (Ne.symm h) _ (hr' j)),
      eq_of_eq_of_connected (fun t A => (hf' t).elim
        (fun h => exists_cartan_ne_zero_of_isGLFactor h.isGLFactor A) fun h => h.2.1 A)
        fun i j h => (G.coroot_root i j).symm.trans (hc i _ (Ne.symm h) _ (hr j))⟩
  have hS (i) : {j | c' j = c' i} = {j | c j = c i} := Set.ext fun j => (hker j i).symm
  have hbot {Q : Submodule ℤ Λ} {i : I} (h : G.root i ∈ Q) : Q ≠ ⊥ := fun h0 => by
    have h1 : G.root i = 0 := by rwa [h0, Submodule.mem_bot] at h
    have h2 := G.coroot_root i i
    rw [h1, map_zero, G.cartan.cartan_diag] at h2
    omega
  -- factors with the same simple roots are isomorphic
  have hmatch (i) : ∃ f : P (c i) ≃ₗ[ℤ] P' (c' i),
      (∀ j ∈ {j | c j = c i}, ∀ x : P (c i), (x : Λ) = G.root j → (f x : Λ) = G.root j) ∧
      (∀ j ∈ {j | c j = c i}, ∀ x, G.coroot j (f x) = G.coroot j x) ∧
      ∀ x y, D.denom * D'.form (f x) (f y) = D'.denom * D.form x y := by
    obtain ⟨π, hπ, hπc⟩ := exists_projection_of_factors hP hc (c i)
    obtain ⟨π', hπ', hπc'⟩ := exists_projection_of_factors hP' hc' (c' i)
    have h' := hf' (c' i)
    rw [hS] at h' hπc'
    have hri (j) (hj : j ∈ {j | c j = c i}) : G.root j ∈ P (c i) := by
      rw [← show c j = c i from hj]
      exact hr j
    have hri' (j) (hj : j ∈ {j | c j = c i}) : G.root j ∈ P' (c' i) := by
      rw [← (hker j i).1 hj]
      exact hr' j
    rcases hf (c i) with h | h
    · rcases h' with h' | h'
      · exact exists_equiv_of_isStandardGLFactor (hbot (hr i)) (hbot (hr' i)) h h'
      · exact absurd h' (not_isSimpleFactor_of_isGLFactor hπ hπc' hri' h.isGLFactor)
    · rcases h' with h' | h'
      · exact absurd h (not_isSimpleFactor_of_isGLFactor hπ' hπc hri h'.isGLFactor)
      · exact exists_equiv_of_isSimpleFactor hG.one_lt.ne' hπc hπc' hπ' hri hri' h h'
  -- the factors without simple roots have rank one, and there are equally many
  let T : {t // P t ≠ ⊥} → Prop := fun t => ∃ i, c i = t
  let T' : {t // P' t ≠ ⊥} → Prop := fun t => ∃ i, c' i = t
  have hT {t} (ht : ¬T t) : {i | c i = t} = ∅ :=
    Set.eq_empty_of_forall_notMem fun i hi => ht ⟨i, hi⟩
  have hT' {t} (ht : ¬T' t) : {i | c' i = t} = ∅ :=
    Set.eq_empty_of_forall_notMem fun i hi => ht ⟨i, hi⟩
  have hgl {t} (ht : ¬T t) : IsStandardGLFactor D (P t) ∅ := by
    have h := hf t
    rw [hT ht] at h
    exact h.resolve_right fun h => h.1.ne_empty rfl
  have hgl' {t} (ht : ¬T' t) : IsStandardGLFactor D' (P' t) ∅ := by
    have h := hf' t
    rw [hT' ht] at h
    exact h.resolve_right fun h => h.1.ne_empty rfl
  let σT : {t // T t} ≃ {t // T' t} := Equiv.ofBijective
    (fun t => ⟨⟨c' t.2.choose, hbot (hr' _)⟩, t.2.choose, rfl⟩)
    ⟨fun s t hst => Subtype.ext (Subtype.ext (s.2.choose_spec.symm.trans (((hker _ _).2
      (congrArg (fun t => t.1.1) hst)).trans t.2.choose_spec))), fun t => by
        obtain ⟨i, hi⟩ := t.2
        exact ⟨⟨⟨c i, hbot (hr i)⟩, i, rfl⟩, Subtype.ext (Subtype.ext (((hker _ _).1
          (Exists.choose_spec (p := fun j => c j = c i) ⟨i, rfl⟩)).trans hi))⟩⟩
  have hσT (i) : σT ⟨⟨c i, hbot (hr i)⟩, i, rfl⟩ = ⟨⟨c' i, hbot (hr' i)⟩, i, rfl⟩ :=
    Subtype.ext (Subtype.ext
      ((hker _ _).1 (Exists.choose_spec (p := fun j => c j = c i) ⟨i, rfl⟩)))
  have hcard : Fintype.card {t // ¬T t} = Fintype.card {t // ¬T' t} := by
    have h1 := (LinearEquiv.ofBijective (DirectSum.coeLinearMap _)
      (DirectSum.isInternal_ne_bot_iff.2 hP)).finrank_eq
    have h2 := (LinearEquiv.ofBijective (DirectSum.coeLinearMap _)
      (DirectSum.isInternal_ne_bot_iff.2 hP')).finrank_eq
    rw [← h2, Module.finrank_directSum, Module.finrank_directSum,
      ← Fintype.sum_subtype_add_sum_subtype T, ← Fintype.sum_subtype_add_sum_subtype T',
      Fintype.sum_equiv σT (fun t => Module.finrank ℤ (P t)) (fun t => Module.finrank ℤ (P' t))
        fun t => by
          obtain ⟨i, hi⟩ := t.2
          rw [show t = ⟨⟨c i, hbot (hr i)⟩, i, rfl⟩ from Subtype.ext (Subtype.ext hi.symm), hσT]
          exact (hmatch i).choose.finrank_eq] at h1
    have h3 := Nat.add_left_cancel h1
    rw [Finset.sum_congr rfl fun t _ => finrank_eq_one_of_isStandardGLFactor t.1.2 (hgl t.2),
      Finset.sum_congr rfl fun t _ => finrank_eq_one_of_isStandardGLFactor t.1.2 (hgl' t.2)] at h3
    simpa using h3
  let σ : {t // P t ≠ ⊥} ≃ {t // P' t ≠ ⊥} := (Equiv.sumCompl T).symm.trans
    ((Equiv.sumCongr σT (Fintype.equivOfCardEq hcard)).trans (Equiv.sumCompl T'))
  have hσ (i) : σ ⟨c i, hbot (hr i)⟩ = ⟨c' i, hbot (hr' i)⟩ := by
    simp only [σ, Equiv.trans_apply]
    rw [Equiv.sumCompl_symm_apply_of_pos (p := T) ⟨i, rfl⟩, Equiv.sumCongr_apply, Sum.map_inl, hσT,
      Equiv.sumCompl_apply_inl]
  have hσ' {t} (ht : ¬T t) : ¬T' (σ t) := by
    simp only [σ, Equiv.trans_apply]
    rw [Equiv.sumCompl_symm_apply_of_neg ht, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.sumCompl_apply_inr]
    exact (Fintype.equivOfCardEq hcard ⟨t, ht⟩).2
  -- the isomorphisms of the factors are put together
  have hall (t : {t // P t ≠ ⊥}) : ∃ f : P t ≃ₗ[ℤ] P' (σ t),
      (∀ j ∈ {j | c j = t}, ∀ x : P t, (x : Λ) = G.root j → (f x : Λ) = G.root j) ∧
      (∀ j ∈ {j | c j = t}, ∀ x, G.coroot j (f x) = G.coroot j x) ∧
      ∀ x y, D.denom * D'.form (f x) (f y) = D'.denom * D.form x y := by
    by_cases ht : T t
    · obtain ⟨t, ht₀⟩ := t
      obtain ⟨i, rfl⟩ := ht
      rw [hσ]
      exact hmatch i
    · rw [hT ht]
      exact exists_equiv_of_isStandardGLFactor t.2 (σ t).2 (hgl ht) (hgl' (hσ' ht))
  choose f hf1 hf2 hf3 using hall
  obtain ⟨φ, hφ⟩ := exists_linearEquiv_of_isInternal (DirectSum.isInternal_ne_bot_iff.2 hP)
    (DirectSum.isInternal_ne_bot_iff.2 hP') σ f
  have htop (x : Λ) : x ∈ ⨆ t : {t // P t ≠ ⊥}, P t :=
    (DirectSum.isInternal_ne_bot_iff.2 hP).submodule_iSup_eq_top ▸ Submodule.mem_top
  refine ⟨φ.toAddEquiv, fun i => (hφ ⟨c i, hbot (hr i)⟩ ⟨_, hr i⟩).trans
      (hf1 ⟨c i, hbot (hr i)⟩ i rfl _ rfl),
    fun i x => ?_, fun x y => bicharacter_eq_of_form_eq hG hD.qRoot_pow hD'.qRoot_pow ?_⟩
  · refine Submodule.iSup_induction (fun t : {t // P t ≠ ⊥} => P t)
      (motive := fun x => G.coroot i (φ x) = G.coroot i x) (htop x) (fun t x hx => ?_) (by simp)
      fun x y hx hy => by rw [map_add, map_add, map_add, hx, hy]
    rw [hφ t ⟨x, hx⟩]
    by_cases hi : c i = t
    · exact hf2 t i hi ⟨x, hx⟩
    · rw [hc i t (Ne.symm hi) x hx, hc' i (σ t) (fun h => hi ?_) _ (f t ⟨x, hx⟩).2]
      have h1 := σ.injective ((Subtype.ext h).trans (hσ i).symm)
      exact (congrArg Subtype.val h1).symm
  · refine Submodule.iSup_induction (fun t : {t // P t ≠ ⊥} => P t)
      (motive := fun x => D.denom * D'.form (φ x) (φ y) = D'.denom * D.form x y) (htop x)
      (fun s x hx => ?_) (by simp)
      fun x x' hx hx' => by simp only [map_add, AddMonoidHom.add_apply, mul_add, hx, hx']
    refine Submodule.iSup_induction (fun t : {t // P t ≠ ⊥} => P t)
      (motive := fun y => D.denom * D'.form (φ x) (φ y) = D'.denom * D.form x y) (htop y)
      (fun t y hy => ?_) (by simp) fun y y' hy hy' => by simp only [map_add, mul_add, hy, hy']
    rw [hφ s ⟨x, hx⟩, hφ t ⟨y, hy⟩]
    rcases eq_or_ne s t with rfl | hst
    · exact hf3 s ⟨x, hx⟩ ⟨y, hy⟩
    · rw [ho s t (fun h => hst (Subtype.ext h)) x hx y hy,
        ho' (σ s) (σ t) (fun h => hst (σ.injective (Subtype.ext h))) _ (f s ⟨x, hx⟩).2 _
          (f t ⟨y, hy⟩).2, mul_zero, mul_zero]

/-- **Standard data exist exactly for the pairs that satisfy the standing assumption.** -/
theorem exists_isStandardBraiding_iff :
    (∃ D : RibbonDatum G ℂ q, IsStandardBraiding D) ↔ SatisfiesRootOfUnityAssumption G q :=
  ⟨fun ⟨_, hD⟩ => ⟨hD.isFrobeniusOrder,
    let ⟨m, c, P, hP, hr, hc, hf, _⟩ := hD.exists_orthogonal_factors
    ⟨m, c, P, hP, hr, hc, fun t => (hf t).imp_left IsStandardGLFactor.isGLFactor⟩⟩,
    exists_isStandardBraiding⟩

end ShortProofs
