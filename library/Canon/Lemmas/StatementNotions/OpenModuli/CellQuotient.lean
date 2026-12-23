/-
Complexes spanned by the cells of a quotient of complexes with monomial actions.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.EquivariantHomotopy

/-!
# Complexes generated over coinvariants

A complex over the coinvariants of complexes `M'` with monomial actions has the same homology if it
has generators over the basis elements of subcomplexes `M` with the homology of the `M'`: it is the
sum of the coinvariants of the `M`.

## Main results

* `StatementNotions.OpenModuli.exists_retraction`: equivariant retractions in characteristic zero.
* `StatementNotions.OpenModuli.IsCoinvariants.isHomologyIso_of_generators`.
-/

universe v

namespace StatementNotions.OpenModuli

open ChainFactorization Submodule Module

variable {K : Type*} [Field K]

section Retraction

variable {G : Type*} [Group G] {B M : Type*} [MulAction G B] [AddCommGroup M] [Module K M]
  {β : Basis B K M} {ρ : Representation K G M}

theorem ne_zero_of_apply_basis {g : G} {b : B} {ε : K} (h : ρ g (β b) = ε • β (g • b)) : ε ≠ 0 := by
  rintro rfl
  rw [zero_smul] at h
  have := congrArg (ρ g⁻¹) h
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
    map_zero] at this
  exact β.ne_zero b this

/-- The coefficients of a translate. -/
theorem repr_apply_smul (hβ : ∀ (g : G) b, ∃ ε : K, ρ g (β b) = ε • β (g • b)) {g : G} {b : B}
    {ε : K} (h : ρ g (β b) = ε • β (g • b)) (x : M) :
    β.repr (ρ g x) (g • b) = ε * β.repr x b := by
  refine LinearMap.congr_fun (f := β.coord (g • b) ∘ₗ ρ g) (g := ε • β.coord b)
    (β.ext fun c => ?_) x
  rw [LinearMap.comp_apply, LinearMap.smul_apply, Basis.coord_apply, Basis.coord_apply]
  by_cases hc : c = b
  · rw [hc, h, LinearEquiv.map_smul, β.repr_self, β.repr_self, Finsupp.smul_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_same]
  · obtain ⟨ε', h'⟩ := hβ g c
    rw [h', LinearEquiv.map_smul, β.repr_self, β.repr_self, Finsupp.smul_apply,
      Finsupp.single_eq_of_ne (fun e => hc (MulAction.injective g e).symm),
      Finsupp.single_eq_of_ne (Ne.symm hc), smul_zero, smul_zero]

variable {B' M' : Type*} [MulAction G B'] [AddCommGroup M'] [Module K M'] {β' : Basis B' K M'}
  {ρ' : Representation K G M'}

/-- An equivariant map to a representation with a basis that is permuted up to scalars has an
equivariant retraction if the images of the basis elements of the source have disjoint supports. -/
theorem exists_retraction [CharZero K] (hβ : ∀ (g : G) b, ∃ ε : K, ρ g (β b) = ε • β (g • b))
    (hβ' : ∀ (g : G) s, ∃ ε : K, ρ' g (β' s) = ε • β' (g • s)) {f : M →ₗ[K] M'}
    (hf : ∀ g x, f (ρ g x) = ρ' g (f x)) (hf0 : ∀ b, f (β b) ≠ 0) {v : B' → B}
    (hv : ∀ (g : G) s, v (g • s) = g • v s) (hfv : ∀ b s, β'.repr (f (β b)) s ≠ 0 → v s = b) :
    ∃ r : M' →ₗ[K] M, (∀ g x, r (ρ' g x) = ρ g (r x)) ∧ ∀ x, r (f x) = x := by
  classical
  let c (b : B) : B' →₀ K := β'.repr (f (β b))
  let r : M' →ₗ[K] M := β'.constr K fun s => ((c (v s)).support.card * c (v s) s)⁻¹ • β (v s)
  have hr (s : B') : r (β' s) = ((c (v s)).support.card * c (v s) s)⁻¹ • β (v s) :=
    β'.constr_basis K _ s
  have hc {g : G} {b : B} {s : B'} {ε ε' : K} (h : ρ g (β b) = ε • β (g • b))
      (h' : ρ' g (β' s) = ε' • β' (g • s)) : ε * c (g • b) (g • s) = ε' * c b s := by
    rw [← repr_apply_smul hβ' h', ← hf, h, LinearMap.map_smul, LinearEquiv.map_smul,
      Finsupp.smul_apply, smul_eq_mul]
  have hcard (g : G) (b : B) : (c (g • b)).support.card = (c b).support.card := by
    obtain ⟨ε, h⟩ := hβ g b
    have hs (s : B') : g • s ∈ (c (g • b)).support ↔ s ∈ (c b).support := by
      obtain ⟨ε', h'⟩ := hβ' g s
      have h₁ := hc h h'
      rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, not_iff_not]
      constructor <;> intro h₂
      · rw [h₂, mul_zero] at h₁
        exact (mul_eq_zero.1 h₁.symm).resolve_left (ne_zero_of_apply_basis h')
      · rw [h₂, mul_zero] at h₁
        exact (mul_eq_zero.1 h₁).resolve_left (ne_zero_of_apply_basis h)
    refine (Finset.card_nbij (g • ·) (fun s h => (hs s).2 h) (MulAction.injective g).injOn
      fun s h => ⟨g⁻¹ • s, (hs _).1 ?_, smul_inv_smul g s⟩).symm
    rwa [smul_inv_smul]
  refine ⟨r, fun g x => ?_, fun x => ?_⟩
  · refine LinearMap.congr_fun (f := r ∘ₗ ρ' g) (g := ρ g ∘ₗ r) (β'.ext fun s => ?_) x
    obtain ⟨ε', h'⟩ := hβ' g s
    obtain ⟨ε, h⟩ := hβ g (v s)
    have h₁ := hc h h'
    have h₂ := ne_zero_of_apply_basis h
    have h₃ := ne_zero_of_apply_basis h'
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h', LinearMap.map_smul, hr, hr,
      LinearMap.map_smul, h, hv, hcard, smul_smul, smul_smul]
    congr 1
    rw [mul_inv, mul_inv, mul_left_comm, mul_assoc]
    congr 1
    by_cases h₄ : c (v s) s = 0
    · rw [h₄, mul_zero] at h₁
      rw [h₄, (mul_eq_zero.1 h₁).resolve_left h₂, inv_zero, mul_zero, zero_mul]
    · have h₅ : c (g • v s) (g • s) ≠ 0 := fun h => by
        rw [h, mul_zero] at h₁
        exact mul_ne_zero h₃ h₄ h₁.symm
      field_simp
      rw [← h₁, mul_comm]
  · refine LinearMap.congr_fun (f := r ∘ₗ f) (g := LinearMap.id) (β.ext fun b => ?_) x
    rw [LinearMap.comp_apply, LinearMap.id_apply, ← β'.linearCombination_repr (f (β b)),
      Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    have h₁ : ((c b).support.card : K) ≠ 0 := by
      rw [Nat.cast_ne_zero, Finset.card_ne_zero, Finsupp.support_nonempty_iff]
      exact fun h => hf0 b (β'.repr.map_eq_zero_iff.1 h)
    have h₂ : ∀ s ∈ (c b).support, r (c b s • β' s) = ((c b).support.card : K)⁻¹ • β b :=
      fun s hs => by
        have hs := Finsupp.mem_support_iff.1 hs
        rw [LinearMap.map_smul, hr, hfv b s hs, smul_smul, mul_inv, mul_comm, mul_assoc,
          inv_mul_cancel₀ hs, mul_one]
    rw [Finset.sum_congr rfl h₂, Finset.sum_const, ← Nat.cast_smul_eq_nsmul K, smul_smul,
      mul_inv_cancel₀ h₁, one_smul]

end Retraction

variable {I : Type*} {G : I → Type*} [∀ i, Group (G i)] {M M' : I → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] [∀ i, AddCommGroup (M' i)] [∀ i, Module K (M' i)]
  {Q Q' : Type v} [AddCommGroup Q] [Module K Q] [AddCommGroup Q'] [Module K Q']
  {B : I → Type*} [∀ i, MulAction (G i) (B i)] {β : ∀ i, Basis (B i) K (M i)} {χ : ∀ i, G i → K}
  {ρ : ∀ i, Representation K (G i) (M i)} {ρ' : ∀ i, Representation K (G i) (M' i)}
  {p' : ∀ i, M' i →ₗ[K] Q'} {f : ∀ i, M i →ₗ[K] M' i} {r : ∀ i, M' i →ₗ[K] M i} {φ : Q →ₗ[K] Q'}
  {J : I → Type*} {a : ∀ i, J i → Q} {b : ∀ i, J i → B i}

/-- Let `Q'` be the sum of the coinvariants of the representations `M' i`, and `M i` retracts of
these with bases `β i` that are permuted up to scalars. A module `Q` over `Q'` is the sum of the
coinvariants of the `M i` if it has generators `a i j` that lie over the images of the basis
elements `b i j`, which meet all orbits, generators over the same orbit are proportional, and none
of them becomes zero in `Q'`. -/
theorem IsCoinvariants.exists_of_generators (hp' : IsCoinvariants χ ρ' p')
    (hβ : ∀ i (g : G i) c, ∃ ε : K, ρ i g (β i c) = ε • β i (g • c))
    (hf : ∀ i g x, f i (ρ i g x) = ρ' i g (f i x)) (hr : ∀ i g x, r i (ρ' i g x) = ρ i g (r i x))
    (hrf : ∀ i x, r i (f i x) = x) (ha : span K (⋃ i, Set.range (a i)) = ⊤)
    (hφ : ∀ i j, ∃ k : K, k ≠ 0 ∧ φ (a i j) = k • p' i (f i (β i (b i j))))
    (hb : ∀ i c, ∃ (j : J i) (g : G i), b i j = g • c)
    (ha' : ∀ i (j j' : J i) (g : G i), b i j' = g • b i j → ∃ k : K, a i j' = k • a i j)
    (h0 : ∀ i j, φ (a i j) = 0 → a i j = 0) :
    ∃ p : ∀ i, M i →ₗ[K] Q, IsCoinvariants χ ρ p ∧ ∀ i x, φ (p i x) = p' i (f i x) := by
  have hinj {i : I} {j : J i} {x : Q} (hx : ∃ k : K, x = k • a i j) (hx' : φ x = 0) : x = 0 := by
    obtain ⟨k, rfl⟩ := hx
    rw [map_smul, smul_eq_zero] at hx'
    rcases hx' with h | h
    · rw [h, zero_smul]
    · rw [h0 i j h, smul_zero]
  have hq (i : I) (c : B i) : ∃ q : Q, φ q = p' i (f i (β i c)) ∧
      ∃ (j : J i) (g : G i), b i j = g • c ∧ ∃ k : K, q = k • a i j := by
    obtain ⟨j, g, hj⟩ := hb i c
    obtain ⟨k, hk, hk'⟩ := hφ i j
    obtain ⟨ε, hε⟩ := hβ i g c
    refine ⟨(χ i g⁻¹ * ε * k⁻¹) • a i j, ?_, j, g, hj, _, rfl⟩
    have h := hp'.apply_act i g⁻¹ (f i (ρ i g (β i c)))
    rw [← hf, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply, hε,
      map_smul, map_smul, ← hj] at h
    rw [h, map_smul, hk', smul_smul, smul_smul, mul_assoc, mul_assoc, inv_mul_cancel₀ hk, mul_one]
  choose q hq j g hj k hk using hq
  let p (i : I) : M i →ₗ[K] Q := (β i).constr K (q i)
  have hp (i : I) (c : B i) : p i (β i c) = q i c := (β i).constr_basis K _ c
  have hφp (i : I) (x : M i) : φ (p i x) = p' i (f i x) := LinearMap.congr_fun
    (f := φ ∘ₗ p i) (g := p' i ∘ₗ f i) ((β i).ext fun c => by
      rw [LinearMap.comp_apply, hp, hq, LinearMap.comp_apply]) x
  refine ⟨p, ⟨fun i g' x => ?_, fun {N} _ _ F F' h => ?_, fun {N} _ _ F hF => ?_⟩, hφp⟩
  · refine LinearMap.congr_fun (f := p i ∘ₗ ρ i g') (g := χ i g' • p i) ((β i).ext fun c => ?_) x
    rw [LinearMap.comp_apply, LinearMap.smul_apply, ← sub_eq_zero]
    refine hinj (j := j i c) ?_ ?_
    · obtain ⟨ε, hε⟩ := hβ i g' c
      obtain ⟨k', hk'⟩ := ha' i (j i c) (j i (g' • c)) (g i (g' • c) * g' * (g i c)⁻¹) (by
        rw [hj, hj, mul_smul, inv_smul_smul, mul_smul])
      refine ⟨ε * k i (g' • c) * k' - χ i g' * k i c, ?_⟩
      rw [hε, map_smul, hp, hp, hk, hk', hk i c, sub_smul]
      simp only [smul_smul, mul_assoc]
    · rw [map_sub, map_smul, hφp, hφp, hf, hp'.apply_act, sub_self]
  · refine LinearMap.ext_on ha ?_
    rintro _ ⟨_, ⟨i, rfl⟩, j', rfl⟩
    obtain ⟨k', -, hk'⟩ := hφ i j'
    have h₁ : a i j' - k' • p i (β i (b i j')) = 0 := by
      refine hinj (j := j') ?_ ?_
      · obtain ⟨k'', hk''⟩ := ha' i j' (j i (b i j')) (g i (b i j')) (hj _ _)
        refine ⟨1 - k' * k i (b i j') * k'', ?_⟩
        rw [hp, hk, hk'', sub_smul, one_smul]
        simp only [smul_smul, mul_assoc]
      · rw [map_sub, map_smul, hφp, hk', sub_self]
    rw [sub_eq_zero.1 h₁, map_smul, map_smul, h]
  · obtain ⟨F', hF'⟩ := hp'.exists_desc (fun i => F i ∘ₗ r i) fun i g' x => by
      rw [LinearMap.comp_apply, hr, hF, LinearMap.comp_apply]
    refine ⟨F' ∘ₗ φ, fun i x => ?_⟩
    rw [LinearMap.comp_apply, hφp, hF', LinearMap.comp_apply, hrf]

/-- A map from a complex with such generators to the coinvariants of complexes `M' i` with monomial
actions is an isomorphism in homology if the basis elements `β i` span subcomplexes of the `M' i`
with the same homology and have disjoint supports. -/
theorem IsCoinvariants.isHomologyIso_of_generators [CharZero K] {B' : I → Type*}
    [∀ i, MulAction (G i) (B' i)] {β' : ∀ i, Basis (B' i) K (M' i)} (hp' : IsCoinvariants χ ρ' p')
    {deg : ∀ i, B i → ℕ} {deg' : ∀ i, B' i → ℕ} {D : ∀ i, M i →ₗ[K] M i} {D' : ∀ i, M' i →ₗ[K] M' i}
    (h : ∀ i, IsMonomialComplex (β i) (ρ i) (deg i) (D i))
    (h' : ∀ i, IsMonomialComplex (β' i) (ρ' i) (deg' i) (D' i)) {DQ : Q →ₗ[K] Q} {DQ' : Q' →ₗ[K] Q'}
    (hD' : ∀ i x, DQ' (p' i x) = p' i (D' i x)) (hf : ∀ i g x, f i (ρ i g x) = ρ' i g (f i x))
    (hdeg : ∀ i c, f i (β i c) ∈ span K (β' i '' {s | deg' i s ≤ deg i c}))
    (hfD : ∀ i, IsHomologyIso (D i) (D' i) (f i)) (hf0 : ∀ i c, f i (β i c) ≠ 0)
    {v : ∀ i, B' i → B i} (hv : ∀ i (g : G i) s, v i (g • s) = g • v i s)
    (hfv : ∀ i c s, (β' i).repr (f i (β i c)) s ≠ 0 → v i s = c) (hφD : φ ∘ₗ DQ = DQ' ∘ₗ φ)
    (ha : span K (⋃ i, Set.range (a i)) = ⊤)
    (hφ : ∀ i j, ∃ k : K, k ≠ 0 ∧ φ (a i j) = k • p' i (f i (β i (b i j))))
    (hb : ∀ i c, ∃ (j : J i) (g : G i), b i j = g • c)
    (ha' : ∀ i (j j' : J i) (g : G i), b i j' = g • b i j → ∃ k : K, a i j' = k • a i j)
    (h0 : ∀ i j, φ (a i j) = 0 → a i j = 0) : IsHomologyIso DQ DQ' φ := by
  choose r hr hrf using fun i => exists_retraction (h i).apply_basis (h' i).apply_basis (hf i)
    (hf0 i) (hv i) (hfv i)
  obtain ⟨p, hp, hφp⟩ := hp'.exists_of_generators (fun i => (h i).apply_basis) hf hr hrf ha hφ hb
    ha' h0
  obtain ⟨ψ, hψ⟩ := hp'.exists_desc (fun i => p i ∘ₗ r i) fun i g x => by
    rw [LinearMap.comp_apply, hr, hp.apply_act, LinearMap.comp_apply]
  have hφi : Function.Injective φ := Function.LeftInverse.injective (g := ψ) fun x =>
    LinearMap.congr_fun (f := ψ ∘ₗ φ) (g := LinearMap.id) (hp.hom_ext fun i x => by
      rw [LinearMap.comp_apply, hφp, hψ, LinearMap.comp_apply, hrf, LinearMap.id_apply]) x
  refine hp.isHomologyIso hp' h h' (fun i x => hφi ?_) hD' hf hdeg hfD hφp
  rw [hφp, ← LinearMap.comp_apply, hφD, LinearMap.comp_apply, hφp, hD']
  exact congrArg (p' i) (LinearMap.congr_fun (hfD i).1 x).symm

end StatementNotions.OpenModuli
