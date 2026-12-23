import Canon.NumberTheory.Automorphic.TraceFormula.Parabolic
import Canon.RepresentationTheory.Smooth.ParabolicLevi.Basic
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix

noncomputable section

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N)

/-- Langlands' Weyl set `W(𝔞_P, 𝔞_{P'})`: the linear isomorphisms `𝔞_P ≃ 𝔞_{P'}` (`𝔞_P` cut out by
the roots `Θ`) that are restrictions to `𝔞_P` of elements of `W₀`, acting on `𝔞₀`.
See more: arthur-intro-trace-formula, §7, p. 33, prose.
See more: clay-harmonic-analysis-trace-formula, §7, unnumbered.
Catalogue: nt-def-langlands-weyl-sets-for-a-pair-of-parabolic-subgroups. -/
def langlandsWeylSet (Θ Θ' : Set ι) :
    Set (P.rootVanishingSubspace Θ ≃ₗ[ℝ] P.rootVanishingSubspace Θ') :=
  {e | ∃ w : P.weylGroup, ∀ H : P.rootVanishingSubspace Θ,
    (e H : N) = Equiv.coweightEquiv P P w.1 H}

namespace Base

variable {P} (b : P.Base)

open Classical in
/-- The simple coweight `ϖ_α^∨ = Σ_β (C⁻¹)_{βα} β^∨ ∈ 𝔞₀^G`: the basis `Δ̂₀^∨` of `𝔞₀^G` dual
to `Δ₀`.
See more: arthur-intro-trace-formula, §5, unnumbered, p. 25.
See more: clay-harmonic-analysis-trace-formula, §5, unnumbered, p. 25.
Catalogue: nt-def-root-system-and-weyl-group-of-a-reductive-group. -/
def simpleCoweight (i : b.support) : N :=
  ∑ j : b.support, (b.cartanMatrixIn ℝ)⁻¹ j i • P.coroot j

open Classical in
/-- The projection `H ↦ H_P` of `𝔞₀ = 𝔞_P ⊕ 𝔞₀^P` onto `𝔞_P` (`Θ = Δ₀^P`):
`H_P = H − Σ_{δ, ε ∈ Θ} (C_Θ⁻¹)_{εδ} δ(H) ε^∨`.
See more: arthur-intro-trace-formula, §5, unnumbered, p. 26.
See more: clay-harmonic-analysis-trace-formula, §5, unnumbered, p. 26.
Catalogue: nt-def-the-bases-p-hat-p-of-a-p-g-and-their-dual-bases-p-hat-p. -/
def parabolicProjection (Θ : Set b.support) : Module.End ℝ N :=
  1 - ∑ δ : Θ, ∑ ε : Θ, ((b.cartanMatrixIn ℝ).submatrix Subtype.val Subtype.val)⁻¹ ε δ •
    (P.toLinearMap (P.root δ.1.1)).smulRight (P.coroot ε.1.1)

open Classical in
/-- The restriction `λ ↦ λ_P = λ|_{𝔞_P}` into `𝔞_P^* ⊆ 𝔞₀^*` (zero on `𝔞₀^P`), the transpose of
`H ↦ H_P`: `λ_P = λ − Σ_{δ, ε ∈ Θ} (C_Θ⁻¹)_{εδ} λ(ε^∨) δ`.
See more: arthur-intro-trace-formula, §5, unnumbered, p. 25.
See more: clay-harmonic-analysis-trace-formula, §5, unnumbered, p. 25.
Catalogue: nt-def-roots-of-a-parabolic-subgroup. -/
def parabolicRestriction (Θ : Set b.support) : Module.End ℝ M :=
  1 - ∑ δ : Θ, ∑ ε : Θ, ((b.cartanMatrixIn ℝ).submatrix Subtype.val Subtype.val)⁻¹ ε δ •
    (P.toLinearMap.flip (P.coroot ε.1.1)).smulRight (P.root δ.1.1)

/-- The roots `Φ_P ⊆ 𝔞_P^*` of `(P, A_P)`, `Θ = Δ₀^P`: the nonzero restrictions `β_P` of the
positive roots `β ∈ Φ₀` (those of `N_P`), a set of forms.
See more: arthur-intro-trace-formula, §5, unnumbered, p. 25.
See more: clay-harmonic-analysis-trace-formula, §5, unnumbered, p. 25.
Catalogue: nt-def-roots-of-a-parabolic-subgroup. -/
def parabolicRoots (Θ : Set b.support) : Set M :=
  {x | x ≠ 0 ∧ ∃ i, b.IsPos i ∧ x = b.parabolicRestriction Θ (P.root i)}

open Classical in
/-- `ρ_P = ½ Σ_{α ∈ Φ_P} (dim 𝔫_α) α = ½ Σ_{β ∈ Φ₀} m_β β_P`, `m_β = dim 𝔤_β` the root-space
dimensions (`1` for split `G`); the roots of `M_P` restrict to `0`.
See more: arthur-intro-trace-formula, §5, unnumbered, p. 25.
See more: clay-harmonic-analysis-trace-formula, §5, unnumbered, p. 25.
Catalogue: nt-def-rho-the-half-sum-of-positive-roots. -/
def parabolicRho [Fintype ι] (m : ι → ℕ) (Θ : Set b.support) : M :=
  (1 / 2 : ℝ) • ∑ i ∈ Finset.univ.filter (fun i => b.IsPos i),
    (m i : ℝ) • b.parabolicRestriction Θ (P.root i)

/-- `Δ_P`: the simple root `α ∈ Δ₀ ∖ Δ₀^P` restricted to `𝔞_P`, `α_P ∈ 𝔞_P^* ⊆ 𝔞₀^*`.
See more: arthur-intro-trace-formula, §5, unnumbered, p. 26.
See more: clay-harmonic-analysis-trace-formula, §5, unnumbered, p. 26.
Catalogue: nt-def-the-bases-p-hat-p-of-a-p-g-and-their-dual-bases-p-hat-p. -/
def parabolicSimpleRoot (Θ : Set b.support) (i : {i : b.support // i ∉ Θ}) : M :=
  b.parabolicRestriction Θ (P.root i.1.1)

/-- `Δ_P^∨`: the projection `(α^∨)_P ∈ 𝔞_P^G` of the coroot of `α ∈ Δ₀ ∖ Δ₀^P`; the basis of
`𝔞_P^G` dual to `Δ̂_P = {ϖ_α | α ∈ Δ₀ ∖ Δ₀^P}`.
See more: arthur-intro-trace-formula, §5, unnumbered, p. 26.
See more: clay-harmonic-analysis-trace-formula, §5, unnumbered, p. 26.
Catalogue: nt-def-the-bases-p-hat-p-of-a-p-g-and-their-dual-bases-p-hat-p. -/
def parabolicSimpleCoroot (Θ : Set b.support) (i : {i : b.support // i ∉ Θ}) : N :=
  b.parabolicProjection Θ (P.coroot i.1.1)

/-- The positive chamber `(𝔞_P^*)^+`: the `Λ ∈ 𝔞_P^*` (zero on `𝔞₀^P`) with `Λ(α^∨) > 0` for
every `α ∈ Δ_P`. For `P = G` it is `𝔞_G^*`.
See more: arthur-intro-trace-formula, §7, p. 34, prose.
See more: clay-harmonic-analysis-trace-formula, §7, unnumbered.
Catalogue: nt-def-positive-weyl-chamber. -/
def positiveChamber (Θ : Set b.support) : Set M :=
  {Λ | (∀ δ ∈ Θ, P.toLinearMap Λ (P.coroot δ) = 0) ∧
    ∀ i : {i : b.support // i ∉ Θ}, 0 < P.toLinearMap Λ (b.parabolicSimpleCoroot Θ i)}

/-- `W(P₁; P)` (`Θ₁ = Δ₀^{P₁}`, `Θ = Δ₀^P`): the `s ∈ W(𝔞_{P₁}, 𝔞_{P₁'})`, `P₁' ⊆ P` standard, with
`s⁻¹α = α ∘ s ∈ Φ_{P₁}` for every `α ∈ Δ_{P₁'}^P`; as maps `𝔞_{P₁} → 𝔞₀`.
See more: arthur-intro-trace-formula, §11, unnumbered, p. 59.
See more: clay-harmonic-analysis-trace-formula, §11, unnumbered, p. 59.
Catalogue: nt-def-the-weyl-set-w-p1-p. -/
def parabolicWeylSet (Θ₁ Θ : Set b.support) :
    Set (P.rootVanishingSubspace (Subtype.val '' Θ₁) →ₗ[ℝ] N) :=
  {f | ∃ Θ' ⊆ Θ, ∃ s ∈ P.langlandsWeylSet (Subtype.val '' Θ₁) (Subtype.val '' Θ'),
    f = (P.rootVanishingSubspace (Subtype.val '' Θ')).subtype ∘ₗ s.toLinearMap ∧
    ∀ i : {i : b.support // i ∉ Θ'}, i.1 ∈ Θ → ∃ φ ∈ b.parabolicRoots Θ₁,
      ∀ H : P.rootVanishingSubspace (Subtype.val '' Θ₁),
        P.toLinearMap φ H = P.toLinearMap (b.parabolicSimpleRoot Θ' i) (s H)}

end Base

end RootPairing

namespace Matrix.GeneralLinearGroup

variable {n : ℕ} (c : Composition n)

/-- The embedding `𝔞_P = ℝ^p ↪ 𝔞₀ = ℝ^n`, `t ↦ (t₁, …, t₁, …, t_p, …, t_p)` (`t_k` repeated `n_k`
times) for the standard parabolic of `c = (n₁, …, n_p)`.
See more: arthur-intro-trace-formula, §5, unnumbered, p. 28.
See more: clay-harmonic-analysis-trace-formula, §5, unnumbered, p. 28.
Catalogue: nt-con-explicit-embedding-a-p-a0-and-the-sets-0-p-p-for-gl-n. -/
def standardSplitComponentEmbedding : (Fin c.length → ℝ) →ₗ[ℝ] Fin n → ℝ :=
  LinearMap.funLeft ℝ ℝ c.index

/-- `Δ₀^P` for `GL(n)`: the simple roots `β_i = e_i^* − e_{i+1}^*` vanishing on `𝔞_P`.
See more: arthur-intro-trace-formula, §5, unnumbered, p. 28.
See more: clay-harmonic-analysis-trace-formula, §5, unnumbered, p. 28.
Catalogue: nt-con-explicit-embedding-a-p-a0-and-the-sets-0-p-p-for-gl-n. -/
def standardLeviSimpleRoots : Set (Module.Dual ℝ (Fin n → ℝ)) :=
  {f | ∃ i j : Fin n, (j : ℕ) = i + 1 ∧
    f = (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i - LinearMap.proj j) ∧
    f ∘ₗ standardSplitComponentEmbedding c = 0}

/-- `Δ_P` for `GL(n)`: the restrictions to `𝔞_P = ℝ^p` of the `β_i ∈ Δ₀ ∖ Δ₀^P` (the nonzero ones).
See more: arthur-intro-trace-formula, §5, unnumbered, p. 28.
See more: clay-harmonic-analysis-trace-formula, §5, unnumbered, p. 28.
Catalogue: nt-con-explicit-embedding-a-p-a0-and-the-sets-0-p-p-for-gl-n. -/
def standardParabolicSimpleRoots : Set (Module.Dual ℝ (Fin c.length → ℝ)) :=
  {g | g ≠ 0 ∧ ∃ i j : Fin n, (j : ℕ) = i + 1 ∧
    g = (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i - LinearMap.proj j) ∘ₗ
      standardSplitComponentEmbedding c}

/-- The root pairing of `GL(n)` over `ℝ` (type `A_{n−1}`), `𝔞₀^* = (ℝ^n)^*`, `𝔞₀ = ℝ^n`: the roots
`e_i^* − e_j^*` and coroots `e_i − e_j`, `i ≠ j`, indexed by the pair `(i, j)`; the reflection of
`(i, j)` swaps the coordinates `i` and `j`.
See more: arthur-intro-trace-formula, §5, unnumbered example (G = GL(n)), pp. 26-27.
See more: arthur-intro-trace-formula, §5, unnumbered, p. 28.
See more: clay-harmonic-analysis-trace-formula, §5, unnumbered example (G = GL(n)), pp. 26-27.
See more: clay-harmonic-analysis-trace-formula, §5, unnumbered, p. 28.
Catalogue: nt-con-explicit-embedding-a-p-a0-and-the-sets-0-p-p-for-gl-n. -/
def rootPairing (n : ℕ) :
    RootPairing {p : Fin n × Fin n // p.1 ≠ p.2} ℝ (Module.Dual ℝ (Fin n → ℝ))
      (Fin n → ℝ) where
  toLinearMap := (Module.Dual.eval ℝ (Fin n → ℝ)).flip
  root := ⟨fun p =>
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) p.1.1 - LinearMap.proj p.1.2,
    fun ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ h => by
      have h1 := LinearMap.congr_fun h (Pi.single a 1)
      have h2 := LinearMap.congr_fun h (Pi.single b 1)
      simp only [LinearMap.sub_apply, LinearMap.proj_apply, Pi.single_apply] at h1 h2
      simp only [ne_eq] at hab hcd
      simp only [Subtype.mk.injEq, Prod.mk.injEq]
      clear h
      split_ifs at h1 h2 <;> subst_vars <;>
        first
        | exact ⟨rfl, rfl⟩
        | exact absurd rfl hab
        | exact absurd rfl hcd
        | (norm_num at h1 <;> norm_num at h2)⟩
  coroot := ⟨fun p => Pi.single p.1.1 1 - Pi.single p.1.2 1,
    fun ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ h => by
      have h1 := congr_fun h a
      have h2 := congr_fun h b
      simp only [Pi.sub_apply, Pi.single_apply] at h1 h2
      simp only [ne_eq] at hab hcd
      simp only [Subtype.mk.injEq, Prod.mk.injEq]
      clear h
      split_ifs at h1 h2 <;> subst_vars <;>
        first
        | exact ⟨rfl, rfl⟩
        | exact absurd rfl hab
        | exact absurd rfl hcd
        | (norm_num at h1 <;> norm_num at h2)⟩
  root_coroot_two := fun ⟨⟨a, b⟩, hab⟩ => by
    change (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a - LinearMap.proj b :
      Module.Dual ℝ (Fin n → ℝ)) (Pi.single a 1 - Pi.single b 1) = 2
    simp [hab, Ne.symm hab]
    norm_num
  reflectionPerm p :=
    (Equiv.prodCongr (Equiv.swap p.1.1 p.1.2) (Equiv.swap p.1.1 p.1.2)).subtypeEquiv
      fun _ => (Equiv.swap p.1.1 p.1.2).injective.ne_iff.symm
  reflectionPerm_root := fun ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ => LinearMap.ext fun x => by
    change (x c - x d) - ((Pi.single a (1 : ℝ) - Pi.single b 1 : Fin n → ℝ) c -
      (Pi.single a (1 : ℝ) - Pi.single b 1 : Fin n → ℝ) d) * (x a - x b) =
      x (Equiv.swap a b c) - x (Equiv.swap a b d)
    simp only [ne_eq] at hab hcd
    simp only [Pi.sub_apply, Pi.single_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all <;> ring
  reflectionPerm_coroot := fun ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ => by
    ext k
    change (Pi.single c (1 : ℝ) - Pi.single d 1 : Fin n → ℝ) k -
      ((Pi.single c (1 : ℝ) - Pi.single d 1 : Fin n → ℝ) a -
        (Pi.single c (1 : ℝ) - Pi.single d 1 : Fin n → ℝ) b) *
        (Pi.single a (1 : ℝ) - Pi.single b 1 : Fin n → ℝ) k =
      (Pi.single (Equiv.swap a b c) (1 : ℝ) - Pi.single (Equiv.swap a b d) 1 : Fin n → ℝ) k
    have hσ : ∀ e, (Pi.single (Equiv.swap a b e) (1 : ℝ) : Fin n → ℝ) k =
        (Pi.single e (1 : ℝ) : Fin n → ℝ) (Equiv.swap a b k) := fun e => by
      simp only [Pi.single_apply, Equiv.swap_apply_eq_iff]
    rw [show (Pi.single (Equiv.swap a b c) (1 : ℝ) - Pi.single (Equiv.swap a b d) 1 :
        Fin n → ℝ) k = (Pi.single c (1 : ℝ) - Pi.single d 1 : Fin n → ℝ) (Equiv.swap a b k) by
      simp only [Pi.sub_apply, hσ]]
    generalize (Pi.single c (1 : ℝ) - Pi.single d 1 : Fin n → ℝ) = v
    simp only [ne_eq] at hab
    simp only [Pi.sub_apply, Pi.single_apply]
    by_cases hka : k = a
    · subst hka
      simp [hab]
    by_cases hkb : k = b
    · subst hkb
      simp [Ne.symm hab]
    · rw [Equiv.swap_apply_of_ne_of_ne hka hkb]
      simp [hka, hkb]

/-- The standard base `Δ₀ = {β_i = e_i^* − e_{i+1}^*}` of `GL(n)` (upper triangular Borel `P₀`):
the indices `(i, i + 1)`.
See more: arthur-intro-trace-formula, §5, unnumbered example (G = GL(n)), pp. 26-27.
See more: arthur-intro-trace-formula, §5, unnumbered, p. 28.
See more: clay-harmonic-analysis-trace-formula, §5, unnumbered example (G = GL(n)), pp. 26-27.
See more: clay-harmonic-analysis-trace-formula, §5, unnumbered, p. 28.
Catalogue: nt-con-explicit-embedding-a-p-a0-and-the-sets-0-p-p-for-gl-n. -/
def standardBase (n : ℕ) : (rootPairing n).Base where
  support := Finset.univ.filter fun p => (p.1.2 : ℕ) = p.1.1 + 1
  linearIndepOn_root := by
    refine LinearIndependent.of_comp (LinearMap.pi fun m => Module.Dual.eval ℝ (Fin n → ℝ)
      fun j => if j ≤ m then (1 : ℝ) else 0) ?_
    have h : (LinearMap.pi fun m => Module.Dual.eval ℝ (Fin n → ℝ)
        fun j => if j ≤ m then (1 : ℝ) else 0) ∘
          (fun i : ((Finset.univ.filter fun p : {p : Fin n × Fin n // p.1 ≠ p.2} =>
            (p.1.2 : ℕ) = p.1.1 + 1 : Finset {p : Fin n × Fin n // p.1 ≠ p.2}) :
              Set {p : Fin n × Fin n // p.1 ≠ p.2}) => (rootPairing n).root i) =
        (fun m : Fin n => (Pi.single m (1 : ℝ) : Fin n → ℝ)) ∘ fun i => i.1.1.1 := by
      funext ⟨⟨⟨k, l⟩, hkl⟩, hi⟩ m
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      change (if k ≤ m then (1 : ℝ) else 0) - (if l ≤ m then 1 else 0) =
        (Pi.single k (1 : ℝ) : Fin n → ℝ) m
      rw [Pi.single_apply]
      simp only [Fin.le_def, Fin.ext_iff]
      split_ifs <;> first | (exfalso; omega) | norm_num
    rw [h]
    refine (Pi.linearIndependent_single_one (Fin n) ℝ).comp _ ?_
    rintro ⟨⟨⟨k, l⟩, hkl⟩, hi⟩ ⟨⟨⟨k', l'⟩, hkl'⟩, hi'⟩ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi' h
    subst h
    have : l = l' := Fin.ext (by omega)
    subst this
    rfl
  linearIndepOn_coroot := by
    refine LinearIndependent.of_comp (LinearMap.pi fun m =>
      ∑ j ∈ Finset.univ.filter (· ≤ m), LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) ?_
    have h : (LinearMap.pi fun m =>
      ∑ j ∈ Finset.univ.filter (· ≤ m), LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) ∘
          (fun i : ((Finset.univ.filter fun p : {p : Fin n × Fin n // p.1 ≠ p.2} =>
            (p.1.2 : ℕ) = p.1.1 + 1 : Finset {p : Fin n × Fin n // p.1 ≠ p.2}) :
              Set {p : Fin n × Fin n // p.1 ≠ p.2}) => (rootPairing n).coroot i) =
        (fun m : Fin n => (Pi.single m (1 : ℝ) : Fin n → ℝ)) ∘ fun i => i.1.1.1 := by
      funext ⟨⟨⟨k, l⟩, hkl⟩, hi⟩ m
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      change (∑ j ∈ Finset.univ.filter (· ≤ m), LinearMap.proj (R := ℝ)
        (φ := fun _ : Fin n => ℝ) j) (Pi.single k 1 - Pi.single l 1) =
          (Pi.single k (1 : ℝ) : Fin n → ℝ) m
      simp only [LinearMap.sum_apply, LinearMap.proj_apply, Pi.sub_apply,
        Pi.single_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_filter,
        Finset.mem_univ, true_and]
      simp only [Fin.le_def, Fin.ext_iff]
      split_ifs <;> first | (exfalso; omega) | norm_num
    rw [h]
    refine (Pi.linearIndependent_single_one (Fin n) ℝ).comp _ ?_
    rintro ⟨⟨⟨k, l⟩, hkl⟩, hi⟩ ⟨⟨⟨k', l'⟩, hkl'⟩, hi'⟩ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi' h
    subst h
    have : l = l' := Fin.ext (by omega)
    subst this
    rfl
  root_mem_or_neg_mem := fun ⟨⟨a, b⟩, hab⟩ => by
    have tele : ∀ (S : AddSubmonoid (Module.Dual ℝ (Fin n → ℝ))), (∀ k l : Fin n,
        (l : ℕ) = k + 1 → (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k -
          LinearMap.proj l : Module.Dual ℝ (Fin n → ℝ)) ∈ S) → ∀ k l : Fin n, k < l →
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k -
          LinearMap.proj l : Module.Dual ℝ (Fin n → ℝ)) ∈ S := by
      intro S hS k l hkl
      obtain ⟨m, hm⟩ : ∃ m, (l : ℕ) = k + m + 1 := ⟨l - k - 1, by rw [Fin.lt_def] at hkl; omega⟩
      induction m generalizing l with
      | zero => exact hS k l hm
      | succ m ih =>
        have := add_mem (ih ⟨k + m + 1, by omega⟩ (by rw [Fin.lt_def]; simp) rfl)
          (hS ⟨k + m + 1, by omega⟩ l (by simp; omega))
        rwa [sub_add_sub_cancel] at this
    have hS : ∀ k l : Fin n, (l : ℕ) = k + 1 →
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k - LinearMap.proj l :
          Module.Dual ℝ (Fin n → ℝ)) ∈ AddSubmonoid.closure ((rootPairing n).root ''
            ↑(Finset.univ.filter fun p : {p : Fin n × Fin n // p.1 ≠ p.2} =>
              (p.1.2 : ℕ) = p.1.1 + 1)) := fun k l hkl =>
      AddSubmonoid.subset_closure ⟨⟨(k, l), fun h => by simp only at h; subst h; omega⟩,
        by simp [hkl], rfl⟩
    rcases lt_or_gt_of_ne hab with h | h
    · exact Or.inl (tele _ hS a b h)
    · refine Or.inr ?_
      change -(LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a - LinearMap.proj b :
        Module.Dual ℝ (Fin n → ℝ)) ∈ _
      rw [neg_sub]
      exact tele _ hS b a h
  coroot_mem_or_neg_mem := fun ⟨⟨a, b⟩, hab⟩ => by
    have tele : ∀ (S : AddSubmonoid (Fin n → ℝ)), (∀ k l : Fin n, (l : ℕ) = k + 1 →
        (Pi.single k (1 : ℝ) - Pi.single l 1 : Fin n → ℝ) ∈ S) → ∀ k l : Fin n, k < l →
        (Pi.single k (1 : ℝ) - Pi.single l 1 : Fin n → ℝ) ∈ S := by
      intro S hS k l hkl
      obtain ⟨m, hm⟩ : ∃ m, (l : ℕ) = k + m + 1 := ⟨l - k - 1, by rw [Fin.lt_def] at hkl; omega⟩
      induction m generalizing l with
      | zero => exact hS k l hm
      | succ m ih =>
        have := add_mem (ih ⟨k + m + 1, by omega⟩ (by rw [Fin.lt_def]; simp) rfl)
          (hS ⟨k + m + 1, by omega⟩ l (by simp; omega))
        rwa [sub_add_sub_cancel] at this
    have hS : ∀ k l : Fin n, (l : ℕ) = k + 1 →
        (Pi.single k (1 : ℝ) - Pi.single l 1 : Fin n → ℝ) ∈
          AddSubmonoid.closure ((rootPairing n).coroot ''
            ↑(Finset.univ.filter fun p : {p : Fin n × Fin n // p.1 ≠ p.2} =>
              (p.1.2 : ℕ) = p.1.1 + 1)) := fun k l hkl =>
      AddSubmonoid.subset_closure ⟨⟨(k, l), fun h => by simp only at h; subst h; omega⟩,
        by simp [hkl], rfl⟩
    rcases lt_or_gt_of_ne hab with h | h
    · exact Or.inl (tele _ hS a b h)
    · refine Or.inr ?_
      change -(Pi.single a (1 : ℝ) - Pi.single b 1 : Fin n → ℝ) ∈ _
      rw [neg_sub]
      exact tele _ hS b a h

/-- `Δ₀^P ⊆ Δ₀` for the standard parabolic of the composition `c`, as the `Θ : Set b.support` of
`RootPairing.Base`: the simple roots `β_i` vanishing on `𝔞_P = ℝ^p ↪ ℝ^n`.
See more: arthur-intro-trace-formula, §5, unnumbered, p. 28.
See more: clay-harmonic-analysis-trace-formula, §5, unnumbered, p. 28.
Catalogue: nt-con-explicit-embedding-a-p-a0-and-the-sets-0-p-p-for-gl-n. -/
def standardLeviSupport : Set (standardBase n).support :=
  {i | (rootPairing n).root i ∘ₗ standardSplitComponentEmbedding c = 0}

end Matrix.GeneralLinearGroup
