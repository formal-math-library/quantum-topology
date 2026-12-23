import Canon.NumberTheory.Automorphic.LGroup.Dual
import Canon.NumberTheory.Automorphic.LocalLanglands
import Canon.NumberTheory.LSeries.Artin
import Canon.NumberTheory.ClassFieldTheory.IdeleArtinMap
import Canon.NumberTheory.GaloisRepresentation.Basic
import Canon.NumberTheory.Automorphic.BeyondEndoscopy
import Canon.NumberTheory.Automorphic.CuspidalSpectrum
import Canon.NumberTheory.Automorphic.TraceFormula.Parabolic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Meromorphic.Basic

noncomputable section

open Filter NumberField IsDedekindDomain

namespace Matrix.GeneralLinearGroup

variable {n : ℕ} (c : Composition n) (R : Type*) [CommRing R]

/-- The Levi projection `q : P → ∏_i GL_{n_i}(R)`, `p ↦ (p_{11}, …, p_{pp})`, of the standard
parabolic `P` of `c = (n_1, …, n_p)`: the `i`-th diagonal block, indexed through `c.embedding i`
(multiplicative on block upper triangular matrices).
See more: clay-harmonic-analysis-trace-formula, §26, unnumbered, p. 188.
Catalogue: nt-def-isobaric-sum. -/
def standardLeviProjection : standardParabolic c R →* ∀ i, GL (Fin (c.blocksFun i)) R :=
  have key (a b : Matrix (Fin n) (Fin n) R) (ha : a.BlockTriangular c.index)
      (hb : b.BlockTriangular c.index) (i : Fin c.length) :
      (a * b).submatrix (c.embedding i) (c.embedding i) =
        a.submatrix (c.embedding i) (c.embedding i) *
          b.submatrix (c.embedding i) (c.embedding i) := by
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (c.embedding i).toEmbedding)),
      Finset.sum_map]
    · rfl
    intro l _ hl
    have hne : i ≠ c.index l := fun h => hl <| by
      obtain ⟨z, hz⟩ := c.mem_range_embedding_iff'.2 h
      exact Finset.mem_map.2 ⟨z, Finset.mem_univ z, hz⟩
    rcases hne.lt_or_gt with h | h
    · rw [hb (by rwa [c.index_embedding]), mul_zero]
    · rw [ha (by rwa [c.index_embedding]), zero_mul]
  { toFun := fun g i =>
      ⟨((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R).submatrix (c.embedding i) (c.embedding i),
        (((g⁻¹ : standardParabolic c R) : GL (Fin n) R) : Matrix (Fin n) (Fin n) R).submatrix
          (c.embedding i) (c.embedding i),
        by rw [← key _ _ g.2 (g⁻¹).2, ← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel,
          Subgroup.coe_one, Units.val_one, Matrix.submatrix_one _ (c.embedding i).injective],
        by rw [← key _ _ (g⁻¹).2 g.2, ← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel,
          Subgroup.coe_one, Units.val_one, Matrix.submatrix_one _ (c.embedding i).injective]⟩
    map_one' := funext fun i => Units.ext <| by
      change Matrix.submatrix _ _ _ = 1
      rw [Subgroup.coe_one, Units.val_one, Matrix.submatrix_one _ (c.embedding i).injective]
    map_mul' := fun a b => funext fun i => Units.ext <| by
      change Matrix.submatrix _ _ _ = Matrix.submatrix _ _ _ * Matrix.submatrix _ _ _
      rw [Subgroup.coe_mul, Units.val_mul, key _ _ a.2 b.2] }

end Matrix.GeneralLinearGroup

namespace Representation

variable {L V : Type*} [Group L] [AddCommGroup V] [Module ℂ V]

/-- The unramified local factor `L(s, π_v, r) = det(1 - r(c_v) q_v^{-s})⁻¹`, `c_v ∈ ᴸG` a
representative of the Satake class of `π_v` and `q_v` the residue cardinality; `r` is
finite-dimensional, as in the source (`r : ᴸG → GL(N, ℂ)`).
See more: clay-harmonic-analysis-trace-formula, equation (26.4), pp. 184-185.
Catalogue: nt-def-local-l-functions-and-epsilon-factors. -/
def unramifiedLFactor [FiniteDimensional ℂ V] (r : Representation ℂ L V) (c : L) (q : ℕ)
    (s : ℂ) : ℂ :=
  (LinearMap.det (1 - ((q : ℂ) ^ (-s)) • r c))⁻¹

/-- The partial L-function `L^S(s, π, r) = ∏_{v ∉ S} det(1 - r(c_v) q_v^{-s})⁻¹`, the index type
`ι` being the places outside `S` (`∏'`, so `1` where the product does not converge); `r`
finite-dimensional. For a maximal Levi `M` and `r` the action of `ᴸM` on the Lie algebra of the
dual unipotent radical, this is the Langlands–Shahidi L-function (that action is not built here).
See more: clay-harmonic-analysis-trace-formula, equation (26.4), pp. 184-185.
See more: clay-harmonic-analysis-trace-formula, §26, unnumbered, p. 187.
See more: arthur-intro-trace-formula, §26, unnumbered.
Catalogue: nt-def-local-l-functions-and-epsilon-factors, nt-con-langlands-shahidi-method. -/
def partialLFunction {ι : Type*} [FiniteDimensional ℂ V] (r : Representation ℂ L V) (c : ι → L)
    (q : ι → ℕ) (s : ℂ) : ℂ :=
  ∏' v, r.unramifiedLFactor (c v) (q v) s

variable {G : Type*} [Group G]

/-- The conjugate `r^σ(τ) = r(σ τ σ⁻¹)` of a representation `r` of a normal subgroup `H` (`Γ_E`)
of `G` (`Γ_F`) by `σ ∈ G`: the order-`ℓ` bijection `r' ↦ (r')^σ`. The other, `r ↦ r ⊗ η`, is
`Representation.twist` (`η` pulled back from `σ ↦ e^{2πi/ℓ}` on `Γ_{E/F}`).
See more: clay-harmonic-analysis-trace-formula, §26, unnumbered, p. 187.
Catalogue: nt-con-cyclic-extension-e-f-of-prime-degree-notation-r-r-bijections. -/
def conjugateNormal {H : Subgroup G} [H.Normal] (r : Representation ℂ H V) (σ : G) :
    Representation ℂ H V :=
  r.comp (MulAut.conjNormal σ).toMonoidHom

end Representation

namespace ComplementaryLemmas.Isobaric

open scoped TensorProduct

variable {F : Type} [Field F] [NumberField F] {n : ℕ} (c : Composition n)

variable (F) in
/-- The archimedean part `𝔸_F → F_∞ = ℝ^{r₁} × ℂ^{r₂}`.
See more: clay-harmonic-analysis-trace-formula, §26, unnumbered, p. 188.
Catalogue: nt-def-isobaric-sum. -/
def archimedeanPart : AdeleRing (𝓞 F) F →+* mixedEmbedding.mixedSpace F :=
  (InfiniteAdeleRing.ringEquiv_mixedSpace F : InfiniteAdeleRing F →+* _).comp
    (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))

variable (F) in
/-- The finite part `𝔸_F → 𝔸_F^∞`.
See more: clay-harmonic-analysis-trace-formula, §26, unnumbered, p. 188.
Catalogue: nt-def-isobaric-sum. -/
def finitePart : AdeleRing (𝓞 F) F →+* FiniteAdeleRing (𝓞 F) F :=
  RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)

/-- The character `x ↦ |x|^s` of the idèles, `|x|` the content.
See more: clay-harmonic-analysis-trace-formula, §26, unnumbered, p. 188.
Catalogue: nt-def-isobaric-sum. -/
def contentPow (s : ℝ) : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ where
  toFun x := Units.mk0 (((IdeleGroup.content F (adeleUnitsToIdele F x) : ℝ) ^ s : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (IdeleGroup.content F _).2 s).ne')
  map_one' := by ext; simp
  map_mul' x y := by
    ext
    simp [Real.mul_rpow (IdeleGroup.content F (adeleUnitsToIdele F x)).2.le
      (IdeleGroup.content F (adeleUnitsToIdele F y)).2.le]

open Matrix.GeneralLinearGroup in
/-- `δ_P^{1/2}` for the standard parabolic `P` of `c = (n_1, …, n_p)`: the character
`x ↦ ∏_i |det x_{ii}|^{(n_{i+1} + ⋯ + n_p - n_1 - ⋯ - n_{i-1})/2}`, so `x ↦ |x_{11} / x_{22}|^{1/2}`
for the Borel subgroup of `GL_2`.
See more: clay-harmonic-analysis-trace-formula, §26, unnumbered, p. 185.
Catalogue: nt-def-isobaric-sum. -/
def sqrtModulus : standardParabolic c (AdeleRing (𝓞 F) F) →* ℂˣ :=
  ∏ i : Fin c.length, (contentPow (((n : ℝ) - c.sizeUpTo (i + 1) - c.sizeUpTo i) / 2)).comp
    (Matrix.GeneralLinearGroup.det.comp
      ((Pi.evalMonoidHom _ i).comp (standardLeviProjection c (AdeleRing (𝓞 F) F))))

variable (W : Fin c.length → Type*) [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℂ (W i)]

variable (F) in
open scoped Classical in
/-- The smooth functions `f : GL_n(𝔸_F) → W_1 ⊗ ⋯ ⊗ W_p`: `f` is invariant under right translation
by an open subgroup of `GL_n(𝔸_F^∞)`, and for continuous linear forms `l_i` on the `W_i` the function
`(l_1 ⊗ ⋯ ⊗ l_p) ∘ f` is `C^∞` in the archimedean variable, a point of the open set of invertible
matrices over `F_∞`.
See more: clay-harmonic-analysis-trace-formula, §26, unnumbered, p. 188.
Catalogue: nt-def-isobaric-sum. -/
def smoothFunctions : Submodule ℂ (GL (Fin n) (AdeleRing (𝓞 F) F) → ⨂[ℂ] i, W i) where
  carrier := {f | (∃ K : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)),
      IsOpen (K : Set (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))) ∧
      ∀ g k, Matrix.GeneralLinearGroup.map (archimedeanPart F) k = 1 →
        Matrix.GeneralLinearGroup.map (finitePart F) k ∈ K → f (g * k) = f g) ∧
    ∀ (l : ∀ i, W i →L[ℂ] ℂ) (b : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)),
      ∃ φ : (Fin n → Fin n → mixedEmbedding.mixedSpace F) → ℂ,
        ContDiffOn ℝ (⊤ : ℕ∞) φ {m | IsUnit (Matrix.of m)} ∧
          ∀ g, Matrix.GeneralLinearGroup.map (finitePart F) g = b →
            PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ (Fin c.length) ℂ).compLinearMap
              fun i => (l i).toLinearMap) (f g) =
            φ (Matrix.of.symm (Matrix.GeneralLinearGroup.map (archimedeanPart F) g).1)}
  zero_mem' := ⟨⟨⊤, isOpen_univ, fun _ _ _ _ => rfl⟩, fun l b => ⟨0, contDiffOn_const, by simp⟩⟩
  add_mem' := by
    rintro f f' ⟨⟨K, hK, h⟩, hs⟩ ⟨⟨K', hK', h'⟩, hs'⟩
    refine ⟨⟨K ⊓ K', by rw [Subgroup.coe_inf]; exact hK.inter hK', fun g k h1 h2 => ?_⟩,
      fun l b => ?_⟩
    · rw [Pi.add_apply, Pi.add_apply, h g k h1 h2.1, h' g k h1 h2.2]
    · obtain ⟨φ, hφ, e⟩ := hs l b
      obtain ⟨φ', hφ', e'⟩ := hs' l b
      exact ⟨φ + φ', hφ.add hφ', fun g hg => by rw [Pi.add_apply, map_add, e g hg, e' g hg]; rfl⟩
  smul_mem' := by
    rintro a f ⟨⟨K, hK, h⟩, hs⟩
    refine ⟨⟨K, hK, fun g k h1 h2 => ?_⟩, fun l b => ?_⟩
    · rw [Pi.smul_apply, Pi.smul_apply, h g k h1 h2]
    · obtain ⟨φ, hφ, e⟩ := hs l b
      exact ⟨a • φ, hφ.const_smul a, fun g hg => by rw [Pi.smul_apply, map_smul, e g hg]; rfl⟩

variable {c W} in
open scoped Classical in
/-- Right translation by an element of `GL_n(𝔸_F)` preserves smooth functions. -/
theorem smoothFunctions_translate {f : GL (Fin n) (AdeleRing (𝓞 F) F) → ⨂[ℂ] i, W i}
    (hf : f ∈ smoothFunctions F c W) (y : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    (fun g => f (g * y)) ∈ smoothFunctions F c W := by
  obtain ⟨⟨K, hK, h⟩, hs⟩ := hf
  let yf := Matrix.GeneralLinearGroup.map (finitePart F) y
  refine ⟨⟨K.comap (MulAut.conj yf⁻¹).toMonoidHom, ?_, fun g k h1 h2 => ?_⟩, fun l b => ?_⟩
  · exact hK.preimage (f := fun x => yf⁻¹ * x * yf⁻¹⁻¹) (by fun_prop)
  · have := h (g * y) (y⁻¹ * k * y) (by simp [h1]) (by simpa using h2)
    rwa [show g * y * (y⁻¹ * k * y) = g * k * y by group] at this
  · obtain ⟨φ, hφ, e⟩ := hs l (b * yf)
    refine ⟨fun m => φ (Matrix.of.symm
      (Matrix.of m * (Matrix.GeneralLinearGroup.map (archimedeanPart F) y).1)),
      hφ.comp ?_ ?_, fun g hg => ?_⟩
    · refine ContDiff.contDiffOn (contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_)
      simp only [Matrix.of_symm_apply, Matrix.mul_apply, Matrix.of_apply]
      fun_prop
    · exact fun m (hm : IsUnit (Matrix.of m)) => hm.mul (Units.isUnit _)
    · rw [e (g * y) (by rw [map_mul, hg]), map_mul]
      rfl

variable {W} in
/-- The representation space of `π_1 ⊞ ⋯ ⊞ π_p`: the smooth functions `f` on `GL_n(𝔸_F)` with
`f(x g) = δ_P^{1/2}(x) (π_1(x_{11}) ⊗ ⋯ ⊗ π_p(x_{pp})) f(g)` for `x ∈ P`.
See more: clay-harmonic-analysis-trace-formula, §26, unnumbered, p. 188.
Catalogue: nt-def-isobaric-sum. -/
def space (π : ∀ i, Representation ℂ (GL (Fin (c.blocksFun i)) (AdeleRing (𝓞 F) F)) (W i)) :
    Submodule ℂ (GL (Fin n) (AdeleRing (𝓞 F) F) → ⨂[ℂ] i, W i) :=
  Representation.coindV (Matrix.GeneralLinearGroup.standardParabolic c _).subtype
    (Representation.twist (PiTensorProduct.mapMonoidHom.comp ((MonoidHom.piMap π).comp
      (Matrix.GeneralLinearGroup.standardLeviProjection c _))) (sqrtModulus c)) ⊓
    smoothFunctions F c W

end ComplementaryLemmas.Isobaric

namespace Representation

open ComplementaryLemmas.Isobaric in
/-- The isobaric sum `π_1 ⊞ ⋯ ⊞ π_p = Ind_P^G(π_1 ⊗ ⋯ ⊗ π_p)` of representations `π_i` of
`GL_{n_i}(𝔸_F)`, `F` a number field: `GL_n(𝔸_F)` acts by right translation on the smooth functions
`f : GL_n(𝔸_F) → W_1 ⊗ ⋯ ⊗ W_p` with
`f(x g) = δ_P^{1/2}(x) (π_1(x_{11}) ⊗ ⋯ ⊗ π_p(x_{pp})) f(g)` for `x ∈ P`, where `P` is the standard
parabolic of the composition `c = (n_1, …, n_p)` of `n` and `x ↦ (x_{11}, …, x_{pp})` its Levi block
projection. The `W_i` are normed spaces; in the source the `π_i` are unitary and cuspidal. The tensor
product is not completed, and contains the values of the functions that are finite under a maximal
compact subgroup.
See more: clay-harmonic-analysis-trace-formula, §26, unnumbered, p. 188.
Catalogue: nt-def-isobaric-sum. -/
def isobaricSum {F : Type} [Field F] [NumberField F] {n : ℕ} (c : Composition n)
    {W : Fin c.length → Type*} [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℂ (W i)]
    (π : ∀ i, Representation ℂ (GL (Fin (c.blocksFun i)) (AdeleRing (𝓞 F) F)) (W i)) :
    Representation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) (space c π) where
  toFun g := (LinearMap.funLeft ℂ _ (· * g)).restrict fun f hf =>
    ⟨fun x h => (congrArg f (mul_assoc _ h g)).trans (hf.1 x (h * g)),
      smoothFunctions_translate hf.2 g⟩
  map_one' := by ext; simp
  map_mul' a b := LinearMap.ext fun f => Subtype.ext <| funext fun x =>
    congrArg f.1 (mul_assoc x a b).symm

end Representation

namespace LanglandsDual

variable {ι L' L R' R : Type*} [Group L'] [Group L]

/-- The global functional equation `L(s, π, r) = ε(s, π, r) L(1 - s, π, r^∨)`, with
`L(s, π, r) = (∏_{v ∈ S} L(s, π_v, r_v)) L^S(s, π, r)` and `ε(s, π, r) = ∏_v ε(s, π_v, r_v, ψ_v)`
(a finite product: `ε_v = 1` at the unramified `v ∉ S`, the first conjunct; `∏ᶠ`). It is an identity
of meromorphic functions on `ℂ`: `L(s, π, r)` and `L(s, π, r^∨)` are meromorphic, and the two sides
agree off a discrete closed set, since at a pole of a factor the values are arbitrary. `LS` is the
continuation of the partial L-function, `Ld`, `LSd` are the factors of `r^∨`; the local factors
`ε_v` are inputs (no `ψ_v` enters).
See more: clay-harmonic-analysis-trace-formula, equation (26.4), pp. 184-185.
Catalogue: nt-def-local-l-functions-and-epsilon-factors. -/
def IsGlobalFunctionalEquation (S : Finset ι) (Lv Ld ε : ι → ℂ → ℂ) (LS LSd : ℂ → ℂ) : Prop :=
  (∀ v ∉ S, ε v = fun _ => 1) ∧
    Meromorphic (fun s => (∏ v ∈ S, Lv v s) * LS s) ∧
    Meromorphic (fun s => (∏ v ∈ S, Ld v s) * LSd s) ∧
    ∀ᶠ s in codiscrete ℂ,
      (∏ v ∈ S, Lv v s) * LS s = (∏ᶠ v, ε v s) * ((∏ v ∈ S, Ld v (1 - s)) * LSd (1 - s))

/-- The principle of functoriality for `ρ : ᴸG' → ᴸG`: every `π' ∈ P'` (automorphic for `G'`)
has some `π ∈ P` (automorphic for `G`) with `c(π) = ρ(c(π'))`, i.e. `c_v(π) = ρ(c_v(π'))` at
almost all `v`.
See more: clay-harmonic-analysis-trace-formula, p. 14, prose.
See more: clay-harmonic-analysis-trace-formula, equation (26.3), p. 183.
Catalogue: nt-def-langlands-functoriality, nt-def-langlands-functoriality-2. -/
def Functoriality (ρ : L' →* L) (P' : Set R')
    (c' : R' → Germ (cofinite : Filter ι) (ConjClasses L')) (P : Set R)
    (c : R → Germ (cofinite : Filter ι) (ConjClasses L)) : Prop :=
  ∀ π' ∈ P', ∃ π ∈ P, c π = Germ.map (ConjClasses.map ρ) (c' π')

/-- Local functoriality for `ρ_v`: `T : π'_v ↦ π_v` matches L-parameters, `rec(T π'_v) =
ρ_v(rec'(π'_v))` (`ρ_v` acting on parameters), and is compatible with the global correspondence
`glob`: `(glob π')_v = T(π'_v)` for `π' ∈ P'` (`loc`, `loc'` the components at `v`).
See more: clay-harmonic-analysis-trace-formula, §26, unnumbered, p. 184.
Catalogue: nt-def-local-langlands-functoriality. -/
def IsLocalFunctorialTransfer {X' X Φ' Φ : Type*} (rec' : X' → Φ') (rec : X → Φ) (ρ : Φ' → Φ)
    (T : X' → X) (P' : Set R') (glob : R' → R) (loc' : R' → X') (loc : R → X) : Prop :=
  (∀ π', rec (T π') = ρ (rec' π')) ∧ ∀ π' ∈ P', loc (glob π') = T (loc' π')

/-- Langlands' conjecture for `G' = {1}`: for an L-homomorphism `ρ : Γ → ᴸG` (`p ∘ ρ = id`,
`Γ = Γ_{F'/F}` or `W_F`) some `π ∈ P` has `c_v(π) = ρ(Frob_v)` at almost all `v`; this is
functoriality from the trivial representation of `{1}`, whose class at `v` is `Frob_v`.
See more: clay-harmonic-analysis-trace-formula, §26, unnumbered, p. 183.
Catalogue: nt-def-langlands-s-conjecture-on-galois-representations. -/
def GaloisFunctoriality {Γ : Type*} [Group Γ] (p : L →* Γ) (ρ : Γ →* L)
    (_hρ : p.comp ρ = MonoidHom.id Γ) (frob : ι → ConjClasses Γ) (P : Set R)
    (c : R → Germ (cofinite : Filter ι) (ConjClasses L)) : Prop :=
  Functoriality ρ {()} (fun _ : Unit => (frob : Germ (cofinite : Filter ι) (ConjClasses Γ))) P c

/-- Langlands' conjecture for `GL(n)`: for `r : Gal(L/K) → GL_n(ℂ)` some `π ∈ P` has
`c(π) = c(r)`: at almost all primes `v` of `K`, `c_v(π)` is the class of `r(σ)` for an arithmetic
Frobenius `σ` at a prime `Q | v` of `L`.
See more: clay-harmonic-analysis-trace-formula, §26, unnumbered, p. 186.
Catalogue: nt-def-langlands-s-conjecture-on-galois-representations-2. -/
def GaloisReciprocityGL {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F]
    [Algebra K F] [IsGalois K F] {n : ℕ} (r : Gal(F/K) →* GL (Fin n) ℂ) (P : Set R)
    (c : R → Germ (cofinite : Filter (HeightOneSpectrum (𝓞 K))) (ConjClasses (GL (Fin n) ℂ))) :
    Prop :=
  ∃ π ∈ P, ∃ f : HeightOneSpectrum (𝓞 K) → ConjClasses (GL (Fin n) ℂ), (f : Germ _ _) = c π ∧
    ∀ᶠ v in cofinite, ∃ (σ : Gal(F/K)) (Q : Ideal (𝓞 F)), Q.IsPrime ∧ Q.LiesOver v.asIdeal ∧
      IsArithFrobAt (𝓞 K) σ Q ∧ f v = ConjClasses.mk (r σ)

end LanglandsDual

namespace NumberField.ArtinReciprocityMap

variable {E : Type*} [Field E] [NumberField E]

/-- The Artin reciprocity map (26.5) `E^×\𝔸_E^× → Γ_E^ab = Gal(E^ab/E)`, induced by `rec_E`
(trivial on `E^×`); it sends a uniformiser at an unramified `v` to the arithmetic Frobenius.
See more: clay-harmonic-analysis-trace-formula, equation (26.5), p. 186.
Catalogue: nt-con-artin-reciprocity-law. -/
def ideleClassHom (r : ArtinReciprocityMap E) :
    (AdeleRing (𝓞 E) E)ˣ ⧸ (Units.map (algebraMap E (AdeleRing (𝓞 E) E)).toMonoidHom).range →*
      Gal(↥(maximalAbelianExtension E (AlgebraicClosure E))/E) :=
  QuotientGroup.lift _ r.reciprocity (by rintro _ ⟨x, rfl⟩; exact r.reciprocity_principal x)

end NumberField.ArtinReciprocityMap

end
