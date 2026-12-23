import Canon.AlgebraicGeometry.EllipticCurve.TateModule
import Canon.NumberTheory.ModularForms.EichlerShimura.Basic
import Canon.NumberTheory.ModularForms.EichlerShimura.Period
import Canon.NumberTheory.ModularForms.SlashAction
import Canon.RepresentationTheory.Smooth.HeckeAlgebra
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.FieldTheory.KrullTopology
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

open CategoryTheory Limits Matrix Manifold
open scoped MatrixGroups OnePoint TensorProduct Topology

noncomputable section

/-- `Ẑ = ∏_v R_v ⊂ 𝔸_f`: the finite adèles integral at every place
(`Ẑ` for `R = ℤ`).
See more: deligne-bourbaki-355, §3, unnumbered (within the proof of Proposition 3.8).
Catalogue: nt-def-principal-congruence-subgroup-3. -/
def IsDedekindDomain.FiniteAdeleRing.integralAdeles (R K : Type) [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] :
    Subring (FiniteAdeleRing R K) :=
  ⨅ v : IsDedekindDomain.HeightOneSpectrum R,
    ((v.adicCompletionIntegers K).toSubring.comap
      (RestrictedProduct.evalRingHom (fun v : IsDedekindDomain.HeightOneSpectrum R =>
        v.adicCompletion K) v) : Subring (FiniteAdeleRing R K))

/-- `K_n ⊂ GL₂(R)`: the kernel of reduction `GL₂(R) → GL₂(R/nR)`;
for `R = Ẑ` Deligne's `K_n`.
See more: deligne-bourbaki-355, §3, unnumbered (within the proof of Proposition 3.8).
Catalogue: nt-def-principal-congruence-subgroup-3. -/
def Matrix.GeneralLinearGroup.principalCongruenceSubgroupGL2 (R : Type*) [CommRing R]
    (n : ℕ) : Subgroup (GL (Fin 2) R) :=
  (GeneralLinearGroup.map (Ideal.Quotient.mk (Ideal.span {(n : R)}))).ker

local notation "𝔸f" => IsDedekindDomain.FiniteAdeleRing ℤ ℚ
local notation "Ẑ" => IsDedekindDomain.FiniteAdeleRing.integralAdeles ℤ ℚ

namespace ModularTower

/-- `K_n = ker(GL₂(Ẑ) → GL₂(ℤ/n))` as a subgroup of `GL₂(𝔸_f)`.
See more: deligne-bourbaki-355, §3, unnumbered (within the proof of Proposition 3.8).
Catalogue: nt-def-principal-congruence-subgroup-3. -/
def levelSubgroup (n : ℕ) : Subgroup (GL (Fin 2) 𝔸f) :=
  (GeneralLinearGroup.principalCongruenceSubgroupGL2 Ẑ n).map
    (GeneralLinearGroup.map Ẑ.subtype)

/-- `Sym^k ℚ²` with `GL₂(ℚ)⁺` acting through matrices on column vectors.
See more: deligne-bourbaki-355, Définition 3.9.
Catalogue: nt-def-the-q-vector-space-w-or-w-k-attached-to-the-universal-ellipt. -/
def symRep (k : ℕ) : Representation ℚ GL(2, ℚ)⁺ (Sym[ℚ]^k (Fin 2 → ℚ)) :=
  Representation.symmetricPowerIndexed
    ((Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] _).toRingEquiv.toMonoidHom.comp
      ((Units.coeHom _).comp (GLPos (Fin 2) ℚ).subtype)) (Fin k)

/-- The `GL₂(ℚ)⁺`-module of all `f : GL₂(𝔸_f) → Sym^k ℚ²`,
`(γ f)(g) = γ · f(γ⁻¹ g)`.
See more: deligne-bourbaki-355, Définition 3.9.
Catalogue: nt-def-the-q-vector-space-w-or-w-k-attached-to-the-universal-ellipt. -/
def adelicFunctions (k : ℕ) :
    Representation ℚ GL(2, ℚ)⁺ (GL (Fin 2) 𝔸f → Sym[ℚ]^k (Fin 2 → ℚ)) where
  toFun γ :=
    { toFun f g := symRep k γ (f (GeneralLinearGroup.map (algebraMap ℚ 𝔸f)
        ((γ⁻¹ : GL(2, ℚ)⁺) : GL (Fin 2) ℚ) * g))
      map_add' _ _ := funext fun _ => map_add _ _ _
      map_smul' c f := funext fun _ => (symRep k γ).map_smul c (f _) }
  map_one' := LinearMap.ext fun f => funext fun g => by
    simp only [map_one, inv_one, OneMemClass.coe_one, one_mul,
      Module.End.one_apply, LinearMap.coe_mk, AddHom.coe_mk]
  map_mul' γ δ := LinearMap.ext fun f => funext fun g => by
    simp only [map_mul, _root_.mul_inv_rev, Subgroup.coe_mul, InvMemClass.coe_inv, map_inv,
      mul_assoc, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk]

/-- `H⁰(ℍ × GL₂(𝔸_f)/K_n, Sym^k)`: the `K_n`-right-invariant functions
`GL₂(𝔸_f) → Sym^k ℚ²`.
See more: deligne-bourbaki-355, Définition 3.9.
Catalogue: nt-def-the-q-vector-space-w-or-w-k-attached-to-the-universal-ellipt. -/
def levelFunctions (k n : ℕ) : Subrepresentation (adelicFunctions k) where
  toSubmodule :=
    { carrier := {f | ∀ g, ∀ x ∈ levelSubgroup n, f (g * x) = f g}
      add_mem' hf hf' g x hx := by simp only [Pi.add_apply, hf g x hx, hf' g x hx]
      zero_mem' _ _ _ := rfl
      smul_mem' c f hf g x hx := by simp only [Pi.smul_apply, hf g x hx] }
  apply_mem_toSubmodule γ f hf g x hx := by
    change symRep k γ (f (_ * (g * x))) = symRep k γ (f (_ * g))
    rw [← mul_assoc, hf _ x hx]

/-- The level-`n` coefficient module `H⁰(ℍ × GL₂(𝔸_f)/K_n, Sym^k)` as an
object of `Rep ℚ GL₂(ℚ)⁺`.
See more: deligne-bourbaki-355, Définition 3.9.
Catalogue: nt-def-the-q-vector-space-w-or-w-k-attached-to-the-universal-ellipt. -/
abbrev levelRep (k n : ℕ) : Rep ℚ GL(2, ℚ)⁺ :=
  Rep.of (X := (levelFunctions k n).toSubmodule) (levelFunctions k n).toRepresentation

/-- `B⁺ ⊂ GL₂(ℚ)⁺`: the stabiliser of the cusp `∞ ∈ ℙ¹(ℚ)` (the upper-triangular
matrices); `ℙ¹(ℚ) = GL₂(ℚ)⁺/B⁺` is the set of cusps of the `M_n^an`.
See more: deligne-bourbaki-355, Définition 3.9.
Catalogue: nt-def-the-q-vector-space-w-or-w-k-attached-to-the-universal-ellipt. -/
def cuspStabilizer : Subgroup GL(2, ℚ)⁺ :=
  MulAction.stabilizer GL(2, ℚ)⁺ (∞ : OnePoint ℚ)

/-- Restriction `H¹(M_n^an, Sym^k) → H¹(B⁺, levelRep k n)`, by Mackey the restriction
`H¹(M_n^an, Sym^k) → ⊕_cusps H¹(Γ_c, Sym^k)` to neighbourhoods of the cusps.
See more: deligne-bourbaki-355, Définition 3.9.
Catalogue: nt-def-the-q-vector-space-w-or-w-k-attached-to-the-universal-ellipt. -/
def cuspRestriction (k n : ℕ) :
    groupCohomology (levelRep k n) 1 ⟶
      groupCohomology (Rep.res cuspStabilizer.subtype (levelRep k n)) 1 :=
  (groupCohomology.resNatTrans ℚ cuspStabilizer.subtype 1).app (levelRep k n)

/-- `H¹_par(M_n^an, Sym^k)`: the interior cohomology, the kernel of `cuspRestriction`
(the image of compactly supported cohomology).
See more: deligne-bourbaki-355, Définition 3.9.
Catalogue: nt-def-the-q-vector-space-w-or-w-k-attached-to-the-universal-ellipt. -/
def parabolicCohomology (k n : ℕ) : ModuleCat ℚ :=
  ModuleCat.of ℚ (LinearMap.ker (cuspRestriction k n).hom)

/-- The pull-back `H¹_par(M_n^an, Sym^k) → H¹_par(M_m^an, Sym^k)` for `n ∣ m`
(so `K_m ⊆ K_n`).
See more: deligne-bourbaki-355, Définition 3.9.
Catalogue: nt-def-the-q-vector-space-w-or-w-k-attached-to-the-universal-ellipt. -/
def levelTransition (k : ℕ) {n m : ℕ} (h : n ∣ m) :
    parabolicCohomology k n ⟶ parabolicCohomology k m :=
  have key {I J : Ideal Ẑ} (hIJ : I ≤ J) :
      (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker ≤
        (GeneralLinearGroup.map (Ideal.Quotient.mk J)).ker := fun g hg => by
    rw [MonoidHom.mem_ker] at hg ⊢
    rw [← Ideal.Quotient.factor_comp_mk hIJ, GeneralLinearGroup.map_comp,
      MonoidHom.comp_apply, hg, map_one]
  let φ : levelRep k n ⟶ levelRep k m := Rep.ofHom
    { toLinearMap := Submodule.inclusion (p := (levelFunctions k n).toSubmodule)
        (p' := (levelFunctions k m).toSubmodule) fun _ hf g x hx => hf g x
          (Subgroup.map_mono (key (Ideal.span_singleton_le_span_singleton.2 (by gcongr))) hx)
      isIntertwining' _ := LinearMap.ext fun _ => rfl }
  ModuleCat.ofHom <| LinearMap.codRestrict _
    (((groupCohomology.functor ℚ _ 1).map φ).hom.domRestrict _) fun x => by
      have hx : ((groupCohomology.resNatTrans ℚ cuspStabilizer.subtype 1).app
          (levelRep k n)).hom x.1 = 0 := x.2
      refine (congrArg (fun f => f.hom x.1)
        ((groupCohomology.resNatTrans ℚ cuspStabilizer.subtype 1).naturality φ)).trans ?_
      exact (congrArg ((Rep.resFunctor cuspStabilizer.subtype ⋙
        groupCohomology.functor ℚ cuspStabilizer 1).map φ).hom hx).trans (map_zero _)

/-- The system `j ↦ H¹_par(M_{m_j}^an, Sym^k)` along a divisibility chain
`m_0 ∣ m_1 ∣ ⋯`.
See more: deligne-bourbaki-355, Définition 3.9.
Catalogue: nt-def-the-q-vector-space-w-or-w-k-attached-to-the-universal-ellipt. -/
def towerDiagram (k : ℕ) (m : ℕ → ℕ) (hm : ∀ j, m j ∣ m (j + 1)) :
    ℕ ⥤ ModuleCat ℚ :=
  Functor.ofSequence fun j => levelTransition k (hm j)

/-- `lim_j H¹_par(M_{m_j}^an, Sym^k)`, the colimit of `towerDiagram`.
See more: deligne-bourbaki-355, Définition 3.9.
Catalogue: nt-def-the-q-vector-space-w-or-w-k-attached-to-the-universal-ellipt. -/
abbrev towerCohomology (k : ℕ) (m : ℕ → ℕ) (hm : ∀ j, m j ∣ m (j + 1)) :
    ModuleCat ℚ :=
  colimit (towerDiagram k m hm)

/-- `W = W_k = lim_n H¹_par(M_n^an, Sym^k(R¹f_*ℚ))`, along the cofinal levels `n = j!`.
See more: deligne-bourbaki-355, Définition 3.9.
Catalogue: nt-def-the-q-vector-space-w-or-w-k-attached-to-the-universal-ellipt. -/
abbrev cohomology (k : ℕ) : ModuleCat ℚ :=
  towerCohomology k Nat.factorial fun j => Nat.factorial_dvd_factorial (Nat.le_succ j)

/-- `W_ℓ = W ⊗ ℚ_ℓ`.
See more: deligne-bourbaki-355, §3, unnumbered (immediately after Définition 3.9).
Catalogue: nt-con-l-adic-galois-representation-attached-to-the-modular-tower. -/
abbrev ellAdicCohomology (ℓ : ℕ) [Fact ℓ.Prime] (k : ℕ) : Type :=
  ℚ_[ℓ] ⊗[ℚ] cohomology k

/-- The levels `ordCompl[p] j!`: prime to `p`, cofinal among integers prime to `p`.
See more: deligne-bourbaki-355, §3, unnumbered (between (3.12) and (3.13)).
Catalogue: nt-con-the-space-v-p-the-limit-of-v-k-n-over-n-prime-to-p. -/
def primeToLevel (p j : ℕ) : ℕ := ordCompl[p] j.factorial

/-- `V(p) = lim_{(n, p) = 1} V^{K_n} = lim_{(n, p) = 1} W_n`, along the levels
`primeToLevel p`; the divisibility of the chain is an argument, filled in by default.
For `p` not prime, `ordCompl[p]` is the identity and this is `W` (a junk value).
See more: deligne-bourbaki-355, §3, unnumbered (between (3.12) and (3.13)).
Catalogue: nt-con-the-space-v-p-the-limit-of-v-k-n-over-n-prime-to-p. -/
def primeToCohomology (p k : ℕ)
    (h : ∀ j, primeToLevel p j ∣ primeToLevel p (j + 1) := by
      exact fun j =>
        Nat.ordCompl_dvd_ordCompl_of_dvd (Nat.factorial_dvd_factorial (Nat.le_succ j)) _) :
    ModuleCat ℚ :=
  towerCohomology k (primeToLevel p) h

end ModularTower

section Analytic

variable {FS : Type} [NormedAddCommGroup FS] [NormedSpace ℂ FS] [FiniteDimensional ℂ FS]
  {HS : Type} [TopologicalSpace HS] (IS : ModelWithCorners ℂ FS HS) [IS.Boundaryless]
  (S : Type) [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ⊤ S]

/-- An elliptic curve `f : E → S` over a complex manifold with
`ψ : T_∞(E) ≅ 𝒪_S`, given by the nowhere-zero holomorphic section `ψ⁻¹(1)`
of `Lie(E/S)`.
See more: deligne-bourbaki-355, §3, unnumbered (within the proof of Proposition 3.8).
Catalogue: nt-def-analytic-moduli-functor-g-n-a-elliptic-curves-with-full-leve. -/
structure AnalyticEllipticCurve where
  /-- The total space `E`. -/
  E : Type
  /-- Its topology. -/
  [top : TopologicalSpace E]
  /-- Its charts, modelled on `S × ℂ`. -/
  [charted : ChartedSpace (ModelProd HS ℂ) E]
  /-- `E` is Hausdorff. -/
  [t2 : T2Space E]
  /-- `E` is a complex manifold. -/
  [manifold : IsManifold (IS.prod 𝓘(ℂ)) ⊤ E]
  /-- The family `f : E → S` with its zero section. -/
  family : EllipticFamily IS S (IS.prod 𝓘(ℂ)) E
  /-- `ψ⁻¹(1)`, a section of `Lie(E/S) = T_∞(E)`. -/
  lieBasis : ∀ s, family.lieAlgebra s
  /-- `ψ` is an isomorphism: `ψ⁻¹(1)` vanishes nowhere. -/
  lieBasis_ne_zero : ∀ s, lieBasis s ≠ 0
  /-- `ψ⁻¹(1)` is holomorphic. -/
  mdifferentiable_lieBasis : MDifferentiable IS (IS.prod 𝓘(ℂ)).tangent
    fun s => (⟨family.zero s, ((lieBasis s).1 : FS × ℂ)⟩ :
      TangentBundle (IS.prod 𝓘(ℂ)) E)

attribute [instance] AnalyticEllipticCurve.top AnalyticEllipticCurve.charted
  AnalyticEllipticCurve.t2 AnalyticEllipticCurve.manifold

namespace AnalyticEllipticCurve

variable {IS S} (X : AnalyticEllipticCurve IS S)

/-- `φ : ℂ → E_s` is a uniformisation `ℂ/Λ ≅ E_s` with `Λ = L.lattice`, `φ(0) = e(s)`.
See more: deligne-bourbaki-355, §3, unnumbered (within the proof of Proposition 3.8).
Catalogue: nt-def-analytic-moduli-functor-g-n-a-elliptic-curves-with-full-leve. -/
def IsUniformization (s : S) (L : PeriodPair) (φ : ℂ → X.E) : Prop :=
  MDifferentiable 𝓘(ℂ) (IS.prod 𝓘(ℂ)) φ ∧ φ 0 = X.family.zero s ∧
    Set.range φ = X.family.proj ⁻¹' {s} ∧ ∀ a b, φ a = φ b ↔ a - b ∈ L.lattice

/-- `Λ_s = H₁(E_s, ℤ) ⊂ ℂ`, the periods of the uniformisation with
`dφ(0)(1) = ψ⁻¹(1)`.
See more: deligne-bourbaki-355, §3, unnumbered (within the proof of Proposition 3.8).
Catalogue: nt-def-analytic-moduli-functor-g-n-b-elliptic-curves-up-to-isogeny. -/
def periods (s : S) : Set ℂ :=
  {c | ∃ (L : PeriodPair) (φ : ℂ → X.E), X.IsUniformization s L φ ∧
    (mfderiv 𝓘(ℂ) (IS.prod 𝓘(ℂ)) φ 0 (1 : ℂ) : FS × ℂ) =
      ((X.lieBasis s).1 : FS × ℂ) ∧ c ∈ L.lattice}

/-- A level-`n` structure `α : E_n ≅ (ℤ/n)²`: holomorphic sections `P, Q`
with `(P s, Q s) = (φ(x/n), φ(y/n))`, `x, y` spanning `Λ/nΛ`. The source has
`n ≥ 1`. At `n = 0` (junk value: `x / 0 = 0`, `x, y` span `Λ`) every curve has exactly
one level-`0` structure, `P = Q = e`, although `E_0 = E` is not `(ℤ/0)² = ℤ²`.
See more: deligne-bourbaki-355, §3, unnumbered (within the proof of Proposition 3.8).
Catalogue: nt-def-analytic-moduli-functor-g-n-a-elliptic-curves-with-full-leve. -/
structure FullLevelStructure (n : ℕ) where
  /-- The first basis section. -/
  P : S → X.E
  /-- The second basis section. -/
  Q : S → X.E
  /-- `P` is holomorphic. -/
  mdifferentiable_P : MDifferentiable IS (IS.prod 𝓘(ℂ)) P
  /-- `Q` is holomorphic. -/
  mdifferentiable_Q : MDifferentiable IS (IS.prod 𝓘(ℂ)) Q
  /-- `(P s, Q s)` is a basis of `E_s[n] = (1/n)Λ/Λ`. -/
  isBasis : ∀ s, ∃ (L : PeriodPair) (φ : ℂ → X.E) (x y : ℂ),
    X.IsUniformization s L φ ∧
      L.lattice = Submodule.span ℤ {x, y, n * L.ω₁, n * L.ω₂} ∧
      P s = φ (x / n) ∧ Q s = φ (y / n)

/-- `φ : ℚ² ≅ T_ℚ(E)`: a continuous frame `ω` of `V_s = ℚΛ_s`,
`V_s = ℚ ω(s) 0 + ℚ ω(s) 1`; continuous, hence a horizontal section of the local
system `T_ℚ(E)` (locally constant as a section of it, though `ω(s) ∈ ℂ` moves with `s`).
See more: deligne-bourbaki-355, §3, unnumbered (within the proof of Proposition 3.8).
Catalogue: nt-def-analytic-moduli-functor-g-n-a-elliptic-curves-with-full-leve,
nt-def-analytic-moduli-functor-g-n-b-elliptic-curves-up-to-isogeny. -/
def IsRationalFrame (ω : S → Fin 2 → ℂ) : Prop :=
  Continuous ω ∧
    ∀ s, Submodule.span ℚ (Set.range (ω s)) = Submodule.span ℚ (X.periods s)

variable (IS S) in
/-- `G_n^a(S)`: isomorphism classes of `(E, φ, ψ, α)`, `φ` a rational frame of
`V_s = ℚΛ_s`; an isomorphism is a biholomorphism over `S` respecting `e`, `P`, `Q`
and `ψ` (so the identity on periods) and `φ`. For `n ≥ 1` as in the source; at `n = 0`
(junk value) `α` is always `P = Q = e`, so `G_0^a(S)` is the classes of `(E, φ, ψ)`.
See more: deligne-bourbaki-355, §3, unnumbered (within the proof of Proposition 3.8).
Catalogue: nt-def-analytic-moduli-functor-g-n-a-elliptic-curves-with-full-leve. -/
def fullLevelModuli (n : ℕ) : Type 1 :=
  Quot fun A B : Σ X : AnalyticEllipticCurve IS S,
      X.FullLevelStructure n × {ω : S → Fin 2 → ℂ // X.IsRationalFrame ω} =>
    ∃ e : Diffeomorph (IS.prod 𝓘(ℂ)) (IS.prod 𝓘(ℂ)) A.1.E B.1.E ⊤,
      B.1.family.proj ∘ e = A.1.family.proj ∧ A.2.2.1 = B.2.2.1 ∧
        ∀ s, e (A.1.family.zero s) = B.1.family.zero s ∧
          e (A.2.1.P s) = B.2.1.P s ∧ e (A.2.1.Q s) = B.2.1.Q s ∧
          (mfderiv (IS.prod 𝓘(ℂ)) (IS.prod 𝓘(ℂ)) e (A.1.family.zero s)
              (A.1.lieBasis s).1 : FS × ℂ) = ((B.1.lieBasis s).1 : FS × ℂ)

/-- `p : 𝔸_f² ≅ V_f(E)` modulo `K_n`, by `φ'' = p⁻¹` on `V_s = ℚΛ_s`:
`ℚ`-linear, an `𝔸_f`-basis on a `ℤ`-basis of `Λ_s`, locally constant modulo
`K_n` along continuous frames of `(Λ_s)`.
See more: deligne-bourbaki-355, §3, unnumbered (within the proof of Proposition 3.8).
Catalogue: nt-def-analytic-moduli-functor-g-n-b-elliptic-curves-up-to-isogeny. -/
def IsRationalLevelStructure (n : ℕ) (p : S → ℂ → Fin 2 → 𝔸f) : Prop :=
  ∀ s₀, ∃ U ∈ 𝓝 s₀, ∃ ω : S → Fin 2 → ℂ, ContinuousOn ω U ∧ ∀ s ∈ U,
    X.periods s = Submodule.span ℤ (Set.range (ω s)) ∧
    (∀ a : Fin 2 → ℚ, p s (∑ i, (a i : ℂ) * ω s i) = ∑ i, a i • p s (ω s i)) ∧
    IsUnit (Matrix.of fun i j => p s (ω s j) i) ∧
    ∃ k ∈ ModularTower.levelSubgroup n,
      ∀ j, p s (ω s j) = (k : Matrix _ _ 𝔸f) *ᵥ p s₀ (ω s₀ j)

/-- `(E, p) ≅ (E', p')` up to isogeny: equal `V_s` and `p' ≡ p` modulo `K_n`,
at every `s`.
See more: deligne-bourbaki-355, §3, unnumbered (within the proof of Proposition 3.8).
Catalogue: nt-def-analytic-moduli-functor-g-n-b-elliptic-curves-up-to-isogeny. -/
def IsogenyLevelEquiv (n : ℕ) (Y : AnalyticEllipticCurve IS S)
    (p q : S → ℂ → Fin 2 → 𝔸f) : Prop :=
  ∀ s, Submodule.span ℚ (X.periods s) = Submodule.span ℚ (Y.periods s) ∧
    ∃ k ∈ ModularTower.levelSubgroup n,
      ∀ c ∈ Submodule.span ℚ (X.periods s), q s c = (k : Matrix _ _ 𝔸f) *ᵥ p s c

variable (IS S) in
/-- `G_n^b(S)`: `(E up to isogeny, φ', c_∞, p mod K_n)` up to isomorphism;
an isomorphism is the identity of `ℂ` (it respects the `c_∞`), so it fixes `φ'`.
See more: deligne-bourbaki-355, §3, unnumbered (within the proof of Proposition 3.8).
Catalogue: nt-def-analytic-moduli-functor-g-n-b-elliptic-curves-up-to-isogeny. -/
def isogenyLevelModuli (n : ℕ) : Type 1 :=
  Quot fun A B : Σ X : AnalyticEllipticCurve IS S,
      {p // X.IsRationalLevelStructure n p} ×
        {ω : S → Fin 2 → ℂ // X.IsRationalFrame ω} =>
    A.1.IsogenyLevelEquiv n B.1 A.2.1.1 B.2.1.1 ∧ A.2.2.1 = B.2.2.1

end AnalyticEllipticCurve

end Analytic

namespace AlgebraicGeometry.Scheme

universe u

open MonoidalCategory CartesianMonoidalCategory MonObj

/-- `α : E_n ≅ (ℤ/n)²_S` by `P, Q ∈ E_n(S)`: over each geometric point
`(a, b) ↦ aP + bQ` is a bijection `(ℤ/n)² → E_n(K)` (this forces `n`
invertible, `E_n` étale).
See more: deligne-bourbaki-355, (3.7).
Catalogue: nt-con-universal-elliptic-curve-over-a-modular-curve. -/
def IsLevelStructure {S : Scheme.{u}} (E : CommGrp (Over S)) (n : ℕ)
    (P Q : 𝟙_ (Over S) ⟶ E.X) : Prop :=
  P ∈ torsionPoints E n _ ∧ Q ∈ torsionPoints E n _ ∧
    ∀ (K : Type u) [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ S),
      ∀ y ∈ torsionPoints E n (Over.mk x), ∃! ab : ZMod n × ZMod n,
        (toUnit (Over.mk x) ≫ P) ^ ab.1.val * (toUnit (Over.mk x) ≫ Q) ^ ab.2.val = y

/-- The universal elliptic curve `E_n → M_n` with `α`: every `(E', α')` over
`S` is the pull-back along a unique `S → M_n` (a cartesian square respecting
`0`, `P`, `Q`).
See more: deligne-bourbaki-355, (3.7).
Catalogue: nt-con-universal-elliptic-curve-over-a-modular-curve. -/
structure UniversalLevelCurve (n : ℕ) where
  /-- The modular curve `M_n`. -/
  M : Scheme.{u}
  /-- The universal elliptic curve `E_n`. -/
  E : EllipticCurve M
  /-- First basis section of `α`. -/
  P : 𝟙_ (Over M) ⟶ E.obj.X
  /-- Second basis section of `α`. -/
  Q : 𝟙_ (Over M) ⟶ E.obj.X
  /-- `α` is a level structure. -/
  isLevelStructure : IsLevelStructure E.obj n P Q
  /-- Universality. -/
  universal : ∀ (S : Scheme.{u}) (E' : EllipticCurve S) (P' Q' : 𝟙_ (Over S) ⟶ E'.obj.X),
    IsLevelStructure E'.obj n P' Q' → ∃! f : S ⟶ M, ∃ g : E'.obj.X.left ⟶ E.obj.X.left,
      IsPullback g E'.obj.X.hom E.obj.X.hom f ∧
        η[E'.obj.X].left ≫ g = f ≫ η[E.obj.X].left ∧
        P'.left ≫ g = f ≫ P.left ∧ Q'.left ≫ g = f ≫ Q.left

/-- A Néron model over `C` of `E` over an open `j : U ↪ C`: `N` smooth,
separated, of finite type, `N|_U ≅ E`, with `Hom_C(Y, N) ≅ Hom_U(Y_U, E)` for
smooth `Y/C` (its group law is induced). Not `AlgebraicGeometry.NeronModel`
(`Canon.AlgebraicGeometry.Variety.RationalMapDomain`, nt-def-n-ron-model-3), which is a
model over `Spec R` of a generic fibre over `Spec K`, `K = Frac R`, with no finite-type
(or separatedness) condition. Here `E` lives on an open `U ↪ C` of an arbitrary scheme `C`
and `N` is of finite type: Deligne's `X̄_Γ` is not affine and `X_Γ` is not a generic fibre.
See more: deligne-bourbaki-355, §2, (2.11).
Catalogue: nt-con-n-ron-model-of-the-universal-elliptic-curve-over-a-modular-c. -/
structure NeronModel {U C : Scheme.{u}} (j : U ⟶ C) [IsOpenImmersion j] (E : Over U) where
  /-- The model `Ē → C`. -/
  N : Over C
  /-- `Ē → C` is smooth. -/
  smooth : Smooth N.hom
  /-- `Ē → C` is separated. -/
  isSeparated : IsSeparated N.hom
  /-- `Ē → C` is of finite type. -/
  finiteType : LocallyOfFiniteType N.hom ∧ QuasiCompact N.hom
  /-- `Ē|_U ≅ E`. -/
  restrict : (Over.pullback j).obj N ≅ E
  /-- The Néron mapping property. -/
  bijective : ∀ Y : Over C, Smooth Y.hom →
    Function.Bijective fun f : Y ⟶ N => (Over.pullback j).map f ≫ restrict.hom

/-- The Néron model of the universal curve over `M_n ↪ X̄`.
See more: deligne-bourbaki-355, §2, (2.11).
Catalogue: nt-con-n-ron-model-of-the-universal-elliptic-curve-over-a-modular-c. -/
abbrev UniversalLevelCurve.NeronModel {n : ℕ} (X : UniversalLevelCurve.{u} n)
    {C : Scheme.{u}} (j : X.M ⟶ C) [IsOpenImmersion j] : Type (u + 1) :=
  Scheme.NeronModel j X.E.obj.X

end AlgebraicGeometry.Scheme
