import Canon.NumberTheory.ClassFieldTheory.SecondInequality
import Canon.NumberTheory.LocalField.BrauerGroup

noncomputable section

open IsDedekindDomain HeightOneSpectrum NumberField CategoryTheory WithZero

universe u

namespace NumberField.IdeleGroup.GaloisAction

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (ρ : GaloisAction K L)

/-- The idèle group `I_L` as a `Gal(L/K)`-module (written additively), `σ` acting by `ρ`.
Original citation: Milne (2020), Class Field Theory, p. 239.
See more: Sharifi, Algebraic Number Theory, Lemma 10.3.19 (proof); Theorem 10.8.8.
Catalogue: nt-not-h-2-l-k-for-a-galois-extension-of-number-fields-via-the-idel. -/
def ideleRep : Rep ℤ Gal(L/K) :=
  letI : MulDistribMulAction Gal(L/K) (IdeleGroup L) := MulDistribMulAction.compHom _ ρ.toHom
  Rep.ofMulDistribMulAction Gal(L/K) (IdeleGroup L)

/-- The idèle class group `C_L = I_L / L^×` as a `Gal(L/K)`-module: the quotient of `I_L` by the
principal idèles, which `ρ` preserves (`σ (a, a, …) = (σ a, σ a, …)`).
Original citation: Milne (2020), Class Field Theory, p. 239.
See more: Sharifi, Algebraic Number Theory, Lemma 10.3.19 (proof); Theorem 10.8.8.
Catalogue: nt-not-h-2-l-k-for-a-galois-extension-of-number-fields-via-the-idel. -/
def ideleClassRep : Rep ℤ Gal(L/K) :=
  Rep.quotient ρ.ideleRep (Subgroup.toAddSubgroup (principal L).range).toIntSubmodule <| by
    have key (σ : Gal(L/K)) (y : Lˣ) : ρ.toHom σ (principal L y) = principal L (σ • y) := by
      refine Prod.ext (funext fun w => Units.ext ?_) (Subtype.ext (funext fun w => Units.ext ?_))
      · have hw : w.LiesOver (w.comap (algebraMap K L)) := ⟨rfl⟩
        exact (congrFun (ρ.infinite_apply σ (principal L y) _) ⟨w, hw⟩).trans
          (congrFun ((ρ.aboveInfinite _).map_diag σ y) ⟨w, hw⟩)
      · let v : HeightOneSpectrum (𝓞 K) := ⟨w.asIdeal.under (𝓞 K),
          (haveI := w.isPrime; inferInstance), Ideal.under_ne_bot (𝓞 K) w.ne_bot⟩
        have hw : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
        exact (congrFun (ρ.finite_apply σ (principal L y) v) ⟨w, hw⟩).trans
          (congrFun ((ρ.aboveFinite v).map_diag σ y) ⟨w, hw⟩)
    rintro σ x ⟨y, hy⟩
    refine ⟨σ • y, ?_⟩
    change principal L (σ • y) = ρ.toHom σ (Additive.toMul x)
    rw [← key]
    exact congrArg _ hy

/-- The projection `I_L → C_L` of `Gal(L/K)`-modules.
Original citation: Milne (2020), Class Field Theory, p. 239.
See more: Sharifi, Algebraic Number Theory, Lemma 10.3.19 (proof); Theorem 10.8.8.
Catalogue: nt-not-h-2-l-k-for-a-galois-extension-of-number-fields-via-the-idel. -/
def ideleClassProj : ρ.ideleRep ⟶ ρ.ideleClassRep := Rep.mkQ _ _ _

/-- `H²(L/K) = H²(Gal(L/K), C_L)`, the second cohomology of `Gal(L/K)` with coefficients in the
idèle class group of `L` (regarded, by inflation, as the part of `H²(K^al/K)` split by `L`).
Original citation: Milne (2020), Class Field Theory, p. 239.
See more: Sharifi, Algebraic Number Theory, Lemma 10.3.19 (proof); Theorem 10.8.8.
Catalogue: nt-not-h-2-l-k-for-a-galois-extension-of-number-fields-via-the-idel. -/
def ideleClassH2 : ModuleCat ℤ := groupCohomology ρ.ideleClassRep 2

/-- `H²(L/K)'`: the image in `H²(L/K)` of the local Brauer groups, i.e. of
`⊕_v Br(L_v/K_v) ≅ H²(Gal(L/K), I_L) → H²(Gal(L/K), C_L)`, the map induced by `I_L → C_L`.
Original citation: Milne (2020), Class Field Theory, p. 240.
See more: Kedlaya, Notes on class field theory, §7.6.
Catalogue: nt-con-h-2-l-k-the-image-of-the-local-brauer-groups-in-h-2-l-k. -/
def localBrauerImage : Submodule ℤ ρ.ideleClassH2 :=
  LinearMap.range (groupCohomology.map (A := ρ.ideleRep) (MonoidHom.id _) ρ.ideleClassProj 2).hom

end NumberField.IdeleGroup.GaloisAction

namespace BrauerGroup

open scoped Classical in
/-- The invariant `inv_v : Br(K_v) → ℚ/ℤ` at an archimedean place: `0` on the trivial class `[F]`
and `1/2` on any other class. For `F = ℝ` this sends `[ℍ]` to `1/2`. For `F = ℂ` every class is
trivial and the value is `0`.
Original citation: Milne (2020), Class Field Theory, p. 240.
See more: Kedlaya, Notes on class field theory, §7.6.
Catalogue: nt-con-the-sum-of-local-invariants-map-sigma-direct-sum-of-br-l-v-k. -/
def archimedeanInvariant {F : Type u} [Field F] (x : BrauerGroup.{u, u} F) :
    ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) :=
  if x = Quotient.mk _ ⟨AlgCat.of F F⟩ then 0 else QuotientAddGroup.mk (2⁻¹ : ℚ)

end BrauerGroup

namespace NumberField

variable (K : Type) [Field K] [NumberField K]

/-- An element `(β_v)_v` of `⊕_v Br(K_v)`, over all places `v` of `K`: a class `β_w ∈ Br(K_w)` at
every infinite place, and a class `β_v ∈ Br(K_v)` at every finite place, trivial for almost all `v`.
Original citation: Milne (2020), Class Field Theory, p. 240.
See more: Kedlaya, Notes on class field theory, §7.6.
Catalogue: nt-con-the-sum-of-local-invariants-map-sigma-direct-sum-of-br-l-v-k. -/
structure LocalBrauerFamily where
  /-- The component `β_w ∈ Br(K_w)` at an infinite place `w`. -/
  inf (w : InfinitePlace K) : BrauerGroup.{0, 0} w.Completion
  /-- The component `β_v ∈ Br(K_v)` at a finite place `v`. -/
  fin (v : HeightOneSpectrum (𝓞 K)) : BrauerGroup.{0, 0} (v.adicCompletion K)
  /-- Almost every finite component is the trivial class `[K_v]`. -/
  finite_support : {v | fin v ≠ Quotient.mk _ ⟨AlgCat.of _ (v.adicCompletion K)⟩}.Finite

variable {K}

/-- The sum-of-local-invariants map `Σ : ⊕_v Br(K_v) → ℚ/ℤ`, `(β_v)_v ↦ Σ_v inv_v(β_v)`.
Restricted to `⊕_v Br(L_v/K_v)` for a finite Galois `L/K`, its image is `(1/n₀)ℤ/ℤ`,
`n₀ = lcm_v [L_w : K_v]`.
Original citation: Milne (2020), Class Field Theory, p. 240.
See more: Kedlaya, Notes on class field theory, §7.6.
Catalogue: nt-con-the-sum-of-local-invariants-map-sigma-direct-sum-of-br-l-v-k. -/
def LocalBrauerFamily.sumInvariants (β : LocalBrauerFamily K) :
    ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) :=
  ∑ w, BrauerGroup.archimedeanInvariant (β.inf w) +
    ∑ᶠ v, BrauerGroup.localInvariant (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) (β.fin v)

variable (K) in
/-- A global invariant map `inv_K : H²(Ω/K) ≃ ℚ/ℤ` on `H` (standing for `H²(Ω/K)`) relative to the
map `loc : ⊕_v Br(K_v) → H` (induced by the `Br(K_v) ↪ H²(Ω/K)`): a group isomorphism whose
composite with `loc` is `Σ_v inv_v`.
Original citation: Milne (2020), Class Field Theory, p. 242.
See more: Sharifi, Algebraic Number Theory, Definition 8.1.6; §10.9, Theorem 10.9.11; Clark,
Noncommutative Algebra.
Catalogue: nt-con-global-invariant-map. -/
structure GlobalInvariantMap (H : Type*) [AddCommGroup H] (loc : LocalBrauerFamily K → H) where
  /-- The isomorphism `inv_K : H ≃ ℚ/ℤ`. -/
  toAddEquiv : H ≃+ ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)
  /-- `inv_K(loc (β_v)_v) = Σ_v inv_v(β_v)`. -/
  map_loc (β : LocalBrauerFamily K) : toAddEquiv (loc β) = β.sumInvariants

namespace GlobalInvariantMap

variable {L : Type} [Field L] [NumberField L] [Algebra K L] {H : Type*} [AddCommGroup H]
  {loc : LocalBrauerFamily K → H} (f : GlobalInvariantMap K H loc)
  (ρ : IdeleGroup.GaloisAction K L) (ι : ρ.ideleClassH2 →+ H)

/-- `inv_{L/K} : H²(L/K) → ℚ/ℤ`, the restriction of `inv_K` along `ι : H²(L/K) → H²(Ω/K)`
(inflation); for the true `ι` it is an isomorphism onto `(1/n)ℤ/ℤ`, `n = [L:K]`.
Original citation: Milne (2020), Class Field Theory, p. 242.
See more: Sharifi, Algebraic Number Theory, Remark 8.1.4; Theorem 10.9.11.
Catalogue: nt-con-the-isomorphism-inv-l-k-h-l-k-1-n-z-z. -/
def relativeInvariant : ρ.ideleClassH2 →+ ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) :=
  f.toAddEquiv.toAddMonoidHom.comp ι

open scoped Classical in
/-- The fundamental class `u_{L/K} ∈ H²(L/K)`: the element with `inv_{L/K}(u_{L/K}) = 1/n mod ℤ`,
`n = [L:K]`, in the group `H²(L/K)` of order `n`. The definition picks such an element by choice
and returns `0` if none exists.
Original citation: Milne (2020), Class Field Theory, p. 242.
See more: Sharifi, Algebraic Number Theory, Definition 8.1.6; §10.9, Theorem 10.9.11; Clark,
Noncommutative Algebra.
Catalogue: nt-def-fundamental-class-2. -/
def fundamentalClass : ρ.ideleClassH2 :=
  if h : ∃ u, f.relativeInvariant ρ ι u = QuotientAddGroup.mk (Module.finrank K L : ℚ)⁻¹ then
    h.choose
  else 0

end GlobalInvariantMap

end NumberField

end
