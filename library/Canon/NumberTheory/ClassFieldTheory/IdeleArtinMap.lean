import Canon.NumberTheory.ClassFieldTheory.IdeleClass
import Canon.NumberTheory.LocalField.ClassFieldTheory.Existence
import Mathlib.Topology.Algebra.Group.Quotient

noncomputable section

open IsDedekindDomain HeightOneSpectrum
open scoped RestrictedProduct

namespace NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- The idèle class group `C_K = I_K / K^×` of a number field `K`, `K^×` embedded diagonally in
the idèle group `I_K`, with the quotient topology.
Original citation: Milne (2020), Class Field Theory, p. 11.
See more: Sutherland, 18.785 Number Theory I (Fall 2021), Lecture 28, introduction and §28.2; Stein,
Algebraic Number Theory, a Computational Approach, Definition 13.3.11; Sharifi, Algebraic Number
Theory, 2.3.
Original citation: Milne (2020), Class Field Theory, p. 171.
See more: Sharifi, Algebraic Number Theory, Definitions 10.3.10, 10.3.11; Sutherland, 18.785 Number
Theory I (Fall 2021), Lecture 28, introduction.
See more: deligne-travaux-de-shimura, §0, unnumbered.
See more: frenkel-lectures-langlands-cft, p. 12, prose.
Catalogue: nt-def-idele-class-group-2. -/
abbrev IdeleClassGroup : Type _ := IdeleGroup K ⧸ (IdeleGroup.principal K).range

variable {K}

/-- The valuative relation on the completion `K_v` at a finite prime `v` given by its valuation
`Valued.v` (`v(π) = exp(-1)` for a uniformiser `π`), under which `K_v` is a local field.
Original citation: Milne (2020), Class Field Theory, p. 11.
See more: Sharifi, Algebraic Number Theory, Definition 5.5.2.
Catalogue: nt-con-global-artin-map. -/
abbrev _root_.IsDedekindDomain.HeightOneSpectrum.adicCompletionValuativeRel
    (v : HeightOneSpectrum (𝓞 K)) : ValuativeRel (v.adicCompletion K) :=
  .ofValuation Valued.v

attribute [local instance] HeightOneSpectrum.adicCompletionValuativeRel

namespace IdeleGroup

/-- The inclusion `K_w^× ↪ I_K` at an infinite place `w`: `a` at `w`, `1` at every other place.
Original citation: Milne (2020), Class Field Theory, p. 11.
See more: Sutherland, 18.785 Number Theory I (Fall 2021), Lecture 28, introduction and §28.2; Stein,
Algebraic Number Theory, a Computational Approach, Definition 13.3.11; Sharifi, Algebraic Number
Theory, 2.3.
Catalogue: nt-con-global-artin-map. -/
def ofInfinitePlace (w : InfinitePlace K) : (w.Completion)ˣ →* IdeleGroup K :=
  letI := Classical.decEq (InfinitePlace K)
  (MonoidHom.mulSingle (fun u : InfinitePlace K => (u.Completion)ˣ) w).prod 1

/-- The inclusion `K_v^× ↪ I_K` at a finite prime `v`: `a` at `v`, `1` at every other place.
Original citation: Milne (2020), Class Field Theory, p. 11.
See more: Sutherland, 18.785 Number Theory I (Fall 2021), Lecture 28, introduction and §28.2; Stein,
Algebraic Number Theory, a Computational Approach, Definition 13.3.11; Sharifi, Algebraic Number
Theory, 2.3.
Catalogue: nt-con-global-artin-map. -/
def ofFinitePlace (v : HeightOneSpectrum (𝓞 K)) : (v.adicCompletion K)ˣ →* IdeleGroup K :=
  letI := Classical.decEq (HeightOneSpectrum (𝓞 K))
  let U (u : HeightOneSpectrum (𝓞 K)) := (Submonoid.ofClass (u.adicCompletionIntegers K)).units
  MonoidHom.prod 1 (show (v.adicCompletion K)ˣ →* FiniteIdeleGroup K from
    { toFun a := RestrictedProduct.mulSingle U v a
      map_one' := RestrictedProduct.mulSingle_one U v
      map_mul' a b := by exact RestrictedProduct.mulSingle_mul U v a b })

variable (K)

/-- The global Artin map `ψ_K : I_K → Gal(K^ab/K)` of Chevalley's approach, built from the local
Artin maps: a continuous homomorphism such that for every prime `v` of `K` the composite
`K_v^× ↪ I_K → Gal(K^ab/K)` is `K_v^× → Gal(K_v^ab/K_v) → Gal(K^ab/K)`, the local Artin map `φ_v`
followed by restriction. At a finite `v` restriction is along a `K`-embedding
`τ : K^ab → K_v^sep`; at an infinite `w` along `τ : K^ab → ℂ` extending `w`, and `φ_w(a)` is
complex conjugation for `a < 0` at a real `w` and `1` otherwise.
Original citation: Milne (2020), Class Field Theory, p. 11.
See more: Sutherland, 18.785 Number Theory I (Fall 2021), Lecture 28, introduction and §28.2; Stein,
Algebraic Number Theory, a Computational Approach, Definition 13.3.11; Sharifi, Algebraic Number
Theory, 2.3.
Catalogue: nt-con-global-artin-map. -/
structure GlobalArtinMap where
  /-- The homomorphism `ψ_K : I_K → Gal(K^ab/K)`. -/
  toMonoidHom : IdeleGroup K →* Gal(↥(maximalAbelianExtension K (AlgebraicClosure K))/K)
  /-- `ψ_K` is continuous (restricted-product topology, Krull topology). -/
  continuous_toMonoidHom : Continuous toMonoidHom
  /-- The local Artin map `φ_v : K_v^× → Gal(K_v^ab/K_v)` at each finite prime `v`. -/
  localArtinMap : ∀ (v : HeightOneSpectrum (𝓞 K)) [IsNonarchimedeanLocalField (v.adicCompletion K)],
    IsNonarchimedeanLocalField.LocalArtinMap (v.adicCompletion K)
      (SeparableClosure (v.adicCompletion K))
  /-- At a finite `v`: `τ (ψ_K(a) x) = φ_v(a) (τ x)` for a `K`-embedding `τ : K^ab → K_v^sep`
  (`τ x ∈ K_v^ab`). -/
  map_ofFinitePlace : ∀ (v : HeightOneSpectrum (𝓞 K))
    [IsNonarchimedeanLocalField (v.adicCompletion K)],
    ∃ τ : ↥(maximalAbelianExtension K (AlgebraicClosure K)) →+*
        SeparableClosure (v.adicCompletion K),
      (∀ x : K, τ (algebraMap K _ x) = algebraMap (v.adicCompletion K) _ (algebraMap K _ x)) ∧
      ∀ (a : (v.adicCompletion K)ˣ) (x : maximalAbelianExtension K (AlgebraicClosure K)),
        ∃ y : maximalAbelianExtension (v.adicCompletion K) (SeparableClosure (v.adicCompletion K)),
          (y : SeparableClosure (v.adicCompletion K)) = τ x ∧
          (((localArtinMap v).toMonoidHom a y : maximalAbelianExtension _ _) :
            SeparableClosure (v.adicCompletion K)) = τ (toMonoidHom (ofFinitePlace v a) x)
  /-- At an infinite `w`: for a `K`-embedding `τ : K^ab → ℂ` extending `w`, `ψ_K(a)` acts through
  `τ` as complex conjugation if `w` is real and `a < 0`, and trivially otherwise. -/
  map_ofInfinitePlace : ∀ w : InfinitePlace K,
    ∃ τ : ↥(maximalAbelianExtension K (AlgebraicClosure K)) →+* ℂ,
      (∀ x : K, τ (algebraMap K _ x) = w.embedding x) ∧
      ∀ (a : (w.Completion)ˣ) (x : maximalAbelianExtension K (AlgebraicClosure K)),
        (∀ hw : w.IsReal, a ∉ InfinitePlace.Completion.unitsPos hw →
          τ (toMonoidHom (ofInfinitePlace w a) x) = starRingEnd ℂ (τ x)) ∧
        ((∀ hw : w.IsReal, a ∈ InfinitePlace.Completion.unitsPos hw) →
          τ (toMonoidHom (ofInfinitePlace w a) x) = τ x)

end IdeleGroup

end NumberField

end
