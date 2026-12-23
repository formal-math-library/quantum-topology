import Canon.NumberTheory.ClassFieldTheory.IdeleClass
import Canon.Algebra.Central.CrossedProduct
import Mathlib.FieldTheory.Galois.Notation
import Mathlib.NumberTheory.NumberField.Completion.LiesOverInstances
import Mathlib.NumberTheory.RamificationInertia.Valuation

noncomputable section

open IsDedekindDomain HeightOneSpectrum NumberField

namespace NumberField

/-- An action of `Gal(L/K)` on `∏_{w|v} L_w` (`Lw w` the completion at `w`, `i w : L → L_w`,
`j w : K_v → L_w`) by ring automorphisms that are continuous, fix the constant families `(a)_w`,
`a ∈ K_v`, and satisfy `σ (i_w a)_w = (i_w (σ a))_w` for `a ∈ L`.
Original citation: Milne (2020), Class Field Theory, p. 203.
See more: Kedlaya, Notes on class field theory, Definition 6.3.1, Remark 6.3.2.
Catalogue: nt-con-galois-action-on-the-product-of-completions-above-a-prime. -/
structure GaloisActionAbove (K L : Type*) [Field K] [Field L] [Algebra K L] {ι : Type*}
    (Kv : Type*) (Lw : ι → Type*) [Field Kv] [∀ w, Field (Lw w)] [∀ w, TopologicalSpace (Lw w)]
    (i : ∀ w, L →+* Lw w) (j : ∀ w, Kv →+* Lw w) where
  /-- The action `σ ↦ (x ↦ σ x)`. -/
  toHom : Gal(L/K) →* RingAut (Π w, Lw w)
  /-- (a) every `σ` acts continuously. -/
  continuous (σ : Gal(L/K)) : Continuous (toHom σ)
  /-- (b) the constant families `(a, …, a)`, `a ∈ K_v`, are fixed. -/
  map_const (σ : Gal(L/K)) (a : Kv) : toHom σ (fun w => j w a) = fun w => j w a
  /-- (c) `σ (…, i_w a, …) = (…, i_w (σ a), …)` for `a ∈ L`. -/
  map_diag (σ : Gal(L/K)) (a : L) : toHom σ (fun w => i w a) = fun w => i w (σ a)

end NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace IsDedekindDomain.HeightOneSpectrum

/-- The primes `w` of `L` above a finite prime `v` of `K` form a finite set.
Original citation: Milne (2020), Class Field Theory, p. 176-177.
See more: Kedlaya, Notes on class field theory, Definitions 6.3.1, 6.3.4; Sharifi, Algebraic Number
Theory, Definition 10.3.20.
Catalogue: nt-con-norm-map-on-ideles. -/
instance (v : HeightOneSpectrum (𝓞 K)) :
    Fintype {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal} :=
  haveI := v.isMaximal
  @Fintype.ofFinite _ <| Finite.of_injective
    (fun w => (⟨w.1.asIdeal, w.1.isPrime, w.2⟩ : v.asIdeal.primesOver (𝓞 L)))
    fun _ _ h => Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val h))

/-- The embedding `K_v → L_w` for a finite prime `w | v`: the completion of `K → L`, uniformly
continuous for the `v`- and `w`-adic uniformities.
Original citation: Milne (2020), Class Field Theory, p. 176-177.
See more: Kedlaya, Notes on class field theory, Definitions 6.3.1, 6.3.4; Sharifi, Algebraic Number
Theory, Definition 10.3.20.
Catalogue: nt-con-norm-map-on-ideles. -/
def adicCompletionMap (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal] : v.adicCompletion K →+* w.adicCompletion L :=
  (adicCompletion.equiv L w).symm.toRingHom.comp <|
    (UniformSpace.Completion.mapRingHom
      (algebraMap (WithVal (v.valuation K)) (WithVal (w.valuation L)))
      (uniformContinuous_algebraMap_liesOver K L v w).continuous).comp
      (adicCompletion.equiv K v).toRingHom

end IsDedekindDomain.HeightOneSpectrum

namespace NumberField.IdeleGroup

/-- The infinite places of `L` above an infinite place `v` of `K` form a finite set.
Original citation: Milne (2020), Class Field Theory, p. 176-177.
See more: Kedlaya, Notes on class field theory, Definitions 6.3.1, 6.3.4; Sharifi, Algebraic Number
Theory, Definition 10.3.20.
Catalogue: nt-con-norm-map-on-ideles. -/
instance (v : InfinitePlace K) : Fintype {w : InfinitePlace L // w.LiesOver v} :=
  Fintype.ofFinite _

variable (K L) in
/-- The local norms of an idèle of `L`: `a ↦ (∏_{w|v} Nm_{L_w/K_v}(a_w))_v ∈ ∏_v K_v^×`, over the
infinite and the finite places `v` of `K`.
Original citation: Milne (2020), Class Field Theory, p. 176-177.
See more: Kedlaya, Notes on class field theory, Definitions 6.3.1, 6.3.4; Sutherland, 18.785 Number
Theory I (Fall 2021), Lecture 28, Definition 28.1; Sharifi, Algebraic Number Theory, Definition
13.3.20.
Catalogue: nt-con-norm-map-on-ideles. -/
def localNorm : IdeleGroup L →*
    (Π v : InfinitePlace K, (v.Completion)ˣ) ×
      Π v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ :=
  (MonoidHom.pi fun v : InfinitePlace K => ∏ w : {w : InfinitePlace L // w.LiesOver v},
    letI := w.2
    letI := (NumberField.LiesOver.completionMap (v := v) (w := w.1)).toAlgebra
    (Units.map (Algebra.norm v.Completion)).comp
      ((Pi.evalMonoidHom (fun w : InfinitePlace L => (w.Completion)ˣ) w.1).comp
        (MonoidHom.fst (Π w : InfinitePlace L, (w.Completion)ˣ) (FiniteIdeleGroup L)))).prod
  (MonoidHom.pi fun v : HeightOneSpectrum (𝓞 K) =>
    ∏ w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal},
    letI := w.2
    letI := (adicCompletionMap v w.1).toAlgebra
    (Units.map (Algebra.norm (v.adicCompletion K))).comp
      ((RestrictedProduct.evalMonoidHom (fun w : HeightOneSpectrum (𝓞 L) => (w.adicCompletion L)ˣ)
        w.1).comp (MonoidHom.snd (Π w : InfinitePlace L, (w.Completion)ˣ) (FiniteIdeleGroup L))))

variable (K L) in
/-- The norm `Nm_{L/K} : I_L → I_K`, `(a_w) ↦ (∏_{w|v} Nm_{L_w/K_v}(a_w))_v`, commuting with the
principal embeddings `L^× → I_L`, `K^× → I_K` and `Nm_{L/K} : L^× → K^×`.
Original citation: Milne (2020), Class Field Theory, p. 176-177.
See more: Kedlaya, Notes on class field theory, Definitions 6.3.1, 6.3.4; Sutherland, 18.785 Number
Theory I (Fall 2021), Lecture 28, Definition 28.1; Sharifi, Algebraic Number Theory, Definition
13.3.20.
Catalogue: nt-con-norm-map-on-ideles. -/
structure NormMap where
  /-- The homomorphism `Nm_{L/K} : I_L → I_K`. -/
  toHom : IdeleGroup L →* IdeleGroup K
  /-- The component at an infinite `v` is `∏_{w|v} Nm_{L_w/K_v}(a_w)`. -/
  infinite_apply (a : IdeleGroup L) (v : InfinitePlace K) : (toHom a).1 v = (localNorm K L a).1 v
  /-- The component at a finite `v` is `∏_{w|v} Nm_{L_w/K_v}(a_w)`. -/
  finite_apply (a : IdeleGroup L) (v : HeightOneSpectrum (𝓞 K)) :
    (toHom a).2.1 v = (localNorm K L a).2 v
  /-- `Nm_{L/K}(i_L x) = i_K(Nm_{L/K} x)` for `x ∈ L^×`. -/
  map_principal (x : Lˣ) :
    toHom (principal L x) = principal K (Units.map (Algebra.norm K : L →* K) x)

/-- The norm `Nm_{L/K} : C_L → C_K` on idèle classes `C = I/K^×`, induced by `Nm_{L/K} : I_L → I_K`.
Original citation: Milne (2020), Class Field Theory, p. 207.
See more: Kedlaya, Notes on class field theory, Definition 6.3.4; Sharifi, Algebraic Number Theory,
Definition 10.3.21.
Catalogue: nt-con-the-norm-map-on-idele-classes. -/
def NormMap.classNorm (N : NormMap K L) :
    IdeleGroup L ⧸ (principal L).range →* IdeleGroup K ⧸ (principal K).range :=
  QuotientGroup.map _ _ N.toHom <| by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (N.map_principal x).symm⟩

variable (K L) in
/-- The action of `Gal(L/K)` on `I_L` for which every inclusion `∏_{w|v} L_w^× → I_L` is a
`G`-homomorphism: each projection `I_L → ∏_{w|v} L_w` is equivariant for the action of
`GaloisActionAbove` on the target, at every infinite and every finite `v`.
Original citation: Milne (2020), Class Field Theory, p. 205.
See more: Kedlaya, Notes on class field theory, Definition 6.3.1.
Catalogue: nt-con-galois-action-on-the-id-le-group-i-l. -/
structure GaloisAction where
  /-- The action `σ ↦ (α ↦ σ α)` on `I_L`. -/
  toHom : Gal(L/K) →* MulAut (IdeleGroup L)
  /-- The action on `∏_{w|v} L_w` at an infinite `v`. -/
  aboveInfinite (v : InfinitePlace K) : GaloisActionAbove K L v.Completion
    (fun w : {w : InfinitePlace L // w.LiesOver v} => w.1.Completion)
    (fun w => algebraMap L w.1.Completion)
    (fun w => letI := w.2; NumberField.LiesOver.completionMap (v := v) (w := w.1))
  /-- The action on `∏_{w|v} L_w` at a finite `v`. -/
  aboveFinite (v : HeightOneSpectrum (𝓞 K)) : GaloisActionAbove K L (v.adicCompletion K)
    (fun w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal} =>
      w.1.adicCompletion L)
    (fun w => algebraMap L (w.1.adicCompletion L)) (fun w => letI := w.2; adicCompletionMap v w.1)
  /-- `I_L → ∏_{w|v} L_w` is equivariant at an infinite `v`. -/
  infinite_apply (σ : Gal(L/K)) (a : IdeleGroup L) (v : InfinitePlace K) :
    (fun w : {w : InfinitePlace L // w.LiesOver v} => ((toHom σ a).1 w.1 : w.1.Completion)) =
      (aboveInfinite v).toHom σ fun w => (a.1 w.1 : w.1.Completion)
  /-- `I_L → ∏_{w|v} L_w` is equivariant at a finite `v`. -/
  finite_apply (σ : Gal(L/K)) (a : IdeleGroup L) (v : HeightOneSpectrum (𝓞 K)) :
    (fun w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal} =>
      ((toHom σ a).2.1 w.1 : w.1.adicCompletion L)) =
      (aboveFinite v).toHom σ fun w => (a.2.1 w.1 : w.1.adicCompletion L)

end NumberField.IdeleGroup

end
