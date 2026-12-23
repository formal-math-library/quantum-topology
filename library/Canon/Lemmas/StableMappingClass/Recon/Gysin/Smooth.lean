/-
The classes `κ` and `ψ` on the smooth curves from the classes `κ` on framed curves.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Stable.Facts
import Canon.Lemmas.StableMappingClass.Recon.Gysin.Evaluation
import Canon.Lemmas.StableMappingClass.Recon.Gysin.Framed
import Canon.Lemmas.StableMappingClass.Recon.Gysin.PsiClasses
import Canon.Lemmas.StableMappingClass.Kappa.Independence

/-!
# Free generation on the smooth curves

When the classes `κ` generate the cohomology of a torus quotient over the smooth curves with `m`
points freely up to a degree and the class `ψ` of one point is non-zero and vanishes on the torus
quotient over the smooth curves with one point, the classes `κ` and `ψ_1, …, ψ_m` generate the
cohomology of the smooth curves freely up to the same degree.  So the values of the polynomials are
independent and give every class of even degree.

## Main definitions

* `StableMappingClass.Recon.smoothKappa`, `StableMappingClass.Recon.smoothPsi`: the classes.
* `StableMappingClass.Recon.IsFreeUpTo M g m j`: free generation up to degree `j`.
* `StableMappingClass.Recon.HasFreeClasses M`: freeness in large genus.
* `StableMappingClass.Recon.forgetSmooth`, `StableMappingClass.Recon.markMap`: forgetting points
  of smooth curves, all but one of them.

## Main results

* `StableMappingClass.Recon.isFreelyGeneratedAt_smooth`.
* `StableMappingClass.Recon.HasFreeClasses.exists_free`.
-/

open DirectSum AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli MvPolynomial

noncomputable section

namespace StableMappingClass

variable {R : Type*} [CommRing R] {X : Type*} [TopologicalSpace X] {σ : Type*} {wt : σ → ℕ}
  {hwt : ∀ i, Even (wt i)} {v : ∀ i, singularCohomologyB R X R (wt i)}

/-- Classes generate freely when some injective map carries their values bijectively. -/
theorem isFreelyGeneratedAt_of_injective {n : ℕ} {W : Type*} {f : singularCohomologyB R X R n → W}
    (hf : Function.Injective f)
    (h : Function.Bijective fun P : weightedHomogeneousSubmodule R wt n =>
      f (evenEval R wt hwt v P.1 n)) : IsFreelyGeneratedAt R wt hwt v n :=
  ⟨fun _ _ e => h.1 (congrArg f e), fun y => (h.2 (f y)).imp fun _ hP => hf hP⟩

end StableMappingClass

namespace StableMappingClass.Recon

variable (M : ModuliIntersectionData.{1})

/-- The degrees of the classes `κ`. -/
local notation "kappaWeight" => fun i : ℕ => 2 * (i + 1)

/-- The degrees of the classes `κ` are even. -/
theorem even_kappaWeight (i : ℕ) : Even (kappaWeight i) :=
  even_two_mul _

/-- The class `κ_{i+1}` on the smooth curves. -/
def smoothKappa (g n i : ℕ) :
    singularCohomologyB ℂ ↥((M.toModularGluingData.boundary g n)ᶜ) ℂ (kappaWeight i) :=
  singularCohomologyB.map ℂ ℂ (kappaWeight i) (smoothInclusion M g n)
    (DirectSum.component ℂ ℕ (singularCohomologyB ℂ (M.space g n) ℂ) (kappaWeight i)
      (kappaClass M (i + 1) g n))

/-- The class `ψ_a` on the smooth curves. -/
def smoothPsi (g n : ℕ) (a : Fin n) :
    singularCohomologyB ℂ ↥((M.toModularGluingData.boundary g n)ᶜ) ℂ 2 :=
  singularCohomologyB.map ℂ ℂ 2 (smoothInclusion M g n) (M.psi a)

/-- The classes `κ` and `ψ` generate the cohomology of the smooth curves freely up to degree `j`. -/
def IsFreeUpTo (g m j : ℕ) : Prop :=
  ∀ n ≤ j, IsFreelyGeneratedAt ℂ (sumWeight (Fin m) kappaWeight)
    (even_sumWeight (hwt := even_kappaWeight) (Fin m))
    (sumClasses (smoothKappa M g m) (smoothPsi M g m)) n

/-- **Freeness in large genus**: in each degree, from some genus on, the classes `κ` and `ψ`
generate the cohomology of the smooth curves with points freely. -/
def HasFreeClasses : Prop :=
  ∀ j, ∃ G₀, ∀ G, G₀ ≤ G → ∀ m, 1 ≤ m → IsFreeUpTo M G m j

variable {M} {g m : ℕ}

/-- The weights as twice the weights of the polynomials. -/
theorem sumWeight_kappaWeight (s : ℕ ⊕ Fin m) :
    sumWeight (Fin m) kappaWeight s = 2 * tautWeight m s := by
  cases s <;> rfl

/-- The values of the evaluation on smooth curves at the variables. -/
theorem smoothEval_X_eq_sumClasses (s : ℕ ⊕ Fin m) :
    smoothEval M g m (MvPolynomial.X s) = ComplexCohomology.of (sumWeight (Fin m) kappaWeight s)
      (sumClasses (smoothKappa M g m) (smoothPsi M g m) s) := by
  rw [smoothEval, AlgHom.comp_apply, tautEval, evenAeval_X]
  rcases s with i | a
  · exact singularCohomologyRingMap_of ℂ _ _ _
  · exact singularCohomologyRingMap_of ℂ _ _ _

/-- **Free generation gives independence and generation on the smooth curves.** -/
theorem free_of_isFreelyGeneratedAt {j : ℕ}
    (h : ∀ n ≤ 2 * j, IsFreelyGeneratedAt ℂ (sumWeight (Fin m) kappaWeight)
      (even_sumWeight (hwt := even_kappaWeight) (Fin m))
      (sumClasses (smoothKappa M g m) (smoothPsi M g m)) n) :
    IsInjectiveUpTo (tautWeight m) (smoothEval M g m) j ∧
      ∀ i ≤ j, IsGeneratedAt (tautWeight m) (smoothEval M g m) i :=
  ⟨isInjectiveUpTo_of_isFreelyGeneratedAt sumWeight_kappaWeight smoothEval_X_eq_sumClasses
      fun _ hi => h _ (Nat.mul_le_mul_left 2 hi),
    fun _ hi => isGeneratedAt_of_isFreelyGeneratedAt sumWeight_kappaWeight
      smoothEval_X_eq_sumClasses (h _ (Nat.mul_le_mul_left 2 hi))⟩

/-- **Freeness in large genus gives independence and generation there.** -/
theorem HasFreeClasses.exists_free (h : HasFreeClasses M) (j : ℕ) :
    ∃ G₀, ∀ G, G₀ ≤ G → ∀ m, 1 ≤ m → m ≤ 3 →
      IsInjectiveUpTo (tautWeight m) (smoothEval M G m) j ∧
        ∀ i ≤ j, IsGeneratedAt (tautWeight m) (smoothEval M G m) i :=
  (h (2 * j)).imp fun _ hG G hGG m h1 _ => free_of_isFreelyGeneratedAt (hG G hGG m h1)

section Quotient

variable {P P₁ : Type 1} [TopologicalSpace P] [TopologicalSpace P₁] [MulAction (Fin m → ℂˣ) P]
  [MulAction (Fin 1 → ℂˣ) P₁]
  {p : C(P, ((M.toModularGluingData.boundary g m)ᶜ : Set (M.space g m)))}
  {p₁ : C(P₁, ((M.toModularGluingData.boundary g 1)ᶜ : Set (M.space g 1)))}

/-- **The classes `κ` and `ψ` generate the cohomology of the smooth curves freely** when the
classes `κ` do so for a torus quotient over them. -/
theorem isFreelyGeneratedAt_smooth [ContinuousSMul (Fin m → ℂˣ) P]
    [ContinuousSMul (Fin 1 → ℂˣ) P₁] [Small.{0} P] [Small.{0} P₁]
    [PathConnectedSpace ↥((M.toModularGluingData.boundary g 1)ᶜ)]
    (hp : IsTorusQuotient (ι := Fin m) p) (hp₁ : IsTorusQuotient (ι := Fin 1) p₁)
    (φ : Fin m → C(↥((M.toModularGluingData.boundary g m)ᶜ),
      ↥((M.toModularGluingData.boundary g 1)ᶜ)))
    (Φ : Fin m → C(P, P₁))
    (hΦ : ∀ i (t : Fin m → ℂˣ) a, Φ i (t • a) = (fun _ : Fin 1 => t i) • Φ i a)
    (hφ : ∀ i a, φ i (p a) = p₁ (Φ i a))
    (hψφ : ∀ i, singularCohomologyB.map ℂ ℂ 2 (φ i) (smoothPsi M g 1 0) = smoothPsi M g m i)
    (hψ0 : singularCohomologyB.map ℂ ℂ 2 p₁ (smoothPsi M g 1 0) = 0)
    (hψ : smoothPsi M g 1 0 ≠ 0) {K : ℕ}
    (hκ : ∀ n ≤ K, IsFreelyGeneratedAt ℂ kappaWeight even_kappaWeight
      (fun i => singularCohomologyB.map ℂ ℂ (kappaWeight i) p (smoothKappa M g m i)) n) :
    ∀ n ≤ K, IsFreelyGeneratedAt ℂ (sumWeight (Fin m) kappaWeight)
      (even_sumWeight (hwt := even_kappaWeight) (Fin m))
      (sumClasses (smoothKappa M g m) (smoothPsi M g m)) n := by
  have h := isFreelyGeneratedAt_sum_of_pullback hp hp₁ Φ φ hΦ hφ
    exists_eq_smul_one_of_pathConnectedSpace hψ0 hψ hκ
  rwa [funext hψφ] at h

end Quotient

section Forget

variable (hforget : ∀ g n (h : 2 < 2 * g + n) (x : M.space g (n + 1)),
  x ∉ M.toModularGluingData.boundary g (n + 1) →
    M.forget h x ∉ M.toModularGluingData.boundary g n)
  (hrelabel : ∀ g n (σ : Equiv.Perm (Fin n)) (x : M.space g n),
    x ∉ M.toModularGluingData.boundary g n →
      M.relabel (g := g) σ x ∉ M.toModularGluingData.boundary g n)

/-- Forgetting the last point of a smooth curve. -/
def forgetSmooth {n : ℕ} (h : 2 < 2 * g + n) :
    C(↥((M.toModularGluingData.boundary g (n + 1))ᶜ),
      ↥((M.toModularGluingData.boundary g n)ᶜ)) :=
  ⟨fun x => ⟨M.forget h x.1, hforget g n h x.1 x.2⟩,
    ((M.forget h).continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- Forgetting all points but the first of a smooth curve. -/
def forgetToOne (hg : 1 ≤ g) : ∀ k,
    C(↥((M.toModularGluingData.boundary g (k + 1))ᶜ),
      ↥((M.toModularGluingData.boundary g 1)ᶜ))
  | 0 => ContinuousMap.id _
  | k + 1 => (forgetToOne hg k).comp (forgetSmooth hforget (n := k + 1) (by omega))

/-- Moving a point to the first place and forgetting all others. -/
def markMap (hg : 1 ≤ g) {k : ℕ} (i : Fin (k + 1)) :
    C(↥((M.toModularGluingData.boundary g (k + 1))ᶜ),
      ↥((M.toModularGluingData.boundary g 1)ᶜ)) :=
  (forgetToOne hforget hg k).comp
    ⟨fun x => ⟨M.relabel (g := g) (Equiv.swap 0 i) x.1, hrelabel g (k + 1) _ x.1 x.2⟩,
      ((M.relabel (g := g) (Equiv.swap 0 i)).hom.continuous.comp
        continuous_subtype_val).subtype_mk _⟩

variable (hpsi : ∀ g n (h : 2 < 2 * g + n) (a : Fin n),
  ComplexCohomology.pullback (smoothInclusion M g (n + 1))
      (ComplexCohomology.pullback (M.forget h) (M.psiClass a)) =
    ComplexCohomology.pullback (smoothInclusion M g (n + 1)) (M.psiClass a.castSucc))

include hpsi in
/-- The class `ψ` at the first point pulls back along forgetting the others. -/
theorem pullback_forgetToOne (hg : 1 ≤ g) : ∀ k,
    ComplexCohomology.pullback (forgetToOne hforget hg k)
        (ComplexCohomology.pullback (smoothInclusion M g 1) (M.psiClass (0 : Fin 1))) =
      ComplexCohomology.pullback (smoothInclusion M g (k + 1)) (M.psiClass (0 : Fin (k + 1)))
  | 0 => DFunLike.congr_fun (singularCohomologyRingMap_id ℂ) _
  | k + 1 => by
    have ih := congrArg
      (ComplexCohomology.pullback (forgetSmooth hforget (g := g) (n := k + 1) (by omega)))
      (pullback_forgetToOne hg k)
    rw [forgetToOne, ← singularCohomologyRingMap_map, ih, singularCohomologyRingMap_map]
    refine Eq.trans ?_ (hpsi g (k + 1) (by omega) 0)
    rw [singularCohomologyRingMap_map]
    rfl

include hpsi in
/-- **The class `ψ` of a point is the pull-back of that of the only point.** -/
theorem map_markMap_smoothPsi (hF : PsiGluingFacts M) (hg : 1 ≤ g) {k : ℕ} (i : Fin (k + 1)) :
    singularCohomologyB.map ℂ ℂ 2 (markMap hforget hrelabel hg i) (smoothPsi M g 1 0) =
      smoothPsi M g (k + 1) i := by
  have h1 : ∀ n (a : Fin n), ComplexCohomology.pullback (smoothInclusion M g n) (M.psiClass a) =
      ComplexCohomology.of 2 (smoothPsi M g n a) := fun _ _ => singularCohomologyRingMap_of ℂ _ _ _
  refine DirectSum.of_injective (β := fun q =>
      singularCohomologyB ℂ ↥((M.toModularGluingData.boundary g (k + 1))ᶜ) ℂ q) 2 ?_
  refine (singularCohomologyRingMap_of ℂ _ _ _).symm.trans (Eq.trans ?_ (h1 (k + 1) i))
  change ComplexCohomology.pullback (markMap hforget hrelabel hg i)
    (ComplexCohomology.of 2 (smoothPsi M g 1 0)) = _
  rw [← h1, markMap, ← singularCohomologyRingMap_map, pullback_forgetToOne hforget hpsi hg,
    singularCohomologyRingMap_map]
  conv_rhs => rw [show i = (Equiv.swap 0 i).symm 0 by rw [Equiv.symm_swap, Equiv.swap_apply_left],
    ← hF.relabel g (k + 1) (by omega), singularCohomologyRingMap_map]
  rfl

end Forget

end StableMappingClass.Recon
