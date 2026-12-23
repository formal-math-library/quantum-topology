/-
The modified quantum master equation without interaction is that of abelian BF theory.
-/
import Canon.FieldTheory.BVBFV.AbelianBFState
import Canon.QuantisationTheory.BVBFV.MasterEquation
import Canon.Lemmas.SharedLemmasB.AbelianVariables
import Canon.Lemmas.FieldTheory.BVBFV.Laplacian
import Canon.Lemmas.FieldTheory.BVBFV.ResidualPairing

/-!
# The modified quantum master equation of abelian BF theory

The operator `ħ² Δ + Ω` of a perturbed theory acts on series of Laurent polynomials in `ħ`, that of
abelian BF theory on functionals of the fields at a fixed `ħ`. For one component they agree: at
every `ħ`, on the part without vertices and in the coordinates of dual bases, the first operator is
the second. So the modified quantum master equation of a theory without interaction holds exactly
when the master equation of abelian BF theory holds at every `ħ`.

* `SharedLemmasB.laplacian_eq_sum_of_darboux`: the Laplacian of an odd symplectic space in dual
  families.
* `SharedLemmasB.hbarValue_masterOperator`: the two operators agree.
* `SharedLemmasB.solvesMasterEquation_iff`: the part without vertices, for any interaction.
* `SharedLemmasB.solvesModifiedQME_iff`: the two equations agree without interaction.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace SharedLemmasB

open BVBFV Module

section Laplacian

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {B : GradedSpace.{0}} {R : Type*} [CommRing R] [Algebra ℝ R]
  {f : List ((GradedSpace.ofDegrees V).prod B).Point → R}

/-- A vector is the sum of the dual vectors of a basis with its pairings as coefficients. -/
theorem sum_pairing_dualVector (hb : IsOddSymplectic b)
    (hf : f ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod B) R) {s : Finset ℤ} {h : ℤ}
    (hs : -1 - h ∈ s) (x : V h) :
    ∑ g ∈ s, ∑ᶠ i : Basis.ofVectorSpaceIndex ℝ (V g),
      algebraMap ℝ R (b h g x (Basis.ofVectorSpace ℝ (V g) i)) •
        insertion (leftPoint B (dualVector b g ((Basis.ofVectorSpace ℝ (V g)).coord i))) f =
      insertion (leftPoint B x) f := by
  have : ∀ g, FiniteDimensional ℝ (V g) := hb.1
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.sum_eq_single (-1 - h)]
  · rw [← insertion_leftPoint_sum (isLinearMap_insertion hf _), hb.sum_coord_smul_dualVector,
      hb.leftPoint_dualVector_pairing B (by ring)]
  · intro g _ hg
    simp [show b h g = 0 from hb.2.2.1 h g (by omega)]
  · exact fun h => absurd hs h

/-- **The Laplacian in a Darboux family**: if every vector is the sum of the vectors `x j` and
`y j` with its pairings with the other one as coefficients, then the Laplacian is the sum of the
second derivatives along `x j` and `y j`. -/
theorem laplacian_eq_sum_of_darboux (hb : IsOddSymplectic b)
    (hf : f ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod B) R) {J : Type*} [Fintype J]
    (d : J → ℤ) (x : ∀ j, V (d j)) (e : J → ℤ) (y : ∀ j, V (e j)) (c : J → ℝ)
    (hde : ∀ j, d j + e j = -1)
    (h : ∀ (φ : ∀ g, V g →ₗ[ℝ] R) g (v : V g), φ g v = ∑ j, c j •
      (b g (e j) v (y j) • φ (d j) (x j) + b g (d j) v (x j) • φ (e j) (y j)))
    (l : List ((GradedSpace.ofDegrees V).prod B).Point) :
    laplacian b f l = ∑ j, c j • f (leftPoint B (y j) :: leftPoint B (x j) :: l) := by
  classical
  have : ∀ g, FiniteDimensional ℝ (V g) := hb.1
  set s : Finset ℤ := hb.2.1.toFinset ∪ (Finset.univ.image d ∪ Finset.univ.image e)
  have hd : ∀ j, -1 - e j ∈ s := fun j => Finset.mem_union_right _ (Finset.mem_union_left _
    (Finset.mem_image.2 ⟨j, Finset.mem_univ _, by have := hde j; omega⟩))
  have he : ∀ j, -1 - d j ∈ s := fun j => Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨j, Finset.mem_univ _, by have := hde j; omega⟩))
  have hsum : ∀ {k : ℤ} (_ : -1 - k ∈ s) (z : V k)
      (m : List ((GradedSpace.ofDegrees V).prod B).Point),
      ∑ g ∈ s, ∑ i : Basis.ofVectorSpaceIndex ℝ (V g),
        b g k (Basis.ofVectorSpace ℝ (V g) i) z •
          f (leftPoint B (dualVector b g ((Basis.ofVectorSpace ℝ (V g)).coord i)) :: m) =
        f (leftPoint B z :: m) := fun hk z m => by
    have h1 := congrFun (sum_pairing_dualVector hb hf hk z) m
    simp only [finsum_eq_sum_of_fintype, Finset.sum_apply, Pi.smul_apply, algebraMap_smul] at h1
    rw [← show insertion (leftPoint B z) f m = f (leftPoint B z :: m) from rfl, ← h1]
    exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => by
      rw [hb.2.2.2.1]; rfl
  have hterm : ∀ g (w : V (-1 - g)) (v : V g), f (leftPoint B w :: leftPoint B v :: l) =
      ∑ j, c j • (b g (e j) v (y j) • f (leftPoint B w :: leftPoint B (x j) :: l) +
        b g (d j) v (x j) • f (leftPoint B w :: leftPoint B (y j) :: l)) := fun g w v =>
    h (fun k => { toFun := fun v => f (leftPoint B w :: leftPoint B v :: l)
                  map_add' := fun v v' => hf.1 [leftPoint B w] l (Sum.inl ⟨k⟩) v v'
                  map_smul' := fun a v => hf.2.1 [leftPoint B w] l (Sum.inl ⟨k⟩) a v }) g v
  rw [laplacian_apply hb (s := s) Finset.subset_union_left]
  simp only [finsum_eq_sum_of_fintype, hterm]
  rw [Finset.sum_congr rfl fun g _ => Finset.sum_comm, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hswap : f (leftPoint B (x j) :: leftPoint B (y j) :: l) =
      f (leftPoint B (y j) :: leftPoint B (x j) :: l) := by
    refine (hf.2.2 [] l _ _).trans ?_
    rw [show koszulSign R (((GradedSpace.ofDegrees V).prod B).degree (leftPoint B (x j)).1)
        (((GradedSpace.ofDegrees V).prod B).degree (leftPoint B (y j)).1) = 1 from
      koszulSign_of_even_mul (by
        show Even (d j * e j)
        rw [show e j = -(d j + 1) by have := hde j; omega, mul_neg]
        exact (Int.even_mul_succ_self _).neg), one_mul]
    rfl
  simp only [smul_add, Finset.sum_add_distrib, smul_comm _ (c j), ← Finset.smul_sum]
  rw [hsum (hd j), hsum (he j), hswap, ← smul_add, ← two_smul ℝ, smul_smul, smul_smul,
    mul_assoc, mul_inv_cancel₀ two_ne_zero, mul_one]

end Laplacian

section Residual

variable {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P} (c : ResidualBases gf)
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ} (hb : IsResidualPairing P b)

/-- A class of the basis of `H(M, ∂₁M)` as a residual field. -/
def fieldA (r : Σ p, Fin (c.rank p)) : ResidualFields P (1 - (r.1 : ℕ)) :=
  residualA P r.1 (c.basisA r.1 r.2)

/-- A class of the basis of `H(M, ∂₂M)` as a residual field. -/
def fieldB (r : Σ p, Fin (c.rank p)) : ResidualFields P ((n : ℤ) - 1 - (n + 1 - r.1 : ℕ)) :=
  residualB P (n + 1 - r.1) (c.basisB r.1 r.2)

include hb in
/-- The classes of the dual bases are dual for the pairing up to a sign. -/
theorem pairing_fieldB_fieldA (r r' : Σ p, Fin (c.rank p)) :
    b _ _ (fieldB c r) (fieldA c r') =
      if r = r' then (-1) ^ (1 + n * (1 + (r.1 : ℕ))) else 0 := by
  obtain ⟨p, i⟩ := r
  obtain ⟨p', j⟩ := r'
  by_cases hp : p = p'
  · subst hp
    have h1 := hb.2.2.2.2 p (n + 1 - p) (gf.repA _ (c.basisA p j)) (gf.repB _ (c.basisB p i))
    rw [gf.classA_repA, gf.classB_repB, c.duality] at h1
    refine h1.trans ?_
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij, if_neg fun h => hij (by simpa using h), mul_zero]
  · rw [if_neg fun h => hp (congrArg Sigma.fst h), hb.2.1 _ _ (by
      have := p.2; have := fun h => hp (Fin.ext h); dsimp only; omega)]
    rfl

include hb in
/-- A residual field is the sum of the classes of the dual bases with its pairings. -/
theorem eq_sum_fieldA_fieldB {R : Type*} [AddCommGroup R] [Module ℝ R]
    (φ : ∀ g, ResidualFields P g →ₗ[ℝ] R) (g : ℤ) (v : ResidualFields P g) :
    φ g v = ∑ r : Σ p, Fin (c.rank p), (-1 : ℝ) ^ (1 + n * (1 + (r.1 : ℕ))) •
      (b g _ v (fieldB c r) • φ _ (fieldA c r) + b g _ v (fieldA c r) • φ _ (fieldB c r)) := by
  classical
  let ψ : ∀ g, ResidualFields P g →ₗ[ℝ] R := fun g => ∑ r : Σ p, Fin (c.rank p),
    (-1 : ℝ) ^ (1 + n * (1 + (r.1 : ℕ))) •
      (((b g _).flip (fieldB c r)).smulRight (φ _ (fieldA c r)) +
        ((b g _).flip (fieldA c r)).smulRight (φ _ (fieldB c r)))
  have hψ : ∀ g v, ψ g v = ∑ r : Σ p, Fin (c.rank p), (-1 : ℝ) ^ (1 + n * (1 + (r.1 : ℕ))) •
      (b g _ v (fieldB c r) • φ _ (fieldA c r) + b g _ v (fieldA c r) • φ _ (fieldB c r)) :=
    fun g v => by simp [ψ]
  have hsign : ∀ k : ℕ, (-1 : ℝ) ^ k * (-1) ^ k = 1 := fun k => by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hA : ∀ r : Σ p, Fin (c.rank p), φ _ (fieldA c r) = ψ _ (fieldA c r) := fun r => by
    rw [hψ, Finset.sum_eq_single r]
    · rw [hb.1, pairing_fieldB_fieldA c hb, if_pos rfl,
        show b _ _ (fieldA c r) (fieldA c r) = 0 from hb.2.2.1 _ _ _ _, zero_smul, add_zero,
        smul_smul, hsign, one_smul]
    · intro r' _ hr
      rw [hb.1, pairing_fieldB_fieldA c hb, if_neg hr,
        show b _ _ (fieldA c r) (fieldA c r') = 0 from hb.2.2.1 _ _ _ _, zero_smul, zero_smul,
        add_zero, smul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hB : ∀ r : Σ p, Fin (c.rank p), φ _ (fieldB c r) = ψ _ (fieldB c r) := fun r => by
    rw [hψ, Finset.sum_eq_single r]
    · rw [pairing_fieldB_fieldA c hb, if_pos rfl,
        show b _ _ (fieldB c r) (fieldB c r) = 0 from hb.2.2.2.1 _ _ _ _, zero_smul, zero_add,
        smul_smul, hsign, one_smul]
    · intro r' _ hr
      rw [pairing_fieldB_fieldA c hb, if_neg hr.symm,
        show b _ _ (fieldB c r) (fieldB c r') = 0 from hb.2.2.2.1 _ _ _ _, zero_smul, zero_smul,
        add_zero, smul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [← hψ]
  refine LinearMap.congr_fun (congrFun (residual_ext P (X := fun _ => R) (fun p x => ?_)
    fun q y => ?_) g) v
  · by_cases hp : p < n + 2
    · obtain ⟨p, rfl⟩ : ∃ p' : Fin (n + 2), p = p' := ⟨⟨p, hp⟩, rfl⟩
      exact LinearMap.congr_fun ((c.basisA p).ext (f₁ := φ _ ∘ₗ residualA P p)
        (f₂ := ψ _ ∘ₗ residualA P p) fun i => hA ⟨p, i⟩) x
    · rw [P.cohomologyA_eq_zero (by omega) x]
      simp only [map_zero]
  · by_cases hq : q < n + 2
    · obtain ⟨p, rfl⟩ : ∃ p : Fin (n + 2), q = n + 1 - p := ⟨⟨n + 1 - q, by omega⟩, by
        dsimp only; omega⟩
      exact LinearMap.congr_fun ((c.basisB p).ext (f₁ := φ _ ∘ₗ residualB P (n + 1 - p))
        (f₂ := ψ _ ∘ₗ residualB P (n + 1 - p)) fun i => hB ⟨p, i⟩) y
    · rw [P.cohomologyB_eq_zero (by omega) y]
      simp only [map_zero]

include hb in
/-- **The Laplacian of the residual fields in dual bases.** -/
theorem laplacian_eq_sum_fieldB_fieldA {B : GradedSpace.{0}} {R : Type*} [CommRing R] [Algebra ℝ R]
    {f : List ((GradedSpace.ofDegrees (ResidualFields P)).prod B).Point → R}
    (hf : f ∈ formalFunctionals ((GradedSpace.ofDegrees (ResidualFields P)).prod B) R)
    (l : List ((GradedSpace.ofDegrees (ResidualFields P)).prod B).Point) :
    laplacian b f l = ∑ r : Σ p, Fin (c.rank p), (-1 : ℝ) ^ (1 + n * (1 + (r.1 : ℕ))) •
      f (leftPoint B (fieldB c r) :: leftPoint B (fieldA c r) :: l) :=
  laplacian_eq_sum_of_darboux hb.isOddSymplectic hf (fun r : Σ p, Fin (c.rank p) => 1 - (r.1 : ℕ))
    (fieldA c) (fun r => (n : ℤ) - 1 - (n + 1 - r.1 : ℕ)) (fieldB c) _
    (fun r => by have := r.1.2; omega) (eq_sum_fieldA_fieldB c hb) l

include hb in
/-- The Laplacian as a sum of second derivatives along dual bases. -/
theorem laplacian_eq_sum_insertion {f : List (stateFields P).Point → ℂ}
    (hf : f ∈ formalFunctionals (stateFields P) ℂ) :
    laplacian b f = ∑ r : Σ p, Fin (c.rank p), ((-1 : ℂ) ^ (1 + n * (1 + (r.1 : ℕ)))) •
      insertion (leftPoint _ (fieldA c r)) (insertion (leftPoint _ (fieldB c r)) f) := by
  funext m
  rw [laplacian_eq_sum_fieldB_fieldA c hb hf, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Pi.smul_apply, ← Complex.coe_smul]
  push_cast
  rfl

end Residual

section Equation

variable {ħ : ℝ} (hħ : ħ ≠ 0)

/-- The value at `ħ` of the part without vertices of a coefficient of a state. -/
def hbarValue : StateRing →+* ℂ :=
  (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 (ħ : ℂ) (Complex.ofReal_ne_zero.2 hħ))).comp
    PowerSeries.constantCoeff

/-- The value of a constant series. -/
theorem hbarValue_constantCoefficient (z : ℂ) (e : ℤ) :
    hbarValue hħ (constantCoefficient z e) = z * (ħ : ℂ) ^ e := by
  simp [hbarValue, constantCoefficient, hbarMonomial]

/-- A ring homomorphism commutes with derivations. -/
theorem map_derivation {W : GradedSpace.{0}} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {s : ℤ} (L : GradedMap W W s) (F : List W.Point → R) (l : List W.Point) :
    φ (derivation L F l) = derivation L (fun m => φ (F m)) l := by
  induction l generalizing F with
  | nil => simp
  | cons x l ih =>
    rw [derivation_cons, derivation_cons, map_add, map_mul, ih, map_list_sum, List.map_map]
    simp only [koszulSign, map_intCast]
    rfl

variable {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P} {c : ResidualBases gf}
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ} (hb : IsResidualPairing P b)
  {F : List (c.gaugeData.variables Unit).Point → StateRing} {f : List (stateFields P).Point → ℂ}

include hb in
/-- **The Laplacian in coordinates is the Laplacian of the residual fields.** -/
theorem hbarValue_residualLaplacian (hf : f ∈ formalFunctionals (stateFields P) ℂ)
    (h : ∀ l, hbarValue hħ (F l) = comap (abelianVariables c) f l)
    (l : List (c.gaugeData.variables Unit).Point) :
    hbarValue hħ (residualLaplacian c.gaugeData F l) =
      comap (abelianVariables c) (laplacian b f) l := by
  let C : (List (stateFields P).Point → ℂ) →+ List (c.gaugeData.variables Unit).Point → ℂ :=
    AddMonoidHom.mk' (comap (abelianVariables c)) (comap_add _)
  have hC : comap (abelianVariables c) (laplacian b f) l = ∑ r : Σ p, Fin (c.rank p),
      ((-1 : ℂ) ^ (1 + n * (1 + (r.1 : ℕ)))) * comap (abelianVariables c)
        (insertion (leftPoint _ (fieldA c r)) (insertion (leftPoint _ (fieldB c r)) f)) l := by
    rw [laplacian_eq_sum_insertion c hb hf]
    show C _ l = _
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun r _ => congrFun (comap_smul _ _ _) l
  have hval : ∀ r : Σ p, Fin (c.rank p), comap (abelianVariables c) f
      (residualPoint c.gaugeData false () r :: residualPoint c.gaugeData true () r :: l) =
        comap (abelianVariables c)
          (insertion (leftPoint _ (fieldA c r)) (insertion (leftPoint _ (fieldB c r)) f)) l := by
    intro r
    have h1 : (abelianVariables c).apply (residualPoint c.gaugeData false () r) =
        [leftPoint _ (fieldB c r)] :=
      congrArg (fun z => [leftPoint (boundaryFields P) z]) (one_smul ℝ (fieldB c r))
    have h2 : (abelianVariables c).apply (residualPoint c.gaugeData true () r) =
        [leftPoint _ (fieldA c r)] :=
      congrArg (fun z => [leftPoint (boundaryFields P) z]) (one_smul ℝ (fieldA c r))
    rw [comap_cons, h1, List.map_singleton, List.sum_singleton, comap_cons, h2,
      List.map_singleton, List.sum_singleton]
  rw [hC, residualLaplacian, Fintype.sum_unique, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, h]
  refine congrArg₂ (· * ·) ?_ (hval r)
  have hs : (1 * (1 + (n : ℤ) * (1 - ((r.1 : ℕ) : ℤ)))).negOnePow =
      ((1 + n * (1 + (r.1 : ℕ)) : ℕ) : ℤ).negOnePow := (Int.negOnePow_eq_iff _ _).2
    ⟨-(n * (r.1 : ℕ)), by push_cast; ring⟩
  show hbarValue hħ (koszulSign StateRing 1 (1 + (n : ℤ) * (1 - ((r.1 : ℕ) : ℤ)))) = _
  rw [koszulSign, map_intCast, hs, Int.coe_negOnePow_natCast]
  push_cast
  rfl

include hb in
/-- **Without vertices the operator of the master equation is that of abelian BF theory.** -/
theorem hbarValue_masterOperator (V : Interaction n P.M Unit)
    (hf : f ∈ formalFunctionals (stateFields P) ℂ)
    (h : ∀ l, hbarValue hħ (F l) = comap (abelianVariables c) f l)
    (l : List (c.gaugeData.variables Unit).Point) :
    hbarValue hħ (masterOperator V c.gaugeData P.boundaryOrientation F l) =
      comap (abelianVariables c) (quantumOperator b ħ f) l := by
  have hp : hbarValue hħ
      (perturbativeBoundaryOperator V c.gaugeData P.boundaryOrientation F l) = 0 := by
    simp [hbarValue, perturbativeBoundaryOperator]
  have hΩ : hbarValue hħ (boundaryDeRhamOperator c.gaugeData F l) =
      comap (abelianVariables c) (abelianBoundaryOperator P ħ f) l := by
    rw [boundaryDeRhamOperator_eq c.gaugeData P.isClopen_aPart, Pi.smul_apply, smul_eq_mul,
      map_mul, hbarValue_constantCoefficient, map_derivation, funext h,
      derivation_comap_abelianVariables, abelianBoundaryOperator_eq P ħ hf, comap_smul, Pi.smul_apply,
      smul_eq_mul, zpow_one]
    ring
  have hL : (ħ ^ 2 : ℝ) • laplacian b f = ((ħ : ℂ) ^ 2) • laplacian b f := by
    rw [← Complex.coe_smul, Complex.ofReal_pow]
  show hbarValue hħ (constantCoefficient 1 2 * residualLaplacian c.gaugeData F l +
    (boundaryDeRhamOperator c.gaugeData F l + _)) = _
  rw [map_add, map_add, map_mul, hΩ, hp, add_zero, hbarValue_residualLaplacian hħ hb hf h,
    hbarValue_constantCoefficient, quantumOperator, hL, comap_add, comap_smul]
  simp

/-- The variables determine a formal functional of the fields. -/
theorem eq_zero_of_comap_abelianVariables (hf : f ∈ formalFunctionals (stateFields P) ℂ)
    (h : comap (abelianVariables c) f = 0) : f = 0 := by
  obtain ⟨b, hb, -⟩ := exists_unique_isResidualPairing P
  funext l
  induction l generalizing f with
  | nil => simpa using congrFun h []
  | cons x l ih =>
    refine ih (insertion_mem hf x) ?_
    have hsingle : ∀ (y : (c.gaugeData.variables Unit).Point) (z : (stateFields P).Point),
        (abelianVariables c).apply y = [z] → comap (abelianVariables c) (insertion z f) = 0 :=
      fun y z hyz => funext fun m => by
        have h1 := congrFun h (y :: m)
        rwa [comap_cons, hyz, List.map_singleton, List.sum_singleton] at h1
    rcases x with ⟨g | q | q, v⟩
    · obtain ⟨g⟩ : ULift ℤ := g
      let φ : ∀ g, ResidualFields P g →ₗ[ℝ] List (c.gaugeData.variables Unit).Point → ℂ :=
        fun g => {
          toFun := fun v => comap (abelianVariables c) (insertion (leftPoint _ v) f)
          map_add' := fun v w => by
            rw [(isLinearMap_insertion hf g).map_add, comap_add]
          map_smul' := fun a v => by
            rw [(isLinearMap_insertion hf g).map_smul, ← Complex.coe_smul, comap_smul]
            rfl }
      show φ g v = 0
      rw [eq_sum_fieldA_fieldB c hb φ g v]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [show φ _ (fieldA c r) = 0 from hsingle (residualPoint c.gaugeData true () r) _
          (congrArg (fun z => [leftPoint (boundaryFields P) z]) (one_smul ℝ (fieldA c r))),
        show φ _ (fieldB c r) = 0 from hsingle (residualPoint c.gaugeData false () r) _
          (congrArg (fun z => [leftPoint (boundaryFields P) z]) (one_smul ℝ (fieldB c r))),
        smul_zero, smul_zero, add_zero, smul_zero]
    · exact hsingle ⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, q), v⟩ _ rfl
    · exact hsingle ⟨Sum.inr (false, ⟨[()], List.cons_ne_nil _ _⟩, q), v⟩ _ rfl

include hb in
/-- **The master equation of abelian BF theory is the part without vertices of the modified master
equation of any interaction.** -/
theorem solvesMasterEquation_iff (V : Interaction n P.M Unit)
    {Ψ : GradedBasis (ResidualFields P) → List (stateFields P).Point → ℂ} (hΨ : IsState Ψ)
    (e : GradedBasis (ResidualFields P))
    (h : ∀ l, hbarValue hħ (F l) = comap (abelianVariables c) (Ψ e) l) :
    SolvesMasterEquation b ħ Ψ ↔
      ∀ l, hbarValue hħ (masterOperator V c.gaugeData P.boundaryOrientation F l) = 0 := by
  have hf := (hΨ.2 e).1
  refine ⟨fun H l => ?_, fun H e' => ?_⟩
  · have h0 := congrFun (comap_smul (abelianVariables c) (0 : ℂ) (Ψ e)) l
    rw [hbarValue_masterOperator hħ hb V hf h, H e]
    simpa using h0
  · have hmem : quantumOperator b ħ (Ψ e) ∈ formalFunctionals (stateFields P) ℂ := by
      refine Submodule.add_mem _ ?_ (abelianBoundaryOperator_eq P ħ hf ▸
        Submodule.smul_mem _ _ (derivation_mem _ hf))
      rw [laplacian_eq_sum_insertion c hb hf, ← Complex.coe_smul]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r _ =>
        Submodule.smul_mem _ _ (insertion_mem (insertion_mem hf _) _))
    have h0 := eq_zero_of_comap_abelianVariables (c := c) hmem
      (funext fun l => (hbarValue_masterOperator hħ hb V hf h l).symm.trans (H l))
    rw [hΨ.1 e e', ← Complex.coe_smul]
    generalize ((|berezinian e e'| ^ (1 / 2 : ℝ) : ℝ) : ℂ) = a
    rw [quantumOperator_smul hb.isOddSymplectic]
    exact (congrArg (a • ·) h0).trans (smul_zero a)

/-- A Laurent polynomial with value zero at all real numbers but zero is zero. -/
theorem eq_zero_of_eval_eq_zero {p : LaurentPolynomial ℂ}
    (h : ∀ (ħ : ℝ) (hħ : ħ ≠ 0), LaurentPolynomial.eval₂ (RingHom.id ℂ)
      (Units.mk0 (ħ : ℂ) (Complex.ofReal_ne_zero.2 hħ)) p = 0) : p = 0 := by
  obtain ⟨N, q, hq⟩ := p.exists_T_pow
  have hq0 : q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot q (Set.Infinite.mono ?_
      ((Set.Ioi_infinite (0 : ℝ)).image Complex.ofReal_injective.injOn))
    rintro _ ⟨ħ, hħ, rfl⟩
    have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ)
      (Units.mk0 (ħ : ℂ) (Complex.ofReal_ne_zero.2 (ne_of_gt hħ)))) hq
    rw [map_mul, h ħ (ne_of_gt hħ), zero_mul, LaurentPolynomial.eval₂_toLaurent] at h1
    exact h1
  rw [hq0, map_zero] at hq
  exact ((LaurentPolynomial.isUnit_T (R := ℂ) (N : ℤ)).mul_left_eq_zero).1 hq.symm

include hb in
/-- **The two modified master equations of a theory without interaction agree**: a state of series
without vertices solves the one equation exactly when its values at all `ħ` solve the other. -/
theorem solvesModifiedQME_iff (V : Interaction n P.M Unit) [IsEmpty V.Monomial]
    {Ψ : ℝ → GradedBasis (ResidualFields P) → List (stateFields P).Point → ℂ}
    (hΨ : ∀ ħ, ħ ≠ 0 → IsState (Ψ ħ)) (e : GradedBasis (ResidualFields P))
    (hF : ∀ l K, PowerSeries.coeff (K + 1) (F l) = 0)
    (h : ∀ ħ (hħ : ħ ≠ 0) l, hbarValue hħ (F l) = comap (abelianVariables c) (Ψ ħ e) l) :
    QuantisationTheory.BVBFV.SolvesModifiedQME V c F ↔
      ∀ ħ, ħ ≠ 0 → SolvesMasterEquation b ħ (Ψ ħ) := by
  refine ⟨fun H ħ hħ => (solvesMasterEquation_iff hħ hb V (hΨ ħ hħ) e (h ħ hħ)).2 fun l =>
    (congrArg (hbarValue hħ) (H l)).trans (map_zero _), fun H l => ?_⟩
  let σ : StateRing →+* StateRing := PowerSeries.C.comp PowerSeries.constantCoeff
  have hσF : ∀ l, σ (F l) = F l := fun l => PowerSeries.ext fun K => by
    rcases K with _ | K
    · simp [σ]
    · rw [hF]; simp [σ]
  have hσ : σ (masterOperator V c.gaugeData P.boundaryOrientation F l) =
      masterOperator V c.gaugeData P.boundaryOrientation F l := by
    have hc : ∀ z k, σ (constantCoefficient z k) = constantCoefficient z k := fun z k => by
      simp [σ, constantCoefficient]
    have hp : perturbativeBoundaryOperator V c.gaugeData P.boundaryOrientation F l = 0 := by
      classical
      refine PowerSeries.ext fun K => ?_
      rw [perturbativeBoundaryOperator, PowerSeries.coeff_mk, map_zero]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [show collapseTerm V c.gaugeData P.boundaryOrientation k F l = 0 from
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun τ _ =>
          isEmptyElim (τ 0), map_zero]
    have hL : σ (residualLaplacian c.gaugeData F l) = residualLaplacian c.gaugeData F l := by
      simp only [residualLaplacian, map_sum, map_mul, hσF, koszulSign, map_intCast]
    have hΩ : σ (boundaryDeRhamOperator c.gaugeData F l) =
        boundaryDeRhamOperator c.gaugeData F l := by
      rw [boundaryDeRhamOperator_eq c.gaugeData P.isClopen_aPart, Pi.smul_apply, smul_eq_mul,
        map_mul, hc, map_derivation, funext hσF]
    show σ (constantCoefficient 1 2 * residualLaplacian c.gaugeData F l +
      (boundaryDeRhamOperator c.gaugeData F l +
        perturbativeBoundaryOperator V c.gaugeData P.boundaryOrientation F l)) = _
    rw [map_add, map_add, map_mul, hc, hL, hΩ, hp, map_zero, ← hp]
    rfl
  refine hσ.symm.trans ((congrArg PowerSeries.C (eq_zero_of_eval_eq_zero fun ħ hħ => ?_)).trans
    (map_zero _))
  exact (solvesMasterEquation_iff hħ hb V (hΨ ħ hħ) e (h ħ hħ)).1 (H ħ hħ) l

end Equation

end SharedLemmasB
