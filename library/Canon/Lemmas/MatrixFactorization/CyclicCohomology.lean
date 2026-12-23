import Canon.Lemmas.MatrixFactorization.KoszulForm
import Canon.Lemmas.MatrixFactorization.Root

/-!
# Factorizations with cyclic cohomology

The cohomology `ker d / im d` of a factorization `X` is *cyclic* for an ideal `I` and a generator
`g` (`GradedFactorization.IsCyclicCohomology`) when the coefficient at `g` induces an isomorphism
of the cohomology with the quotient of the polynomial ring by `I`.  A factorization in Koszul form
over a factorization of rank one, for pairs whose chosen elements form a regular sequence, has
this property.  A map between two such factorizations that commutes with the differentials acts
on the cohomology as the multiplication by a polynomial, which does not lie in the ideal of the
target as soon as the map has a root outside one of the two ideals.
-/

open RingTheory.Sequence

open scoped Pointwise

namespace MatrixFactorization

namespace Kos

variable {S : Type*} [CommRing S] (N : Type*) [AddCommGroup N] [Module S N]

/-- Every element of `N` is the component at `e_T` of an element of the Koszul factorization. -/
theorem proj_surjective : ∀ l : List (S × S × Bool), Function.Surjective (proj N l)
  | [] => fun x => ⟨x, rfl⟩
  | p :: l => fun x => by
    obtain ⟨z, hz⟩ := proj_surjective l x
    rcases p with ⟨a, b, f⟩
    cases f
    · exact ⟨(z, 0), hz⟩
    · exact ⟨(0, z), hz⟩

end Kos

namespace GradedFactorization

variable {ι : Type} {n : ℕ} {w w₀ w' : MvPolynomial ι ℚ}

/-- The cohomology of the factorization `X` is cyclic, for the ideal `I` and the generator `g`:
the coefficient at `g` of a coboundary lies in `I`, a cocycle whose coefficient at `g` lies in
`I` is a coboundary, and some cocycle has the coefficient `1` at `g` modulo `I`.  So the
coefficient at `g` induces an isomorphism of `ker d / im d` with the quotient of the polynomial
ring by `I`. -/
def IsCyclicCohomology (X : GradedFactorization ι n w) (I : Ideal (MvPolynomial ι ℚ))
    (g : X.Gen) : Prop :=
  (∀ y, X.basis.repr (X.d y) g ∈ I) ∧
  (∀ z, X.d z = 0 → X.basis.repr z g ∈ I → ∃ y, X.d y = z) ∧
  ∃ z, X.d z = 0 ∧ X.basis.repr z g - 1 ∈ I

/-- For a factorization with only one generator, the multiples of the module by an ideal are the
elements whose coefficient lies in the ideal. -/
theorem mem_smul_top_iff_of_forall_eq (F₀ : GradedFactorization ι n w₀) (g₀ : F₀.Gen)
    (hg₀ : ∀ g, g = g₀) (I : Ideal (MvPolynomial ι ℚ)) (x : F₀.carrier) :
    x ∈ (I • ⊤ : Submodule (MvPolynomial ι ℚ) F₀.carrier) ↔ F₀.basis.repr x g₀ ∈ I := by
  constructor
  · intro hx
    refine Submodule.smul_induction_on hx (fun r hr m _ => ?_) (fun x y hx hy => ?_)
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact I.mul_mem_right _ hr
    · rw [map_add, Finsupp.add_apply]
      exact I.add_mem hx hy
  · intro hx
    have e : x = F₀.basis.repr x g₀ • F₀.basis g₀ := by
      apply F₀.basis.repr.injective
      refine Finsupp.ext fun g => ?_
      rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, hg₀ g, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    rw [e]
    exact Submodule.smul_mem_smul hx Submodule.mem_top

/-- A factorization of the zero potential in Koszul form over a factorization with only one
generator, for pairs whose chosen elements form a weakly regular sequence in some order, has
cyclic cohomology for the ideal of the chosen elements. -/
theorem IsKoszulOver.isCyclicCohomology {F : GradedFactorization ι n w}
    {F₀ : GradedFactorization ι n w₀} {l : List (MvPolynomial ι ℚ × MvPolynomial ι ℚ × Bool)}
    {emb : F₀.Gen → F.Gen} (hF : IsKoszulOver F F₀ l emb) (hw : w = 0) (g₀ : F₀.Gen)
    (hg₀ : ∀ g, g = g₀)
    (hreg : ∃ l', l.Perm l' ∧ IsWeaklyRegular (MvPolynomial ι ℚ) (l'.map Kos.chosen)) :
    IsCyclicCohomology F (Ideal.ofList (l.map Kos.chosen)) (emb g₀) := by
  subst hw
  obtain ⟨ψ, hψ, σ, hσ, hc⟩ := hF
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> ring
  -- the coefficient of `F` in terms of the component of the Koszul factorization
  have hc' : ∀ z, F.basis.repr z (emb g₀)
      = σ * F₀.basis.repr (Kos.proj F₀.carrier l (ψ z)) g₀ := by
    intro z
    rw [hc, ← mul_assoc, hσσ, one_mul]
  have : Subsingleton F₀.Gen := ⟨fun a b => (hg₀ a).trans (hg₀ b).symm⟩
  have hreg' : ∃ l', l.Perm l' ∧ IsWeaklyRegular F₀.carrier (l'.map Kos.chosen) := by
    obtain ⟨l', hp, hr⟩ := hreg
    exact ⟨l', hp, ((F₀.basis.repr.trans (Finsupp.uniqueLinearEquiv (MvPolynomial ι ℚ)
      (MvPolynomial ι ℚ) g₀)).isWeaklyRegular_congr _).mpr hr⟩
  have hpot : ∀ x : F₀.carrier, Kos.potential l • x = 0 := by
    intro x
    obtain ⟨z, rfl⟩ := Kos.proj_surjective F₀.carrier l x
    have h1 : Kos.diff F₀.carrier l (Kos.diff F₀.carrier l z) = Kos.potential l • z :=
      Kos.diff_diff F₀.carrier l z
    have h2 : Kos.diff F₀.carrier l (Kos.diff F₀.carrier l z) = 0 := by
      have h3 : ψ (F.d (F.d (ψ.symm z)))
          = Kos.diff F₀.carrier l (Kos.diff F₀.carrier l z) := by
        rw [hψ, hψ, ψ.apply_symm_apply]
      rw [← h3, F.d_sq, zero_smul, map_zero]
    rw [← map_smul, ← h1, h2, map_zero]
  have hmem := mem_smul_top_iff_of_forall_eq F₀ g₀ hg₀ (Ideal.ofList (l.map Kos.chosen))
  refine ⟨fun y => ?_, fun z hz hzI => ?_, ?_⟩
  · rw [hc', hψ]
    exact Ideal.mul_mem_left _ _ ((hmem _).1 (Kos.proj_diff_mem hreg' hpot (ψ y)))
  · have h1 : Kos.diff F₀.carrier l (ψ z) = 0 := by rw [← hψ, hz, map_zero]
    have h2 : Kos.proj F₀.carrier l (ψ z)
        ∈ (Ideal.ofList (l.map Kos.chosen) • ⊤ : Submodule (MvPolynomial ι ℚ) F₀.carrier) := by
      rw [hmem]
      have h3 : F₀.basis.repr (Kos.proj F₀.carrier l (ψ z)) g₀
          = σ * F.basis.repr z (emb g₀) := hc z g₀
      rw [h3]
      exact Ideal.mul_mem_left _ _ hzI
    obtain ⟨y, hy⟩ := Kos.exists_diff_eq hreg' hpot (ψ z) h1 h2
    refine ⟨ψ.symm y, ψ.injective ?_⟩
    rw [hψ, ψ.apply_symm_apply, hy]
  · obtain ⟨z, hz, hzn⟩ := Kos.exists_cocycle hreg' hpot (σ • F₀.basis g₀)
    refine ⟨ψ.symm z, ψ.injective ?_, ?_⟩
    · rw [hψ, ψ.apply_symm_apply, hz, map_zero]
    · rw [hmem, map_sub, Finsupp.sub_apply, map_smul, Module.Basis.repr_self,
        Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hzn
      rw [hc', ψ.apply_symm_apply]
      have h4 : σ * F₀.basis.repr (Kos.proj F₀.carrier l z) g₀ - 1
          = σ * (F₀.basis.repr (Kos.proj F₀.carrier l z) g₀ - σ) := by
        rw [mul_sub, hσσ]
      rw [h4]
      exact Ideal.mul_mem_left _ _ hzn

/-- A linear map between two factorizations with cyclic cohomology that commutes with the
differentials acts on the cohomology as the multiplication by a polynomial `r`: for every cocycle
`z`, the coefficient of the image of `z` is `r` times the coefficient of `z`, modulo the ideal of
the target; and `r` carries the ideal of the source into the ideal of the target. -/
theorem IsCyclicCohomology.exists_mul {X : GradedFactorization ι n w}
    {Y : GradedFactorization ι n w'} {I I' : Ideal (MvPolynomial ι ℚ)} {g : X.Gen} {g' : Y.Gen}
    (hX : IsCyclicCohomology X I g) (hY : IsCyclicCohomology Y I' g')
    (E : X.carrier →ₗ[MvPolynomial ι ℚ] Y.carrier) (hE : ∀ x, E (X.d x) = Y.d (E x)) :
    ∃ r : MvPolynomial ι ℚ,
      (∀ z, X.d z = 0 → Y.basis.repr (E z) g' - r * X.basis.repr z g ∈ I') ∧
      ∀ a ∈ I, a * r ∈ I' := by
  obtain ⟨hX1, hX2, z₀, hz₀, hz₀1⟩ := hX
  obtain ⟨hY1, -, -⟩ := hY
  refine ⟨Y.basis.repr (E z₀) g', fun z hz => ?_, fun a ha => ?_⟩
  · -- `z - s z₀` is a coboundary for the coefficient `s` of `z`
    have h1 : X.d (z - X.basis.repr z g • z₀) = 0 := by
      rw [map_sub, map_smul, hz, hz₀, smul_zero, sub_zero]
    have h2 : X.basis.repr (z - X.basis.repr z g • z₀) g ∈ I := by
      have e : X.basis.repr (z - X.basis.repr z g • z₀) g
          = -(X.basis.repr z g * (X.basis.repr z₀ g - 1)) := by
        rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
        ring
      rw [e]
      exact I.neg_mem (I.mul_mem_left _ hz₀1)
    obtain ⟨y, hy⟩ := hX2 _ h1 h2
    have e : Y.basis.repr (E z) g' - Y.basis.repr (E z₀) g' * X.basis.repr z g
        = Y.basis.repr (Y.d (E y)) g' := by
      rw [← hE, hy, map_sub, map_smul, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
        smul_eq_mul]
      ring
    rw [e]
    exact hY1 _
  · have h1 : X.d (a • z₀) = 0 := by rw [map_smul, hz₀, smul_zero]
    have h2 : X.basis.repr (a • z₀) g ∈ I := by
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact I.mul_mem_right _ ha
    obtain ⟨y, hy⟩ := hX2 _ h1 h2
    have e : a * Y.basis.repr (E z₀) g' = Y.basis.repr (Y.d (E y)) g' := by
      rw [← hE, hy, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [e]
    exact hY1 _

/-- A linear map between two factorizations with cyclic cohomology that commutes with the
differentials and has a root `ρ` outside the ideal of the source or outside the ideal of the
target does not vanish on the cohomology: the polynomial by which it acts does not lie in the
ideal of the target. -/
theorem IsCyclicCohomology.notMem_of_hasRoot {X : GradedFactorization ι n w}
    {Y : GradedFactorization ι n w'} {I I' : Ideal (MvPolynomial ι ℚ)} {g : X.Gen} {g' : Y.Gen}
    (hX : IsCyclicCohomology X I g) (hY : IsCyclicCohomology Y I' g')
    (E : X.carrier →ₗ[MvPolynomial ι ℚ] Y.carrier) (hE : ∀ x, E (X.d x) = Y.d (E x))
    (r : MvPolynomial ι ℚ)
    (hr : ∀ z, X.d z = 0 → Y.basis.repr (E z) g' - r * X.basis.repr z g ∈ I')
    (ρ : MvPolynomial ι ℚ) (hρ : HasRoot X Y E ρ) (hρI : ρ ∉ I ∨ ρ ∉ I') : r ∉ I' := by
  intro hrI
  obtain ⟨hX1, hX2, z₀, hz₀, hz₀1⟩ := hX
  obtain ⟨hY1, hY2, w₀, hw₀, hw₀1⟩ := hY
  obtain ⟨E', h, h', -, hd', -, -, e1, e2⟩ := hρ
  have hd'' : ∀ x, E' (Y.d x) = X.d (E' x) := fun x => LinearMap.congr_fun hd' x
  have e1' : ∀ x, E' (E x) - ρ • x = h (X.d x) + X.d (h x) := fun x => LinearMap.congr_fun e1 x
  have e2' : ∀ x, E (E' x) - ρ • x = h' (Y.d x) + Y.d (h' x) := fun x => LinearMap.congr_fun e2 x
  -- the image of a cocycle has its coefficient in the ideal of the target
  have hEI : ∀ z, X.d z = 0 → Y.basis.repr (E z) g' ∈ I' := by
    intro z hz
    have h1 := hr z hz
    have e : Y.basis.repr (E z) g'
        = (Y.basis.repr (E z) g' - r * X.basis.repr z g) + r * X.basis.repr z g := by ring
    rw [e]
    exact I'.add_mem h1 (I'.mul_mem_right _ hrI)
  rcases hρI with hρI | hρI
  · apply hρI
    obtain ⟨y, hy⟩ := hY2 (E z₀) (by rw [← hE, hz₀, map_zero]) (hEI z₀ hz₀)
    have h1 : ρ • z₀ = X.d (E' y - h z₀) := by
      have h2 := e1' z₀
      rw [hz₀, map_zero, zero_add, ← hy, hd''] at h2
      rw [map_sub, ← h2]
      abel
    have h3 : ρ * X.basis.repr z₀ g ∈ I := by
      have h4 := hX1 (E' y - h z₀)
      rwa [← h1, map_smul, Finsupp.smul_apply, smul_eq_mul] at h4
    have e : ρ = ρ * X.basis.repr z₀ g - ρ * (X.basis.repr z₀ g - 1) := by ring
    rw [e]
    exact I.sub_mem h3 (I.mul_mem_left _ hz₀1)
  · apply hρI
    have hc : X.d (E' w₀) = 0 := by rw [← hd'', hw₀, map_zero]
    have h1 : E (E' w₀) = ρ • w₀ + Y.d (h' w₀) := by
      have h2 := e2' w₀
      rw [hw₀, map_zero, zero_add] at h2
      rw [← h2]
      abel
    have h3 : ρ * Y.basis.repr w₀ g' ∈ I' := by
      have h4 := hEI (E' w₀) hc
      rw [h1, map_add, Finsupp.add_apply, map_smul, Finsupp.smul_apply, smul_eq_mul] at h4
      have e : ρ * Y.basis.repr w₀ g'
          = (ρ * Y.basis.repr w₀ g' + Y.basis.repr (Y.d (h' w₀)) g')
            - Y.basis.repr (Y.d (h' w₀)) g' := by ring
      rw [e]
      exact I'.sub_mem h4 (hY1 _)
    have e : ρ = ρ * Y.basis.repr w₀ g' - ρ * (Y.basis.repr w₀ g' - 1) := by ring
    rw [e]
    exact I'.sub_mem h3 (I'.mul_mem_left _ hw₀1)

end GradedFactorization

end MatrixFactorization
