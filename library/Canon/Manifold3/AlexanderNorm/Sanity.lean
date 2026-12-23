/-
Tests for first homology modulo torsion, its Alexander polynomials and the Alexander norm.
-/
import Canon.Lemmas.Alexander.McMullen.OrderComparison
import Canon.Lemmas.Alexander.Multivariable
import Canon.Lemmas.Alexander.SpacePolynomial
import Canon.Lemmas.Alexander.TorusBundle
import Canon.Lemmas.Alexander.Unknot
import Canon.Lemmas.Manifold3.FreeFirstHomology
import Canon.Lemmas.Manifold3.ProjectiveSpace
import Canon.Lemmas.Manifold3.SphereQuotient
import Canon.Manifold3.AlexanderNorm
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Tests for `Manifold3.FreeFirstHomology`, `Manifold3.IsAlexanderPolynomial`,
`Manifold3.alexanderNorm`

* `H` is the universal torsion-free abelian quotient of the fundamental group: it has no torsion
  and its homomorphisms to `ℤ` and to `ℝ` are those of the group.  It is zero for real projective
  three-space.
* Conjugation by `g⁻¹`, which in loop order is the deck translation of the loop `g`, is the action
  of the class of `g`.  The Alexander polynomials are closed under units and unique up to units;
  for a simply connected space they are the units; when the abelianised group is infinite cyclic
  they are the Alexander polynomials in one variable (`Alexander.IsAlexanderPolynomial`); for rank
  at least two they are the gcds of the first elementary ideal of the relative module, as in the
  sources.
* The width of the support is `0` on monomials and on `0`, `|φ h - φ h'|` for two terms whatever their
  coefficients, `2 |φ h|` for `1 - t^h + t^2h`; it is a seminorm in `φ` and does not see a unit
  factor.  The Alexander norm is this width at an Alexander polynomial and does not depend on
  which one is taken.
* The torus bundle with monodromy of order six has the Alexander polynomial `1 - t + t²`, so that
  `1` is none of its polynomials, and Alexander norm `2` at a generator of first cohomology.
-/

namespace Manifold3.AlexanderNormSanity

open AddMonoidAlgebra

universe u

variable {X : Type u} [TopologicalSpace X] {x₀ : X}

/-- The class modulo torsion of an element of the fundamental group. -/
noncomputable def cls (g : FundamentalGroup X x₀) : FreeFirstHomology X x₀ :=
  freeClass (Additive.ofMul (Abelianization.of g))

theorem cls_surjective : Function.Surjective (cls (X := X) (x₀ := x₀)) := by
  intro h
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective _ h
  obtain ⟨g, rfl⟩ : ∃ g, Additive.ofMul (Abelianization.of g) = c :=
    QuotientGroup.mk_surjective c.toMul
  exact ⟨g, rfl⟩

theorem cls_mul (g g' : FundamentalGroup X x₀) : cls (g * g') = cls g + cls g' := by
  rw [cls, map_mul, ofMul_mul, map_add]
  rfl

section Homology

/-- Property.  First homology modulo torsion has no torsion. -/
theorem eq_zero_of_nsmul_eq_zero {n : ℕ} (hn : n ≠ 0) {h : FreeFirstHomology X x₀}
    (e : n • h = 0) : h = 0 := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective _ h
  rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at e
  refine (QuotientAddGroup.eq_zero_iff c).2 ?_
  obtain ⟨m, hm, hmc⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 e
  exact isOfFinAddOrder_iff_nsmul_eq_zero.2
    ⟨m * n, Nat.mul_pos hm (Nat.pos_of_ne_zero hn), by rw [mul_nsmul', hmc]⟩

/-- Property.  A homomorphism of the fundamental group to a torsion-free commutative group
factors in exactly one way through first homology modulo torsion. -/
theorem existsUnique_lift {A : Type*} [AddCommGroup A]
    (hA : ∀ (n : ℕ) (a : A), n ≠ 0 → n • a = 0 → a = 0)
    (f : FundamentalGroup X x₀ →* Multiplicative A) :
    ∃! F : FreeFirstHomology X x₀ →+ A, ∀ g, F (cls g) = (f g).toAdd := by
  refine ⟨QuotientAddGroup.lift _ (MonoidHom.toAdditiveLeft (Abelianization.lift f)) ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨n, hn, hnc⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hc
    exact hA n _ hn.ne' (by rw [← map_nsmul, hnc, map_zero])
  · exact fun g => by simp [cls, freeClass]
  · intro F hF
    refine AddMonoidHom.ext fun h => ?_
    obtain ⟨g, rfl⟩ := cls_surjective h
    rw [hF g]
    simp [cls, freeClass]

/-- Value.  A real class takes on the class of a loop its value on the loop. -/
theorem freeEval_cls (φ : RealFirstCohomology X x₀) (g : FundamentalGroup X x₀) :
    freeEval φ (cls g) = φ (Additive.ofMul g) := by
  simp [freeEval, cls, freeClass, abelianEval]

end Homology

section Polynomial

/-- Property.  The class of a loop `g` acts on the homology of the cover as the deck translation of
`g`: it sends the class of `k` to that of `g⁻¹ * k * g`, the loop `g`, then `k`, then `g`
reversed. -/
theorem single_cls_smul (g : FundamentalGroup X x₀) (k : (deckClass X x₀).ker)
    (hk : g⁻¹ * (k : FundamentalGroup X x₀) * g ∈ (deckClass X x₀).ker) :
    (single (freeClass (Additive.ofMul (Abelianization.of g))) (1 : ℤ) :
        AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)) •
      Alexander.MultiModule.mk (deckClass X x₀) deckClass_surjective k =
    Alexander.MultiModule.mk (deckClass X x₀) deckClass_surjective ⟨_, hk⟩ := by
  have h := Alexander.single_smul_mk (deckClass X x₀) deckClass_surjective g⁻¹ k
  have e : ((deckClass X x₀) g⁻¹).toAdd = freeClass (Additive.ofMul (Abelianization.of g)) := by
    simp [deckClass]
  rw [e] at h
  rw [h]
  exact congrArg _ (Subtype.ext (congrArg (g⁻¹ * (k : FundamentalGroup X x₀) * ·) (inv_inv g)))

/-- Property.  A product of an Alexander polynomial and a unit is one. -/
theorem IsAlexanderPolynomial.unit_mul {Δ u : AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)}
    (h : IsAlexanderPolynomial x₀ Δ) (hu : IsUnit u) : IsAlexanderPolynomial x₀ (u * Δ) :=
  Module.IsOrderB.unit_mul h hu

/-- Property.  Two Alexander polynomials divide one another. -/
theorem dvd_of_isAlexanderPolynomial {Δ Δ' : AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)}
    (h : IsAlexanderPolynomial x₀ Δ) (h' : IsAlexanderPolynomial x₀ Δ') : Δ ∣ Δ' ∧ Δ' ∣ Δ :=
  Module.IsOrderB.dvd_dvd h h'

/-- Example.  For a simply connected space the Alexander polynomials are the units: `1` is one,
and `2` is not. -/
theorem isAlexanderPolynomial_iff_isUnit_of_simplyConnected [SimplyConnectedSpace X]
    (Δ : AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)) :
    IsAlexanderPolynomial x₀ Δ ↔ IsUnit Δ :=
  Alexander.isOrder_multiModule_iff_isUnit_of_injective _ _
    (fun _ _ _ => Subsingleton.elim _ _) Δ

/-- Link.  When `χ` is an abelianisation onto `ℤ` and `e` is the isomorphism of first homology
modulo torsion with `ℤ` that it gives, an element is an Alexander polynomial exactly when its
image is an order of the module in one variable on which the class of a loop acts as its deck
translation. -/
theorem isAlexanderPolynomial_iff_module (e : FreeFirstHomology X x₀ ≃+ ℤ)
    (χ : FundamentalGroup X x₀ →* Multiplicative ℤ) (hχ : Function.Surjective χ)
    (he : ∀ g, (χ g).toAdd = -e (cls g))
    (Δ : AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)) :
    IsAlexanderPolynomial x₀ Δ ↔
      Module.IsOrderB (LaurentPolynomial ℤ) (Alexander.Module χ hχ)
        (mapDomainRingEquiv ℤ e Δ) :=
  (Alexander.isOrder_multiModule_congr (deckClass X x₀) deckClass_surjective χ hχ
    (MulEquiv.refl _) e (fun g => by simp [he, deckClass, cls]) Δ).symm

/-- An abelianisation `χ` of the fundamental group onto `ℤ` identifies first homology modulo
torsion with `ℤ`. -/
theorem exists_equiv_int (χ : FundamentalGroup X x₀ →* Multiplicative ℤ)
    (hχ : Function.Surjective χ) (hker : χ.ker = commutator (FundamentalGroup X x₀)) :
    ∃ e : FreeFirstHomology X x₀ ≃+ ℤ, ∀ g, (χ g).toAdd = -e (cls g) := by
  obtain ⟨F, hF, -⟩ := existsUnique_lift (A := ℤ)
    (fun n a hn ha => (smul_eq_zero.1 ha).resolve_left hn) χ
  have hinj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro h hh
    obtain ⟨g, rfl⟩ := cls_surjective h
    rw [hF, toAdd_eq_zero, ← MonoidHom.mem_ker, hker] at hh
    have : Abelianization.of g = 1 := (QuotientGroup.eq_one_iff g).2 hh
    simp [cls, this]
  have hsurj : Function.Surjective F := fun n => by
    obtain ⟨g, hg⟩ := hχ (Multiplicative.ofAdd n)
    exact ⟨cls g, by rw [hF, hg]; rfl⟩
  exact ⟨(AddEquiv.ofBijective F ⟨hinj, hsurj⟩).trans (AddEquiv.neg ℤ), fun g =>
    ((neg_neg (F (cls g))).trans (hF g)).symm⟩

/-- Link.  For a path connected space whose abelianised fundamental group is infinite cyclic, the
Alexander polynomials in one variable, `Alexander.IsAlexanderPolynomial`, are the images of the
Alexander polynomials in `ℤ[H]` under the two identifications of `H` with `ℤ`. -/
theorem isAlexanderPolynomial_oneVariable_iff [PathConnectedSpace X]
    (hX : Nonempty (Abelianization (FundamentalGroup X x₀) ≃* Multiplicative ℤ))
    (p : LaurentPolynomial ℤ) :
    Alexander.IsAlexanderPolynomial X p ↔
      ∃ (e : FreeFirstHomology X x₀ ≃+ ℤ) (Δ : AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)),
        IsAlexanderPolynomial x₀ Δ ∧ mapDomainRingEquiv ℤ e Δ = p := by
  constructor
  · intro h
    obtain ⟨χ, hχ, hker, hp⟩ := h.forall_basepoint x₀
    obtain ⟨e, he⟩ := exists_equiv_int χ hχ hker
    refine ⟨e, (mapDomainRingEquiv ℤ e).symm p, ?_, RingEquiv.apply_symm_apply _ p⟩
    rw [isAlexanderPolynomial_iff_module e χ hχ he, RingEquiv.apply_symm_apply]
    exact hp
  · rintro ⟨e, Δ, hΔ, rfl⟩
    obtain ⟨a⟩ := hX
    let χ : FundamentalGroup X x₀ →* Multiplicative ℤ :=
      (AddMonoidHom.toMultiplicative e.toAddMonoidHom).comp (deckClass X x₀)
    have hχ : Function.Surjective χ := e.surjective.comp deckClass_surjective
    have he : ∀ g, (χ g).toAdd = -e (cls g) := fun g => by simp [χ, deckClass, cls]
    refine ⟨inferInstance, x₀, χ, hχ, le_antisymm (fun g hg => ?_)
      (Abelianization.commutator_subset_ker χ),
      (isAlexanderPolynomial_iff_module e χ hχ he Δ).1 hΔ⟩
    have h0 : cls g = 0 := by
      have h1 := he g
      rw [MonoidHom.mem_ker.1 hg, toAdd_one, eq_comm, neg_eq_zero] at h1
      exact (map_eq_zero_iff e e.injective).1 h1
    obtain ⟨n, hn, hnc⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1
      ((QuotientAddGroup.eq_zero_iff _).1 h0)
    have h2 : Abelianization.of g ^ n = 1 := hnc
    have h3 : a (Abelianization.of g) = 1 := by
      have h4 := congrArg (fun y => (a y).toAdd) h2
      simpa [hn.ne'] using h4
    exact (QuotientGroup.eq_one_iff g).1 ((map_eq_one_iff a a.injective).1 h3)

/-- Link.  When the rank of `H` is at least two, an Alexander polynomial is a greatest common
divisor of the first elementary ideal of the relative module `A`, presented by the rows of `B`:
the universal module with a crossed homomorphism over the deck class. -/
theorem isAlexanderPolynomial_iff_elementaryIdeal {X : Type} [TopologicalSpace X] {x₀ : X}
    [Module.Free ℤ (FreeFirstHomology X x₀)] [Module.Finite ℤ (FreeFirstHomology X x₀)]
    (hH : 2 ≤ Module.finrank ℤ (FreeFirstHomology X x₀)) (hG : Group.FG (FundamentalGroup X x₀))
    {A : Type} [AddCommGroup A] [Module (AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)) A]
    {c : FundamentalGroup X x₀ → A}
    (hc : ∀ g h, c (g * h) = c g + single (deckClass X x₀ g).toAdd (1 : ℤ) • c h)
    (hspan : Submodule.span (AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)) (Set.range c) = ⊤)
    (huniv : ∀ (N : Type) [AddCommGroup N]
      [Module (AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)) N] (f : FundamentalGroup X x₀ → N),
      (∀ g h, f (g * h) = f g + single (deckClass X x₀ g).toAdd (1 : ℤ) • f h) →
      ∃ L : A →ₗ[AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)] N, ∀ g, L (c g) = f g)
    {s : ℕ} {κ : Type*} (B : Matrix κ (Fin s) (AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)))
    (P : (Fin s → AddMonoidAlgebra ℤ (FreeFirstHomology X x₀))
      →ₗ[AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)] A) (hP : Function.Surjective P)
    (hker : LinearMap.ker P =
      Submodule.span (AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)) (Set.range B))
    (Δ : AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)) :
    IsAlexanderPolynomial x₀ Δ ↔ B.elementaryIdeal 1 ≤ Ideal.span {Δ} ∧
      ∀ e, B.elementaryIdeal 1 ≤ Ideal.span {e} → e ∣ Δ :=
  Alexander.McMullen.isOrder_multiModule_iff_elementaryIdeal hH hG deckClass_surjective hc hspan
    huniv B P hP hker Δ

end Polynomial

section Norm

variable (φ : RealFirstCohomology X x₀)

/-- Value.  The width of `0` is `0`. -/
theorem supportWidth_zero :
    supportWidth (0 : AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)) φ = 0 := by
  simp [supportWidth]

/-- Two weights of the support differ by at most the width. -/
theorem sub_le_supportWidth {Δ : AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)}
    {h h' : FreeFirstHomology X x₀} (hh : h ∈ Δ.coeff.support) (hh' : h' ∈ Δ.coeff.support) :
    freeEval φ h - freeEval φ h' ≤ supportWidth Δ φ := by
  rw [supportWidth, dif_pos ⟨h, hh⟩]
  exact Finset.le_sup' (fun p => freeEval φ p.1 - freeEval φ p.2)
    (b := (h, h')) (Finset.mem_product.2 ⟨hh, hh'⟩)

/-- The width is at most every bound of the differences. -/
theorem supportWidth_le {Δ : AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)} {b : ℝ} (hb : 0 ≤ b)
    (H : ∀ h ∈ Δ.coeff.support, ∀ h' ∈ Δ.coeff.support, freeEval φ h - freeEval φ h' ≤ b) :
    supportWidth Δ φ ≤ b := by
  rw [supportWidth]
  split
  · exact Finset.sup'_le _ _ fun p hp =>
      H _ (Finset.mem_product.1 hp).1 _ (Finset.mem_product.1 hp).2
  · exact hb

/-- Property.  The width is not negative. -/
theorem supportWidth_nonneg (Δ : AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)) :
    0 ≤ supportWidth Δ φ := by
  by_cases h : Δ.coeff.support.Nonempty
  · obtain ⟨x, hx⟩ := h
    simpa using sub_le_supportWidth φ hx hx
  · rw [supportWidth, dif_neg h]

/-- Value.  The width of a monomial is `0`. -/
theorem supportWidth_single (h : FreeFirstHomology X x₀) (c : ℤ) :
    supportWidth (single h c) φ = 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [single_zero, supportWidth_zero]
  · have hs : (single h c).coeff.support = {h} := by
      classical simp [hc]
    refine le_antisymm (supportWidth_le φ le_rfl ?_) (supportWidth_nonneg φ _)
    intro x hx y hy
    rw [hs, Finset.mem_singleton] at hx hy
    rw [hx, hy, sub_self]

/-- Value.  For two terms with nonzero coefficients, whatever these are, the width is the distance
of the values of `φ`. -/
theorem supportWidth_two {h h' : FreeFirstHomology X x₀} (hne : h ≠ h') {a b : ℤ} (ha : a ≠ 0)
    (hb : b ≠ 0) :
    supportWidth (single h a + single h' b) φ = |freeEval φ h - freeEval φ h'| := by
  classical
  have hs : (single h a + single h' b).coeff.support = {h, h'} := by
    ext x
    rcases eq_or_ne x h with rfl | hx
    · simp [hne, ha]
    · rcases eq_or_ne x h' with rfl | hx' <;> simp_all [eq_comm]
  refine le_antisymm (supportWidth_le φ (abs_nonneg _) ?_) ?_
  · intro x hx y hy
    rw [hs, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp
    · exact le_abs_self _
    · rw [abs_sub_comm]; exact le_abs_self _
    · simp
  · exact abs_sub_le_iff.2
      ⟨sub_le_supportWidth φ (by rw [hs]; simp) (by rw [hs]; simp),
        sub_le_supportWidth φ (by rw [hs]; simp) (by rw [hs]; simp)⟩

/-- Value.  For `1 - t^h + t^(2h)` the width is twice the absolute value of `φ h`. -/
theorem supportWidth_three {h : FreeFirstHomology X x₀} (h0 : h ≠ 0) :
    supportWidth (single (0 : FreeFirstHomology X x₀) (1 : ℤ) + single h (-1) +
      single (h + h) 1) φ = 2 * |freeEval φ h| := by
  classical
  have hh : h + h ≠ 0 := fun e => h0 (eq_zero_of_nsmul_eq_zero two_ne_zero (by rwa [two_nsmul]))
  have hhh : h + h ≠ h := by simpa using h0
  have hs : (single (0 : FreeFirstHomology X x₀) (1 : ℤ) + single h (-1) +
      single (h + h) 1).coeff.support = {0, h, h + h} := by
    ext x
    rcases eq_or_ne x 0 with rfl | hx
    · simp [h0.symm, hh.symm]
    · rcases eq_or_ne x h with rfl | hx'
      · simp [hx, hhh.symm]
      · rcases eq_or_ne x (h + h) with rfl | hx'' <;> simp_all [eq_comm]
  have hv : freeEval φ (h + h) = 2 * freeEval φ h := by rw [map_add, two_mul]
  refine le_antisymm (supportWidth_le φ (by positivity) ?_) ?_
  · intro x hx y hy
    rw [hs, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx hy
    have h1 := le_abs_self (freeEval φ h)
    have h2 := neg_abs_le (freeEval φ h)
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      (try simp only [hv, map_zero]) <;> linarith
  · have h1 := sub_le_supportWidth φ (h := h + h) (h' := 0)
      (Δ := single (0 : FreeFirstHomology X x₀) (1 : ℤ) + single h (-1) + single (h + h) 1)
      (by rw [hs]; simp) (by rw [hs]; simp)
    have h2 := sub_le_supportWidth φ (h := 0) (h' := h + h)
      (Δ := single (0 : FreeFirstHomology X x₀) (1 : ℤ) + single h (-1) + single (h + h) 1)
      (by rw [hs]; simp) (by rw [hs]; simp)
    rw [hv, map_zero] at h1 h2
    rcases abs_cases (freeEval φ h) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith

/-- Property.  A factor `± t^h` does not change the width. -/
theorem supportWidth_single_mul (Δ : AddMonoidAlgebra ℤ (FreeFirstHomology X x₀))
    (h : FreeFirstHomology X x₀) (ε : ℤˣ) :
    supportWidth (single h (ε : ℤ) * Δ) φ = supportWidth Δ φ := by
  have hc : ∀ x, (single h (ε : ℤ) * Δ).coeff x = ε * Δ.coeff (-h + x) := fun x => by
    rw [AddMonoidAlgebra.coeff_single_mul_apply]
  refine le_antisymm (supportWidth_le φ (supportWidth_nonneg φ Δ) ?_)
    (supportWidth_le φ (supportWidth_nonneg φ _) ?_)
  · intro x hx y hy
    rw [Finsupp.mem_support_iff, hc] at hx hy
    have := sub_le_supportWidth φ (Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hx))
      (Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hy))
    simpa using this
  · intro x hx y hy
    rw [Finsupp.mem_support_iff] at hx hy
    have := sub_le_supportWidth φ (Δ := single h (ε : ℤ) * Δ) (h := h + x) (h' := h + y)
      (Finsupp.mem_support_iff.2 (by simpa [hc] using hx))
      (Finsupp.mem_support_iff.2 (by simpa [hc] using hy))
    simpa using this

/-- Property.  The width is subadditive in the class. -/
theorem supportWidth_add_le (Δ : AddMonoidAlgebra ℤ (FreeFirstHomology X x₀))
    (ψ : RealFirstCohomology X x₀) :
    supportWidth Δ (φ + ψ) ≤ supportWidth Δ φ + supportWidth Δ ψ := by
  refine supportWidth_le _ (add_nonneg (supportWidth_nonneg φ Δ) (supportWidth_nonneg ψ Δ)) ?_
  intro x hx y hy
  obtain ⟨g, rfl⟩ := cls_surjective x
  obtain ⟨g', rfl⟩ := cls_surjective y
  have h1 := sub_le_supportWidth φ hx hy
  have h2 := sub_le_supportWidth ψ hx hy
  simp only [freeEval_cls, AddMonoidHom.add_apply] at h1 h2 ⊢
  linarith

/-- Property.  The width scales by the absolute value of the factor. -/
theorem supportWidth_smul_le (Δ : AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)) (r : ℝ) :
    supportWidth Δ (r • φ) ≤ |r| * supportWidth Δ φ := by
  refine supportWidth_le _ (mul_nonneg (abs_nonneg r) (supportWidth_nonneg φ Δ)) ?_
  intro x hx y hy
  obtain ⟨g, rfl⟩ := cls_surjective x
  obtain ⟨g', rfl⟩ := cls_surjective y
  have h1 := sub_le_supportWidth φ hx hy
  have h2 := sub_le_supportWidth φ hy hx
  simp only [freeEval_cls, AddMonoidHom.smul_apply, smul_eq_mul] at h1 h2 ⊢
  rcases abs_cases r with ⟨e, hr⟩ | ⟨e, hr⟩ <;> rw [e] <;> nlinarith

/-- Property.  The Alexander norm read from an Alexander polynomial is the width of its support. -/
theorem alexanderNorm_eq_supportWidth {Δ : AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)}
    (hΔ : IsAlexanderPolynomial x₀ Δ) : alexanderNorm hΔ φ = supportWidth Δ φ :=
  rfl

/-- Property.  For a finitely generated fundamental group every Alexander polynomial gives the
same norm. -/
theorem alexanderNorm_unique [Group.FG (FundamentalGroup X x₀)]
    {Δ Δ' : AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)}
    (hΔ : IsAlexanderPolynomial x₀ Δ) (hΔ' : IsAlexanderPolynomial x₀ Δ') :
    alexanderNorm hΔ' φ = alexanderNorm hΔ φ := by
  obtain ⟨_, _⟩ := free_finite_freeFirstHomology (X := X) (x₀ := x₀)
  have : UniqueSums (FreeFirstHomology X x₀) :=
    (Module.Free.chooseBasis ℤ (FreeFirstHomology X x₀)).repr.toAddEquiv.uniqueSums_iff.mpr
      inferInstance
  have : IsDomain (AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)) := NoZeroDivisors.to_isDomain _
  exact congrFun (supportWidth_congr (Module.IsOrderB.associated hΔ hΔ')) φ

/-- Property.  The Alexander norm is a seminorm in the class: it is not negative, it is
subadditive and it scales by the absolute value of a factor. -/
theorem alexanderNorm_seminorm {Δ : AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)}
    (hΔ : IsAlexanderPolynomial x₀ Δ) (ψ : RealFirstCohomology X x₀) (r : ℝ) :
    0 ≤ alexanderNorm hΔ φ ∧
      alexanderNorm hΔ (φ + ψ) ≤ alexanderNorm hΔ φ + alexanderNorm hΔ ψ ∧
        alexanderNorm hΔ (r • φ) ≤ |r| * alexanderNorm hΔ φ :=
  ⟨supportWidth_nonneg φ Δ, supportWidth_add_le φ Δ ψ, supportWidth_smul_le φ Δ r⟩

/-- Example and value.  For a simply connected space there are Alexander polynomials and each
gives the norm `0`. -/
theorem alexanderNorm_of_simplyConnected [SimplyConnectedSpace X] :
    (∃ Δ, IsAlexanderPolynomial x₀ Δ) ∧
      ∀ Δ, ∀ hΔ : IsAlexanderPolynomial x₀ Δ, alexanderNorm hΔ φ = 0 := by
  refine ⟨⟨1, (isAlexanderPolynomial_iff_isUnit_of_simplyConnected 1).2 isUnit_one⟩,
    fun Δ hΔ => ?_⟩
  have : Subsingleton (FreeFirstHomology X x₀) :=
    ⟨fun a b => by
      obtain ⟨g, rfl⟩ := cls_surjective a
      obtain ⟨g', rfl⟩ := cls_surjective b
      rw [Subsingleton.elim g g']⟩
  refine le_antisymm (supportWidth_le φ le_rfl fun h _ h' _ => ?_) (supportWidth_nonneg φ Δ)
  rw [Subsingleton.elim h h', sub_self]

end Norm

section Examples

open Alexander

/-- Value.  Real projective three-space has no first homology modulo torsion. -/
theorem subsingleton_freeFirstHomology_projectiveSpace
    (P : SphereQuotient Quaternion.signSubgroup) :
    Subsingleton (FreeFirstHomology (SphereQuotient Quaternion.signSubgroup) P) := by
  obtain ⟨e⟩ := SphereQuotient.nonempty_fundamentalGroup_mulEquiv Quaternion.signSubgroup P
  have hc : Nat.card (FundamentalGroup (SphereQuotient Quaternion.signSubgroup) P) = 2 :=
    (Nat.card_congr e.toEquiv).trans Quaternion.card_signSubgroup
  refine ⟨fun a b => ?_⟩
  suffices H : ∀ a, a = (0 : FreeFirstHomology (SphereQuotient Quaternion.signSubgroup) P) by
    rw [H a, H b]
  intro a
  obtain ⟨g, rfl⟩ := cls_surjective a
  refine eq_zero_of_nsmul_eq_zero two_ne_zero ?_
  have hg : g * g = 1 := by
    have := pow_card_eq_one' (x := g)
    rwa [hc, pow_two] at this
  rw [two_nsmul, ← cls_mul, hg, cls, map_one, ofMul_one, map_zero]

/-- An identification of the first homology modulo torsion of the torus bundle with `ℤ`. -/
theorem exists_torusBundle_equiv :
    ∃ (e : FreeFirstHomology TorusBundle.Space (TorusBundle.proj 0) ≃+ ℤ)
      (χ : FundamentalGroup TorusBundle.Space (TorusBundle.proj 0) →* Multiplicative ℤ),
      Function.Surjective χ ∧
        χ.ker = commutator (FundamentalGroup TorusBundle.Space (TorusBundle.proj 0)) ∧
        ∀ g, (χ g).toAdd = -e (cls g) := by
  obtain ⟨χ, hχ, hker⟩ := TorusBundle.exists_surjective_ker_eq_commutator
  obtain ⟨e, he⟩ := exists_equiv_int χ hχ hker
  exact ⟨e, χ, hχ, hker, he⟩

/-- Non-example.  The element `1` is no Alexander polynomial of the torus bundle, whose polynomials
are the associates of `1 - t + t²`. -/
theorem not_isAlexanderPolynomial_one_torusBundle :
    ¬ IsAlexanderPolynomial (TorusBundle.proj 0) 1 := by
  obtain ⟨e, χ, hχ, hker, he⟩ := exists_torusBundle_equiv
  intro h
  have h' := (TorusBundle.isAlexanderPolynomial_space_iff _).1
    ⟨inferInstance, _, χ, hχ, hker, (isAlexanderPolynomial_iff_module e χ hχ he 1).1 h⟩
  rw [map_one] at h'
  exact TorusBundle.not_isUnit (h'.isUnit isUnit_one)

/-- Value.  The Alexander polynomials of the torus bundle are exactly the elements that an
identification of first homology modulo torsion with `ℤ` carries to associates of `t² - t + 1`. -/
theorem isAlexanderPolynomial_torusBundle_iff :
    ∃ e : FreeFirstHomology TorusBundle.Space (TorusBundle.proj 0) ≃+ ℤ, ∀ Δ,
      IsAlexanderPolynomial (TorusBundle.proj 0) Δ ↔
        Associated (mapDomainRingEquiv ℤ e Δ)
          (LaurentPolynomial.T 2 - LaurentPolynomial.T 1 + 1) := by
  obtain ⟨e, χ, hχ, hker, he⟩ := exists_torusBundle_equiv
  refine ⟨e, fun Δ => ⟨fun h => (TorusBundle.isAlexanderPolynomial_space_iff _).1
    ⟨inferInstance, _, χ, hχ, hker, (isAlexanderPolynomial_iff_module e χ hχ he Δ).1 h⟩,
    fun h => (isAlexanderPolynomial_iff_module e χ hχ he Δ).2 ?_⟩⟩
  obtain ⟨d, hd⟩ := Alexander.exists_isOrder_module χ hχ
  exact hd.of_associated (((TorusBundle.isAlexanderPolynomial_space_iff d).1
    ⟨inferInstance, _, χ, hχ, hker, hd⟩).trans h.symm)

/-- Value.  The class of a loop whose lift to `ℝ² × ℝ` ends at the deck transform
`(x, s) ↦ (A x, s + 1)` of the base point acts on the homology of the cover by the monodromy `A`,
not by its inverse: the lattice loop `v` goes to the lattice loop `A v`. -/
theorem single_cls_smul_torusBundle
    (g : FundamentalGroup TorusBundle.Space (TorusBundle.proj 0))
    (k k' : (deckClass TorusBundle.Space (TorusBundle.proj 0)).ker) (v : TorusBundle.Lattice)
    (hg : (TorusBundle.isQuotientCoveringMap_proj.fundamentalGroupEquiv ⟨0, rfl⟩ g).unop =
      SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))
    (hk : (TorusBundle.isQuotientCoveringMap_proj.fundamentalGroupEquiv ⟨0, rfl⟩ k.1).unop =
      SemidirectProduct.inl (Multiplicative.ofAdd v))
    (hk' : (TorusBundle.isQuotientCoveringMap_proj.fundamentalGroupEquiv ⟨0, rfl⟩ k'.1).unop =
      SemidirectProduct.inl (Multiplicative.ofAdd
        ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • v))) :
    (single (cls g) (1 : ℤ) :
        AddMonoidAlgebra ℤ (FreeFirstHomology TorusBundle.Space (TorusBundle.proj 0))) •
      Alexander.MultiModule.mk (deckClass _ _) deckClass_surjective k =
    Alexander.MultiModule.mk (deckClass _ _) deckClass_surjective k' := by
  have hd : g⁻¹ * k.1 * g ∈ (deckClass TorusBundle.Space (TorusBundle.proj 0)).ker := by
    simpa using (MonoidHom.normal_ker _).conj_mem _ k.2 g⁻¹
  refine (single_cls_smul g k hd).trans (congrArg _ (Subtype.ext ?_))
  apply (TorusBundle.isQuotientCoveringMap_proj.fundamentalGroupEquiv ⟨0, rfl⟩).injective
  apply MulOpposite.unop_injective
  simp only [map_mul, map_inv, MulOpposite.unop_mul, MulOpposite.unop_inv, hg, hk, hk']
  rw [← mul_assoc, ← map_inv SemidirectProduct.inr, ← SemidirectProduct.inl_aut]
  rfl

/-- Example and value.  The torus bundle, a closed 3-manifold with first Betti number one, has an
Alexander polynomial; every one is an associate of `1 - t + t²` and gives the norm `2` to a
generator of first cohomology, the bound of McMullen for its fibre, a torus. -/
theorem torusBundle_alexanderNorm :
    ∃ (g : FundamentalGroup TorusBundle.Space (TorusBundle.proj 0))
      (φ : RealFirstCohomology TorusBundle.Space (TorusBundle.proj 0)),
      φ (Additive.ofMul g) = 1 ∧
      (∃ Δ, IsAlexanderPolynomial (TorusBundle.proj 0) Δ) ∧
      ∀ Δ, ∀ hΔ : IsAlexanderPolynomial (TorusBundle.proj 0) Δ, alexanderNorm hΔ φ = 2 := by
  obtain ⟨e, χ, hχ, hker, he⟩ := exists_torusBundle_equiv
  obtain ⟨g, hg⟩ := cls_surjective (e.symm 1)
  let φ : RealFirstCohomology TorusBundle.Space (TorusBundle.proj 0) :=
    (Int.castAddHom ℝ).comp (MonoidHom.toAdditiveLeft χ⁻¹)
  have hφ : ∀ k, φ (Additive.ofMul k) = (e (cls k) : ℝ) := fun k => by simp [φ, he]
  have key : ∀ Δ, IsAlexanderPolynomial (TorusBundle.proj 0) Δ →
      Associated (mapDomainRingEquiv ℤ e Δ)
        (LaurentPolynomial.T 2 - LaurentPolynomial.T 1 + 1) := fun Δ h =>
    (TorusBundle.isAlexanderPolynomial_space_iff _).1
      ⟨inferInstance, _, χ, hχ, hker, (isAlexanderPolynomial_iff_module e χ hχ he Δ).1 h⟩
  refine ⟨g, φ, by rw [hφ, hg]; simp, ?_, fun Δ hΔ => ?_⟩
  · obtain ⟨d, hd⟩ := Alexander.exists_isOrder_module χ hχ
    exact ⟨(mapDomainRingEquiv ℤ e).symm d, (isAlexanderPolynomial_iff_module e χ hχ he _).2
      (by rwa [RingEquiv.apply_symm_apply])⟩
  · obtain ⟨u, hu⟩ := (key Δ hΔ).symm
    obtain ⟨n, ε, hε⟩ : ∃ (n : ℤ) (ε : ℤˣ), (u : LaurentPolynomial ℤ) = single n (ε : ℤ) := by
      obtain ⟨n, h | h⟩ := AddMonoidAlgebra.int_isUnit_iff.1 u.isUnit
      exacts [⟨n, 1, h⟩, ⟨n, -1, h⟩]
    have hΔ' : Δ = single (e.symm n) (ε : ℤ) *
        (single (0 : FreeFirstHomology TorusBundle.Space (TorusBundle.proj 0)) (1 : ℤ) +
          single (e.symm 1) (-1) + single (e.symm 1 + e.symm 1) 1) := by
      apply (mapDomainRingEquiv ℤ e).injective
      rw [← hu, hε, map_mul, map_add, map_add]
      simp only [mapDomainRingEquiv_single, AddEquiv.apply_symm_apply, map_add,
        LaurentPolynomial.T, ← AddMonoidAlgebra.one_def]
      rw [show (single (1 : ℤ) (-1 : ℤ) : LaurentPolynomial ℤ) = -single 1 1 from
        single_neg 1 1]
      rw [map_one]
      ring_nf
    rw [alexanderNorm_eq_supportWidth, hΔ', supportWidth_single_mul, supportWidth_three _ (by simp),
      ← hg, freeEval_cls, hφ,
      hg]
    simp

end Examples

end Manifold3.AlexanderNormSanity
