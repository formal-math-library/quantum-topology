import Canon.Lemmas.Checks.SectionDivisor

/-!
# Comparison of the degrees of two line bundles

The degrees of two line bundles on an integral Noetherian scheme over a field differ by the sum of
the differences of the orders of two rational sections.  The orders are compared in frames.

## Main results

* `AlgebraicGeometry.Scheme.Modules.sectionDegree_eq_add`: comparison of degrees.
* `AlgebraicGeometry.Scheme.Modules.orderAt_smul_frame`: comparison of orders in frames.
* `AlgebraicGeometry.Scheme.isUnit_germ_of_ord_eq_zero`: functions of order zero.
-/

noncomputable section

universe u

open CategoryTheory Order

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- The order of a function is not negative where it is defined. -/
theorem ord_germ_nonneg {V : X.Opens} [Nonempty V] {a : Γ(X, V)} (ha : a ≠ 0) {x : X}
    (hx : x ∈ V) : 0 ≤ ord (X.germToFunctionField V a) x := by
  have h₁ := ord_le_smul hx ha (1 : X.functionField)
  have h₂ := ord_of_isUnit (isUnit_one (M := Γ(X, V))) hx
  rw [map_one] at h₂
  rw [h₂, Algebra.smul_def, mul_one] at h₁
  exact h₁

/-- A function of order zero at a point of codimension one is a unit there. -/
theorem isUnit_germ_of_ord_eq_zero {V : X.Opens} [Nonempty V] {a : Γ(X, V)} (ha : a ≠ 0) {x : X}
    (hx : x ∈ V) (hc : coheight x = 1) (h : ord (X.germToFunctionField V a) x = 0) :
    IsUnit (X.presheaf.germ V x hx a) := by
  have : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hc.le
  have ha' : X.presheaf.germ V x hx a ≠ 0 :=
    (map_ne_zero_iff _ (germ_injective_of_isIntegral X x hx)).2 ha
  rw [← algebraMap_germ_eq_germToFunctionField _ hx, ord_eq_iff hc
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 ha')] at h
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero ha'))
  have h' : Ring.ordFrac (X.presheaf.stalk x) (algebraMap _ X.functionField
    (X.presheaf.germ V x hx a)) = Multiplicative.ofAdd (0 : ℤ) := h
  rw [Ring.ordFrac_eq_ord _ ha',
    Ring.ordMonoidWithZeroHom_eq_coe _ (mem_nonZeroDivisors_of_ne_zero ha') hn.symm] at h'
  have hn0 : n = 0 := by exact_mod_cast Multiplicative.ofAdd.injective (WithZero.coe_inj.1 h')
  rw [hn0] at hn
  have hs : Subsingleton (X.presheaf.stalk x ⧸ Ideal.span {X.presheaf.germ V x hx a}) :=
    Module.length_eq_zero_iff.1 hn.symm
  exact Ideal.span_singleton_eq_top.1 (Submodule.Quotient.subsingleton_iff.1 hs)

namespace Modules

variable {L L' : X.Modules} {U U' : X.Opens} {s : Γ(L, U)} {s' : Γ(L', U')}

omit [IsIntegral X] [IsLocallyNoetherian X] in
/-- A multiple of a frame is zero only if the factor is. -/
theorem IsTrivializingSection.smul_ne_zero {V : X.Opens} {t : Γ(L, V)}
    (ht : L.IsTrivializingSection t) {a : Γ(X, V)} (ha : a ≠ 0) : a • t ≠ 0 := fun h0 =>
  ha ((ht V le_rfl).1 (by
    have h : L.presheaf.map (homOfLE (le_refl V)).op t = t :=
      ConcreteCategory.congr_hom (L.presheaf.map_id (Opposite.op V)) t
    simp only [h, h0, zero_smul]))

/-- **Comparison of degrees**: the difference of the degrees is the sum of the differences of the
orders. -/
theorem sectionDegree_eq_add [CompactSpace X] {K : Type u} [Field K] (f : X ⟶ Spec (.of K))
    (hL : L.IsInvertible) (hL' : L'.IsInvertible) (hs : s ≠ 0) (hs' : s' ≠ 0) {m : X → ℤ}
    (h : ∀ x, L'.orderAt s' x = L.orderAt s x + m x) :
    (Function.support m).Finite ∧
      L'.sectionDegree f s' = L.sectionDegree f s + ∑ᶠ x, m x * f.residueDegree x := by
  have h₁ := Checks.SectionDivisor.finite_support_orderAt hL hs
  have h₂ := Checks.SectionDivisor.finite_support_orderAt hL' hs'
  have hm : (Function.support m).Finite := (h₁.union h₂).subset fun x hx => by
    by_contra h'
    rw [Set.mem_union, not_or, Function.mem_support, Function.mem_support, not_not, not_not] at h'
    exact hx (by linarith [h x, h'.1, h'.2])
  refine ⟨hm, ?_⟩
  rw [sectionDegree, sectionDegree, ← finsum_add_distrib
    (h₁.subset fun x hx => left_ne_zero_of_mul hx) (hm.subset fun x hx => left_ne_zero_of_mul hx)]
  exact finsum_congr fun x => by rw [h, add_mul]

/-- **Comparison of orders**: if two line bundles have frames on two opens and a map between them is
given in the frames by functions, the order of a value is that of the argument plus that of the
function for the second frames. -/
theorem orderAt_smul_frame {V₀ V₁ W : X.Opens} [Nonempty W] (h₀ : W ≤ V₀) (h₁ : W ≤ V₁)
    {e₀ : Γ(L, V₀)} {e₁ : Γ(L, V₁)} {e₀' : Γ(L', V₀)} {e₁' : Γ(L', V₁)}
    (he₁ : L.IsTrivializingSection e₁) (he₁' : L'.IsTrivializingSection e₁') {t t' : Γ(X, W)ˣ}
    (he : L.presheaf.map (homOfLE h₁).op e₁ = (t : Γ(X, W)) • L.presheaf.map (homOfLE h₀).op e₀)
    (he' : L'.presheaf.map (homOfLE h₁).op e₁' =
      (t' : Γ(X, W)) • L'.presheaf.map (homOfLE h₀).op e₀') {a₀ : Γ(X, V₀)} {a₁ : Γ(X, W)}
    (ha : a₁ ≠ 0) (h : X.presheaf.map (homOfLE h₀).op a₀ * t = t' * a₁) {x : X} (hx : x ∈ V₁) :
    L'.orderAt (a₀ • e₀') x = L.orderAt e₀ x + ord (X.germToFunctionField W a₁) x := by
  have hg : ∀ {b : Γ(X, W)}, b ≠ 0 → X.germToFunctionField W b ≠ 0 := fun hb =>
    (map_ne_zero_iff _ (germToFunctionField_injective X W)).2 hb
  have ht : (↑t⁻¹ : Γ(X, W)) ≠ 0 := t⁻¹.isUnit.ne_zero
  rw [orderAt_eq L ⟨V₁, e₁, hx, he₁, W, h₀, h₁, inferInstance, ↑t⁻¹, ht, by
      rw [he, smul_smul, Units.inv_mul, one_smul], rfl⟩,
    orderAt_eq L' ⟨V₁, e₁', hx, he₁', W, h₀, h₁, inferInstance, ↑t⁻¹ * a₁, mul_ne_zero ht ha, ?_,
      rfl⟩, map_mul, ord_mul (hg ht) (hg ha)]
  rw [L'.map_smul, he', smul_smul, mul_assoc, mul_comm a₁, ← h, mul_left_comm, Units.inv_mul,
    mul_one]

end Modules

end AlgebraicGeometry.Scheme

end
