import Canon.Lemmas.LanglandsSatake.Transversal.ChartAlgebra
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.TransversalChartBound

/-!
# One degree beyond the strict bound on a piece of an orbit in a chart

In the setting of the strict bound on a piece `Y` of an orbit in a chart let moreover the relations
among the horizontal generators come from the slice and let surjections onto their module over
the slice with kernel supported at the origin split. Then the extensions with supports in `Y`
vanish also in the degree `q` with `q + n = 2 m + d + 1`.

## Main results

* `LanglandsSatake.Transversal.subsingleton_ext_of_transversal_vectorFields_succ`: the vanishing.
-/

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement Semipurity SatakePackage.Semipurity

open scoped ModuleCat

noncomputable section

namespace SatakePackage.LanglandsSatake.Transversal

open _root_.LanglandsSatake.Transversal

attribute [local instance] sectionsAlgebra operatorsRing

/-- The elements of a family lie in the span of the commuting fields dual to functions on which
the family is independent. -/
theorem self_mem_span_dualFields {R D : Type u} [CommRing R] [Ring D] {ψ : R →+* D}
    (hψ : Function.Injective ψ) {d : ℕ} {v w : Fin d → D} {θ δ : Fin d → Derivation ℤ R R}
    {z : Fin d → R} (hv : ∀ a f, v a * ψ f = ψ f * v a + ψ (θ a f))
    (hdet : IsUnit (Matrix.of fun a i => θ a (z i)).det)
    (hspan : ∀ i, w i ∈ (combination ψ v).range)
    (hw : ∀ i f, w i * ψ f = ψ f * w i + ψ (δ i f))
    (hdual : ∀ i j, δ j (z i) = if i = j then 1 else 0) (b : Fin d) :
    v b ∈ Submodule.span D (Set.range w) := by
  classical
  have h : v b - ∑ i, ψ (θ b (z i)) * w i = 0 := by
    refine eq_zero_of_commute_functions hψ hv hdet
      (sub_mem (self_mem_range_combination ψ v b)
        (sum_mem fun i _ => smul_mem_range_combination ψ (N := D) _ (hspan i))) fun l => ?_
    rw [Commute, SemiconjBy, sub_mul, hv, Finset.sum_mul, mul_sub, Finset.mul_sum]
    have hi : ∀ i, ψ (θ b (z i)) * w i * ψ (z l) =
        ψ (z l) * (ψ (θ b (z i)) * w i) + if l = i then ψ (θ b (z i)) else 0 := fun i => by
      rw [mul_assoc, hw, mul_add, hdual, ← mul_assoc, ← mul_assoc, ← map_mul, mul_comm,
        map_mul, apply_ite ψ, map_one, map_zero, mul_ite, mul_one, mul_zero]
    simp only [hi, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    abel
  rw [sub_eq_zero.1 h]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

section

variable {R D : Type u} [CommRing R] [Ring D] {ψ : R →+* D} [IsNoetherianRing R]
  [IsNoetherianRing D] [HasExt.{u} (ModuleCat.{u} D)] {k : Type u} [Field k] [CharZero k]
  [Algebra k D] (hψ : Function.Injective ψ) {d p r : ℕ}
  {v w : Fin d → D} {θ δ : Fin d → Derivation ℤ R R} {z : Fin d → R}
  (hv : ∀ a f, v a * ψ f = ψ f * v a + ψ (θ a f))
  (hbr : ∀ a b, v a * v b - v b * v a ∈ (combination ψ v).range)
  (hdet : IsUnit (Matrix.of fun a i => θ a (z i)).det)
  (hspan : ∀ i, w i ∈ (combination ψ v).range) (hw : ∀ i a, w i * ψ a = ψ a * w i + ψ (δ i a))
  (hwc : ∀ i j, Commute (w i) (w j)) (hdual : ∀ i j, δ j (z i) = if i = j then 1 else 0)
  (hfields : ∀ {r : ℕ} (f : Fin r ↪ Fin d),
    (∀ s : Finset D, ∃ (q : ℕ) (T : Fin q → D), (∀ P ∈ s, P ∈ (combination ψ T).range) ∧
      (∀ j a, w (f j) * T a - T a * w (f j) ∈ (combination ψ T).range) ∧
      ∀ a x, T a * ψ x ∈ (combination ψ T).range) ∧
    ∀ [Module R D], (∀ (a : R) (P : D), a • P = P * ψ a) →
      ∃ (B : Type) (b : Module.Basis (B × (Fin r →₀ ℕ)) R D),
        ∀ β α j, b (β, α + Finsupp.single j 1) = b (β, α) * w (f j)) (f : Fin r ↪ Fin d)
  (ρ : WeylAlgebra k (Fin p) →ₐ[k] D) {σ : Fin p → R} (hρX : ∀ l, ρ (WeylAlgebra.X l) = ψ (σ l))
  {ε : Fin p → R → R}
  (hρD : ∀ l a, ρ (WeylAlgebra.D l) * ψ a = ψ a * ρ (WeylAlgebra.D l) + ψ (ε l a))
  (hρv : ∀ l b, ρ (WeylAlgebra.D l) * v b - v b * ρ (WeylAlgebra.D l) ∈ (combination ψ v).range)
  (hσ : ∀ a l, θ a (σ l) = 0)

include hψ hv hbr hdet hspan hw hwc hdual hfields hρX hρD hρv hσ in
/-- One degree beyond the strict bound over a ring of operators. -/
theorem subsingleton_ext_succ_of_slice {M L : ModuleCat.{u} D}
    (hL : ∀ j (ℓ : L), ∃ a : ℕ, ψ (z (f j) ^ a) • ℓ = 0)
    (hLσ : ∀ l (ℓ : L), ∃ a : ℕ, ψ (σ l) ^ a • ℓ = 0) {r₀ : ℕ} (s : Fin r₀ → M)
    (hgen : Submodule.span D (Set.range s) = ⊤) (hkill : ∀ a i, v a • s i = 0)
    {M₀ : Type u} [AddCommGroup M₀] [Module (WeylAlgebra k (Fin p)) M₀] {m₀ : Fin r₀ → M₀}
    (hm₀ : Submodule.span (WeylAlgebra k (Fin p)) (Set.range m₀) = ⊤)
    (hrel : ∀ P : Fin r₀ → WeylAlgebra k (Fin p), ∑ a, P a • m₀ a = 0 → ∑ a, ρ (P a) • s a = 0)
    (hpres : ∀ y : Fin r₀ → D, ∑ a, y a • s a = 0 →
      (fun a => (Submodule.Quotient.mk (y a) : orbitQuotient v)) ∈ Submodule.span D
          (Set.range fun P : LinearMap.ker
              (Fintype.linearCombination (WeylAlgebra k (Fin p)) m₀) =>
            fun a => (Submodule.Quotient.mk (ρ ((P : Fin r₀ → WeylAlgebra k (Fin p)) a)) :
              orbitQuotient v)))
    (hM₀ : ∀ (N : Type u) [AddCommGroup N] [Module (WeylAlgebra k (Fin p)) N],
      (∀ l (y : N), ∃ a : ℕ, (WeylAlgebra.X l : WeylAlgebra k (Fin p)) ^ a • y = 0) →
        ∀ g : M₀ →ₗ[WeylAlgebra k (Fin p)] N, g = 0)
    (hsplit : ∀ (E : Type u) [AddCommGroup E] [Module (WeylAlgebra k (Fin p)) E]
      (g : E →ₗ[WeylAlgebra k (Fin p)] M₀), Function.Surjective g →
        (∀ l (y : E), g y = 0 → ∃ a : ℕ, (WeylAlgebra.X l : WeylAlgebra k (Fin p)) ^ a • y = 0) →
        ∃ t : M₀ →ₗ[WeylAlgebra k (Fin p)] E, g ∘ₗ t = LinearMap.id) :
    Subsingleton (Ext.{u} M L (r + 1)) := by
  let := Module.compHom D (ψ.toOpposite fun a b => (Commute.all a b).map ψ)
  have : SMulCommClass R D D := ⟨fun a P Q => mul_assoc P Q (ψ a)⟩
  have hright : ∀ (a : R) (P : D), a • P = P * ψ a := fun _ _ => rfl
  obtain ⟨B, b, hb⟩ := (hfields f).2 hright
  obtain ⟨Bd, bd, hbd⟩ := (hfields (Function.Embedding.refl (Fin d))).2 hright
  obtain ⟨π, hπX, hπw, -, hπρ⟩ := exists_transversal_hom hψ hv hdet hbr hspan hw hdual ρ hρX
    (dualFields_apply_eq_zero hψ hv hspan hw hσ) hρD hρv
  have hhor : ∀ a j, w j • s a = 0 := fun a => dualFields_smul_eq_zero hspan fun b => hkill b a
  -- the two left ideals agree, and so do the two maps of the slice modulo them
  have hvw : Submodule.span D (Set.range v) = Submodule.span D (Set.range w) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨b, rfl⟩
      exact self_mem_span_dualFields hψ hv hdet hspan hw hdual b
    · rintro _ ⟨j, rfl⟩
      obtain ⟨cw, hcw⟩ := hspan j
      rw [← hcw, combination_apply]
      exact sum_mem fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  have hπρ' : ∀ P, (Submodule.Quotient.mk (π P) : orbitQuotient w) =
      Submodule.Quotient.mk (ρ P) := fun P => by
    have h := hπρ (Submodule.Quotient.mk 1 : orbitQuotient w) (fun j => by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨j, rfl⟩)) P
    rwa [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one] at h
  let T := LinearMap.pi fun a : Fin r₀ => (Submodule.quotEquivOfEq _ _ hvw).toLinearMap ∘ₗ
    (LinearMap.proj a : (Fin r₀ → orbitQuotient v) →ₗ[D] orbitQuotient v)
  exact subsingleton_ext_succ_of_transversal (k := k) (ψ := ψ) hright hw hwc hψ bd hbd
    (π : WeylAlgebra k (Fin p) →+* _) hπw (L := L) f (hfields f).1 b hb
    (fun j j' => (hdual (f j) (f j')).trans (if_congr f.injective.eq_iff rfl rfl)) hL
    (WeylAlgebra.X : Fin p → WeylAlgebra k (Fin p))
    (fun l ℓ => (hLσ l ℓ).imp fun a ha => by
      change π (WeylAlgebra.X l) ^ a • ℓ = 0
      rw [hπX]; exact ha) s hgen hhor hm₀
    (fun P hP => (Finset.sum_congr rfl fun a _ => hπρ (s a) (hhor a) (P a)).trans (hrel P hP))
    (fun y hy => by
      have h := Submodule.mem_map_of_mem (f := T) (hpres y hy)
      rw [Submodule.map_span, ← Set.range_comp] at h
      refine Submodule.span_mono ?_ h
      rintro _ ⟨P, rfl⟩
      exact ⟨P, funext fun a => hπρ' _⟩)
    hM₀ (fun T' _ _ hT φ => exists_extension_of_split hm₀ WeylAlgebra.X hsplit hT φ)

end

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))
  [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))]
  [IsNoetherianRing Γ(X.left, U)]
  {d : ℕ} {v : Fin d → (differentialOperatorSheaf X).obj.obj (op U)}
  {θ : Fin d → Derivation ℤ Γ(X.left, U) Γ(X.left, U)}
  (hv : ∀ a f, v a * functionOperators X U f =
    functionOperators X U f * v a + functionOperators X U (θ a f))
  (hord : ∀ a, v a ∈ (differentialFrameOn X hU c).orderLT 2)
  (hbr : ∀ a b, v a * v b - v b * v a ∈ (combination (functionOperators X U) v).range)
  (S : Fin d ↪ Fin n) (hdet : IsUnit (Matrix.of fun a i => θ a (c.coord (S i))).det)
  {p : ℕ} (ρ : WeylAlgebra k (Fin p) →ₐ[k] (differentialOperatorSheaf X).obj.obj (op U))
  {σ : Fin p → Γ(X.left, U)} (hρX : ∀ l, ρ (WeylAlgebra.X l) = functionOperators X U (σ l))
  {ε : Fin p → Γ(X.left, U) → Γ(X.left, U)}
  (hρD : ∀ l a, ρ (WeylAlgebra.D l) * functionOperators X U a =
    functionOperators X U a * ρ (WeylAlgebra.D l) + functionOperators X U (ε l a))
  (hρv : ∀ l b, ρ (WeylAlgebra.D l) * v b - v b * ρ (WeylAlgebra.D l) ∈
    (combination (functionOperators X U) v).range)
  (hσ : ∀ a l, θ a (σ l) = 0)

include hU hv hord hbr hdet hρX hρD hρv hσ in
/-- A D-module generated by horizontal vectors whose relations come from a slice over which it
has neither maps nor extensions to modules supported at the origin has no extensions by `O` with
supports in a coordinate subspace of codimension `m` where the slice coordinates vanish, in
degrees up to `2 m + d + 1 - n`. -/
theorem subsingleton_ext_of_transversal_vectorFields_succ
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsChartModule U M)
    (hlat : IsLatticeModule (functionOperators X U) v ((sectionsAt U).obj M))
    {m : ℕ} (e : Fin m ↪ Fin n) {Y : Set X.left} (hY : IsLocallyClosed Y)
    (hYeq : Y = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j))))
    (hσY : ∀ l, σ l ∈ Ideal.span (Set.range fun j => c.coord (e j)))
    {r₀ : ℕ} (s : Fin r₀ → (sectionsAt U).obj M)
    (hgen : Submodule.span ((differentialOperatorSheaf X).obj.obj (op U)) (Set.range s) = ⊤)
    (hkill : ∀ a i, v a • s i = 0)
    {M₀ : Type u} [AddCommGroup M₀] [Module (WeylAlgebra k (Fin p)) M₀] {m₀ : Fin r₀ → M₀}
    (hm₀ : Submodule.span (WeylAlgebra k (Fin p)) (Set.range m₀) = ⊤)
    (hrel : ∀ P : Fin r₀ → WeylAlgebra k (Fin p), ∑ a, P a • m₀ a = 0 → ∑ a, ρ (P a) • s a = 0)
    (hpres : ∀ y : Fin r₀ → (differentialOperatorSheaf X).obj.obj (op U), ∑ a, y a • s a = 0 →
      (fun a => (Submodule.Quotient.mk (y a) : orbitQuotient v)) ∈
        Submodule.span ((differentialOperatorSheaf X).obj.obj (op U))
          (Set.range fun P : LinearMap.ker
              (Fintype.linearCombination (WeylAlgebra k (Fin p)) m₀) =>
            fun a => (Submodule.Quotient.mk (ρ ((P : Fin r₀ → WeylAlgebra k (Fin p)) a)) :
              orbitQuotient v)))
    (hM₀ : ∀ (N : Type u) [AddCommGroup N] [Module (WeylAlgebra k (Fin p)) N],
      (∀ l (y : N), ∃ a : ℕ, (WeylAlgebra.X l : WeylAlgebra k (Fin p)) ^ a • y = 0) →
        ∀ g : M₀ →ₗ[WeylAlgebra k (Fin p)] N, g = 0)
    (hsplit : ∀ (E : Type u) [AddCommGroup E] [Module (WeylAlgebra k (Fin p)) E]
      (g : E →ₗ[WeylAlgebra k (Fin p)] M₀), Function.Surjective g →
        (∀ l (y : E), g y = 0 →
          ∃ a : ℕ, (WeylAlgebra.X l : WeylAlgebra k (Fin p)) ^ a • y = 0) →
        ∃ t : M₀ →ₗ[WeylAlgebra k (Fin p)] E, g ∘ₗ t = LinearMap.id)
    {q : ℕ} (hq : q + n ≤ 2 * m + d + 1) :
    Subsingleton (Ext.{u} ((extendByZero hY).obj M) (structureModule X) q) := by
  rcases hq.lt_or_eq with hlt | heq
  · exact subsingleton_ext_of_transversal_vectorFields hU c hv hord hbr S hdet ρ hρX hρD hρv hσ
      hM hlat e hY hYeq hσY s hgen hkill hm₀ hrel hM₀ (Nat.le_of_lt_succ hlt)
  have := isNoetherianRing_sheafSections hU c
  obtain ⟨hlt, hE⟩ := ext_structureModule hU c e hY hYeq hM
  by_cases hqm : q < m
  · exact hlt q hqm
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hqm)
  obtain ⟨e'⟩ := hE i
  obtain ⟨-, ε, hε, -⟩ := hasSocle_structureModule X hU c e hY hYeq
  obtain ⟨w, δ, hspan, hw, hwc, hdual, hfields⟩ := exists_adaptedFields hU c hv hord hbr S hdet
  obtain ⟨r, f, g, hr, hfg⟩ := exists_embedding_range e S
  have hψ : Function.Injective (functionOperators X U) :=
    coordinateFrame_coeff X hU c ▸ (coordinateFrame X hU c).coeff_injective
  have hL := fun j ℓ => hε _ ⟨g j, congrArg c.coord (hfg j)⟩ ℓ
  have hLσ := fun l ℓ => exists_pow_smul_eq_zero (fun j => hε _ ⟨j, rfl⟩ ℓ) (hσY l)
  rcases (show i ≤ r + 1 by omega).lt_or_eq with hi | rfl
  · have := subsingleton_ext_of_slice hψ hv hbr hdet hspan hw hwc hdual (hfields f) ρ hρX hρD hρv
      hσ hlat hL hLσ s hgen hkill hm₀ hrel hM₀ (Nat.le_of_lt_succ hi)
    exact e'.toEquiv.subsingleton
  · have := subsingleton_ext_succ_of_slice hψ hv hbr hdet hspan hw hwc hdual hfields f ρ hρX hρD
      hρv hσ hL hLσ s hgen hkill hm₀ hrel hpres hM₀ hsplit
    exact e'.toEquiv.subsingleton

end SatakePackage.LanglandsSatake.Transversal
