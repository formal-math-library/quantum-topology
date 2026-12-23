/-
Injectivity of the Roger–Yang map from spanning and independence of values, and integral
coefficients.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.ClassicalMap
import Canon.Lemmas.Skein.RogerYang.Span.Reduced

/-!
# Injectivity from independence of values

Let the coefficients be the Laurent polynomials in the punctures over a ring that embeds in `ℂ`.
If the reduced links span and the values of different reduced links, times monomials in the
horocycle lengths, are linearly independent over `ℂ`, then every semilinear map to functions with
these values is injective.  So the injectivity with integral coefficients needs nothing beyond
what the one with complex coefficients needs.

## Main results

* `Skein.RogerYang.injective_of_span_reduced`: injectivity over a ring embedded in `ℂ`.
* `Skein.RogerYang.exists_integralMap_injective`: the map with integral coefficients exists and
  every such map is injective.
-/

open scoped Manifold ContDiff
open Teichmuller Set

noncomputable section

namespace Skein.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] {U : Type*} [TopologicalSpace U] {ι : U → Sbar}

omit [TopologicalSpace Sbar] in
/-- The value of a horocycle character on a monomial. -/
theorem horocycleCharacter_single {k : Type*} [CommRing k]
    {χ : AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ) →+* (DecoratedSpace ι → ℂ)} {ε : k → ℂ}
    (hχ : ∀ c x, χ (AddMonoidAlgebra.single 0 c) x = ε c)
    (hχv : ∀ (v : ↥(range ι)ᶜ) x, χ (AddMonoidAlgebra.single (Finsupp.single v 1) 1) x =
      ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ))
    (m : ↥(range ι)ᶜ →₀ ℤ) (c : k) (x : DecoratedSpace ι) :
    χ (AddMonoidAlgebra.single m c) x =
      ε c * m.prod fun v z => ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) ^ z := by
  let h : ↥(range ι)ᶜ → ℂ := fun v => ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ)
  have hne : ∀ v, h v ≠ 0 := fun v =>
    Complex.ofReal_ne_zero.2 (x.horocycleLength ⟨v.1, v.2⟩).2.ne'
  let f : (↥(range ι)ᶜ →₀ ℤ) → ℂ := fun m => χ (AddMonoidAlgebra.single m 1) x
  have hf : ∀ a b, f (a + b) = f a * f b := fun a b => by
    show χ _ x = χ _ x * χ _ x
    rw [← Pi.mul_apply, ← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]
  have hf0 : f 0 = 1 := by
    show χ _ x = 1
    rw [← AddMonoidAlgebra.one_def, map_one, Pi.one_apply]
  have hfs : ∀ v (z : ℤ), f (Finsupp.single v z) = h v ^ z := fun v z => by
    induction z using Int.induction_on with
    | zero => simpa using hf0
    | succ n hn =>
      rw [Finsupp.single_add, hf, hn, zpow_add₀ (hne v), zpow_one,
        show f (Finsupp.single v 1) = h v from hχv v x]
    | pred n hn =>
      have e := hf (Finsupp.single v (-(n : ℤ) - 1)) (Finsupp.single v 1)
      rw [← Finsupp.single_add, sub_add_cancel, hn,
        show f (Finsupp.single v 1) = h v from hχv v x] at e
      rw [zpow_sub₀ (hne v), zpow_one, eq_div_iff (hne v)]
      exact e.symm
  have hfm : f m = m.prod fun v z => h v ^ z := by
    induction m using Finsupp.induction with
    | zero => simpa using hf0
    | single_add v z m hv hz hm =>
      rw [hf, hfs, hm, Finsupp.prod_add_index' (fun v => zpow_zero _)
        (fun v a b => zpow_add₀ (hne v) a b), Finsupp.prod_single_index (zpow_zero _)]
  rw [show AddMonoidAlgebra.single m c =
    AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single m 1 by simp, map_mul, Pi.mul_apply, hχ]
  exact congrArg (ε c * ·) hfm

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
  {o : Manifold.Orientation (𝓡 2) Sbar}

/-- **Injectivity from spanning and independence.**  A semilinear map to functions with the values
of reduced links is injective when these links span and their values times horocycle monomials
are independent over `ℂ`. -/
theorem injective_of_span_reduced {k : Type*} [CommRing k] (ε : k →+* ℂ)
    (hε : Function.Injective ε) {s : (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ))ˣ}
    {u : ↥(range ι)ᶜ → (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ))ˣ}
    (hu : ∀ v, (u v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1)
    (hspan : Submodule.span (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ))
      (Span.reducedSet ι o _ s u) = ⊤)
    (hind : ∀ (N : ℕ) (L : Fin N → Link (range ι)ᶜ) (p q : Fin N → ℕ)
      (c : ∀ i, Fin (p i) → ℝ × ℝ → Sbar × ℝ) (a : ∀ i, Fin (q i) → ℝ × ℝ → Sbar × ℝ)
      (α : Fin N → (↥(range ι)ᶜ →₀ ℤ)),
      (∀ i, (L i).IsCrossingless (c i) (a i)) → (∀ i, IsEssentialParam (L i) (c i) (a i)) →
      (∀ i, Span.HasSimpleEnds (a i)) →
      Function.Injective (fun i => (LinkClass.mk (L i), α i)) → ∀ z : Fin N → ℂ,
      (∀ x : DecoratedSpace ι,
        ∑ i, z i * ((α i).prod fun v e => ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) ^ e) *
          classicalValue x (c i) (a i) = 0) → z = 0)
    (Φ : SkeinModule o (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) s u →+ DecoratedSpace ι → ℂ)
    (hz : ∀ (z : k) b x, Φ ((AddMonoidAlgebra.single 0 z :
      AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) • b) x = ε z * Φ b x)
    (hv : ∀ (v : ↥(range ι)ᶜ) b x, Φ ((u v).val • b) x =
      ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * Φ b x)
    (hval : ∀ (L : Link (range ι)ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
      (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a → IsEssentialParam L c a →
        ∀ x, Φ (SkeinModule.mk o _ s u L) x = classicalValue x c a) :
    Function.Injective Φ := by
  classical
  obtain ⟨χ, hχ, hχv⟩ := exists_ringHom_horocycle ι ε
  have hΦ := map_smul_of_smul hχ hχv Φ hz fun v b x => by rw [← hu, hv]
  refine (injective_iff_map_eq_zero Φ).2 fun b hb => ?_
  have hmem : b ∈ Submodule.span (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ))
      (id '' Span.reducedSet ι o _ s u) := by
    rw [image_id, hspan]
    exact Submodule.mem_top
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1 hmem
  rw [Finsupp.mem_supported] at hl
  choose L p q c a hc he ha heq using fun y : l.support => hl y.2
  let T := (y : l.support) × ((l y.1).coeff.support : Finset (↥(range ι)ᶜ →₀ ℤ))
  let e : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  have hinj : Function.Injective fun i : Fin (Fintype.card T) =>
      (LinkClass.mk (L (e i).1), (e i).2.1) := by
    intro i j hij
    simp only [Prod.mk.injEq] at hij
    refine e.injective ?_
    have h1 : (e i).1 = (e j).1 := Subtype.ext <| by
      rw [heq (e i).1, heq (e j).1]
      exact congrArg (fun K => Submodule.Quotient.mk (Finsupp.single K 1)) hij.1
    revert h1 hij
    generalize e i = t
    generalize e j = t'
    obtain ⟨y, m, hm⟩ := t
    obtain ⟨y', m', hm'⟩ := t'
    rintro ⟨-, h2⟩ h1
    dsimp only at h1 h2
    subst h1 h2
    rfl
  have h0 := hind (Fintype.card T) (fun i => L (e i).1) (fun i => p (e i).1) (fun i => q (e i).1)
    (fun i => c (e i).1) (fun i => a (e i).1) (fun i => (e i).2.1) (fun i => hc _) (fun i => he _)
    (fun i => ha _) hinj (fun i => ε ((l (e i).1.1).coeff (e i).2.1)) fun x => by
    have hx := congr_fun hb x
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.sum_apply, Pi.zero_apply,
      ← Finset.sum_coe_sort] at hx
    rw [← hx, e.sum_comp fun t : T => ε ((l t.1.1).coeff t.2.1) *
      (t.2.1.prod fun v z => ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) ^ z) *
        classicalValue x (c t.1) (a t.1), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [id_eq, hΦ, Pi.mul_apply]
    rw [show Φ y.1 x = classicalValue x (c y) (a y) from by
      rw [heq y]; exact hval _ _ _ _ _ (hc y) (he y) x]
    conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single (l y.1)]
    rw [Finsupp.sum, map_sum, Finset.sum_apply, Finset.sum_mul]
    refine Eq.trans ?_ (Finset.sum_coe_sort _ _)
    exact Finset.sum_congr rfl fun m _ => by rw [horocycleCharacter_single hχ hχv]
  suffices hl0 : l = 0 by simp [hl0]
  ext y m
  by_contra hne
  have hy : y ∈ l.support := Finsupp.mem_support_iff.2 fun h => hne (by simp [h])
  have hm : m ∈ (l y).coeff.support := Finsupp.mem_support_iff.2 (by simpa using hne)
  have h1 := congr_fun h0 (e.symm ⟨⟨y, hy⟩, ⟨m, hm⟩⟩)
  rw [Pi.zero_apply] at h1
  rw [Equiv.apply_symm_apply, map_eq_zero_iff ε hε] at h1
  exact hne (by simpa using h1)

/-- **The Roger–Yang map with integral coefficients.**  Given values of links, spanning by reduced
links, commutation of stacks and independence of the values, a product with the stacking law is
commutative, the map exists with the values of all crossingless links, and every map with the
values of reduced multicurves is injective. -/
theorem exists_integralMap_injective {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n)
    {u : ↥(range ι)ᶜ → (AddMonoidAlgebra ℤ (↥(range ι)ᶜ →₀ ℤ))ˣ}
    (hu : ∀ v, (u v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1)
    (hW : ∀ x : DecoratedSpace ι, ∃ W : Link (range ι)ᶜ → ℂ,
      (∀ L L', L.IsotopicB L' → W L = W L') ∧
      (∀ Lp LA LB, IsCrossingTriple o Lp LA LB → W Lp = W LA + W LB) ∧
      (∀ (v : ↥(range ι)ᶜ) Lp Ll Lr, IsPunctureTriple o v.1 Lp Ll Lr →
        ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * W Lp = W Ll + W Lr) ∧
      (∀ L L', IsTrivialLoopUnion o L L' → W L' = -2 * W L) ∧
      (∀ (v : ↥(range ι)ᶜ) L L', IsPunctureLoopUnion o v.1 L L' → W L' = 2 * W L) ∧
      (∀ α β, W (α.stack β) = W α * W β) ∧ W (Link.empty _) = 1 ∧
      ∀ (L : Link (range ι)ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
        (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a → W L = classicalValue x c a)
    (hspan : Submodule.span (AddMonoidAlgebra ℤ (↥(range ι)ᶜ →₀ ℤ))
      (Span.reducedSet ι o _ 1 u) = ⊤)
    (hcomm : ∀ α β : Link (range ι)ᶜ, SkeinModule.mk o (AddMonoidAlgebra ℤ (↥(range ι)ᶜ →₀ ℤ)) 1 u
      (α.stack β) = SkeinModule.mk o _ 1 u (β.stack α))
    (hind : ∀ (N : ℕ) (L : Fin N → Link (range ι)ᶜ) (p q : Fin N → ℕ)
      (c : ∀ i, Fin (p i) → ℝ × ℝ → Sbar × ℝ) (a : ∀ i, Fin (q i) → ℝ × ℝ → Sbar × ℝ)
      (α : Fin N → (↥(range ι)ᶜ →₀ ℤ)),
      (∀ i, (L i).IsCrossingless (c i) (a i)) → (∀ i, IsEssentialParam (L i) (c i) (a i)) →
      (∀ i, Span.HasSimpleEnds (a i)) →
      Function.Injective (fun i => (LinkClass.mk (L i), α i)) → ∀ z : Fin N → ℂ,
      (∀ x : DecoratedSpace ι,
        ∑ i, z i * ((α i).prod fun v e => ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) ^ e) *
          classicalValue x (c i) (a i) = 0) → z = 0) :
    let R := AddMonoidAlgebra ℤ (↥(range ι)ᶜ →₀ ℤ)
    let A := SkeinModule o R 1 u
    ∀ mul : A →ₗ[R] A →ₗ[R] A,
      (∀ α β : Link (range ι)ᶜ, mul (SkeinModule.mk o R 1 u α) (SkeinModule.mk o R 1 u β) =
        SkeinModule.mk o R 1 u (α.stack β)) →
      (∀ b b', mul b b' = mul b' b) ∧
    let P : (A →+ DecoratedSpace ι → ℂ) → Prop := fun Φ =>
      (∀ (v : ↥(range ι)ᶜ) (b : A) x,
        Φ ((u v).val • b) x = ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * Φ b x) ∧
      (∀ b b', Φ (mul b b') = Φ b * Φ b') ∧
      Φ (SkeinModule.mk o R 1 u (Link.empty _)) = 1 ∧
      (∀ b, DecoratedSpace.IsSmooth (Φ b)) ∧
      ∀ (L : Link (range ι)ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
        (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a → IsEssentialParam L c a →
        ∀ x, Φ (SkeinModule.mk o R 1 u L) x = classicalValue x c a
    (∃ Φ, P Φ ∧ ∀ (L : Link (range ι)ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
        (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a →
        ∀ x, Φ (SkeinModule.mk o R 1 u L) x = classicalValue x c a) ∧
      ∀ Φ, P Φ → Function.Injective Φ := by
  intro R A mul hmul
  refine ⟨?_, ⟨?_, fun Φ ⟨hv, _, _, _, hval⟩ => ?_⟩⟩
  · have h : mul = mul.flip := by
      refine LinearMap.ext_on span_range_mk ?_
      rintro _ ⟨α, rfl⟩
      refine LinearMap.ext_on span_range_mk ?_
      rintro _ ⟨β, rfl⟩
      rw [LinearMap.flip_apply, hmul, hmul, hcomm]
    exact fun b b' => LinearMap.congr_fun₂ h b b'
  · have hspan' : Submodule.span R (SkeinModule.mk o R 1 u '' {L | ∃ (p q : ℕ)
        (c : Fin p → ℝ × ℝ → Sbar × ℝ) (a : Fin q → ℝ × ℝ → Sbar × ℝ),
        L.IsCrossingless c a ∧ IsEssentialParam L c a}) = ⊤ := by
      rw [eq_top_iff, ← hspan]
      refine Submodule.span_mono ?_
      rintro _ ⟨L, p, q, c, a, h, he, -, rfl⟩
      exact mem_image_of_mem _ ⟨p, q, c, a, h, he⟩
    obtain ⟨Φ, -, hv, hm, h1, hsm, hval, -⟩ := exists_classicalMap (o := o) hS (Int.castRingHom ℂ)
      (c₀ := 1) (s := 1) (by simp [AddMonoidAlgebra.one_def]) (by simp) hu hW hspan'
    exact ⟨Φ, ⟨hv, hm mul hmul, h1, hsm, fun L p q c a h _ x => hval L p q c a h x⟩, hval⟩
  · refine injective_of_span_reduced (Int.castRingHom ℂ) Int.cast_injective hu hspan hind Φ
      (fun z b x => ?_) hv hval
    have e : (AddMonoidAlgebra.single 0 z : R) = (z : R) := by
      simp [R, AddMonoidAlgebra.intCast_def]
    rw [e, Int.cast_smul_eq_zsmul, map_zsmul, Pi.smul_apply, zsmul_eq_mul, eq_intCast]

end Skein.RogerYang
