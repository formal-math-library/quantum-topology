import Canon.Lemmas.LanglandsSpectral.HK.Torsor.DiscDescent

/-!
# Functions on discs over a domain and over its fractions

Let a tuple of points of a curve be defined over a domain `D`.  The functions on its disc over `D`
are those over a field of fractions, up to powers of the ideal of the points and up to denominators
in `D`.  So a function on the punctured disc that is invertible over the fractions is invertible
after a localisation of `D`.

## Main results

* `MainEquivalence.discHom_mem_pow_iff`: orders of vanishing over larger parameters.
* `MainEquivalence.exists_isUnit_puncturedHom`: invertible functions on the punctured disc.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open LanglandsSpectral
open scoped TensorProduct

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {D : Type u} [CommRing D] [Algebra k D]
  {x : I → ((Spec (.of D)).asOver (Spec (.of k)) ⟶ X)}

omit [IsAlgClosed k] in
/-- The ideal of the points lies in all maximal ideals of the functions on the disc. -/
theorem discKer_le_jacobson (x : I → ((Spec (.of D)).asOver (Spec (.of k)) ⟶ X)) :
    discKer x 0 ≤ Ideal.jacobson ⊥ :=
  have := isAdicComplete_discKer x
  IsAdicComplete.le_jacobson_bot _

section Injective

variable {A : Type u} [CommRing A] [Algebra k A]
  {y : I → ((Spec (.of A)).asOver (Spec (.of k)) ⟶ X)} {g : D →ₐ[k] A}
  (hy : ∀ j, y j = algHomEquivSpec g ≫ x j) (hg : Function.Injective g)

include hg

/-- The order of vanishing of a function on the disc can be seen over larger parameters. -/
theorem discHom_mem_pow_iff (e : ℕ) (s : discRing x) :
    discHom hy s ∈ discKer y 0 ^ e ↔ s ∈ discKer x 0 ^ e := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨θ, hθ, hθe⟩ := exists_quotient_change_discHom hy e
    let _ := g.toRingHom.toAlgebra
    have := (isBandIdeal_discKer x).projective_quotient e
    have h1 : (1 : A) ⊗ₜ[D] Ideal.Quotient.mk (discKer x 0 ^ e) s = 0 := hθ.1 <| by
      rw [hθe, map_one, one_mul, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.2 h
    have h2 := Module.Flat.rTensor_preserves_injective_linearMap (M := discRing x ⧸ discKer x 0 ^ e)
      (Algebra.linearMap D A) hg
    refine Ideal.Quotient.eq_zero_iff_mem.1 ((TensorProduct.lid D _).symm.injective (h2 ?_))
    rw [map_zero, map_zero, TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul,
      Algebra.linearMap_apply, map_one, h1]
  · rw [← map_discKer_discHom hy, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ h

end Injective

section Fractions

variable {K : Type u} [CommRing K] [Algebra k K]
  {y : I → ((Spec (.of K)).asOver (Spec (.of k)) ⟶ X)} {g : D →ₐ[k] K} [IsDomain D]
  (hy : ∀ j, y j = algHomEquivSpec g ≫ x j) (hg : Function.Injective g)
  (hK : ∀ a : K, ∃ h : D, h ≠ 0 ∧ g h * a ∈ g.range)

include hK

/-- Functions on the disc over the fractions have denominators, up to powers of the ideal. -/
theorem exists_mul_sub_discHom_mem (e : ℕ) (t : discRing y) : ∃ h : D, h ≠ 0 ∧ ∃ s : discRing x,
    discHom hy (algebraMap D _ h) * t - discHom hy s ∈ discKer y 0 ^ e := by
  obtain ⟨θ, hθ, hθe⟩ := exists_quotient_change_discHom hy e
  let _ := g.toRingHom.toAlgebra
  obtain ⟨τ, hτ⟩ := hθ.2 (Ideal.Quotient.mk _ t)
  suffices H : ∃ h : D, h ≠ 0 ∧ ∃ s : discRing x,
      Ideal.Quotient.mk (discKer y 0 ^ e) (discHom hy (algebraMap D _ h)) * θ τ =
        Ideal.Quotient.mk _ (discHom hy s) by
    obtain ⟨h, h0, s, hs⟩ := H
    exact ⟨h, h0, s, Ideal.Quotient.eq.1 (by rw [map_mul, ← hτ, hs])⟩
  clear hτ
  induction τ using TensorProduct.induction_on with
  | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
  | tmul a s =>
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨h, h0, d, hd⟩ := hK a
    refine ⟨h, h0, algebraMap D _ d * s, ?_⟩
    rw [hθe, ← map_mul, ← mul_assoc, discHom_algebraMap, ← map_mul, ← hd, map_mul (discHom hy),
      discHom_algebraMap]
    rfl
  | add τ σ h₁ h₂ =>
    obtain ⟨a, ha, s, hs⟩ := h₁
    obtain ⟨b, hb, t, ht⟩ := h₂
    refine ⟨a * b, mul_ne_zero ha hb, algebraMap D _ b * s + algebraMap D _ a * t, ?_⟩
    simp only [map_mul, map_add, ← hs, ← ht]
    ring

include hg

/-- Membership in an ideal over the fractions, with denominators. -/
theorem exists_mul_mem_of_discHom_mem (𝔠 : Ideal (discRing x)) (e : ℕ) {s : discRing x}
    (hs : discHom hy s ∈ 𝔠.map (discHom hy) ⊔ discKer y 0 ^ e) :
    ∃ h : D, h ≠ 0 ∧ algebraMap D _ h * s ∈ 𝔠 ⊔ discKer x 0 ^ e := by
  suffices H : ∀ t ∈ 𝔠.map (discHom hy) ⊔ discKer y 0 ^ e, ∃ h : D, h ≠ 0 ∧ ∃ c ∈ 𝔠,
      discHom hy (algebraMap D _ h) * t - discHom hy c ∈ discKer y 0 ^ e by
    obtain ⟨h, h0, c, hc, hm⟩ := H _ hs
    rw [← map_mul, ← map_sub, discHom_mem_pow_iff hy hg] at hm
    exact ⟨h, h0, Submodule.mem_sup.2 ⟨c, hc, _, hm, by ring⟩⟩
  intro u hu
  obtain ⟨t, ht, j, hj, rfl⟩ := Submodule.mem_sup.1 hu
  clear hu
  suffices H : ∃ h : D, h ≠ 0 ∧ ∃ c ∈ 𝔠,
      discHom hy (algebraMap D _ h) * t - discHom hy c ∈ discKer y 0 ^ e by
    obtain ⟨h, h0, c, hc, hm⟩ := H
    refine ⟨h, h0, c, hc, ?_⟩
    rw [mul_add, add_sub_right_comm]
    exact add_mem hm (Ideal.mul_mem_left _ _ hj)
  induction ht using Submodule.span_induction with
  | mem _ ht =>
    obtain ⟨c, hc, rfl⟩ := ht
    exact ⟨1, one_ne_zero, c, hc, by simp⟩
  | zero => exact ⟨1, one_ne_zero, 0, zero_mem _, by simp⟩
  | add t u _ _ h₁ h₂ =>
    obtain ⟨a, ha, c, hc, hac⟩ := h₁
    obtain ⟨b, hb, d, hd, hbd⟩ := h₂
    refine ⟨a * b, mul_ne_zero ha hb, algebraMap D _ b * c + algebraMap D _ a * d,
      add_mem (Ideal.mul_mem_left _ _ hc) (Ideal.mul_mem_left _ _ hd), ?_⟩
    convert add_mem (Ideal.mul_mem_left _ (discHom hy (algebraMap D _ b)) hac)
      (Ideal.mul_mem_left _ (discHom hy (algebraMap D _ a)) hbd) using 1
    simp only [map_mul, map_add]
    ring
  | smul r t _ h =>
    obtain ⟨a, ha, c, hc, hac⟩ := h
    obtain ⟨b, hb, s, hs⟩ := exists_mul_sub_discHom_mem hy hK e r
    refine ⟨b * a, mul_ne_zero hb ha, s * c, Ideal.mul_mem_left _ _ hc, ?_⟩
    convert add_mem (Ideal.mul_mem_left _ (discHom hy (algebraMap D _ b) * r) hac)
      (Ideal.mul_mem_left _ (discHom hy c) hs) using 1
    simp only [map_mul, smul_eq_mul]
    ring

/-- **Functions on the punctured disc that are invertible over the fractions** are invertible after
a localisation of the parameters. -/
theorem exists_isUnit_puncturedHom {z : puncturedRing x} (hz : IsUnit (puncturedHom hy z)) :
    ∃ h : D, h ≠ 0 ∧ ∀ {A : Type u} [CommRing A] [Algebra k A]
      {w : I → ((Spec (.of A)).asOver (Spec (.of k)) ⟶ X)} {f : D →ₐ[k] A}
      (hw : ∀ j, w j = algHomEquivSpec f ≫ x j), IsUnit (f h) → IsUnit (puncturedHom hw z) := by
  have hx := isBandIdeal_discKer x
  obtain ⟨N, hN⟩ := hx.exists_pow_mul_mem z
  -- the regular multiples of `z` by functions that vanish to order `N`
  let 𝔠 : Ideal (discRing x) := (Submodule.map (LinearMap.toSpanSingleton _ _ z)
    (discKer x 0 ^ N)).comap (Algebra.linearMap (discRing x) (puncturedRing x))
  obtain ⟨v, hv⟩ := hz.exists_right_inv
  obtain ⟨M, hM⟩ := (isBandIdeal_discKer y).exists_pow_mul_mem v
  have hle : discKer y 0 ^ (N + M) ≤ 𝔠.map (discHom hy) := by
    rw [pow_add, ← map_discKer_discHom hy, ← Ideal.map_pow, map_discKer_discHom hy, Ideal.map,
      ← Ideal.span_eq (discKer y 0 ^ M), Ideal.span_mul_span', Ideal.span_le]
    rintro _ ⟨_, ⟨t, ht, rfl⟩, j, hj, rfl⟩
    obtain ⟨c, hc⟩ := hN t ht
    obtain ⟨r, hr⟩ := hM j hj
    have h : discHom hy t * j = r * discHom hy c := (isBandIdeal_discKer y).injective <| by
      rw [map_mul, map_mul, hr, ← puncturedHom_algebraMap, ← puncturedHom_algebraMap, hc, map_mul,
        mul_mul_mul_comm, mul_comm v, hv]
      ring
    change discHom hy t * j ∈ _
    rw [h]
    exact Ideal.mul_mem_left _ _
      (Ideal.mem_map_of_mem _ ⟨t, ht, (Algebra.smul_def t z).trans hc.symm⟩)
  obtain ⟨n, b, hb⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (hx.fg.pow (n := N + M))
  choose h h0 hh using fun i => exists_mul_mem_of_discHom_mem hy hg hK 𝔠 (N + M + 1)
    (s := b i) (Ideal.mem_sup_left (hle ((discHom_mem_pow_iff hy hg _ _).2
      (hb.le (Submodule.subset_span ⟨i, rfl⟩)))))
  refine ⟨∏ i, h i, Finset.prod_ne_zero_iff.2 fun i _ => h0 i, fun {A} _ _ w f hw hf => ?_⟩
  have hc : discKer w 0 ^ (N + M) ≤ 𝔠.map (discHom hw) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot ((isBandIdeal_discKer w).fg.pow)
      (discKer_le_jacobson w) ?_
    rw [smul_eq_mul, ← pow_succ', ← map_discKer_discHom hw, ← Ideal.map_pow, ← Ideal.map_pow,
      ← Ideal.map_sup, ← hb, Ideal.map_le_iff_le_comap]
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_)
    have hi : IsUnit (discHom hw (algebraMap D _ (h i))) := by
      rw [discHom_algebraMap]
      refine IsUnit.map _ (isUnit_of_dvd_unit ?_ hf)
      rw [map_prod]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    change discHom hw (b i) ∈ Ideal.map (discHom hw) _
    rw [← Ideal.unit_mul_mem_iff_mem _ hi, ← map_mul]
    exact Ideal.mem_map_of_mem _ (hh i)
  have htop : (⊤ : Ideal (puncturedRing w)) ≤ Ideal.span {puncturedHom hw z} := by
    rw [← Ideal.top_pow, ← (isBandIdeal_discKer w).map_eq_top, ← Ideal.map_pow]
    refine (Ideal.map_mono hc).trans ?_
    rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    rintro c ⟨t, -, ht⟩
    refine Ideal.mem_span_singleton'.2 ⟨algebraMap _ _ (discHom hw t), ?_⟩
    rw [← puncturedHom_algebraMap, ← puncturedHom_algebraMap, ← map_mul]
    exact congrArg _ ((Algebra.smul_def t z).symm.trans ht)
  exact Ideal.span_singleton_eq_top.1 (top_le_iff.1 htop)

end Fractions

end MainEquivalence
