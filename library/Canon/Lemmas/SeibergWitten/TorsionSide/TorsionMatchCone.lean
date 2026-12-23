import Canon.Lemmas.SeibergWitten.TorsionSide.BraidSkein
import Canon.Lemmas.SeibergWitten.TorsionSide.MilnorAssembly
import Canon.Lemmas.GroupRing.ConeSeries.SignSeparation

/-!
# The torsion and the series of a manifold compared on an open cone

For first Betti number at least two the monopole series of a closed manifold, summed over the
torsion of the first homology, is compared with the Milnor torsion one class at a time: in
`T = t^{1/2}` the two images along a class of an open cone agree after multiplication by a
non-zero series, up to a sign and a power of `T` which may depend on the class.  The power is
even, and it is linear in the class on a smaller cone, where both series have a single least
term.  So the two series agree up to one sign and one translation.

* `GroupRing.exists_eq_translate_of_forall_mapSeries`: series with images which agree up to signs
  and translations along every level of an open cone.
* `GroupRing.exists_eq_translate_of_forall_mul_doubledSeries`: the same read in `T`.
* `SeibergWitten.TorsionSide.exists_symmetric_milnorTorsion_of_cone`: the sums of the invariants
  are the coefficients of the symmetric Milnor torsion.
-/

open GroupRing AddMonoidAlgebra

namespace GroupRing

variable {L : Type*} [AddCommGroup L]

/-- If the image of `f` is a signed translate of that of `m` along a level at which each of
them has a single least term, the translation is the difference of the levels of these terms. -/
theorem eq_sub_of_mapSeries_eq_translate {φ : L →+ ℤ} {f m : L → ℤ} {a b : L}
    (ha : f a ≠ 0) (ha' : ∀ c, f c ≠ 0 → c ≠ a → φ a < φ c)
    (hb : m b ≠ 0) (hb' : ∀ c, m c ≠ 0 → c ≠ b → φ b < φ c) {k : ℤ} {σ : ℤˣ}
    (h : ∀ n, mapSeries φ f n = σ * mapSeries φ m (n - k)) : k = φ (a - b) := by
  have key : ∀ {u : L → ℤ} {c : L}, u c ≠ 0 → (∀ d, u d ≠ 0 → d ≠ c → φ c < φ d) →
      mapSeries φ u (φ c) ≠ 0 ∧ ∀ n, mapSeries φ u n ≠ 0 → φ c ≤ n := fun {u c} hc hc' => by
    refine ⟨?_, fun n hn => ?_⟩
    · rwa [mapSeries_eq_apply fun d hd hdc => ?_]
      by_contra hne
      exact (hc' d hd hne).ne hdc.symm
    · obtain ⟨d, hd, rfl⟩ := exists_of_mapSeries_ne_zero hn
      rcases eq_or_ne d c with rfl | hne
      · exact le_rfl
      · exact (hc' d hd hne).le
  obtain ⟨hfa, hfmin⟩ := key ha ha'
  obtain ⟨hmb, hmmin⟩ := key hb hb'
  have h1 : φ b ≤ φ a - k := hmmin _ (right_ne_zero_of_mul (h (φ a) ▸ hfa))
  have h2 : φ a ≤ φ b + k := hfmin _ (by
    rw [h, add_sub_cancel_right]
    exact mul_ne_zero σ.ne_zero hmb)
  rw [map_sub]
  omega

variable [Module.Free ℤ L] [Module.Finite ℤ L]

/-- **Series with images which agree up to signs and translations along every level of an open
cone** agree up to one sign and one translation. -/
theorem exists_eq_translate_of_forall_mapSeries {U : Set (L →+ ℤ)} {f m : L → ℤ}
    (hU : IsOpenCone U) (hne : U.Nonempty) (hf : ∀ φ ∈ U, IsFiniteBelow φ f)
    (hm : ∀ φ ∈ U, IsFiniteBelow φ m)
    (h : ∀ φ ∈ U, ∃ (k : ℤ) (σ : ℤˣ), ∀ n, mapSeries φ f n = σ * mapSeries φ m (n - k)) :
    ∃ (ε : ℤˣ) (g : L), ∀ c, f c = ε * m (c - g) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · refine ⟨1, 0, fun c => ?_⟩
    rw [eq_zero_of_forall_mapSeries_eq_zero hU hne hf fun φ hφ => ?_]
    · simp
    obtain ⟨k, σ, hk⟩ := h φ hφ
    funext n
    simp [hk, mapSeries_zero]
  rcases eq_or_ne f 0 with rfl | hf0
  · refine absurd (eq_zero_of_forall_mapSeries_eq_zero hU hne hm fun φ hφ => ?_) hm0
    obtain ⟨k, σ, hk⟩ := h φ hφ
    funext n
    have hn := hk (n + k)
    rw [mapSeries_zero, add_sub_cancel_right, Pi.zero_apply, eq_comm, mul_eq_zero] at hn
    exact hn.resolve_left σ.ne_zero
  -- a smaller cone on which both series have a fixed least term
  obtain ⟨φ₀, hφ₀⟩ := hne
  obtain ⟨b₀, hb₀⟩ := Function.ne_iff.1 hm0
  obtain ⟨φ₁, hφ₁, b, hb, hb'⟩ := exists_unique_least_term hU hm hφ₀ hb₀
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.1 hf0
  have hV₁ := hU.setOf_least_term hm b
  obtain ⟨φ₂, hφ₂, a, ha, ha'⟩ :=
    exists_unique_least_term hV₁ (fun φ hφ => hf φ hφ.1) (φ₀ := φ₁) ⟨hφ₁, hb'⟩ ha₀
  set m' := seriesAction (single (a - b) (1 : ℤ)) m
  have hm'c : ∀ c, m' c = m (c - (a - b)) := fun c =>
    (seriesAction_single _ _ _ _).trans (one_mul _)
  suffices hfm : f = m' ∨ f = -m' by
    rcases hfm with hfm | hfm
    · exact ⟨1, a - b, fun c => by simp [hfm, hm'c]⟩
    · exact ⟨-1, a - b, fun c => by simp [hfm, hm'c]⟩
  refine eq_or_eq_neg_of_forall_mapSeries (hV₁.setOf_least_term (fun φ hφ => hf φ hφ.1) a)
    ⟨φ₂, hφ₂, ha'⟩ (fun φ hφ => hf φ hφ.1.1) (fun φ hφ => (hm φ hφ.1.1).seriesAction _)
    fun φ hφ => ?_
  obtain ⟨⟨hφU, hφb⟩, hφa⟩ := hφ
  obtain ⟨k, σ, hk⟩ := h φ hφU
  obtain rfl := eq_sub_of_mapSeries_eq_translate ha hφa hb hφb hk
  have hpush : ∀ n, mapSeries φ m' n = mapSeries φ m (n - φ (a - b)) := fun n => by
    rw [mapSeries_seriesAction (π := φ) (ψ := AddMonoidHom.id ℤ) (by simpa using hm φ hφU),
      mapDomain_single, seriesAction_single, one_mul]
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact Or.inl (funext fun n => by simp [hk, hpush])
  · exact Or.inr (funext fun n => by simp [hk, hpush])

/-- A signed power of `T` carrying one series in `t` to another is one of `t`. -/
theorem exists_eq_translate_of_doubledSeries_eq {f m : ℤ → ℤ}
    (hf : IsFiniteBelow (AddMonoidHom.id ℤ) f) (hm : IsFiniteBelow (AddMonoidHom.id ℤ) m) {k : ℤ}
    {σ : ℤˣ} (h : doubledSeries f = HahnSeries.single k (σ : ℤ) * doubledSeries m) :
    ∃ (j : ℤ) (τ : ℤˣ), ∀ n, f n = τ * m (n - j) := by
  have hc : ∀ N, (if Even N then f (N / 2) else 0) =
      (σ : ℤ) * if Even (N - k) then m ((N - k) / 2) else 0 := fun N => by
    rw [← coeff_doubledSeries hf, ← coeff_doubledSeries hm, h, HahnSeries.coeff_single_mul]
  rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
  · refine ⟨j, σ, fun n => ?_⟩
    have := hc (2 * n)
    rwa [if_pos (even_two_mul n), ← mul_sub, if_pos (even_two_mul _),
      Int.mul_ediv_cancel_left _ two_ne_zero, Int.mul_ediv_cancel_left _ two_ne_zero] at this
  · refine ⟨0, 1, fun n => ?_⟩
    have h1 := hc (2 * n)
    rw [if_pos (even_two_mul n), if_neg (by grind), mul_zero,
      Int.mul_ediv_cancel_left _ two_ne_zero] at h1
    have h2 := hc (2 * n + (2 * j + 1))
    rw [add_sub_cancel_right, if_neg (by grind), if_pos (even_two_mul n),
      Int.mul_ediv_cancel_left _ two_ne_zero, eq_comm, mul_eq_zero] at h2
    simp [h1, h2.resolve_left σ.ne_zero]

/-- **Comparison in `T = t^{1/2}`**: if along every level of an open cone the image of `f` times
a non-zero series is a signed power of `T` times that of `m`, then `f` is a signed translate of
`m`. -/
theorem exists_eq_translate_of_forall_mul_doubledSeries {U : Set (L →+ ℤ)} {f m : L → ℤ}
    (hU : IsOpenCone U) (hne : U.Nonempty) (hf : ∀ φ ∈ U, IsFiniteBelow φ f)
    (hm : ∀ φ ∈ U, IsFiniteBelow φ m)
    (h : ∀ φ ∈ U, ∃ P : LaurentSeries ℤ, P ≠ 0 ∧ ∃ (k : ℤ) (σ : ℤˣ),
      P * doubledSeries (mapSeries φ f) =
        HahnSeries.single k (σ : ℤ) * (P * doubledSeries (mapSeries φ m))) :
    ∃ (ε : ℤˣ) (g : L), ∀ c, f c = ε * m (c - g) := by
  refine exists_eq_translate_of_forall_mapSeries hU hne hf hm fun φ hφ => ?_
  obtain ⟨P, hP, k, σ, hk⟩ := h φ hφ
  exact exists_eq_translate_of_doubledSeries_eq
    (IsFiniteBelow.mapSeries (π := φ) (ψ := AddMonoidHom.id ℤ) (hf φ hφ))
    (IsFiniteBelow.mapSeries (π := φ) (ψ := AddMonoidHom.id ℤ) (hm φ hφ))
    (mul_left_cancel₀ hP (hk.trans (mul_left_comm _ _ _)))

end GroupRing

namespace SeibergWitten.TorsionSide

universe u

open scoped Manifold ContDiff algebraMap
open AlgebraicTopology

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
  [Topology.CWComplex (Set.univ : Set M)] [Topology.CWComplex.Finite (Set.univ : Set M)]
  [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- **The symmetric Milnor torsion from the classes of an open cone.**  If along every class of
an open cone the sums of a conjugation-invariant function over the classes of `c₁(det S) / 2`,
read in `T = t^{1/2}`, are up to a unit those of an integral Milnor torsion inverted, after
multiplication by a non-zero series, then the sums are up to one sign the coefficients of the
symmetric Milnor torsion. -/
theorem exists_symmetric_milnorTorsion_of_cone
    (SW : SmoothEulerStructure (𝓡∂ 3) M → ℤ) (hconj : ∀ S, SW S.conj = SW S)
    {y : MonoidAlgebra ℤ (Multiplicative ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))))}
    (hy : Topology.CWComplex.IsMilnorTorsion (X := M) (y : FractionRing _))
    {U : Set (((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) →+ ℤ)}
    (hU : IsOpenCone U) (hne : U.Nonempty)
    (hfin : ∀ φ ∈ U, IsFiniteBelow φ fun c =>
      ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M) (_ : IsHalfChernClass o S c), SW S)
    (h : ∀ φ ∈ U, ∃ P : LaurentSeries ℤ, P ≠ 0 ∧ ∃ (k : ℤ) (σ : ℤˣ),
      P * doubledSeries (mapSeries φ fun c =>
          ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M) (_ : IsHalfChernClass o S c), SW S) =
        HahnSeries.single k (σ : ℤ) *
          (P * doubledSeries (mapSeries φ fun c => y.coeff (Multiplicative.ofAdd (-c))))) :
    ∃ m : MonoidAlgebra ℤ (Multiplicative ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))),
      ({m' | Topology.CWComplex.IsMilnorTorsion (X := M) (m' : FractionRing _) ∧
        MonoidAlgebra.mapDomain (fun h => h⁻¹) m' = m'} : Set (MonoidAlgebra ℤ _)) = {m, -m} ∧
      ∃ ε : ℤˣ, ∀ c, ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M)
          (_ : IsHalfChernClass o S c), SW S =
        ε * m.coeff (Multiplicative.ofAdd c) := by
  have hfg : @Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) _ _ (AddCommGroup.toIntModule _) := by
    convert Manifold.finite_homology_one_of_compact (𝓡∂ 3) (M := M)
    exact Subsingleton.elim _ _
  have : AddGroup.FG (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) :=
    Module.Finite.iff_addGroup_fg.1 hfg
  have : Module.Finite ℤ ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) :=
    Module.Finite.iff_addGroup_fg.2 inferInstance
  have : Module.Free ℤ ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) :=
    Module.free_of_finite_type_torsion_free'
  obtain ⟨ε, g, hg⟩ := exists_eq_translate_of_forall_mul_doubledSeries hU hne hfin
    (m := fun c => y.coeff (Multiplicative.ofAdd (-c))) (fun φ _ => isFiniteBelow_of_finite
      ((y.coeff.support.finite_toSet.preimage (f := fun c => Multiplicative.ofAdd (-c))
        fun _ _ _ _ hcd => neg_injective (Multiplicative.ofAdd.injective hcd)).subset fun _ hc =>
          Finsupp.mem_support_iff.2 hc)) h
  refine exists_symmetric_milnorTorsion_of_sums SW hconj ε hy (g := Multiplicative.ofAdd g)
    fun c => ?_
  rw [hg c, neg_sub, sub_eq_add_neg, ofAdd_add, ofAdd_neg]

end SeibergWitten.TorsionSide
