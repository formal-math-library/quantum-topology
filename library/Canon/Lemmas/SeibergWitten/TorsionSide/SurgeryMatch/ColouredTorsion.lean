/-
Lemmas only: the torsion of a link exterior along a class from a closed braid of the link.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.SurgeryMatch.LinkTorsion

/-!
# The torsion of a link exterior from a closed braid of the link

Let a link of the three-sphere be isotopic, with numbered components, to the closed braid of a
word and let a class be `a i` on the meridians, with the value `1` at the component of a slot `q`.
Then the torsion along the class of the coverings of the exterior is, times `t - 1` and up to a
signed power of `t`, the principal cofactor at `q` of the free differentials of the Artin
relators, the generator of a slot carrying the value of its component.

## Main results

* `Knot.Tube.exists_isModelTorsion_eq_cofactor`: the torsion.
-/

open scoped Manifold ContDiff Topology LaurentPolynomial
open CategoryTheory Set Metric GroupRing MulAction Topology.RelCWComplex SingularHomology
open LaurentPolynomial (T)

noncomputable section

namespace Knot.Tube

open SeibergWitten.TorsionSide

/-- **The torsion along a class from a closed braid of the link.**  The torsion along the class
of every covering with commutative group of the exterior, if there is one value for all of them,
is the cofactor of the Fox matrix over `t - 1`, up to a signed power of `t`. -/
theorem exists_isModelTorsion_eq_cofactor {m n : ℕ} [NeZero m]
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (N : Tube L)
    (hN : N.PreservesOrientation (Manifold.sphereOrientation 3))
    {w : List (Fin (n - 1) × Bool)} (hw : w ≠ []) {f : Fin m → Fin n}
    {C : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hC : Braid.IsClosedBraidFrom w f C)
    (hiso : L.IsotopicB C.toSphere) (a : Fin m → ℤ) {lab : Fin n → Fin m}
    (hlab : ∀ k, (Braid.strandPerm w).SameCycle (f (lab k)) k) (q : Fin n) (hq : a (lab q) = 1)
    {K : Type} [Field K] (θ : ℤ[T;T⁻¹] →+* K) (hθ : Function.Injective θ) {τL : K}
    (hτL : ∀ {F G : Type} [TopologicalSpace F] [CommGroup G] [MulAction G F]
      [ContinuousConstSMul G F] {p : F → ↥N.exterior} (_ : IsQuotientCoveringMap p G)
      (ψ : G →* Multiplicative ℤ),
      (∀ i (Λ : C(ℝ, F)) (g : G),
        (∀ x, p (Λ x) = N.exteriorMeridian i (Circle.exp (2 * Real.pi * x))) →
        Λ 1 = g • Λ 0 → ψ g = Multiplicative.ofAdd (a i)) →
      IsModelTorsion F (θ.comp (Alexander.groupRingHom ψ)) τL) :
    ∃ (ε : ℤˣ) (k : ℤ), τL * (θ (T 1) - 1) = ((ε : ℤ) : K) * θ (T k) *
      θ ((Alexander.multiMatrix (Braid.artinRelator w)
        (FreeGroup.lift fun s => Multiplicative.ofAdd (a (lab s)))).adjugate q q) := by
  obtain ⟨_, E, _, _, p, hp⟩ := N.exists_isMaximalAbelianCovering_exterior
  have hpq := hp.1.toMultiplicative
  have := hpq.toContinuousConstSMul
  have := hp.2.1
  obtain ⟨κ, hκ, -⟩ := N.existsUnique_hom_meridianH1 a
  let ψ : Multiplicative (integralH1 ↥N.exterior) →* Multiplicative ℤ :=
    AddMonoidHom.toMultiplicative κ
  have hψ : ∀ i (Λ : C(ℝ, E)) (g : Multiplicative (integralH1 ↥N.exterior)),
      (∀ x, p (Λ x) = N.exteriorMeridian i (Circle.exp (2 * Real.pi * x))) →
      Λ 1 = g • Λ 0 → ψ g = Multiplicative.ofAdd (a i) := fun i Λ g hΛ hg => by
    rw [← hκ i]
    exact congrArg (fun c => Multiplicative.ofAdd (κ c))
      (hp.eq_class_of_lift (N.exteriorMeridian i) hΛ hg)
  obtain ⟨NC, hNC, -⟩ :=
    Tube.exists_preservesOrientation_sphereLinkingNumber_eq C.toSphere fun _ => 0
  obtain ⟨Φ, -, himage, hmer⟩ := N.exists_diffeomorph_of_isotopicB NC hN hNC hiso
  let h : ↥N.exterior ≃ₜ ↥NC.exterior :=
    (Φ.toHomeomorph.image N.exterior).trans (Homeomorph.setCongr himage)
  have hh : ∀ i z, h (N.exteriorMeridian i z) = NC.exteriorMeridian i z := fun i z =>
    Subtype.ext (hmer i _ (Circle.norm_coe z).le)
  obtain ⟨u, hu⟩ := Alexander.exists_isModelTorsion_exterior_of_colours hw hC NC hpq h ψ a hlab q hq
    (fun i => by
      obtain ⟨Λ, hΛ, hΛ1⟩ := hp.exists_lift_circle (N.exteriorMeridian i)
      obtain ⟨x, γ, c, hc, hm⟩ := NC.exists_meridian_translation_of_circle hNC h hpq.continuous
        (i := i) Λ (Multiplicative.ofAdd (integralH1.map (N.exteriorMeridian i)
          integralH1.circleGenerator)) (fun x => by
          rw [hΛ x, hh]
          show NC i (0, (Circle.exp (2 * Real.pi * x) : ℂ)) = _
          rw [Circle.coe_exp]
          push_cast
          rfl) hΛ1
      exact ⟨x, _, γ, c, hc, hm, congrArg Multiplicative.ofAdd (hκ i)⟩) θ hθ
  obtain ⟨v, hv⟩ := (hτL hpq ψ hψ).exists_unit_eq _ θ hu
  obtain ⟨ε, k, hk⟩ := exists_eq_sign_mul_T θ (v * u)
  refine ⟨ε, k, ?_⟩
  have hT1 : θ (T 1) - 1 ≠ 0 := sub_ne_zero.2 (by
    rw [← map_one θ, hθ.ne_iff, ← LaurentPolynomial.T_zero]
    exact LaurentPolynomial.T_injective.ne one_ne_zero)
  rw [hv, mul_assoc, div_mul_cancel₀ _ hT1, ← mul_assoc, ← map_mul, ← Units.val_mul, hk]

end Knot.Tube
