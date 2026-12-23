import Canon.Lemmas.LanglandsStatement.Whittaker.Shriek
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.RelativeCoordinates
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.OperatorExtension

/-!
# The differential operators of a smooth algebra are noetherian

A module over the operators of an algebra is noetherian as soon as its inverse images to the members
of a finite étale cover are.  So the operators of a smooth algebra over a field of characteristic
zero are a left noetherian ring: near each point there are coordinates.

## Main results

* `SatakeTheory.CoarseFunctor.Spencer.isNoetherian_of_inverseImage`
* `SatakeTheory.CoarseFunctor.Spencer.isNoetherianRing_differentialOperators`
-/

universe u

noncomputable section

open CategoryTheory DerivedGeometry DerivedGeometry.SmoothCrystals
open scoped TensorProduct

namespace SatakeTheory.CoarseFunctor.Spencer

attribute [local instance] functionsModule

section Descent

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n, Module.Projective R (PrincipalParts k R n)]

/-- **A module over the operators is noetherian** if its inverse images to a finite cover are. -/
theorem isNoetherian_of_inverseImage {ι : Type*} [Finite ι] {S : ι → Type u}
    [∀ i, CommRing (S i)] [∀ i, Algebra k (S i)] [∀ i, Algebra R (S i)]
    [∀ i, IsScalarTower k R (S i)]
    (hS : ∀ (M : Type u) [AddCommGroup M] [Module R M] (m : M),
      (∀ i, (1 : S i) ⊗ₜ[R] m = 0) → m = 0) (N : ModuleCat.{u} (differentialOperators k R))
    (hN : ∀ i, IsNoetherian (differentialOperators k (S i)) ((inverseImage k R (S i)).obj N)) :
    IsNoetherian (differentialOperators k R) N := by
  let Φ (J : Submodule (differentialOperators k R) N) (i : ι) :
      Submodule (differentialOperators k (S i)) ((inverseImage k R (S i)).obj N) :=
    Submodule.span _ (toInverseImage (S i) N '' J)
  have hmono : Monotone Φ := fun J J' h i => Submodule.span_mono (Set.image_mono h)
  have hΦ : StrictMono Φ := fun J J' h => by
    refine (hmono h.le).lt_of_not_ge fun h' => h.not_ge fun x hx => ?_
    obtain ⟨Q, q, hq⟩ : ∃ (Q : ModuleCat.{u} (differentialOperators k R)) (q : N ⟶ Q),
        ∀ y, q.hom y = 0 ↔ y ∈ J :=
      ⟨.of _ (N ⧸ J), ModuleCat.ofHom J.mkQ, fun y => Submodule.Quotient.mk_eq_zero J⟩
    refine (hq x).1 (hS Q (q.hom x) fun i => ?_)
    have hker : Φ J i ≤ LinearMap.ker ((inverseImage k R (S i)).map q).hom := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨y, hy, rfl⟩
      exact (congrArg (fun z => (1 : S i) ⊗ₜ[R] z) ((hq y).2 hy)).trans
        (TensorProduct.tmul_zero _ _)
    exact hker (h' i (Submodule.subset_span ⟨x, hx, rfl⟩))
  have h (i : ι) : WellFoundedLT (Submodule (differentialOperators k (S i))
      ((inverseImage k R (S i)).obj N))ᵒᵈ := ⟨(isNoetherian_iff'.1 (hN i)).wf⟩
  have : WellFoundedGT (∀ i, Submodule (differentialOperators k (S i))
      ((inverseImage k R (S i)).obj N)) := ⟨(inferInstance : WellFoundedLT (∀ i,
        (Submodule (differentialOperators k (S i)) ((inverseImage k R (S i)).obj N))ᵒᵈ)).wf⟩
  exact isNoetherian_iff'.2 hΦ.wellFoundedGT

/-- The inverse image of a cyclic module along a formally étale map is cyclic. -/
theorem finite_inverseImage {S : Type u} [CommRing S] [Algebra k S] [Algebra R S]
    [IsScalarTower k R S] [Algebra.FormallyEtale R S]
    {N : ModuleCat.{u} (differentialOperators k R)} {x : N}
    (hx : ∀ y : N, ∃ P : differentialOperators k R, P • x = y) :
    Module.Finite (differentialOperators k S) ((inverseImage k R S).obj N) := by
  let g := LinearMap.toSpanSingleton (differentialOperators k S) ((inverseImage k R S).obj N)
    (toInverseImage S N x)
  have key (y : S ⊗[R] N) : ∃ θ, g θ = y := by
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero g⟩
    | add y z hy hz =>
      obtain ⟨θ, hθ⟩ := hy
      obtain ⟨η, hη⟩ := hz
      exact ⟨θ + η, (map_add g θ η).trans (congrArg₂ _ hθ hη)⟩
    | tmul s y =>
      obtain ⟨P, rfl⟩ := hx y
      refine ⟨mulOperator s * extendOperator k R S P, (mul_smul _ _ _).trans ?_⟩
      rw [← toInverseImage_smul]
      exact (inducedAction_mulOperator N (mulOperator_smul N) s _).trans
        ((TensorProduct.smul_tmul' s (1 : S) (P • x)).trans (by rw [smul_eq_mul, mul_one]))
  exact Module.Finite.of_surjective g fun y => key (toTensor N y)

end Descent

/-- **The operators of a smooth algebra are noetherian.** -/
theorem isNoetherianRing_differentialOperators {k R : Type u} [Field k] [CharZero k] [CommRing R]
    [Algebra k R] [Algebra.Smooth k R] : IsNoetherianRing (differentialOperators k R) := by
  choose f hf H using fun p : PrimeSpectrum R =>
    exists_relative_coordinates (k := k) (S := k) p.asIdeal
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover
    (fun p => (PrimeSpectrum.basicOpen (f p) : Set (PrimeSpectrum R)))
    fun p => (PrimeSpectrum.basicOpen (f p)).isOpen.mem_nhds (hf p)
  have ht (p : PrimeSpectrum R) : ∃ q : t, f q ∉ p.asIdeal := by
    obtain ⟨q, hq, hp⟩ := Set.mem_iUnion₂.1 (ht.ge (Set.mem_univ p))
    exact ⟨⟨q, hq⟩, hp⟩
  choose q hq using ht
  refine isNoetherianRing_iff.2 (isNoetherian_of_inverseImage (k := k)
    (S := fun i : t => Localization.Away (f i)) (fun M _ _ m hm =>
      eq_zero_of_forall_tmul_eq_zero hq M m fun p => hm (q p))
    (ModuleCat.of _ (differentialOperators k R)) fun i => ?_)
  obtain ⟨-, n, -, c, -⟩ := H i (Localization.Away (f i))
  have : Algebra.Etale R (Localization.Away (f i)) := .of_isLocalizationAway (f i)
  have : Algebra.Smooth k (Localization.Away (f i)) := .comp k R _
  have := c.isNoetherianRing_differentialOperators.1
  have := finite_inverseImage (S := Localization.Away (f i)) (x := (1 : differentialOperators k R))
    (N := ModuleCat.of _ (differentialOperators k R)) fun P => ⟨P, mul_one P⟩
  infer_instance

end SatakeTheory.CoarseFunctor.Spencer
