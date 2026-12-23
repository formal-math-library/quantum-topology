import Canon.Lemmas.LanglandsSpectral.LS.DeformationPairing
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.FunctionalAnnihilates
import Canon.Lemmas.MainEquivalence.SingularSupport.FunctionalEigenvalues
import Canon.Lemmas.MainEquivalence.SingularSupport.Proofs.PointEquivalences
import Canon.Lemmas.MainEquivalence.SingularSupport.Proofs.ResidueCriterion

/-!
# Eigenvalues at a point of the singular support

Let a coherent sheaf have a point of its singular support over a point of a prestack, and let its
inverse image at the point have commuting maps with coefficients, among them the classes along the
deformations of the point.  These maps have eigenvalues: those of a nilpotent matrix are nilpotent,
and the functional of the point vanishes on a class of degree two with eigenvalue zero.

## Main results

* `SatakeTheory.MainEquivalence.exists_eigenvalues_functionalPoint`: over a ring.
* `SatakeTheory.MainEquivalence.exists_officialEigenvalues`: on a prestack.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial SSet InfinityCat CommDGAlgCat DerivedGeometry
open DerivedGeometry.DG DerivedGeometry.DGModule DerivedGeometry.Prestack LanglandsSpectral
open LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open SSet (hoObj)

namespace SatakeTheory.MainEquivalence

/-- Finite modules over the homology in degree zero are coherent. -/
theorem isCoherent_heartModule {k : Type u} [Field k] [CharZero k]
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (V : ModuleCat.{u} (zeroHomology R.1))
    [Module.Finite (zeroHomology R.1) V] : (heartModule R V).toDGModule.IsCoherent := by
  refine ⟨⟨0, 0, fun n h => homologyVanishes_heartModule R V (by omega)⟩, fun n => ?_⟩
  obtain rfl | h := eq_or_ne n 0
  · exact (hasFiniteHomology_iff_finite 0).2 (Module.Finite.equiv (heartModuleEquiv R V).symm)
  · exact ⟨∅, by simp, (homologyVanishes_heartModule R V h).trans le_sup_right⟩

/-- The ideal of a module kills the maps to it. -/
theorem smul_eq_zero_of_mem {k : Type u} [Field k] [CharZero k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {I : Ideal (zeroHomology R.1)}
    {M : SemifreeModule R.1.obj} {r : zeroHomology R.1} (hr : r ∈ I) {n : ℤ}
    (z : homHomology M.toDGModule (heartModule R (.of _ (_ ⧸ I))).toDGModule n) : r • z = 0 := by
  have h : stableClass (r • homId (heartModule R (.of _ (zeroHomology R.1 ⧸ I))).toDGModule) =
      stableClass 0 := by
    rw [stableClass_smul, stableClass_homId, stableClass_zero]
    have h₁ : r • 𝟙 (ModuleCat.of (zeroHomology R.1) (zeroHomology R.1 ⧸ I)) = 0 := by
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.Quotient.eq_zero_iff_mem.2 (I.mul_mem_right a hr)
    have h₂ := (heart R).map_smul r (𝟙 (ModuleCat.of (zeroHomology R.1) (zeroHomology R.1 ⧸ I)))
    rw [h₁, Functor.map_zero, CategoryTheory.Functor.map_id] at h₂
    exact h₂.symm
  rw [← homComp_smul_homId_left r z, stableClass_bijective.1 h, map_zero, AddMonoidHom.zero_apply]

/-- The support of the maps from a module to the residue field of a point of the base. -/
theorem mem_support_of_mem_residueSupport {k : Type u} [Field k] [CharZero k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {M : SemifreeModule R.1.obj}
    {P : PrimeSpectrum (SingularityRing R.1)} (h : P ∈ residueSupport M)
    {I : Ideal (zeroHomology R.1)} (hI : P.asIdeal.comap (algebraMap (zeroHomology R.1) _) = I) :
    P ∈ Module.support (SingularityRing R.1) (TotalHom M (heartModule R (.of _ (_ ⧸ I)))) := by
  subst hI
  exact h.2.2

/-- The ring acts on the maps to the residue field of a rational point through the field. -/
theorem exists_smul_eq_algebraMap_smul {k : Type u} [Field k] [CharZero k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {K : Type u} [CommRing K] [Algebra k K]
    (hK : Function.Bijective (algebraMap k K)) (θ : zeroHomology R.1 →ₐ[k] K)
    {M : SemifreeModule R.1.obj} (r : zeroHomology R.1) : ∃ c : k, ∀ (n : ℤ) (z : homHomology
      M.toDGModule (heartModule R (.of _ (_ ⧸ RingHom.ker θ))).toDGModule n),
        r • z = algebraMap k (zeroHomology R.1) c • z := by
  obtain ⟨c, hc⟩ := hK.2 (θ r)
  refine ⟨c, fun n z => ?_⟩
  rw [← sub_eq_zero, ← sub_smul]
  exact smul_eq_zero_of_mem (by rw [RingHom.mem_ker, map_sub, θ.commutes, hc, sub_self]) z

/-- **Eigenvalues at a functional** on the classes of degree two. -/
theorem exists_eigenvalues_functionalPoint {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} [Algebra.FiniteType k (zeroHomology R.1)]
    (hR : (differentials R.1).IsPerfectOfTorAmplitude 0 1) {K : Type u} [CommRing K] [IsDomain K]
    [Algebra k K] (hK : Function.Bijective (algebraMap k K)) {θ : zeroHomology R.1 →ₐ[k] K}
    {Λ : singularityFunctionals (θ : zeroHomology R.1 →+* K)} {M : SemifreeModule R.1.obj}
    (hM : M.toDGModule.IsCoherent)
    (hΛ : functionalPoint (θ : zeroHomology R.1 →+* K) Λ ∈ residueSupport M)
    {C : Type*} [Category* C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] {X L : C}
    (hL : (β_ L L).hom = 𝟙 _) {J : ℕ → C} (a : ∀ n, J n ⊗ L ≅ J (n + 2))
    (Φ : ∀ n : ℕ, homHomology M.toDGModule
      (heartModule R (.of _ (_ ⧸ RingHom.ker θ))).toDGModule (-n) ≃+ (X ⟶ J n))
    (hΦ : ∀ (n : ℕ) (c : k) z, Φ n (algebraMap k (zeroHomology R.1) c • z) = c • Φ n z)
    {E : Type*} [AddCommGroup E] [Module k E] (B : E →ₗ[k] (X ⟶ X ⊗ L))
    (hB : ∀ κ κ', B κ ≫ B κ' ▷ L = B κ' ≫ B κ ▷ L ≫ (α_ _ _ _).hom ≫ _ ◁ (β_ L L).hom ≫
      (α_ _ _ _).inv)
    {P : homCycles (differentials R.1) (DGModule.self R.1.obj) (-1) → E → Prop}
    (hP : ∀ g, ∃ κ, P g κ) (hc : ∀ {g κ}, P g κ → ∃ c : k, ∀ (n : ℕ)
      (h : -2 + -n = -((n + 2 : ℕ) : ℤ)) z, Φ (n + 2) (homComp h z
        (contractAtiyah M (homClass g))) = c • (B κ ≫ Φ n z ▷ L ≫ (a n).hom)) :
    ∃ A : Module.Dual k E, (∀ κ, B κ = 0 → A κ = 0) ∧
      (∀ {Z} {m : ℕ} {i : Fin m → (X ⟶ Z)} {p : Fin m → (Z ⟶ X)} (_ : ∑ a, p a ≫ i a = 𝟙 Z)
        {φ : Z ⟶ Z ⊗ L} {n : ℕ} (_ : coefficientPow φ n = 0) {e : Fin m → Fin m → E}
        (_ : ∀ a b, i a ≫ φ ≫ p b ▷ L = B (e a b)), IsNilpotent (Matrix.of fun a b => A (e a b))) ∧
      ∀ {g κ}, P g κ → A κ = 0 → Λ.1 (homClass g) = 0 := by
  have hF := exists_evalHom_functionalPoint Λ
  obtain ⟨F, hF, hFa, hFι⟩ := hF
  generalize functionalPoint (θ : zeroHomology R.1 →+* K) Λ = Q at hΛ hF
  have hFa (r) : F (algebraMap (zeroHomology R.1) _ r) = θ r := RingHom.congr_fun hFa r
  have hmem (s) : s ∈ Q.asIdeal ↔ F s = 0 := by rw [← hF, RingHom.mem_ker]
  have hS := mem_support_of_mem_residueSupport (I := RingHom.ker θ) hΛ <| by
    ext r
    rw [Ideal.mem_comap, hmem, hFa, RingHom.mem_ker]
  have := isNoetherianRing_singularityRing R.2 hR
  have := finite_totalHom_of_isCoherent R.2 hR hM
    (isCoherent_heartModule R (.of _ (_ ⧸ RingHom.ker θ)))
  have hk (s : SingularityRing R.1) : ∃ c : k,
      s - algebraMap (zeroHomology R.1) (SingularityRing R.1) (algebraMap k _ c) ∈ Q.asIdeal := by
    obtain ⟨c, hc⟩ := hK.2 (F s)
    exact ⟨c, (hmem _).2 (by rw [map_sub, hFa, θ.commutes, hc, sub_self])⟩
  have hc {g κ} (h : P g κ) : ∃ c : k, ∀ (n : ℕ) (h : -2 + -n = -((n + 2 : ℕ) : ℤ)) z,
      Φ (n + 2) (homComp h z (contractAtiyah M (homClass g))) =
        B (c • κ) ≫ Φ n z ▷ L ≫ (a n).hom :=
    (hc h).imp fun c hc n h z => by rw [hc n h z, map_smul, Linear.smul_comp]
  have hξ (ξ : DegreeTwoClass R.1) : ∃ κ, ∀ (n : ℕ) (h : -2 + -n = -((n + 2 : ℕ) : ℤ)) z,
      Φ (n + 2) (homComp h z (contractAtiyah M ξ)) = B κ ≫ Φ n z ▷ L ≫ (a n).hom := by
    have hg : ∃ g : homCycles (differentials R.1) (DGModule.self R.1.obj) (-1), homClass g = ξ :=
      QuotientAddGroup.mk_surjective ξ
    obtain ⟨g, rfl⟩ := hg
    exact (hP g).elim fun κ h => (hc h).elim fun c hc => ⟨c • κ, hc⟩
  have hA := exists_eigenvalues_of_functionals hS hk
    (exists_smul_eq_algebraMap_smul hK θ) hL a Φ hΦ B hB hξ
  obtain ⟨A, hA, hA', hA''⟩ := hA
  exact ⟨A, hA, hA', fun {g κ} h hκ => (hFι _).symm.trans ((hmem _).1 ((hc h).elim fun c hc =>
    hA'' _ (c • κ) hc (by rw [map_smul, hκ, smul_zero])))⟩

attribute [local instance] FreeGenerators.order DivisionRing.toRatAlgebra
  quasicategory_underlyingSSet_qcohMonoidal preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh
  additive_shift_hoQCoh pretriangulated_hoQCoh preadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours monoidalPreadditiveColours
  linearColours monoidalLinearColours commShiftRightColours

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y : Prestack k} {σ : Y.points _⦋0⦌}
  {K : CommAlgCat.{u} k}

/-- **Eigenvalues of commuting maps at a point of the singular support** of a sheaf. -/
theorem exists_officialEigenvalues (hK : Function.Bijective (algebraMap k K))
    (hσ : Y.proj.app _ σ = constantVertex K) {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    [Algebra.FiniteType k (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ y)).1)]
    (hR : (differentials (algebraOf ((dgPoints.algebra Y).app _ y)).1).IsPerfectOfTorAmplitude 0 1)
    (hy : (dgPoints.algebra Y).app _ y = algebraVertex (algebraOf ((dgPoints.algebra Y).app _ y)))
    {h : hoObj y.1.1 ⟶ hoObj σ} (G : FreeGenerators (algebraOf ((dgPoints.algebra Y).app _ y)).1)
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ y)).1 →ₐ[k] K}
    (hh : dgPoints.IsEvaluationAlong h θ) {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    {M : SemifreeModule (algebraOf ((dgPoints.algebra Y).app _ y)).1.obj}
    (hM : (Prestack.pointValue hy).app _ x = moduleObject _ M) (hMc : M.toDGModule.IsCoherent)
    (hKf : IsDomain K)
    (Λ : singularityFunctionals
      (θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ y)).1 →+* K))
    (hΛ : functionalPoint
      (θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ y)).1 →+* K) Λ ∈ residueSupport M)
    {L : ColoursQCoh hm (pointSlice Y σ)} (hL : Nonempty (L ≅ (𝟙_ _)⟦(2 : ℤ)⟧)) {E : Type*}
    [AddCommGroup E] [Module k E]
    (B : E →ₗ[k] ((pullbackColourMap hm (pointSlice.toBase Y σ)).obj
      ((CoarseFunctor.toColours hm Y).obj (hoObj x)) ⟶ (pullbackColourMap hm
        (pointSlice.toBase Y σ)).obj ((CoarseFunctor.toColours hm Y).obj (hoObj x)) ⊗ L))
    (hB : ∀ κ κ', B κ ≫ B κ' ▷ L = B κ' ≫ B κ ▷ L ≫ (α_ _ _ _).hom ≫ _ ◁ (β_ L L).hom ≫
      (α_ _ _ _).inv)
    (hc : ∀ g (d : ShiftDeformation K (Fin 1 → K) σ),
      d.IsPushforward h (G.shiftMap θ (fun _ : Fin 1 ↦ g) fun _ ↦ 1) → ∃ κ, IsClassAlong d (B κ)) :
    ∃ A : Module.Dual k E, (∀ κ, B κ = 0 → A κ = 0) ∧
      (∀ {Z} {N : ℕ} {i : Fin N → (_ ⟶ Z)} {p : Fin N → (Z ⟶ _)} (_ : ∑ a, p a ≫ i a = 𝟙 Z)
        {φ : Z ⟶ Z ⊗ L} {n : ℕ} (_ : coefficientPow φ n = 0) {e : Fin N → Fin N → E}
        (_ : ∀ a b, i a ≫ φ ≫ p b ▷ L = B (e a b)), IsNilpotent (Matrix.of fun a b => A (e a b))) ∧
      ∀ g (d : ShiftDeformation K (Fin 1 → K) σ),
        d.IsPushforward h (G.shiftMap θ (fun _ : Fin 1 ↦ g) fun _ ↦ 1) →
          ∀ κ, IsClassAlong d (B κ) → A κ = 0 → Λ.1 (homClass g) = 0 := by
  obtain ⟨e⟩ := hL
  have := pointSlice.quasicategory_base Y
  have hε : ∃ ε : SSet.Edge y.1.1 σ, edgeClass ε = h := TwoCells.exists_homMk_eq h
  obtain ⟨ε, rfl⟩ := hε
  have hΦ := exists_gradedFunctionals hK hσ hy ε G hh hM e
  obtain ⟨J, a, Φ, hΦ, hΦ'⟩ := hΦ
  have hβ := MulFamily.braiding_self_eq_id_of_iso e braiding_shift_two_self
  have hA := exists_eigenvalues_functionalPoint hR hK hMc hΛ hβ a Φ hΦ B hB (P := fun g κ =>
    ∃ d : ShiftDeformation K (Fin 1 → K) σ, d.IsPushforward (edgeClass ε) (G.shiftMap θ
      (fun _ : Fin 1 ↦ g) fun _ ↦ 1) ∧ IsClassAlong d (B κ)) (fun g => ?_) fun h => ?_
  · obtain ⟨A, hA, hA', hA''⟩ := hA
    exact ⟨A, hA, hA', fun g d hd κ h h₀ => hA'' ⟨d, hd, h⟩ h₀⟩
  · have hd := exists_isPushforward_shiftMap G hh (fun _ : Fin 1 => g) fun _ => (1 : Fin 1 → K)
    obtain ⟨d, hd⟩ := hd
    have h := hc g d hd
    obtain ⟨κ, h⟩ := h
    exact ⟨κ, d, hd, h⟩
  · obtain ⟨d, hd, h⟩ := h
    exact hΦ' hd h

end SatakeTheory.MainEquivalence
