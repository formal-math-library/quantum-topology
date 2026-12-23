import Canon.Lemmas.MainEquivalence.Exchange.Involutions
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.ExchangedBounds
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.PairBounds
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.PairCones
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.SimpleMaps
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.Proofs.SystemMaps
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.AdditiveCrystals

/-!
# The exchange of the two bundles and the Satake category

The exchange of the two bundles of a chain keeps the bounds of crystals on the affine Grassmannian.
So it takes the crystal of a simple object of the Satake category to that of another one.

## Main results

* `SatakeTheory.MainEquivalence.exchange_comp_exchange`: the exchange is an involution.
* `SatakeTheory.MainEquivalence.exists_exchange_iso`: it permutes the crystals of the simple objects.
-/

noncomputable section

universe w u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry DerivedGeometry LanglandsStatement
  LanglandsSatake HopfAlgebra
open ClassicalLanglands (pushforwardDModule)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (underlyingPullback isStableCategory_qcoh)
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open SatakeTheory.OneLabel

namespace SatakeTheory.MainEquivalence

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

section Bounds

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] {s : ℤ}
  {A B : PairCrystals k H}

/-- Isomorphic crystals have the same bounds. -/
theorem HasFramedBound.of_iso [IsAlgClosed k] (h : HasFramedBound s A) (e : A ≅ B) :
    HasFramedBound s B :=
  HasChartBound.of_retract h (Retract.ofIso ((hoPullback (framedToLoops k H 1)).mapIso e.symm))

/-- The bound of a shift. -/
theorem HasFramedBound.of_shift [IsAlgClosed k] (h : HasFramedBound (s + 1) (A⟦(1 : ℤ)⟧)) :
    HasFramedBound s A := by
  have hC := isStableCategory_qcoh (loopPrestack k H (Fin 2)).deRham
  obtain ⟨B, hB⟩ := InfinityCat.exists_isSuspension hC A.as.as
  let := InfinityCat.suspensionHasShift hC
  obtain ⟨e⟩ := InfinityCat.nonempty_shift_iso_of_isSuspension
    (InfinityCat.suspensionShiftIso hC) hB
  exact (hasChartBound_iff_of_isSuspension (isSuspension_underlyingPullback _ hB)).1
    (h.of_iso (B := SSet.hoObj B) e)

/-- The exchange of the bundles keeps the level. -/
theorem zeroOver_exchange {ρ : MatrixRealisation k H} {N : ℕ} (h : ZeroOver (offLevel ρ N) A) :
    ZeroOver (offLevel ρ N) ((hoPullback (exchange k H)).obj A) := by
  let S : Set (loopPrestack k H (Fin 2)).obj :=
    {Q | ofLevel (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) ρ N 0 1 Q}
  have e : {Q | (exchange k H).obj Q ∈ S} = S := Set.ext fun (Q : LoopChain k H (Fin 2)) => by
    have h (g : LoopGroup k H Q.base) : OneLabel.HasLevel ρ N g⁻¹ ↔ OneLabel.HasLevel ρ N g :=
      ⟨fun h => ⟨inv_inv g ▸ h.2, h.1⟩, fun h => ⟨h.2, (inv_inv g).symm ▸ h.1⟩⟩
    have h' := h ((Q.loop 0)⁻¹ * Q.loop 1)
    rwa [mul_inv_rev, inv_inv] at h'
  have h' := ZeroOver.pullback (G := exchange k H) (S := S) (fun f h => ofLevel_of_hom f h) h
  rwa [e] at h'

end Bounds

/-- The exchange of the bundles is an involution. -/
theorem exchange_comp_exchange {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] :
    (exchange k H).comp (exchange k H) = BasedFunctor.id _ := by
  have h : (![1, 0] ∘ ![1, 0] : Fin 2 → Fin 2) = id := by decide
  change LoopChain.restrict (![1, 0] ∘ ![1, 0]) = LoopChain.restrict id
  rw [h]

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H) {P : BorelTorus k H X}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (Prestack.QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hLE : L.crystal = levelCrystal ρ P E) (hρ : IsSelfDual ρ)
  (hloc : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat X.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)))
  (hpull : ∀ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
      ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙ (SSet.hoFunctor.map
        (Prestack.underlyingPullback ((Prestack.schemeDeRham k).map f.hom))).toFunctor))

include hH hE hLE hρ hloc hpull

/-- **The exchange of the two bundles** permutes the crystals of the simple objects. -/
theorem exists_exchange_iso (V : ρ.SatakeCategory P) [Simple V] :
    ∃ V' : ρ.SatakeCategory P, Simple V' ∧ Nonempty
      ((hoPullback (exchange k H)).obj ((pairCrystal L).obj V) ≅ (pairCrystal L).obj V') := by
  have : Algebra.Smooth k H := hH.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have hC := isStableCategory_qcoh (loopPrestack k H (Fin 2)).deRham
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hC) (hD := hC)
    (F := underlyingPullback (deRhamMap (exchange k H)))
    (Prestack.preservesSmallColimits_underlyingPullback_field _)
  have : HasKernels (ρ.SatakeCategory P) := (abelian_axioms_satakeCategory ρ P).2.2.2.1
  have : (pairCrystal L).Additive := L.additive_toCrystals (fun n =>
    hLE ▸ additive_levelCrystal ρ P (fun Y => (hE Y).isEquivalence) n) _ _ _ _
  have h₀ (V : ρ.SatakeCategory P) : ∃ n, ZeroOver (offLevel ρ n) ((pairCrystal L).obj V) :=
    ⟨_, mem_zeroCrystals_iff.1 (L.supportedAt_toCrystals_of_start_le _ 0 1 le_rfl)⟩
  refine exists_iso_of_involution (S := pairCrystal L) (surjective_satakeCrystal_map hH hE hLE)
    (σ := StableHomotopy.map hC hC (underlyingPullback (deRhamMap (exchange k H))))
    ((LanglandsTheory.hoPullback_comp _ _).trans (LanglandsTheory.hoPullback_eq_id
      (congrArg BasedFunctor.toFunctor exchange_comp_exchange)))
    (b := fun A => HasFramedBound 0 A ∧ ∃ n, ZeroOver (offLevel ρ n) A) (b' := HasFramedBound (-1))
    (fun A h => ⟨h.1.exchange hH P, h.2.imp fun _ => zeroOver_exchange⟩)
    (fun A h => h.exchange hH P) (fun A h => h.1.of_shift)
    (fun V => ⟨hasFramedBound_pairCrystal hH hE hLE hρ V, h₀ V⟩)
    (fun V _ h => Simple.not_isZero V (isZero_of_hasFramedBound hH hE hLE hρ h))
    (fun V _ T hT ⟨e⟩ hf ⟨h, n, hn⟩ => ?_)
    (fun A ⟨h, n, hn⟩ h' => exists_pairCrystal_hom_ne_zero hH hE hLE hρ hloc hpull hn h h') V
  obtain ⟨m, hm⟩ := h₀ V
  exact ⟨hasFramedBound_of_distTriang hH hE hLE hρ hT e hf hn h, max n m,
    zeroOver_of_distTriang (O := fun a => a ∈ offLevel ρ (max n m)) mem_avoiding_of_hom hT
      (ZeroOver.of_iso (fun y hy => hm y (offLevel_anti (le_max_right _ _) hy)) e.symm)
      fun y hy => hn y (offLevel_anti (le_max_left _ _) hy)⟩

end SatakeTheory.MainEquivalence

end
