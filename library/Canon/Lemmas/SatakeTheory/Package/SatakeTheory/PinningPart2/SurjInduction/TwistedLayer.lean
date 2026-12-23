import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.FibreInstance.ChartLayer
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.FibreInstance.TwistedProduct
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SurjInduction.ChartNonvanishing

/-!
# A layer of the twisted product of two intersection cohomology modules

Let `j : U × Amb → Amb × Amb` be an open immersion over an open `u : U → Amb` in which the twisted
pairs are a product and the twisted product of `A = IC_θ` and `B = IC_μ` is `u^* A ⊠ e_* B`. Over a
locally closed part `C` of the Schubert variety of `θ` inside `U`, the extensions of the twisted
product have the sum of the two parities, and a non-zero class of lowest degree reaches when the
generators of the lines of the two factors do.

## Main results

* `SatakeTheory.isHolonomicDModule_twistedProduct`
* `SatakeTheory.image_schubertVariety_subset_dimensionLocus`
* `SatakeTheory.subsingleton_ext_twistedLayer`, `SatakeTheory.reaches_twistedLayer`
-/

set_option maxSynthPendingDepth 3

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Topology HopfAlgebra
  DerivedCategory DerivedGeometry ClassicalLanglands ClassicalLanglands.ProperComparison
  LanglandsStatement SatakePackage.LanglandsStatement LanglandsSatake SatakePackage.LanglandsSatake

open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt smooth_prod smooth_ambientPair

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : IsReductive k H) (P : BorelTorus k H X)
  (ρ : MatrixRealisation k H) {M N : ℕ} {θ μ : X →+ ℤ} (hθ : P.IsDominant θ)
  (hμ : P.IsDominant μ) (hbθ : ρ.IsBounded N (P.loopPoint θ))
  (hbμ : ρ.IsBounded M (P.loopPoint μ))

include hG hbθ in
/-- A Schubert variety of level `N` in a higher level lies in the lattices of level `N`. -/
theorem schubertVariety_subset_closure_bounded :
    ρ.schubertVariety P (M + N) θ ⊆
      closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}) := by
  refine closure_mono ?_
  rintro _ ⟨g, ⟨hg, hgθ⟩, rfl⟩
  exact ⟨g, isBounded_of_mem_closure_arcOrbit hG P ρ hbθ (subset_closure hgθ), rfl⟩

include hG hθ hbθ in
/-- The module `IC_θ` of a higher level vanishes off the lattices of level `N`. -/
theorem isZeroOn_compl_closure_bounded
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (M + N) k))}
    (hA : ρ.IsIntersectionCohomology P (M + N) θ A) :
    IsZeroOn A ⟨(closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))ᶜ,
      isClosed_closure.isOpen_compl⟩ :=
  fun W hW => isZeroOn_of_isIntermediateExtension hA.2 W fun _ hx hcl => hW hx
    (schubertVariety_subset_closure_bounded hG P ρ hbθ ((ρ.closure_schubertCell hG P hθ).le hcl))

include hG hθ hμ in
/-- The twisted product of `IC_θ` and `IC_μ` is holonomic. -/
theorem isHolonomicDModule_twistedProduct
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (M + N) k))}
    (hA : ρ.IsIntersectionCohomology P (M + N) θ A)
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient M k))}
    (hB : ρ.IsIntersectionCohomology P M μ B) :
    IsHolonomicDModule (((twistedProduct ρ M (M + N)).obj A).obj B) := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  have Q : HolonomicPreservation.{u + 1} k := holonomicPreservation
  have : Algebra.Smooth k H := hG.1
  have := JetAlgebra.smooth k H (2 * M)
  have := smooth_graphAmbient ρ M (M + N)
  have := (graphPairs ρ M (M + N)).property.1
  have := (ambientPair ρ (M + N) (M + N)).property.1
  rw [twistedProduct_obj_obj_eq ρ A B]
  exact ((Q.holPush (pairVarietyHom ρ M (M + N))).obj ⟨_, holonomicComplexes_single _
    (isHolonomicDModule_pairModule_graphLift ρ P
      (MatrixRealisation.IsIntersectionCohomology.isSatakeModule hG P ρ hθ hA)
      (MatrixRealisation.IsIntersectionCohomology.isSatakeModule hG P ρ hμ hB))⟩).property.2
        (-(jetsDimension k H (2 * M) : ℤ))

variable {U : Over (Spec (CommRingCat.of k))} [Smooth U.hom]
  {u : U ⟶ ρ.latticeAmbient (M + N) k}
  {e : ρ.latticeAmbient M k ⟶ ρ.latticeAmbient (M + N) k} [IsClosedImmersion e.left]
  (j : U ⨯ ρ.latticeAmbient (M + N) k ⟶
    ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k)
  [IsOpenImmersion j.left]
  {C : Set (ρ.latticeAmbient (M + N) k).left} (hC : IsLocallyClosed C)
  (hCu : C ⊆ Set.range u.left)
  (hjZ : j.left ⁻¹' ((prod.fst : ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k ⟶
      _).left ⁻¹' C ∩ closure (pairPoints ρ P (M + N) (M + N) θ μ)) =
    (prod.fst : U ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left ⁻¹' (u.left ⁻¹' C) ∩
      (prod.snd : U ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left ⁻¹'
        (e.left '' ρ.schubertVariety P M μ))
  {n₁ n : ℕ} (hU : dimensionLocus U n₁ = ⊤)
  (hK : closure (pairPoints ρ P (M + N) (M + N) θ μ) ⊆
    dimensionLocus (ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k) (n₁ + n))

omit [IsClosedImmersion e.left] in
include hG hμ hbμ hCu hjZ hU hK in
/-- **The image of the second Schubert variety lies in the complementary dimension.** -/
theorem image_schubertVariety_subset_dimensionLocus (hCne : C.Nonempty) :
    e.left '' ρ.schubertVariety P M μ ⊆ dimensionLocus (ρ.latticeAmbient (M + N) k) n := by
  obtain ⟨c, hc⟩ := hCne
  have hirr : IsIrreducible (ρ.schubertVariety P M μ) := by
    rw [← ρ.closure_schubertCell hG P hμ]
    exact (ρ.isIrreducible_schubertCell hG P hμ hbμ).closure
  refine (hirr.image _ e.left.continuous.continuousOn).isConnected.isPreconnected.subset_isClopen
    ⟨Semipurity.isClosed_dimensionLocus n, (dimensionLocus _ n).isOpen⟩ ?_
  obtain ⟨x, rfl⟩ := hCu hc
  obtain ⟨y, hy⟩ := hirr.nonempty
  -- a point of the product over the two points
  obtain ⟨z, hz₁, hz₂⟩ : ∃ z : (U ⨯ ρ.latticeAmbient (M + N) k).left,
      (prod.fst : U ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left z = x ∧
      (prod.snd : U ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left z = e.left y := by
    have h := isPullback_prod_left U (ρ.latticeAmbient (M + N) k)
    obtain ⟨z, h₁, h₂⟩ := Scheme.exists_preimage_of_isPullback h x (e.left y)
      (Subsingleton.elim _ _)
    exact ⟨z, h₁, h₂⟩
  have hz : z ∈ j.left ⁻¹' _ := hjZ.ge ⟨(show (prod.fst : U ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left z
    ∈ u.left ⁻¹' C by rw [hz₁]; exact hc), Set.mem_preimage.2 (by
      rw [hz₂]; exact Set.mem_image_of_mem _ hy)⟩
  exact ⟨_, Set.mem_image_of_mem _ hy,
    hz₂ ▸ ((preimage_dimensionLocus_product j (rfl : n₁ + n = n₁ + n) hU).subset (hK hz.2)).2⟩

variable [QuasiCompact U.hom] [IsSeparated U.hom]
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (M + N) k))}
  (hA : ρ.IsIntersectionCohomology P (M + N) θ A)
  {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient M k))}
  (hB : ρ.IsIntersectionCohomology P M μ B)
  [IsOpenImmersion u.left]
  (hrange : Set.range j.left = (prod.fst : ρ.latticeAmbient (M + N) k ⨯
    ρ.latticeAmbient (M + N) k ⟶ _).left ⁻¹' Set.range u.left)
  {T : SheafOfModules.{u} (differentialOperatorSheaf
    (ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k))}
  (θT : (restrictDModules j).obj T ≅
    ((externalProduct U (ρ.latticeAmbient (M + N) k)).obj ((restrictDModules u).obj A)).obj
      ((pushforwardDModule e).obj B))
  {i i' : ℕ} (hi : (i : ℤ) + θ P.twoRho = n₁) (hi' : (i' : ℤ) + μ P.twoRho = n)

omit [ConnectedSpace (PrimeSpectrum H)] in
include hA hB in
/-- The two factors are coherent. -/
theorem isCoherentDModule_factors :
    IsCoherentDModule ((restrictDModules u).obj A) ∧
      IsCoherentDModule ((pushforwardDModule e).obj B) := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  let Amb : ℕ → SmoothVariety k := fun L =>
    ⟨ρ.latticeAmbient L k, ρ.smooth_latticeAmbient L k, inferInstance, inferInstance⟩
  let U' : SmoothVariety k := ⟨U, ‹_›, inferInstance, inferInstance⟩
  let u' : U' ⟶ Amb (M + N) := ObjectProperty.homMk u
  let e' : Amb M ⟶ Amb (M + N) := ObjectProperty.homMk e
  have : IsOpenImmersion u'.hom.left := ‹IsOpenImmersion u.left›
  have : IsClosedImmersion (toSchemeHom e') := ‹IsClosedImmersion e.left›
  exact ⟨(isHolonomicDModule_restrictDModules_hom u'
      (isHolonomic_of_isIntermediateExtension hA.2)).1,
    (LanglandsSatake.isHolonomicDModule_pushforward e'
      (isHolonomic_of_isIntermediateExtension hB.2)).1⟩

omit [ConnectedSpace (PrimeSpectrum H)] in
include hU hA hB hCu hjZ θT hi hi' hrange in
/-- **The parities of the factors add over a layer.** -/
theorem subsingleton_ext_twistedLayer
    (hαp : ∀ q, Odd (q + i) → Subsingleton (Ext
      ((zeroExtension (hC.preimage u.left.continuous)).obj ((restrictDModules u).obj A))
      (structureModuleOfDim U n₁) q))
    (hβp : ∀ q, Odd (q + i') → Subsingleton (Ext
      ((zeroExtension (e.left.isClosedEmbedding.isClosedMap _
        (isClosed_closure (s := ρ.schubertPoints P M μ))).isLocallyClosed).obj
          ((pushforwardDModule e).obj B)) (structureModuleOfDim (ρ.latticeAmbient (M + N) k) n) q))
    {s : ℕ} (hs : (s : ℤ) + (θ + μ) P.twoRho = n) {q : ℕ} (hq : Odd (q + (s + n₁))) :
    Subsingleton (Ext ((zeroExtension ((hC.preimage (prod.fst : ρ.latticeAmbient (M + N) k ⨯
      ρ.latticeAmbient (M + N) k ⟶ _).left.continuous).inter
        (isClosed_closure (s := pairPoints ρ P (M + N) (M + N) θ μ)).isLocallyClosed)).obj T)
      (structureModuleOfDim
        (ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k) (n₁ + n)) q) := by
  obtain ⟨hF, hG'⟩ := isCoherentDModule_factors P ρ (u := u) (e := e) hA hB
  have hp : i + i' = s + n₁ := by
    rw [AddMonoidHom.add_apply] at hs
    omega
  exact subsingleton_ext_chartLayer j rfl hU hF hG' θT (hC.preimage u.left.continuous) _ _
    (fun x hx => hrange.ge (hCu hx.1)) hjZ hαp hβp (hp ▸ hq)

include hG hθ hμ hbθ hbμ hU hK hA hB hC hCu hjZ θT hi hi' hrange in
/-- **A non-zero class of the lowest degree reaches over a layer.** -/
theorem reaches_twistedLayer (hCne : C.Nonempty) (hCθ : C ⊆ ρ.schubertVariety P (M + N) θ)
    {α : Ext (structureModuleOfDim U n₁) ((restrictDModules u).obj A) i}
    (hα : ∀ a, ∃ c : k, c • α = a)
    (hα₀ : ∀ q < i, Subsingleton
      (Ext (structureModuleOfDim U n₁) ((restrictDModules u).obj A) q))
    (hαr : Reaches (hC.preimage u.left.continuous) α (structureModuleOfDim U n₁))
    (hαs : ∀ q < i, Subsingleton (Ext ((zeroExtension (hC.preimage u.left.continuous)).obj
      (structureModuleOfDim U n₁)) (structureModuleOfDim U n₁) q))
    {β : Ext (structureModuleOfDim (ρ.latticeAmbient (M + N) k) n)
      ((pushforwardDModule e).obj B) i'}
    (hβ : ∀ b, ∃ c : k, c • β = b)
    (hβ₀ : ∀ q < i', Subsingleton (Ext (structureModuleOfDim (ρ.latticeAmbient (M + N) k) n)
      ((pushforwardDModule e).obj B) q))
    (hβr : Reaches (e.left.isClosedEmbedding.isClosedMap _
      (isClosed_closure (s := ρ.schubertPoints P M μ))).isLocallyClosed β
      (structureModuleOfDim (ρ.latticeAmbient (M + N) k) n))
    (hβs : ∀ q < i', Subsingleton (Ext ((zeroExtension (e.left.isClosedEmbedding.isClosedMap _
      (isClosed_closure (s := ρ.schubertPoints P M μ))).isLocallyClosed).obj
        (structureModuleOfDim (ρ.latticeAmbient (M + N) k) n))
      (structureModuleOfDim (ρ.latticeAmbient (M + N) k) n) q))
    (hT : IsHolonomicDModule T)
    (hT₀ : ∀ x, x ∉ closure (pairPoints ρ P (M + N) (M + N) θ μ) →
      IsZero ((SheafOfModules.stalkAb _ x).obj T))
    {s : ℕ} (hs : (s : ℤ) + (θ + μ) P.twoRho = n)
    (v : Ext (structureModuleOfDim
      (ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k) (n₁ + n)) T (s + n₁))
    (hv : v ≠ 0) :
    Reaches ((hC.preimage (prod.fst : ρ.latticeAmbient (M + N) k ⨯
      ρ.latticeAmbient (M + N) k ⟶ _).left.continuous).inter
        (isClosed_closure (s := pairPoints ρ P (M + N) (M + N) θ μ)).isLocallyClosed) v
      (structureModuleOfDim
        (ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k) (n₁ + n)) := by
  obtain ⟨hF, hG'⟩ := isCoherentDModule_factors P ρ (u := u) (e := e) hA hB
  have hp : i + i' = s + n₁ := by
    rw [AddMonoidHom.add_apply] at hs
    omega
  have hUθ : (Set.range u.left ∩ ρ.schubertPoints P (M + N) θ).Nonempty := by
    obtain ⟨c, hc⟩ := hCne
    exact mem_closure_iff.1 (hCθ hc) _ u.left.isOpenEmbedding.isOpen_range (hCu hc)
  refine reaches_chartLayer j rfl hU hF hG' θT (hC.preimage u.left.continuous) _ _
    (fun x hx => hrange.ge (hCu hx.1)) hjZ hp hα hβ hα₀ hβ₀ hαr hβr hαs hβs v fun h0 => hv ?_
  exact ext_pairPoints_eq_zero_of_restrictDModules_eq_zero hG P ρ hθ hμ hbθ hbμ hT
    hT₀ hK
    u.left.isOpenEmbedding.isOpen_range hUθ j (fun x hx => hrange.ge hx.2)
    (by rw [AddMonoidHom.add_apply] at hs ⊢; push_cast; omega) v h0

end SatakePackage.SatakeTheory

end
