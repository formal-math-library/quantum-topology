import Canon.Lemmas.MainEquivalence.Covectors.Proofs.ModifyingFrames
import Canon.Lemmas.MainEquivalence.Hecke.PointMotions
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.AgreeingCovectors
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ChangedCovectors
import Canon.Lemmas.MainEquivalence.Hecke.SectionFrames

/-!
# Covectors of a value of a Hecke functor near a bundle with a moving point

Let `ξ` be a covector at a bundle, and let a translation `t ^ l` change the bundle into one with a
covector of a half-twisted crystal. The velocity of the translation has a value `c` under `ξ`. If no
other loop in the closure of the orbit of `t ^ l` has the same value and the same property, then the
value of the Hecke functor of `l` at the crystal has the covector `ξ - c ds` on a chart of bundles
with a moving point, where `s` is the coordinate of the point.

## Main result

* `SatakeTheory.MainEquivalence.exists_schemeCovector_of_power`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
  DerivedGeometry.Prestack LanglandsStatement ClassicalLanglands LanglandsTheory HopfAlgebra
  LanglandsSpectral MonoidalCategory CartesianMonoidalCategory SatakeTheory.CoarseFunctor Opposite
  SatakeTheory.OneLabel LaurentSeries
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.SmoothCrystalsLight (openPoint)

/-- Arcs keep levels. -/
theorem SatakeTheory.OneLabel.HasLevel.toLoopGroup_mul {k H : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] {R : CommAlgCat.{u} k} {ρ : MatrixRealisation k H} {N : ℕ}
    {g : LoopGroup k H R} (hg : OneLabel.HasLevel ρ N g) (a : ArcGroup k H R) :
    OneLabel.HasLevel ρ N (ArcGroup.toLoopGroup k H R a * g) := by
  have h := hg.mul_loops_mul (DiscChange.id R) a 1
  rw [map_one, mul_one] at h
  exact h

namespace SatakeTheory.MainEquivalence

attribute [local instance] sectionsAlgebra

/-- The values of functions at the points under an affine open. -/
theorem curveValue_pointUnder {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {V : X.left.Opens} (hV : IsAffineOpen V) {R : CommAlgCat.{u} k} (η : .of k Γ(X.left, V) ⟶ R)
    (h : ⊤ ≤ (pointUnder (openPoint hV) (Under.mk η)).left ⁻¹ᵁ V) (a : Γ(X.left, V)) :
    curveValue _ h a = η.hom a := by
  have : CommRingCat.ofHom (curveValue (pointUnder (openPoint hV) (Under.mk η)) h) =
      CommRingCat.ofHom η.hom.toRingHom :=
    Spec.map_injective ((cancel_mono hV.fromSpec).1 (specMap_curveValue hV h))
  exact congrArg (fun f => f.hom a) this

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.BorelTorus k H Λ}
  {ι : Type u} [Finite ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)} {b : D.P.Base} (hD : D.torus = P.torus)
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (hb : P.HasBasedRootDatum D.P b)
  {l : Λ →+ ℤ} (hl : b.IsDominantCoweight l)
  {F : StableHomotopy (isStableCategory_halfTwisted L)} {A : Type u} [CommRing A] [Algebra k A]
  [IsNoetherianRing A] {α : A →ₐ[k] End ((ofHalfTwisted L).obj F)}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t} {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K] {χ : A →ₐ[k] K}
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k K)))}
  {U : X.left.Opens} {s : Γ(X.left, U)} (hU : IsAffineOpen U) (hs : IsCoordinate X.hom s)
  {hxU : ratPointImage x ∈ U} (hst : X.left.presheaf.germ U _ hxU s = t)
  {Q : SquareRootPoint L} [Algebra.Smooth k Q.point.algebra]
  {n : Q.point ⟶ (⟨.of k K, T⟩ : BunPoint X (hopfGroup k H))}
  {η : .of k Γ(X.left, U) ⟶ Q.point.algebra}
  {σ : PointSection Q.point (pointUnder (openPoint hU) (Under.mk η))}
  (hn : testHom n.map ≫ pointUnder (openPoint hU) (Under.mk η) = toUnit _ ≫ x)
  {m N : ℕ} (hσ : σ.IsVersal (le_preimage_openPoint hU) hU hs m) (hm : 2 * N < m)
  {ρ : MatrixRealisation k H} {J : SchemeCrystals (ρ.latticeAmbient N k)}
  (hJ : IsOrbitCrystal P (-l) J)
  (hN : OneLabel.HasLevel ρ N (D.power l : LoopGroup k H K))
  {M : SchemeCrystals (testScheme Q.point.algebra)} {β : A →ₐ[k] End M}
  {E : SchemeCrystals (ρ.latticeAmbient N k ⊗ testScheme Q.point.algebra)} {γ : A →ₐ[k] End E}
  {ε : E ⟶ (schemeInverse (snd _ _)).obj M} (hε : (schemeInverse (snd _ _)).IsUniversalArrowTo ε)
  (hγ : ∀ r, (γ r : E ⟶ E) ≫ ε = ε ≫ (schemeInverse (snd _ _)).map (β r : M ⟶ M))
  (hE : vanishesOff _ (loopClosed (testScheme Q.point.algebra) ρ N) E)
  (hval : HasLoopValues σ hU hs (fun _ _ => le_preimage_openPoint hU trivial) J γ α)
  (r : DiscFrame ht ⟨.of k K, T⟩)
  {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k K, T⟩ : BunPoint X (hopfGroup k H))}
  (h : D.power l ∈ modifyingLoopsFor α χ r ξ)
  (h' : ∀ g ∈ modifyingLoopsFor α χ r ξ, g ∈ D.boundedLoops b l →
    loopForm r ξ (velocity (derivationT k K) g) =
      loopForm r ξ (velocity (derivationT k K) (D.power l)) →
        (D.power l)⁻¹ * g ∈ (ArcGroup.toLoopGroup k H K).range)

include hG hD hev hb hl hst hn hσ hm hJ hN hε hγ hE hval h h'

/-- **The covector of a direct image on a chart** of bundles with a moving point, if the translation
`t ^ l` is the only loop that counts. -/
theorem exists_schemeCovector_of_power [IsDomain (CommAlgCat.of k K)] :
    ∃ (θ : FunctorCovector (F := (Scheme.schemePoints (.of k)).obj (testScheme Q.point.algebra))
        (testHom n.map)) (φ : tangentVectors n.map.hom → K),
      (∀ D', φ D' + loopForm r ξ (velocity (derivationT k K) (D.power l)) * D'.1 (η.hom s) =
        ξ.toFun n D') ∧ (∀ D', θ.toFun (toPoint n.map) D' = φ D') ∧ IsSchemeCovector β χ θ := by
  have : Algebra.Smooth k H := hG.1
  let c₀ : K := loopForm r ξ (velocity (derivationT k K) (D.power l))
  let v : tangentVectors n.map.hom →ₗ[K] K :=
    { toFun := fun D' => D'.1 (η.hom s)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f : tangentVectors n.map.hom →ₗ[K] K := ξ.toFun n
  obtain ⟨θ, hθ⟩ := exists_schemeCovector n.map (f - c₀ • v)
  refine ⟨θ, _, fun D' => sub_add_cancel (f D') (c₀ * v D'), hθ, ?_⟩
  obtain ⟨_, hpos⟩ := hb.isReduced_and_positiveRoots_eq hG
  have hl₁ : P.IsDominant l := (BorelTorus.isDominant_iff hev hpos).2 hl
  obtain ⟨r', hr'⟩ := exists_discFrame hU hs ht (x := pointUnder (openPoint hU) (Under.mk η))
    (fun _ _ => le_preimage_openPoint hU trivial) σ hst n hn
  obtain ⟨c, hc₁, hc₂⟩ := exists_arc_modifyingLoopsFor hG (α := α) (χ := χ) r r' ξ
  have hg₀ : OneLabel.HasLevel ρ N (ArcGroup.toLoopGroup k H K c⁻¹ * D.power l) :=
    OneLabel.HasLevel.toLoopGroup_mul (R := .of k K) hN c⁻¹
  have e (g : LoopGroup k H K) : (ArcGroup.toLoopGroup k H K c⁻¹ * D.power l)⁻¹ * g =
      (D.power l)⁻¹ * (ArcGroup.toLoopGroup k H K c * g) := by
    rw [map_inv]
    group
  have hv : loopForm r' ξ (velocity (derivationT k K)
      (ArcGroup.toLoopGroup k H K c⁻¹ * D.power l)) = c₀ := by
    rw [hc₂, map_inv, mul_inv_cancel_left]
  have hθ' (D' : tangentVectors n.map.hom) (a : K) (ha : ξ.toFun n D' = a) :
      θ.toFun (toPoint n.map) D' = a - D'.1 (curveValue
        (pointUnder (openPoint hU) (Under.mk η)) (fun _ _ => le_preimage_openPoint hU trivial) s) *
          c₀ := by
    have h₁ : θ.toFun (toPoint n.map) D' = f D' - c₀ * (D'.1 (η.hom s) : K) := hθ D'
    refine h₁.trans (congrArg₂ (fun a b : K => a - b) ha ((mul_comm _ _).trans
      (congrArg (fun a : K => a * c₀) (congrArg D'.1 ?_))))
    exact (curveValue_pointUnder hU η (fun _ _ => le_preimage_openPoint hU trivial) s).symm
  obtain ⟨b₁, hb₁, hb₂⟩ := exists_motion hs (η ≫ n.map)
  have hb₃ : (b₁.hom (curveValue (R := .of k Γ(X.left, U)) (openPoint hU)
      (le_preimage_openPoint hU) s) : DualNumber K).snd = 1 :=
    (congrArg (fun a => (b₁.hom a : DualNumber K).snd) (curveValue_openPoint hU _ s)).trans hb₂
  have : IsOpenImmersion (openPoint hU).left := inferInstanceAs (IsOpenImmersion hU.fromSpec)
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have := smooth_of_isOpenImmersion (openPoint hU)
  refine isSchemeCovector_of_modification σ hU hs _ hG hl₁ hg₀ (r := r') (ξ := ξ)
    (Q₀ := fun g => loopForm r' ξ (velocity (derivationT k K) g) = c₀) hε hγ hE hJ hval
    (hσ.staysVersal hm.le) ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨q, rfl⟩
    obtain rfl : q = IsLocalRing.closedPoint K := Subsingleton.elim (α := PrimeSpectrum K) _ _
    exact (windowPoint_mem_schubertCell_iff hG hl₁ hg₀).2 ⟨c⁻¹, 1, by
      rw [map_one, mul_one, power_eq_loopTranslation_of_cell hD hev]⟩
  · refine (hc₁ _).2 ?_
    rwa [map_inv, mul_inv_cancel_left]
  · intro Q₁ B _ ρ' σ' _ g hg hgl hQ e he g₁ hg₁ c' hc' F Φ hΦ
    exact exists_hom_agrees_of_cell hG hl₁ hr' hst hn (hv.symm ▸ hθ') ρ' σ' hg hgl hQ e he hg₁ c'
      hc' F Φ hΦ
  · intro Q₁ B ρ' σ' hsm g hgN hg e he g₁ hg₁ F
    exact exists_hom_isMoved_of_motion (C := .of k Γ(X.left, U)) (ν := openPoint hU)
      (hν := le_preimage_openPoint hU) (c := c₀) hσ hm.le hr' hst hn hsm hgN hg he hg₁ F hθ' hb₁ hb₃
  · intro g hg hgN hgl hgv
    rw [e]
    refine h' _ ((hc₁ g).1 hg) ?_ ((hc₂ g).symm.trans hgv)
    obtain ⟨m', a, a', hm', hml, rfl⟩ := mem_boundedLoops_of_range_subset hG hD hev hb hl hgN hgl
    exact ⟨m', c * a, a', hm', hml, by simp only [map_mul, mul_assoc]⟩

end SatakeTheory.MainEquivalence

end
