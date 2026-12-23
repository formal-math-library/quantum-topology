import Canon.Lemmas.LanglandsStatement.Satake.CellIntersectionCohomology
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.ModifyingLoops
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ChartCovectors
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LoopSupport
import Canon.Lemmas.MainEquivalence.Hecke.SchubertLoops
import Canon.Lemmas.MainEquivalence.Uniformisation.FrameChanges

/-!
# Covectors of a value of a Hecke functor at an orbit

Let a value of a Hecke functor on a chart of the stack of bundles be given by the crystal of an
orbit. If one loop of the inverse orbit modifies a bundle with a covector, and the number of its
velocity singles it out, then the value has the covector that the modification gives.

## Main result

* `SatakeTheory.MainEquivalence.isSchemeCovector_of_modification`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
  DerivedGeometry.Prestack LanglandsStatement ClassicalLanglands LanglandsTheory LanglandsSpectral
  MonoidalCategory CartesianMonoidalCategory SatakeTheory.CoarseFunctor SatakeTheory.OneLabel Opposite
  HopfAlgebra

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Algebra.FinitePresentation k H]
  {L : StackLine (bunStack X (hopfGroup k H))} {ρ : MatrixRealisation k H} {N : ℕ}
  {A : Type u} [CommRing A] [Algebra k A]
  {F : StableHomotopy (isStableCategory_halfTwisted L)}
  {P : SquareRootPoint L} {x : testScheme P.point.algebra ⟶ X} (σ : PointSection P.point x)
  {V : X.left.Opens} {s' : Γ(X.left, V)} (hV : IsAffineOpen V) (hs' : IsCoordinate X.hom s')
  (hx : ⊤ ≤ x.left ⁻¹ᵁ V)
  {E : SchemeCrystals (ρ.latticeAmbient N k ⊗ testScheme P.point.algebra)}

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {B₀ : HopfAlgebra.BorelTorus k H Λ} {l : Λ →+ ℤ} (hl : B₀.IsDominant l)
  {J : SchemeCrystals (ρ.latticeAmbient N k)} {γ : A →ₐ[k] End E}
  {α : A →ₐ[k] End ((ofHalfTwisted L).obj F)} [IsNoetherianRing A]
  [Algebra.Smooth k P.point.algebra] {K : Type u} [Field K]
  [IsAlgClosed K] [Algebra k K] {χ : A →ₐ[k] K} {z : P.point.algebra ⟶ .of k K}
  {θ : FunctorCovector (F := (Scheme.schemePoints (.of k)).obj (testScheme P.point.algebra))
    (testHom z)}
  {g₀ : LoopGroup k H (CommAlgCat.of k K)} (hg₀ : OneLabel.HasLevel ρ N g₀)
  {y₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t₀ : X.left.presheaf.stalk (ratPointImage y₀)} {ht₀ : IsUniformizerAt y₀ t₀}
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k K)))}
  {r : DiscFrame ht₀ ⟨.of k K, T⟩}
  {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k K, T⟩ : BunPoint X (hopfGroup k H))}
  {Q₀ : LoopGroup k H (CommAlgCat.of k K) → Prop}

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [IsSmoothProjectiveCurve X.hom]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- Covectors that agree have isomorphic covectors that agree. -/
theorem agrees_comp {K R : CommAlgCat.{u} k} {Q : BunPoint X (hopfGroup k H)}
    {T T' : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op K))}
    {u : Q ⟶ (⟨K, T⟩ : BunPoint X (hopfGroup k H))}
    {w : (⟨K, T⟩ : BunPoint X (hopfGroup k H)) ⟶ (⟨K, T'⟩ : BunPoint X (hopfGroup k H))}
    (hw : w.map = 𝟙 K)
    {Φ : Covector (X := bunStack X (hopfGroup k H)) (⟨K, T⟩ : BunPoint X (hopfGroup k H))}
    {Φ' : Covector (X := bunStack X (hopfGroup k H)) (⟨K, T'⟩ : BunPoint X (hopfGroup k H))}
    (h : Φ.IsMap w Φ') {σ' : R ⟶ Q.algebra} {z : R ⟶ K}
    {θ : FunctorCovector (F := (Scheme.schemePoints (.of k)).obj (testScheme R)) (testHom z)}
    (hA : Agrees (W := bunStack X (hopfGroup k H)) σ' u Φ θ) :
    Agrees (W := bunStack X (hopfGroup k H)) σ' (u ≫ w) Φ' θ := by
  intro D D' hD
  have hu : (u ≫ w).map = u.map := (congrArg (u.map ≫ ·) hw).trans (Category.comp_id _)
  let D₀ : Q.algebra →ₗ[k] K := D.1
  let D₁ : tangentVectors ((bunStack X (hopfGroup k H)).p.map u).hom := ⟨D.1, fun a b =>
    (D.2 a b).trans (congrArg (fun f : Q.algebra ⟶ K => f.hom a * D₀ b + f.hom b * D₀ a) hu)⟩
  have h₁ := h.apply (g := u) rfl D₁
  have h₂ : tangentPush w rfl D₁ = D :=
    Subtype.ext (LinearMap.ext fun a => congrArg (fun f : K ⟶ K => f.hom (D.1 a)) hw)
  rw [h₂] at h₁
  exact h₁.trans ((congrArg (fun f : K ⟶ K => f.hom (Φ.toFun u D₁)) hw).trans (hA D₁ D' hD))

include hG hl in
/-- **Theorem H at an orbit.** -/
theorem isSchemeCovector_of_modification [IsDomain (CommAlgCat.of k K)]
    {M : SchemeCrystals (testScheme P.point.algebra)} {β : A →ₐ[k] End M}
    {η : E ⟶ (schemeInverse (snd (ρ.latticeAmbient N k) (testScheme P.point.algebra))).obj M}
    (hη : (schemeInverse (snd (ρ.latticeAmbient N k)
      (testScheme P.point.algebra))).IsUniversalArrowTo η)
    (hγ : ∀ r, (γ r : E ⟶ E) ≫ η = η ≫ (schemeInverse (snd (ρ.latticeAmbient N k)
      (testScheme P.point.algebra))).map (β r : M ⟶ M))
    (hE : vanishesOff _ (loopClosed (testScheme P.point.algebra) ρ N) E)
    (hJ : IsOrbitCrystal B₀ (-l) J) (hval : HasLoopValues σ hV hs' hx J γ α)
    (hver : StaysVersal ρ N σ hV hs' hx)
    (hcell : Set.range (loopPointOver hg₀).left ⊆ ρ.schubertCell B₀ N l)
    (hmod : g₀ ∈ modifyingLoopsFor (E := ⟨.of k K, T⟩) α χ r ξ)
    (h₁ : ∀ {Q : BunPoint X (hopfGroup k H)} {B : CommAlgCat.{u} k} [Algebra.Smooth k B]
      (ρ' : B ⟶ Q.algebra) (σ' : P.point.algebra ⟶ Q.algebra),
      (Algebra.TensorProduct.productMap ρ'.hom σ'.hom).toRingHom.Smooth →
      ∀ {g : LoopGroup k H B} (hg : OneLabel.HasLevel ρ N g),
        Set.range (loopPointOver hg).left ⊆ ρ.schubertCell B₀ N l →
      IsChangedBy hV hs' hx σ σ' ((loopGroupPresheaf k H).map ρ' g) →
      ∀ e : Q.algebra ⟶ .of k K, σ' ≫ e = z → ∀ {g₁ : LoopGroup k H (CommAlgCat.of k K)},
        (loopGroupPresheaf k H).map (ρ' ≫ e) g = g₁ →
      ∀ c : ArcGroup k H (CommAlgCat.of k K), g₀ * ArcGroup.toLoopGroup k H _ c = g₁ → ∀
        (G : Glueing (r.offPoint.move (loopSection k H (.of k K) g₁)))
        (Φ : Covector (X := bunStack X (hopfGroup k H)) G.toBun),
        IsMoved (E := ⟨.of k K, T⟩) r ξ g₁ Φ → ∃ u : Q ⟶ G.toBun, u.map = e ∧
          Agrees (W := bunStack X (hopfGroup k H)) σ' u Φ θ)
    (h₂ : ∀ {Q : BunPoint X (hopfGroup k H)} {B : CommAlgCat.{u} k} (ρ' : B ⟶ Q.algebra)
      (σ' : P.point.algebra ⟶ Q.algebra),
      (Algebra.TensorProduct.productMap ρ'.hom σ'.hom).toRingHom.Smooth →
      ∀ {g : LoopGroup k H B}, OneLabel.HasLevel ρ N g →
      IsChangedBy hV hs' hx σ σ' ((loopGroupPresheaf k H).map ρ' g) →
      ∀ e : Q.algebra ⟶ .of k K, σ' ≫ e = z → ∀ {g₁ : LoopGroup k H (CommAlgCat.of k K)},
        (loopGroupPresheaf k H).map (ρ' ≫ e) g = g₁ →
      ∀ G : Glueing (r.offPoint.move (loopSection k H (.of k K) g₁)), ∃ u : Q ⟶ G.toBun,
        u.map = e ∧ ∀ Φ : Covector (X := bunStack X (hopfGroup k H)) G.toBun,
          AgreesAlong (W := bunStack X (hopfGroup k H)) ρ' σ' u Φ θ →
            IsMoved (E := ⟨.of k K, T⟩) r ξ g₁ Φ ∧ Q₀ g₁)
    (huniq : ∀ g ∈ modifyingLoopsFor (E := ⟨.of k K, T⟩) α χ r ξ, ∀ hg : OneLabel.HasLevel ρ N g,
      Set.range (loopPointOver hg).left ⊆ ρ.schubertVariety B₀ N l → Q₀ g →
        g₀⁻¹ * g ∈ (ArcGroup.toLoopGroup k H K).range) :
    IsSchemeCovector β χ θ := by
  obtain ⟨⟨T₁, o₁, f₁, hf₁, hc₁⟩, Φ, hΦ, hΦ'⟩ := hmod
  obtain ⟨Y, b, hY, hb, hb'⟩ := ρ.exists_smooth_immersion_schubertCell (N := N) hG B₀ hl
  have : AlgebraicGeometry.IsReduced (testScheme (.of k K)).left :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of K)))
  obtain ⟨y, hy⟩ := exists_lift_over_of_range_subset b (loopPointOver hg₀) (hcell.trans hb'.ge)
  refine isSchemeCovector_of_hasLoopValues σ hV hs' hx hG (K := K) (T := T₁) (T' := T) (r := r)
    (D := fun g G Φ => IsMoved (E := ⟨.of k K, T⟩) r ξ g Φ ∧ Q₀ g) hη hγ hval hver
    (isClosed_closure (s := ρ.schubertPoints B₀ N l))
    (vanishesOff_of_hasLoopValues hG hl hJ hE hval) (hasLoops_schubertVariety hG B₀ l)
    (isClosed_closure.isOpen_compl) hb' hy (fun g hg hg' h => hJ.isUnit _
      ((range_subset_schubertCell_neg_iff hG hl hg hg').2 (h.trans hb'.le))) hΦ' ?_ ?_ ?_
  · intro Q B _ ρ' σ' hsm g hg hr hc e hz c hg₁
    obtain ⟨G₁⟩ := Glueing.nonempty (r.offPoint.move
      (loopSection k H (.of k K) (g₀ * ArcGroup.toLoopGroup k H _ c)))
    obtain ⟨Φ₁, v, hv, hv', h⟩ := hΦ.exists_isMoved_mul hG c G₁
    have : IsIso (𝟙 (CommAlgCat.of k K)) := inferInstance
    obtain ⟨w, hw, hw'⟩ := exists_isMap_inv hv hv'
    obtain ⟨u, hu, hA⟩ := h₁ ρ' σ' hsm hg (hr.trans hb'.le) hc e hz hg₁.symm c rfl G₁ Φ₁ h
    have hw : w.map = 𝟙 (CommAlgCat.of k K) := hw.trans IsIso.inv_id
    exact ⟨u ≫ w, ((congrArg (u.map ≫ ·) hw).trans (Category.comp_id _)).trans hu,
      agrees_comp hw hw' hA⟩
  · exact fun ρ' σ' hsm _ hg hc e hz _ hg₁ G => h₂ ρ' σ' hsm hg hc e hz hg₁ G
  · rintro g hg hr G Φ₁ ⟨h, hQ⟩ hΦ₁
    obtain ⟨c, hc⟩ := huniq g ⟨G, Φ₁, h, hΦ₁⟩ hg hr hQ
    exact ((loopPointOver_eq_iff hg₀ hg).2 ⟨c, by rw [hc, mul_inv_cancel_left]⟩).symm

end SatakeTheory.MainEquivalence

end
