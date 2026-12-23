import Canon.Lemmas.MainEquivalence.Covectors.Proofs.AffineCovectors
import Canon.Lemmas.MainEquivalence.DirectImages.AffineCover
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.SingleLocalPoints
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ChartModifications
import Canon.Lemmas.MainEquivalence.ProjectiveLine.Proofs.LineFactor

/-!
# Covectors of a value of a Hecke functor on a chart

Let a value of a Hecke functor on a chart of the stack of bundles be the direct image of a crystal
that is given by `F` along loops, and that is a twist of `F` near a smooth open part of its support.
If one loop there changes the bundle into one with a covector of `F`, and no other loop does, then
the direct image has the corresponding covector.

## Main result

* `SatakeTheory.MainEquivalence.isSchemeCovector_of_hasLoopValues`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
  DerivedGeometry.Prestack LanglandsStatement ClassicalLanglands LanglandsTheory LanglandsSpectral
  MonoidalCategory CartesianMonoidalCategory SatakeTheory.CoarseFunctor SatakeTheory.OneLabel Opposite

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
  {J : SchemeCrystals (ρ.latticeAmbient N k)} {γ : A →ₐ[k] End E}
  {α : A →ₐ[k] End ((ofHalfTwisted L).obj F)} [IsNoetherianRing A]
  [Algebra.Smooth k P.point.algebra] {S : Set (ρ.latticeAmbient N k).left} {K : Type u} [Field K]
  [IsAlgClosed K] [Algebra k K] {χ : A →ₐ[k] K} {z : P.point.algebra ⟶ .of k K}
  {θ : FunctorCovector (F := (Scheme.schemePoints (.of k)).obj (testScheme P.point.algebra))
    (testHom z)}
  {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] {b : Y ⟶ ρ.latticeAmbient N k}
  [IsImmersion b.left] {O : Set (ρ.latticeAmbient N k).left}
  {g₀ : LoopGroup k H (CommAlgCat.of k K)} {hg₀ : OneLabel.HasLevel ρ N g₀}
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k K)))}
  {Φ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k K, T⟩ : BunPoint X (hopfGroup k H))}

include hG in
/-- **Extensions by zero near the open orbit** have the covector. -/
theorem mem_characteristicPoints_of_hasLoopValues
    (hval : HasLoopValues σ hV hs' hx J γ α) (hdeep : StaysVersal ρ N σ hV hs' hx) (hS : IsClosed S)
    (hE : vanishesOff (ρ.latticeAmbient N k ⊗ testScheme P.point.algebra)
      ((fst (ρ.latticeAmbient N k) (testScheme P.point.algebra)).left ⁻¹' S) E)
    (hloop : HasLoops (H := H) S) (hO : IsOpen O) (hb : Set.range b.left = S ∩ O)
    {y : testScheme (.of k K) ⟶ Y} (hy : y ≫ b = loopPointOver hg₀)
    (hJ : ∀ {B : CommAlgCat.{u} k} [_root_.IsReduced B] (g : LoopGroup k H B)
      (hg : OneLabel.HasLevel ρ N g) (hg' : OneLabel.HasLevel ρ N g⁻¹),
        Set.range (loopPointOver hg).left ⊆ Set.range b.left →
        IsUnit (toSkeleton ((toSheafColours _).obj ((schemeInverse (loopPointOver hg')).obj J))))
    (hΦ : IsCovectorFor (x := (⟨.of k K, T⟩ : BunPoint X (hopfGroup k H))) α χ Φ)
    (hU : ∀ {Q : BunPoint X (hopfGroup k H)} {B : CommAlgCat.{u} k} [Algebra.Smooth k B]
      (ρ' : B ⟶ Q.algebra) (σ' : P.point.algebra ⟶ Q.algebra),
      (Algebra.TensorProduct.productMap ρ'.hom σ'.hom).toRingHom.Smooth →
      ∀ {g : LoopGroup k H B} (hg : OneLabel.HasLevel ρ N g),
        Set.range (loopPointOver hg).left ⊆ Set.range b.left →
      IsChangedBy hV hs' hx σ σ' ((loopGroupPresheaf k H).map ρ' g) →
      ∀ e : Q.algebra ⟶ .of k K, σ' ≫ e = z → ∀ c : ArcGroup k H (CommAlgCat.of k K),
        g₀ * ArcGroup.toLoopGroup k H _ c = (loopGroupPresheaf k H).map (ρ' ≫ e) g →
      ∃ u : Q ⟶ (⟨.of k K, T⟩ : BunPoint X (hopfGroup k H)), u.map = e ∧
        Agrees (W := bunStack X (hopfGroup k H)) σ' u Φ θ)
    {C V : Over (Spec (CommRingCat.of k))} [IsAffine C.left] [Smooth C.hom] {i : V ⟶ C}
    {a : V ⟶ ρ.latticeAmbient N k} [IsClosedImmersion i.left] [IsOpenImmersion a.left]
    {G : SchemeCrystals (C ⊗ testScheme P.point.algebra)} {δ : A →ₐ[k] End G}
    (e : (schemeInverse (i ▷ testScheme P.point.algebra)).obj G ≅
      (schemeInverse (a ▷ testScheme P.point.algebra)).obj E)
    (he : ∀ r, (schemeInverse (i ▷ testScheme P.point.algebra)).map (δ r) ≫ e.hom =
      e.hom ≫ (schemeInverse (a ▷ testScheme P.point.algebra)).map (γ r))
    (hG' : vanishesOff (C ⊗ testScheme P.point.algebra)
      (Set.range (i ▷ testScheme P.point.algebra).left) G)
    {v : testScheme (.of k K) ⟶ V ⊗ testScheme P.point.algebra}
    (hv : v ≫ a ▷ testScheme P.point.algebra = lift (loopPointOver hg₀) (testHom z)) :
    v ≫ i ▷ testScheme P.point.algebra ∈ Joint.characteristicPoints
      ((Scheme.schemePoints (.of k)).map (snd C (testScheme P.point.algebra))) δ χ θ := by
  have hK : IsField (CommAlgCat.of k K) := Field.toIsField K
  have : IsDomain (CommAlgCat.of k K) := hK.isDomain
  let b₀ : BunPoint X (hopfGroup k H) := ⟨.of k K, T⟩
  obtain ⟨⟨_, M, hM, sq, hsq⟩, rfl⟩ := exists_squareRootPoint_of_isField L (b := b₀) hK
  let x₀ : SquareRootPoint L := ⟨b₀, M, hM, sq, hsq⟩
  have : IsDomain ((squareRootGerbe L).p.obj x₀) := hK.isDomain
  refine mem_characteristicPoints_of_isTwistAlong (W := squareRootGerbe L) (x := x₀)
    (F := (ofHalfTwisted L).obj F) (α := α) hS hE hK
    (hasAffineDiagonal_squareRootGerbe L) (fun p => IsAlgClosed.splits (k := K) p) hO hb (y := y)
    (hy.trans (lift_fst _ _).symm) (lift_snd _ _) (fun B l t hl ht => ?_) e he hG' hv
  have : Algebra.Smooth k B := smooth_of_isOpenImmersion l
  have : _root_.IsReduced B := isReduced_of_smooth k B
  have hr : Set.range (l ≫ b).left ⊆ Set.range b.left := by
    rintro _ ⟨p, rfl⟩
    exact ⟨l.left p, rfl⟩
  obtain ⟨f, hf, g, hg, e₁⟩ := hloop (l ≫ b) (hr.trans (hb ▸ Set.inter_subset_left))
    (PrimeSpectrum.comap t.hom.toRingHom ⊥)
  obtain ⟨t, rfl⟩ := exists_toAway_comp_eq t (f := f) (isUnit_iff_ne_zero (G₀ := K).2 hf)
  obtain ⟨w, ρ', σ', e', rfl, hz, hsm, hc, i', hi⟩ := hval g hg ⟨hg.2, (inv_inv g).symm ▸ hg.1⟩ t z
  have hrg : Set.range (loopPointOver hg).left ⊆ Set.range b.left := by
    rw [e₁]
    rintro _ ⟨p, rfl⟩
    exact ⟨l.left ((testHom (toAway f)).left p), rfl⟩
  obtain ⟨c, hc'⟩ := (loopPointOver_eq_iff hg₀ (hg.push (ρ' ≫ e'))).1 (hy.symm.trans
    ((congrArg (· ≫ b) ht.symm).trans ((Category.assoc _ _ _).trans
      ((testHom_comp_toAway rfl (l ≫ b)).symm.trans ((congrArg (_ ≫ ·) e₁.symm).trans
        (map_loopPointOver hg _))))))
  have : Algebra.Smooth k (awayAlgebra f) := .comp k B (Localization.Away f)
  obtain ⟨u, hu, hA⟩ := hU ρ' σ' hsm hg hrg hc e' hz c
    (hc'.trans (DiscChange.loops_ofUnit_one _ g))
  obtain ⟨m, rfl⟩ := exists_root_hom (P := w) (Q := x₀) (K := K) (RingEquiv.refl K) u
  exact ⟨f, w, ρ', σ', m, congrArg (fun e => toAway f ≫ ρ' ≫ e) hu, (congrArg (σ' ≫ ·) hu).trans hz,
    ⟨hsm, (hdeep g hg ρ' σ' hsm hc).squareRootGerbe two_ne_zero.isUnit,
      e₁ ▸ ⟨⟨_, hJ g hg _ hrg⟩, i', hi⟩⟩, _, hΦ.isCharacteristic (Q := x₀) hG hK, hA⟩

variable {y₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t₀ : X.left.presheaf.stalk (ratPointImage y₀)} {ht₀ : IsUniformizerAt y₀ t₀}
  {T' : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k K)))}
  {r : DiscFrame ht₀ ⟨.of k K, T'⟩}
  {D : ∀ (g : LoopGroup k H (CommAlgCat.of k K))
    (G : Glueing (r.offPoint.move (loopSection k H (.of k K) g))),
      Covector (X := bunStack X (hopfGroup k H)) G.toBun → Prop}

include hG in
/-- **Theorem H on a chart.** -/
theorem isSchemeCovector_of_hasLoopValues [IsDomain (CommAlgCat.of k K)]
    {M : SchemeCrystals (testScheme P.point.algebra)} {β : A →ₐ[k] End M}
    {η : E ⟶ (schemeInverse (snd (ρ.latticeAmbient N k) (testScheme P.point.algebra))).obj M}
    (hη : (schemeInverse (snd (ρ.latticeAmbient N k)
      (testScheme P.point.algebra))).IsUniversalArrowTo η)
    (hγ : ∀ r, (γ r : E ⟶ E) ≫ η = η ≫ (schemeInverse (snd (ρ.latticeAmbient N k)
      (testScheme P.point.algebra))).map (β r : M ⟶ M))
    (hval : HasLoopValues σ hV hs' hx J γ α) (hdeep : StaysVersal ρ N σ hV hs' hx) (hS : IsClosed S)
    (hE : vanishesOff (ρ.latticeAmbient N k ⊗ testScheme P.point.algebra)
      ((fst (ρ.latticeAmbient N k) (testScheme P.point.algebra)).left ⁻¹' S) E)
    (hloop : HasLoops (H := H) S) (hO : IsOpen O) (hb : Set.range b.left = S ∩ O)
    {y : testScheme (.of k K) ⟶ Y} (hy : y ≫ b = loopPointOver hg₀)
    (hJ : ∀ {B : CommAlgCat.{u} k} [_root_.IsReduced B] (g : LoopGroup k H B)
      (hg : OneLabel.HasLevel ρ N g) (hg' : OneLabel.HasLevel ρ N g⁻¹),
        Set.range (loopPointOver hg).left ⊆ Set.range b.left →
        IsUnit (toSkeleton ((toSheafColours _).obj ((schemeInverse (loopPointOver hg')).obj J))))
    (hΦ : IsCovectorFor (x := (⟨.of k K, T⟩ : BunPoint X (hopfGroup k H))) α χ Φ)
    (hU : ∀ {Q : BunPoint X (hopfGroup k H)} {B : CommAlgCat.{u} k} [Algebra.Smooth k B]
      (ρ' : B ⟶ Q.algebra) (σ' : P.point.algebra ⟶ Q.algebra),
      (Algebra.TensorProduct.productMap ρ'.hom σ'.hom).toRingHom.Smooth →
      ∀ {g : LoopGroup k H B} (hg : OneLabel.HasLevel ρ N g),
        Set.range (loopPointOver hg).left ⊆ Set.range b.left →
      IsChangedBy hV hs' hx σ σ' ((loopGroupPresheaf k H).map ρ' g) →
      ∀ e : Q.algebra ⟶ .of k K, σ' ≫ e = z → ∀ c : ArcGroup k H (CommAlgCat.of k K),
        g₀ * ArcGroup.toLoopGroup k H _ c = (loopGroupPresheaf k H).map (ρ' ≫ e) g →
      ∃ u : Q ⟶ (⟨.of k K, T⟩ : BunPoint X (hopfGroup k H)), u.map = e ∧
        Agrees (W := bunStack X (hopfGroup k H)) σ' u Φ θ)
    (hU' : ∀ {Q : BunPoint X (hopfGroup k H)} {B : CommAlgCat.{u} k} (ρ' : B ⟶ Q.algebra)
      (σ' : P.point.algebra ⟶ Q.algebra),
      (Algebra.TensorProduct.productMap ρ'.hom σ'.hom).toRingHom.Smooth →
      ∀ {g : LoopGroup k H B}, OneLabel.HasLevel ρ N g →
        IsChangedBy hV hs' hx σ σ' ((loopGroupPresheaf k H).map ρ' g) →
      ∀ e : Q.algebra ⟶ .of k K, σ' ≫ e = z → ∀ {g₀ : LoopGroup k H (CommAlgCat.of k K)},
        (loopGroupPresheaf k H).map (ρ' ≫ e) g = g₀ →
      ∀ G : Glueing (r.offPoint.move (loopSection k H (.of k K) g₀)), ∃ u : Q ⟶ G.toBun,
        u.map = e ∧ ∀ Φ : Covector (X := bunStack X (hopfGroup k H)) G.toBun,
          AgreesAlong (W := bunStack X (hopfGroup k H)) ρ' σ' u Φ θ → D g₀ G Φ)
    (huniq : ∀ {g : LoopGroup k H (CommAlgCat.of k K)} (hg : OneLabel.HasLevel ρ N g),
      Set.range (loopPointOver hg).left ⊆ S →
      ∀ (G : Glueing (r.offPoint.move (loopSection k H (.of k K) g)))
        (Φ : Covector (X := bunStack X (hopfGroup k H)) G.toBun), D g G Φ →
          IsCovectorFor (x := G.toBun) α χ Φ → loopPointOver hg = loopPointOver hg₀) :
    IsSchemeCovector β χ θ := by
  have := ρ.isProper_latticeAmbient N k
  have := ρ.smooth_latticeAmbient N k
  have : Smooth (testScheme P.point.algebra).hom :=
    HasRingHomProperty.Spec_iff.2 (RingHom.smooth_algebraMap.2 inferInstance)
  obtain ⟨n, U, hU₀, hU₁⟩ := ρ.exists_affineOpens_latticeAmbient N (loopPointOver hg₀).left
  refine isCharacteristic_of_localPoints (E := E) (γ := γ)
    (Joint.isCovectorFactor_projectiveLine k) hη hγ
    (s := lift (loopPointOver hg₀) (testHom z)) ?_ (U := U) ?_ hU₁ ?_
  · intro s hs
    obtain ⟨g, hg, rfl, hgS, G, Φ, hD, hΦ⟩ := exists_modification_of_mem_localPoints σ hV hs' hx hG
      hval hdeep hS hE hloop hU' hs
    rw [huniq hg hgS G Φ hD hΦ]
    rfl
  · rwa [lift_fst]
  · intro C V i a G δ e v _ _ _ _ hv hG' he
    exact mem_characteristicPoints_of_hasLoopValues σ hV hs' hx hG hval hdeep hS hE hloop hO hb
      hy hJ hΦ hU e he hG' hv

end SatakeTheory.MainEquivalence

end
