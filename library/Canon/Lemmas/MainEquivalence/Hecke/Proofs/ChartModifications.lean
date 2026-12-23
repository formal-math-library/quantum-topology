import Canon.Lemmas.MainEquivalence.Covectors.Proofs.GerbeCharts
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.RootMaps
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.SupportedCovectors
import Canon.Lemmas.MainEquivalence.Hecke.LatticeLoops
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LoopValues
import Canon.Lemmas.MainEquivalence.Levels.RootLifting
import Canon.Lemmas.MainEquivalence.Uniformisation.MovedCovectors
import Canon.Lemmas.SatakeTheory.Existence.Values.SmoothOverReduced

/-!
# Local points of a covector are modifications

Let a value of a Hecke functor on a chart of the stack of bundles be the direct image of a crystal
that is given by `F` along loops.  The local points of a covector are then lattices of loops that
change the bundle into one with a covector of `F`.

## Main result

* `SatakeTheory.MainEquivalence.exists_modification_of_mem_localPoints`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
  DerivedGeometry.Prestack LanglandsStatement ClassicalLanglands LanglandsTheory LanglandsSpectral
  MonoidalCategory CartesianMonoidalCategory SatakeTheory.CoarseFunctor SatakeTheory.OneLabel Opposite

namespace SatakeTheory.MainEquivalence

/-- Local points lie over the point of the covector and over the support of the crystal. -/
theorem range_subset_of_mem_localPoints {k : Type u} [Field k] [CharZero k]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A] {R : CommAlgCat.{u} k}
    [Algebra.Smooth k R] {T : Over (Spec (CommRingCat.of k))} {S : Set T.left} (hS : IsClosed S)
    {E : SchemeCrystals (T ⊗ testScheme R)} {γ : A →ₐ[k] End E}
    (hE : vanishesOff (T ⊗ testScheme R) ((fst T (testScheme R)).left ⁻¹' S) E)
    {K : CommAlgCat.{u} k} [IsDomain K] (hK : IsField K) {χ : A →ₐ[k] K} {z : R ⟶ K}
    {θ : FunctorCovector (F := (Scheme.schemePoints (.of k)).obj (testScheme R)) (testHom z)}
    {s : testScheme K ⟶ T ⊗ testScheme R} (hs : s ∈ localPoints γ χ θ) :
    Set.range (s ≫ fst _ _).left ⊆ S ∧ s ≫ snd _ _ = testHom z := by
  obtain ⟨C, V, i, a, G, δ, v, hC, hC', hi, rfl, hG, hm, hv⟩ := hs
  change testScheme K ⟶ V ⊗ testScheme R at v
  have hCR := smooth_tensor_testScheme C R
  have hCR' := isSeparated_tensor_testScheme C R
  have hr := hm.range_subset hG hS hE hK hv
  refine ⟨?_, ?_⟩
  · have e : (v ≫ a ▷ testScheme R) ≫ fst T (testScheme R) = v ≫ fst V (testScheme R) ≫ a := by simp
    rw [e]
    exact hr
  · have h : (v ≫ i ▷ testScheme R) ≫ snd C (testScheme R) = testHom z := hv.1
    rw [← h]
    simp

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

section Reframe

variable {K : CommAlgCat.{u} k}
  {y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage y)}
  {ht : IsUniformizerAt y t} {R : OffPoint (hopfGroup k H) (pointCover ht)}
  {g g' : LoopGroup k H R.algebra}

/-- A glued bundle for another loop with the same lattice. -/
def reframeLoop (G : Glueing (R.move (loopSection k H R.algebra g))) (c : ArcGroup k H R.algebra)
    (h : g * ArcGroup.toLoopGroup k H R.algebra c = g') :
    Glueing (R.move (loopSection k H R.algebra g')) :=
  let G' := G.reframe (algHomEquivSpec c.val.ofConv)
    (loopSection_toLoopGroup k H R.algebra c).symm
  { torsor := G'.torsor
    off := G'.off
    frame := G'.frame
    frame_proj := G'.frame_proj
    comm := by
      refine Eq.trans (congrArg (· ≫ G'.off.hom) ?_) G'.comm
      subst h
      exact (congrArg (lift R.point · ≫ R.torsor.act) (loopSection_mul k H _ _ _)).trans
        (R.torsor.action.act_mul _ _ _) }

end Reframe

variable {J : SchemeCrystals (ρ.latticeAmbient N k)} {γ : A →ₐ[k] End E}
  {α : A →ₐ[k] End ((ofHalfTwisted L).obj F)} [IsNoetherianRing A]
  [Algebra.Smooth k P.point.algebra] {S : Set (ρ.latticeAmbient N k).left} {K : Type u} [Field K]
  [IsAlgClosed K] [Algebra k K] {χ : A →ₐ[k] K} {z : P.point.algebra ⟶ .of k K}
  {θ : FunctorCovector (F := (Scheme.schemePoints (.of k)).obj (testScheme P.point.algebra))
    (testHom z)}
  {y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage y)}
  {ht : IsUniformizerAt y t}
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k K)))}
  {r : DiscFrame ht ⟨.of k K, T⟩}
  {C : ∀ (g : LoopGroup k H (CommAlgCat.of k K))
    (G : Glueing (r.offPoint.move (loopSection k H (.of k K) g))),
      Covector (X := bunStack X (hopfGroup k H)) G.toBun → Prop}

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)

include hG in
/-- **Local points are modifications.** -/
theorem exists_modification_of_mem_localPoints (hval : HasLoopValues σ hV hs' hx J γ α)
    (hdeep : StaysVersal ρ N σ hV hs' hx) (hS : IsClosed S)
    (hE : vanishesOff (ρ.latticeAmbient N k ⊗ testScheme P.point.algebra)
      ((fst (ρ.latticeAmbient N k) (testScheme P.point.algebra)).left ⁻¹' S) E)
    (hloop : HasLoops (H := H) S)
    (hU : ∀ {Q : BunPoint X (hopfGroup k H)} {B : CommAlgCat.{u} k} (ρ' : B ⟶ Q.algebra)
      (σ' : P.point.algebra ⟶ Q.algebra),
      (Algebra.TensorProduct.productMap ρ'.hom σ'.hom).toRingHom.Smooth →
      ∀ {g : LoopGroup k H B}, OneLabel.HasLevel ρ N g →
        IsChangedBy hV hs' hx σ σ' ((loopGroupPresheaf k H).map ρ' g) →
      ∀ e : Q.algebra ⟶ .of k K, σ' ≫ e = z → ∀ {g₀ : LoopGroup k H (CommAlgCat.of k K)},
        (loopGroupPresheaf k H).map (ρ' ≫ e) g = g₀ →
      ∀ G : Glueing (r.offPoint.move (loopSection k H (.of k K) g₀)), ∃ u : Q ⟶ G.toBun,
        u.map = e ∧ ∀ Φ : Covector (X := bunStack X (hopfGroup k H)) G.toBun,
          AgreesAlong (W := bunStack X (hopfGroup k H)) ρ' σ' u Φ θ → C g₀ G Φ)
    {s : testScheme (.of k K) ⟶ ρ.latticeAmbient N k ⊗ testScheme P.point.algebra}
    (hs : s ∈ localPoints γ χ θ) :
    ∃ (g : LoopGroup k H (CommAlgCat.of k K)) (hg : OneLabel.HasLevel ρ N g),
      s = lift (loopPointOver hg) (testHom z) ∧ Set.range (loopPointOver hg).left ⊆ S ∧
      ∃ (G : Glueing (r.offPoint.move (loopSection k H (.of k K) g)))
        (Φ : Covector (X := bunStack X (hopfGroup k H)) G.toBun),
        C g G Φ ∧ IsCovectorFor (x := G.toBun) α χ Φ := by
  have hK : IsField (CommAlgCat.of k K) := Field.toIsField K
  have : IsDomain (CommAlgCat.of k K) := hK.isDomain
  obtain ⟨hr, hsz⟩ := range_subset_of_mem_localPoints hS hE hK hs
  obtain ⟨g₁, hg₁, hs₁⟩ := hloop.exists_loop (s ≫ fst _ _) hr
  obtain ⟨T₁, o₁, f₁, hf₁, hc₁⟩ := Glueing.nonempty (r.offPoint.move (loopSection k H (.of k K) g₁))
  let b₁ : BunPoint X (hopfGroup k H) := ⟨.of k K, T₁⟩
  obtain ⟨⟨_, M, hM, sq, hsq⟩, rfl⟩ := exists_squareRootPoint_of_isField L (b := b₁) hK
  let x₀ : SquareRootPoint L := ⟨b₁, M, hM, sq, hsq⟩
  have : IsDomain ((squareRootGerbe L).p.obj x₀) := hK.isDomain
  have : IsLocalRing ((bunStack X (hopfGroup k H)).p.obj x₀.point) :=
    let := hK.toField
    inferInstanceAs (IsLocalRing (CommAlgCat.of k K))
  -- the conclusion from a covector of the changed bundle
  have fin {g₀ : LoopGroup k H (CommAlgCat.of k K)} (hg₀ : OneLabel.HasLevel ρ N g₀)
      (h₀ : loopPointOver hg₀ = loopPointOver hg₁)
      {w : SquareRootPoint L} {B : CommAlgCat.{u} k} (ρ' : B ⟶ w.point.algebra)
      (σ' : P.point.algebra ⟶ w.point.algebra)
      (hsm : (Algebra.TensorProduct.productMap ρ'.hom σ'.hom).toRingHom.Smooth)
      {g : LoopGroup k H B} (hl : OneLabel.HasLevel ρ N g)
      (hc : IsChangedBy hV hs' hx σ σ' ((loopGroupPresheaf k H).map ρ' g))
      (e : w.point.algebra ⟶ .of k K) (hz : σ' ≫ e = z)
      (hg : (loopGroupPresheaf k H).map (ρ' ≫ e) g = g₀) :
      ∃ u : w ⟶ x₀, u.point.map = e ∧ ∀ Φ : Covector (X := squareRootGerbe L) x₀,
        Joint.IsCharacteristic (X := squareRootGerbe L) (x := x₀) α χ Φ →
        AgreesAlong (W := squareRootGerbe L) ρ' σ' u Φ θ →
        ∃ (g : LoopGroup k H (CommAlgCat.of k K)) (hg : OneLabel.HasLevel ρ N g),
          s = lift (loopPointOver hg) (testHom z) ∧ Set.range (loopPointOver hg).left ⊆ S ∧
          ∃ (G : Glueing (r.offPoint.move (loopSection k H (.of k K) g)))
            (Φ : Covector (X := bunStack X (hopfGroup k H)) G.toBun),
            C g G Φ ∧ IsCovectorFor (x := G.toBun) α χ Φ := by
    obtain ⟨c, hc'⟩ := (loopPointOver_eq_iff hg₁ hg₀).1 h₀.symm
    obtain ⟨u, hu, hU⟩ := hU ρ' σ' hsm hl hc e hz hg (reframeLoop ⟨T₁, o₁, f₁, hf₁, hc₁⟩ c hc')
    obtain ⟨m, rfl⟩ := exists_root_hom (P := w) (Q := x₀) (K := K) (RingEquiv.refl K) u
    refine ⟨m, hu, fun Φ hΦ hA => ?_⟩
    obtain ⟨Φ, rfl⟩ := (bijective_rootCovector two_ne_zero.isUnit).2 Φ
    have e₁ : s ≫ fst _ _ = loopPointOver hg₀ := (h₀.trans hs₁).symm
    refine ⟨g₀, hg₀, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_, e₁ ▸ hr,
      reframeLoop ⟨T₁, o₁, f₁, hf₁, hc₁⟩ c hc', Φ, hU Φ hA, x₀, 𝟙 _, Φ,
      inferInstance, hK, Φ.isMap_id, ?_⟩
    · rw [lift_fst, e₁]
    · rw [lift_snd, hsz]
    · have e : ((bunStack X (hopfGroup k H)).p.map (𝟙 x₀.point)).hom.comp χ = χ := by
        rw [CategoryTheory.Functor.map_id]
        exact AlgHom.ext fun a => rfl
      exact e.symm ▸ hΦ
  have : IsLocalRing ((squareRootGerbe L).p.obj x₀) :=
    let := hK.toField
    inferInstanceAs (IsLocalRing (CommAlgCat.of k K))
  obtain ⟨w₁, n₁, c₁, g₁, hw₁, _⟩ := Joint.exists_chart hG x₀
  obtain ⟨B, w, a, ρ', σ', u, Φ, hQ, hΦ, hA⟩ := exists_covector_of_mem_localPoints
    (W := squareRootGerbe L) (x := x₀) (F := (ofHalfTwisted L).obj F) (α := α) hS hE hK
    (hasAffineDiagonal_squareRootGerbe L) hw₁ c₁ g₁
    (Q := fun B w a ρ' σ' u => ∀ Φ : Covector (X := squareRootGerbe L) x₀,
      Joint.IsCharacteristic (X := squareRootGerbe L) (x := x₀) α χ Φ →
      AgreesAlong (W := squareRootGerbe L) ρ' σ' u Φ θ →
      ∃ (g : LoopGroup k H (CommAlgCat.of k K)) (hg : OneLabel.HasLevel ρ N g),
        s = lift (loopPointOver hg) (testHom z) ∧ Set.range (loopPointOver hg).left ⊆ S ∧
        ∃ (G : Glueing (r.offPoint.move (loopSection k H (.of k K) g)))
          (Φ : Covector (X := bunStack X (hopfGroup k H)) G.toBun),
          C g G Φ ∧ IsCovectorFor (x := G.toBun) α χ Φ) hs fun B a b hB _ ha hb => by
    obtain ⟨f, hf, g, hg, e⟩ := hloop a ha (PrimeSpectrum.comap b.hom.toRingHom ⊥)
    obtain ⟨t, rfl⟩ := exists_toAway_comp_eq b (f := f)
      (isUnit_iff_ne_zero (G₀ := K).2 hf)
    obtain ⟨w, ρ', σ', e', rfl, hz, hsm, hc, i, hi⟩ := hval g hg ⟨hg.2, (inv_inv g).symm ▸ hg.1⟩ t z
    obtain ⟨u, rfl, hu⟩ := fin (hg.push (ρ' ≫ e')) ((map_loopPointOver hg _).symm.trans
      ((congrArg (_ ≫ ·) e).trans ((testHom_comp_toAway rfl a).trans (hb.trans hs₁.symm)))) ρ' σ'
        hsm hg hc e' hz (DiscChange.loops_ofUnit_one _ g).symm
    exact ⟨f, w, ρ', σ', u, rfl, hz, ⟨hsm, (hdeep g hg ρ' σ' hsm hc).squareRootGerbe
      two_ne_zero.isUnit, e ▸ ⟨_, i, hi⟩⟩, hu⟩
  exact hQ Φ hΦ hA

end SatakeTheory.MainEquivalence

end
