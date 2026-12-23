import Canon.Lemmas.MainEquivalence.HighestParts.LinearGroup
import Canon.Lemmas.MainEquivalence.HighestParts.MultipleParts
import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.GradedMaps
import Canon.Lemmas.MainEquivalence.HighestParts.SplitProjections
import Canon.Lemmas.MainEquivalence.LeviDatum.StandardStack
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.CharacterTwists
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.DeepLines
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.DeepParts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.EmptyWords
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.HighestValues
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordForms

/-!
# Sheaves of large degree on the local systems and words

Let `M` be a Levi subgroup of the dual group, with a character. The sheaves `Q n` of large degree on
the local systems of the dual group restrict to the powers `χ n` of the character on the local
systems of `M`. Products of `χ n` with words of labels are words of representations of `M`, and the
direct images of these are telescopes of the products of `Q n` with words.

## Main result

* `SatakeTheory.MainEquivalence.exists_wordSheaves`
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated MonoidalCategory AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement LanglandsSpectral.RankOne HopfAlgebra
  ClassicalLanglands SatakeTheory.Parabolic SatakeTheory.CoarseFunctor SatakeTheory.Tori FDComod
  _root_.MainEquivalence CurveField Filter Function TensorProduct
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open Triangulated.CompactThick (telescopeMap)

namespace SatakeTheory.MainEquivalence

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours isTriangulatedColours hasCoproductsColours

set_option maxHeartbeats 400000 in -- many hypotheses
/-- **Sheaves of large degree and words.** There are sheaves `Q n` on the local systems of the dual
group with maps from their restrictions to invertible sheaves `χ n` on the local systems of the Levi
subgroup.  Let `𝒪 n` be the crystals that vanish on the `n`-th open part.  For large `n` the maps
from a shift of the structure sheaf to products of `Q n` with values of bounded crystals are zero
for crystals without maps to `𝒪 n`, and they are maps from words for crystals in `𝒪 n`.  Products of
`χ n` with words are words of the highest parts, and the direct images of the latter are telescopes
of products of `Q n` with words. -/
theorem exists_wordSheaves {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
    {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}
    [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k Hd]
    [ConnectedSpace (PrimeSpectrum Hd)] (hG : HopfAlgebra.IsReductive k H)
    {P : HopfAlgebra.Pinning k H Λ} (hGd : HopfAlgebra.IsReductive k Hd)
    {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    (hη : IsClassifyingStack k Hd η)
    -- the Langlands functor
    {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    (hL : IsDetLine L) {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    (hcoeff : IsVacuumCoefficient P θ coeff)
    {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
    {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)}
    (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c)
    -- the parabolic subgroup of the dual group
    {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
    {l : Module.Dual ℤ Λ →+ ℤ} {π : Hd →ₐc[k] A} {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A}
    {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} (hD : IsLeviDatum Pd.torus l π ι ρ ζ)
    {BM : Prestack k} {ηM : classifyingPoints k B ⟶ BM.obj} (hηM : IsClassifyingStack k B ηM)
    (D : ParabolicStack π ι ρ η ηM) (x : point k ⟶ schemeDeRham X)
    (hE : D.HasEdges X x ζ (unitBijective e))
    -- the Levi subgroup of `G`
    {μ : Module.Dual ℤ Λ} (hμ : P.IsDominant μ.toAddMonoidHom)
    -- the character of `P`
    {α : Module.Dual ℤ Λ}
    (hα : α ∈ Pd.toBorelTorus.simpleRoots) (h₀ : 0 < l α)
    (h : ∀ β ∈ Pd.toBorelTorus.simpleRoots, β ≠ α → l β = 0)
    (hlμ : ∀ α ∈ Pd.positiveRoots, ∀ c, Pd.IsCoroot α c → (l α = 0 ↔ c μ = 0))
    {d : Hd} {g : GroupLike k (ParabolicFunctions Pd.torus l)} (hd : IsCellFunction Pd.torus l d g)
    (hdμ : Pd.torus d = AddMonoidAlgebra.single μ 1) (hg : IsGroupLikeElem k (ι (π d)))
    [SSet.Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    -- deep types
    {t : ℤ} (ht : Scheme.Modules.HasLineDegree X.hom θ t) {I F : Type u} [Finite I]
    [Algebra.FinitePresentation k H]
    {C₀ : CellDatum k H I Λ (Λ →+ ℤ)} [C₀.P.IsReduced] (hev : ∀ x l, C₀.P.toLinearMap x l = l x)
    {b : C₀.P.Base} {n : b.support → ℕ} (V : ∀ i : b.support, C₀.FundamentalRep b i (n i)) [Field F]
    [Algebra k F] [IsCurveField k F] {C : TwoChartCover X.hom}
    {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
    (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
    (R₀ : RootDecomposition P.torus C₀.P) (hC₀ : C₀.torus = P.torus) {j₀ : b.support}
    (hj₀ : μ (C₀.P.root j₀) < 0) (hj₀' : ∀ j ∈ b.support, j ≠ j₀ → μ (C₀.P.root j) = 0)
    (hb : leviBorelTorus hG (R₀.toBorelTorus P.isMaximalTorus b) μ.toAddMonoidHom =
      leviBorelTorus hG P.toBorelTorus μ.toAddMonoidHom)
    (β : CellDatum.DeepTypes V (t • ∑ᶠ β ∈ P.toBorelTorus.positiveCoroots, (β : Λ →+ ℤ))
      μ.toAddMonoidHom j₀)
    (D₀ : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus)
      (ι.comp π)) {G : _} (hR : IsRealisation η G) {G' : _} (hR' : IsRealisation ηM G')
    -- representations of highest weights `n μ`
    {W₀ : ℕ → (levelRepresentations
      ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus)).FullSubcategory} {m : ℤ}
    (i₀ : W₀ 0 ≅ 𝟙_ _) (i₁ : D₀.functor.obj (W₀ 1) ≅ characterObj _ hg)
    (hW : ∀ n : ℕ, HasWeight (degreeCocharacter k Hd) (n * m) (W₀ n).obj ∧
      let U := (corestrict (graphHom (.id k Hd) 1).toCoalgHom).obj (W₀ n).obj
      Simple U ∧ Pd.IsHighestWeight U (n • μ) ∧ ∃ v : U, v ≠ 0 ∧
        (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction Pd.torus) l)).toLinearMap.lTensor U
          (U.coact v) = v ⊗ₜ[k] ((g ^ n : GroupLike k _) : ParabolicFunctions Pd.torus l))
    (hW' : ∀ n (f : W₀ 1 ⊗ W₀ n ⟶ W₀ (n + 1)), f ≠ 0 → IsIso (D₀.functor.map f))
    {A : ColoursQCoh hm (localSystems X BG)}
    (ν : (ofSheafColours _ ⋙ e) ⋙ StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c ⋙ CoarseFunctor.toColours hm _ ≅ tensorRight A)
    {R : ColoursQCoh hm (localSystems X BM) ⥤ ColoursQCoh hm (localSystems X BG)}
    (aR : pullbackColourMap hm (localSystemsMap X (D.ofLevi ≫ D.toWhole)) ⊣ R)
    {K : ℕ → FDComod k B} (k₀ : K 0 ≅ 𝟙_ _) (κ : ∀ n, K (n + 1) ⊗ D₀.functor.obj (W₀ 1) ≅ K n)
    (i : ℤ) :
    let V := (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus)).ι ⋙
      corestrict (graphHom (.id k Hd) 1).toCoalgHom ⋙ hR.sheaves
    let V' := D₀.functor ⋙ hR'.sheaves
    let v := pullbackColourMap hm (evaluationAt x BG)
    let v' := pullbackColourMap hm (evaluationAt x BM)
    let q := pullbackColourMap hm (localSystemsMap X (D.ofLevi ≫ D.toWhole))
    let S := StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c ⋙ CoarseFunctor.toColours hm _
    let s := halfTwistedTStructure hG L
    let 𝒪 (m : ℕ) := vanishingHalfTwisted L (β.below (X := X) C δ (genus k F) m)
    let I₀ : ColoursQCoh hm (localSystems X BG) := (𝟙_ _)⟦-i⟧
    let a₀ : LabelWord x (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
      Pd.torus)).FullSubcategory :=
        ⟨0, (𝟙_ _, Fin.elim0), (shiftFunctor (ColoursQCoh hm (pointTuples X 0)) (-i)).obj (𝟙_ _)⟩
    ∃ (π : ∀ n, W₀ 1 ⊗ W₀ n ⟶ W₀ (n + 1)) (Q : ℕ → ColoursQCoh hm (localSystems X BG))
      (κ' : ∀ n, Q n ⟶ Q (n + 1) ⊗ v.obj (V.obj (W₀ 1)))
      (χ : ℕ → ColoursQCoh hm (localSystems X BM))
      (p : ∀ n, χ (n + 1) ⊗ v'.obj (V'.obj (W₀ 1)) ≅ χ n) (ε : ∀ n, q.obj (Q n) ⟶ χ n),
      (∀ n, (tensorLeft (χ n)).IsEquivalence) ∧ Nonempty (χ 0 ≅ 𝟙_ _) ∧
      (∀ b : ℤ, ∀ᶠ n in atTop, ∀ T, s.le b T → (𝒪 n).leftOrthogonal T →
        ∀ f : I₀ ⟶ Q n ⊗ S.obj T, f = 0) ∧
      ∀ N, ∃ (Φ : ∀ a, q.obj ((LabelWord.sheavesWith (x := x) V (W₀ N)).obj a) ⟶
            (LabelWord.sheavesWith V' (W₀ N)).obj a)
          (u : ∀ {w n d : ℕ}, w + n = d → ∀ a : LabelWord x _, (χ (N + d) ⊗
            (LabelWord.sheavesWith V' (W₀ N)).obj ((LabelWord.mul (W₀ n)).obj a) ≅
              a.twist hR'.sheaves D₀.functor (K w)))
          (z : ∀ d, I₀ ⟶ Q (N + d) ⊗ (LabelWord.sheavesWith V (W₀ N)).obj
            ((LabelWord.mul (W₀ d)).obj a₀)),
        let G := LabelWord.sheavesWith (x := x) V (W₀ N)
        let G' := LabelWord.sheavesWith (x := x) V' (W₀ N)
        let τ (a) := (LabelWord.mulWith (x := x) V (W₀ N) (W₀ 1) a).hom
        let τ' (a) := (LabelWord.mulWith (x := x) V' (W₀ N) (W₀ 1) a).hom
        (∀ {a b : LabelWord x _} (i : a ⟶ b), q.map (G.map i) ≫ Φ b = Φ a ≫ G'.map i) ∧
        (∀ {w n d : ℕ} (h : w + n = d) (a : LabelWord x _), χ (N + (d + 1)) ◁
          (τ' ((LabelWord.mul (W₀ n)).obj a) ≫ G'.map (LabelWord.mulHom (π n) a)) ≫
            (u (n := n + 1) (d := d + 1) (congrArg (· + 1) h) a).hom =
              (α_ _ _ _).inv ≫ (p (N + d)).hom ▷ _ ≫ (u h a).hom) ∧
        (∀ {w n d : ℕ} (h : w + n = d) {a a' : LabelWord x _} (i : a ⟶ a'),
          χ (N + d) ◁ G'.map ((LabelWord.mul (W₀ n)).map i) ≫ (u h a').hom =
            (u h a).hom ≫ LabelWord.Hom.twist (K w) i) ∧
        (∀ {w n d : ℕ} (h : w + (n + 1) = d) (h' : w + 1 + n = d) (a : LabelWord x _),
          ∃ i : (LabelWord.mul (W₀ n)).obj ((LabelWord.mul (W₀ 1)).obj a) ⟶
            (LabelWord.mul (W₀ (n + 1))).obj a,
            χ (N + d) ◁ G'.map i ≫ (u h a).hom = (u h' ((LabelWord.mul (W₀ 1)).obj a)).hom ≫
              (a.absorb hR'.sheaves D₀.functor (κ w)).hom) ∧
        (∀ d, z d ≫ κ' (N + d) ▷ _ ≫ (α_ _ _ _).hom ≫ Q (N + d + 1) ◁
          (τ _ ≫ G.map (LabelWord.mulHom (π d) a₀)) = z (d + 1)) ∧
        (∀ b : ℤ, ∀ᶠ d in atTop, ∀ T, s.le b T → 𝒪 (N + d) T →
          Bijective fun f : G.obj ((LabelWord.mul (W₀ d)).obj a₀) ⟶ S.obj T =>
            z d ≫ Q (N + d) ◁ f) ∧
        -- words of degree `w m`
        ∀ (a : LabelWord x _) {b : ℤ} {c : Fin a.length → ℤ} {w : ℕ},
          HasWeight (degreeCocharacter k Hd) b a.labels.1.obj →
          (∀ j, HasWeight (degreeCocharacter k Hd) (c j) (a.labels.2 j).obj) →
          b + ∑ j, c j = w * m → compactCrystals X _ a.crystal →
          ∃ (Y : _) (y : _ ⟶ Y) (δ' : _) (ψ : Y ⟶ R.obj (a.twist hR'.sheaves D₀.functor (K w))),
            Triangle.mk (telescopeMap.{u} (fun n => Q (N + (w + n)) ⊗
              G.obj ((LabelWord.mul (W₀ n)).obj a)) fun n => κ' (N + (w + n)) ▷ _ ≫
                (α_ _ _ _).hom ≫ _ ◁ (τ _ ≫ G.map (LabelWord.mulHom (π n) a))) y δ' ∈
                  distTriang (ColoursQCoh hm (localSystems X BG)) ∧
            (∀ n, Sigma.ι (fun n : ULift.{u} ℕ => Q (N + (w + n.down)) ⊗
              G.obj ((LabelWord.mul (W₀ n.down)).obj a)) ⟨n⟩ ≫ y ≫ ψ =
                aR.homEquiv _ _ (Functor.OplaxMonoidal.δ q _ _ ≫ (ε (N + (w + n)) ⊗ₘ Φ _) ≫
                  (u (Eq.refl (w + n)) a).hom)) ∧
            Bijective fun v : I₀ ⟶ Y ⊗ A => v ≫ ψ ▷ A := by
  have := isDomain_of_connectedSpace k Hd
  intro V' V'' v v' q S' s 𝒪 I₀ a₀
  by_contra hn
  -- the parabolic subgroup as an attractor
  obtain ⟨ι', ρ', η', hD', hη', h₁, h₂, h₃⟩ := hD.exists_standard D
  let D' : ParabolicStack _ ι' ρ' η ηM :=
    ⟨D.stack, η', hη', D.toWhole, h₁, D.ofLevi, h₂, D.toLevi, h₃⟩
  have hl : Pd.toBorelTorus.IsDominant l :=
    BorelTorus.isDominant_of_forall_simpleRoots hGd _ fun β hβ => by
      by_cases hβα : β = α
      · exact hβα ▸ h₀.le
      · exact (h β hβ hβα).ge
  have hl₀ : ∃ α ∈ Pd.toBorelTorus.roots, l α ≠ 0 :=
    ⟨α, BorelTorus.positiveRoots_subset _ (BorelTorus.simpleRoots_subset _ hα), h₀.ne'⟩
  -- the powers of the character
  obtain ⟨BL, ηL, -, hηL, -⟩ :=
    exists_classifyingStack_point k (AddMonoidAlgebra k ℤ) (isEquivalence_toAnimated k)
  obtain ⟨r, hr⟩ := LanglandsTheory.exists_inducedMap hη' hηL (groupLikeHom g⁻¹)
  obtain ⟨χ, p, i', hχ⟩ := exists_characterPowers (hm := hm) hηL
  -- the sheaves of large degree
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh (localSystems X BG)) hc
  have : e.Additive := adj.left_adjoint_additive
  have hs (n : ℕ) := (hW n).2.1
  have hj (j : b.support) (hj : j ≠ j₀) := hj₀' j j.2 fun h => hj (Subtype.ext h)
  choose v₀ hv hvg using fun n => (hW n).2.2.2
  have hlines := exists_deepLines (hm := hm) hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' adj x hl hl₀
    hd hdμ hlμ hηL hηM hD' D' hr hE ht hv hvg (𝒱 := fun n => V'.obj (W₀ n))
    (fun n => hR.isRepresentationClass_sheaves _) hχ p i' aR ν
    (U := β.below (X := X) C δ (genus k F)) (.of_forall fun m => β.isOpenPart_below C δ _ m)
    (β.eventually_hasNoConstantTerm hψ hδ hj₀ hj hG hC₀ hμ hb L)
    (β.eventually_nonempty_iso hψ hδ hj₀ hj hG hC₀ hμ hb)
    (eventually_bijective_map_comp hθω hG hGd hdual hη hS hcoeff hc' adj x ht hev V hψ hδ R₀ hC₀ hμ
      hj₀ hj₀' β (fun n => (hW n).2.2.1) fun n => hR.isRepresentationClass_sheaves _)
  dsimp only [D'] at hlines
  obtain ⟨Q, κ', π', ε, φ, hπ, hφ₀, hφ, hQ₁, hQ₂, hQ⟩ := hlines
  -- the labels
  have := hD.finiteType
  have := hD.connectedSpace
  have := HighestPart.full hGd hD D₀
  have : (tensorLeft (D₀.functor.obj (W₀ 1))).IsEquivalence :=
    have := isEquivalence_tensorLeft_characterObj hg
    Functor.isEquivalence_of_iso ((tensoringLeft _).mapIso i₁.symm)
  have hK (n : ℕ) : (tensorLeft (K n)).Full :=
    have := isEquivalence_tensorLeft_of_steps κ k₀ n
    inferInstance
  have hV := preservesZeroMorphisms_labels (hm := hm) hR
    (ψ := (AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus)
  have (n : ℕ) : Simple (W₀ n).obj :=
    have : Simple (corestrictObj (graphHom (.id k Hd) 1).toCoalgHom (W₀ n).obj) := hs n
    LanglandsSatake.simple_of_simple_corestrictObj (graphHom (.id k Hd) 1).toCoalgHom _
  choose π₀ hπ₀ _ _ using fun n => exists_map_product_eq (D := ColoursQCoh hm BG) V' (U := W₀ 1)
    (V := W₀ n) (W := W₀ (n + 1)) (exists_map_label_eq hR ((hW 1).1.tensor (hW n).1) (by
      convert (hW (n + 1)).1 using 1
      push_cast
      ring)) (hπ n) (P := fun f => IsIso (D₀.functor.map f) ∧ IsSplitEpi f)
    fun f hf => ⟨hW' n f hf, isSplitEpi_of_ne_zero hGd hf⟩
  obtain rfl := funext hπ₀
  -- the projections of words
  have hlm : l μ = m := D₀.apply_eq_of_iso_characterObj hD hdμ hg (by simpa using (hW 1).1) i₁
  have hgm : ζ (ι' g.1) = AddMonoidAlgebra.single m 1 := by
    rw [← hlm, ← hd.mk_eq]
    exact hD'.apply_eq_single hdμ
  have hforms := exists_wordForms (hD.isReductive hGd) hD hηM D' hr x
    (isInducedClassifyingMap_comp D.isInduced_ofLevi D.isInduced_toWhole) hR hR' D₀ hgm i₀
      (fun n => (hW n).1) ((linearEquivOfIso i₁).finrank_eq.trans (Module.finrank_self k)) hχ i' hφ₀
  dsimp only [D'] at hforms
  obtain ⟨τ, Φ, e₁, hΦ, hΦ', _, he₁, hτ⟩ := hforms
  obtain ⟨e₀⟩ := nonempty_labelWords_iso_shift (hm := hm) x V' (𝟭 _) (Iso.refl _)
    Fin.elim0 (-i)
  refine hn ⟨π₀, Q, κ', fun n => pulledValue x (D.ofLevi ≫ r) (χ n), lineStep p e₁, ε,
    isEquivalence_pulledValue p i' e₁, ⟨unitLine i'⟩, hQ₁ (-i), fun N => ?_⟩
  by_contra hn
  obtain ⟨u, hu₁, hu₂, hu₃, hu₄⟩ := exists_wordLines (V := V') (V' := hR'.sheaves) (D := D₀.functor)
    π₀ i₀ κ k₀ p i' hK τ hΦ hΦ' hφ he₁ N aR (Q := Q) (ε := ε)
    (P := fun w {M B} s ψ => ∃ (Y : _) (y : _ ⟶ Y) (δ' : _) (ψ' : Y ⟶ R.obj M),
      Triangle.mk (telescopeMap.{u} (fun n => Q (N + (w + n)) ⊗ B n) fun n =>
        κ' (N + (w + n)) ▷ B n ≫ (α_ _ _ _).hom ≫ _ ◁ s n) y δ' ∈
          distTriang (ColoursQCoh hm (localSystems X BG)) ∧
      (∀ n, Sigma.ι (fun n : ULift.{u} ℕ => Q (N + (w + n.down)) ⊗ B n.down) ⟨n⟩ ≫ y ≫ ψ' = ψ n) ∧
      Bijective fun v : I₀ ⟶ Y ⊗ A => v ≫ ψ' ▷ A)
    (P₁ := fun d Y => D'.weightsLE x ζ 0 ((CoarseFunctor.toColours hm _).inv.obj
      ((pullbackColourMap hm (fibreProduct.fst _ _ ≫ localSystemsMap X r : reducedSystems x
        D'.ofLevi ⟶ localSystems X BL)).obj ((pullbackColourMap hm (evaluationAt x BL)).obj (χ d)) ⊗
          (pullbackColourMap hm (D'.toWholeSystems X x)).obj Y)))
    (P₂ := ((ObjectProperty.localizingClosure.{u} fun E : StableHomotopy (isStableCategory_qcoh
      (localSystems X BM)) => ∃ d < 0, IsWeightColour X ηM ζ d E).trW).inverseImage
        (CoarseFunctor.toColours hm _).inv) (fun w {Y M} f h₁ h₂ {B} β {s} hs => by
      obtain ⟨Z, y, δ', ψ', hT, hψ, hb⟩ := hQ N w f h₁ h₂ β hs
      exact ⟨Z, y, δ', ψ', hT, hψ, hb (-i)⟩)
    (E := fun w a => HasDegree a (w * m)) (fun {w a} ha => by
      obtain ⟨b, c, hb, hc, h⟩ := ha
      exact weightsLE_sheavesWith hD' hηM D' hr hR (hχ (N + w)) hgm (hW N).1 hb hc (by
        rw [h, Nat.cast_add, add_mul])) hτ
  obtain ⟨z, hz₁, hz₂⟩ := hQ₂ N (-i) (β_ _ _ ≪≫ whiskerRightIso e₀.symm _)
    (fun n => LabelWord.mulWith V' (W₀ N) (W₀ n) a₀) fun n => LabelWord.mulWith_step (π₀ n) a₀
  exact hn ⟨fun a => LabelWord.projectWith τ Φ (W₀ N) a, u, z,
    fun i => LabelWord.map_comp_projectWith τ (W₀ N) i (hΦ i), hu₁, hu₂, hu₃, hz₁, hz₂,
      fun a {b c w} hb hc h _ => hu₄ ⟨b, c, hb, hc, h⟩⟩

end SatakeTheory.MainEquivalence

end
