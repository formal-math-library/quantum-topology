import Canon.Lemmas.MainEquivalence.CurveClasses.LineDegree
import Canon.Lemmas.MainEquivalence.DeepCoweights.MaximalParabolic
import Canon.Lemmas.MainEquivalence.HighestParts.LinearGroup
import Canon.Lemmas.MainEquivalence.HighestParts.MultipleWeights
import Canon.Lemmas.MainEquivalence.Reducible.InverseLines
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.BoundedWords
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.DeepParts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.EmptyWords
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LanglandsProducts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ShiftedUnits
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.TransferredWords
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordProducts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordSheaves
import Canon.Lemmas.MainEquivalence.Reducible.ShiftedValues
import Canon.Lemmas.MainEquivalence.Reducible.TwistedTransfers
import Canon.Lemmas.MainEquivalence.TwoCharts.FunctionFields

/-!
# Values at words of the Levi subgroup

Let `M` be the Levi subgroup of a maximal parabolic subgroup of a reductive group `G`, and let `e`
and `e'` be left adjoints of the Langlands functors of `G` and `M`.  On the local systems of the
dual group of `M` take the words of highest parts of representations of the dual group of `G`.  The
maps from the vacuum of `G` to the values of `e` at the direct images of these words are the maps
from the vacuum of `M` to the values of `e'` at the words: both are the maps of the words with
further labels, restricted to bundles of deep types.

## Main results

* `SatakeTheory.MainEquivalence.simple_of_corestrictObj`: representations that are irreducible for a
  subgroup.
* `SatakeTheory.MainEquivalence.exists_wordValues`: the values.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack Limits
  Pretriangulated LanglandsStatement LanglandsTheory LanglandsSpectral ClassicalLanglands HopfAlgebra
  SatakeTheory.Parabolic MonoidalCategory SatakeTheory.CoarseFunctor SatakeTheory.Tori FDComod
  _root_.MainEquivalence LanglandsSpectral.RankOne InfinityCat Filter

namespace SatakeTheory.MainEquivalence

/-- A representation is irreducible if it is so for a subgroup. -/
theorem simple_of_corestrictObj {k A B : Type u} [Field k] [AddCommGroup A] [Module k A]
    [Coalgebra k A] [AddCommGroup B] [Module k B] [Coalgebra k B] (i : A →ₗc[k] B)
    (V : FDComod.{u, u} k A) [Simple (corestrictObj i V)] : Simple V := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k)
    (Nat.pos_of_ne_zero (finrank_ne_zero_of_simple (corestrictObj i V)))
  refine simple_of_forall_act_stable V fun S hS =>
    eq_bot_or_eq_top_of_simple (corestrictObj i V) S fun φ x hx => ?_
  rw [act_corestrictObj]
  exact hS _ x hx

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours isTriangulatedColours hasCoproductsColours
  monoidalPreadditiveColours commShiftLeftColours isTriangulatedLeftColours commShiftToColours
  isTriangulated_toColours

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}

variable [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] (hG : HopfAlgebra.IsReductive k H)
  {P : HopfAlgebra.Pinning k H Λ} (hGd : HopfAlgebra.IsReductive k Hd)
  {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
  (hη : IsClassifyingStack k Hd η)
  -- the Langlands functor
  {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom)) (hL : IsDetLine L)
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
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
  (hμr : P.toBorelTorus.radicalCoroots μ.toAddMonoidHom = μ.toAddMonoidHom)
  {Pd' : HopfAlgebra.Pinning k B (Module.Dual ℤ Λ)} (hdual' : (leviPinning hG P hμ).IsDual Pd')
  (hPd' : Pd'.torus.comp (ι.comp π) = Pd.torus)
  -- the character of `P`
  (hlr : Pd.toBorelTorus.radicalCoroots l = l) {α : Module.Dual ℤ Λ}
  (hα : α ∈ Pd.toBorelTorus.simpleRoots) (h₀ : 0 < l α)
  (h : ∀ β ∈ Pd.toBorelTorus.simpleRoots, β ≠ α → l β = 0)
  (hlμ : ∀ α ∈ Pd.positiveRoots, ∀ c, Pd.IsCoroot α c → (l α = 0 ↔ c μ = 0))
  {d : Hd} {g : GroupLike k (ParabolicFunctions Pd.torus l)} (hd : IsCellFunction Pd.torus l d g)
  (hdμ : Pd.torus d = AddMonoidAlgebra.single μ 1) (hg : IsGroupLikeElem k (ι (π d)))

include hGd hdual hη hθ hθω hL hS hcoeff hc hc' adj hD hηM hE hμr hdual' hPd' hlr hα h₀ h hlμ hd
  hdμ

set_option maxHeartbeats 800000 in
/-- **Values at words** of highest parts: those of the left adjoint of the Langlands functor of the
group at the direct images of the words are those of the left adjoint of the Langlands functor of
the Levi subgroup. -/
theorem exists_wordValues :
    -- the Langlands functor of the Levi subgroup
    ∃ (L' : StackLine (bunStack X (hopfGroup k
        (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom))))
      (S' : representationFamily X BM ⟶ (automorphicFamily k
        (H ⧸ fixedIdeal (innerAction P.torus) μ.toAddMonoidHom) X : SSet.{u + 1}))
      (coeff' : (LanglandsStatement.halfTwisted L' : SSet.{u + 1}) ⟶ QCoh (point k))
      (c' : (LanglandsStatement.halfTwisted L' : SSet.{u + 1}) ⟶ QCoh (localSystems X BM))
      (e' : StableHomotopy (isStableCategory_qcoh (localSystems X BM)) ⥤
        StableHomotopy (isStableCategory_halfTwisted L')),
      IsDetLine L' ∧ IsSatakeMap (leviPinning hG P hμ).toBorelTorus Pd'.toBorelTorus ηM S' ∧
        IsVacuumCoefficient (leviPinning hG P hμ) θ coeff' ∧ SSet.PreservesSmallColimits.{u} c' ∧
        HasLanglandsLaws ηM S' coeff' c' ∧
        Nonempty (e' ⊣ StableHomotopy.map (isStableCategory_halfTwisted L')
          (isStableCategory_qcoh (localSystems X BM)) c') ∧
    -- words of graded representations of `Ĝ`
    ∀ (D₀ : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus) (ι.comp π))
      {G : _} (hG : IsRealisation ηM G) {R : _}
      (_ : inverseImage (localSystemsMap X (D.ofLevi ≫ D.toWhole)) ⊣ R)
      -- the representation `V₀` of highest weight `μ`, and characters of `M̂`
      {V₀ : (levelRepresentations _).FullSubcategory} {m : ℤ}
      (_ : HasWeight (degreeCocharacter k Hd) m V₀.obj) (_ : Simple V₀.obj)
      (_ : D₀.functor.obj V₀ ≅ characterObj _ hg) {K : ℕ → FDComod k B} (_ : K 0 ≅ 𝟙_ _)
      (κ : ∀ n, K (n + 1) ⊗ D₀.functor.obj V₀ ≅ K n) (i : ℤ),
      let q (b : ℤ) : ObjectProperty (levelRepresentations _).FullSubcategory :=
        fun U => HasWeight (degreeCocharacter k Hd) b U.obj
      let F := ofSheafColours (localSystems X BM) ⋙ R ⋙ vacuumValues e i
      let F' := ofSheafColours (localSystems X BM) ⋙ vacuumValues e' i
      ∃ θ : ∀ {n : ℕ} {a : LabelWord x (levelRepresentations _).FullSubcategory},
          (∃ (b : ℤ) (c : Fin a.length → ℤ), q b a.labels.1 ∧ (∀ j, q (c j) (a.labels.2 j)) ∧
            b + ∑ j, c j = n * m) → compactCrystals X _ a.crystal →
              (F.obj (a.twist hG.sheaves D₀.functor (K n)) ≅
                F'.obj (a.twist hG.sheaves D₀.functor (K n))),
        -- maps of words
        (∀ {n : ℕ} {a b : LabelWord x _} (i : a ⟶ b) ha hb ha' hb',
          F.map (LabelWord.Hom.twist (K n) i) ≫ (θ (a := b) hb hb').hom =
            (θ (a := a) ha ha').hom ≫ F'.map (LabelWord.Hom.twist (K n) i)) ∧
        -- a further factor `V₀`
        ∀ {n : ℕ} (a : LabelWord x _) ha ha' hb hb',
          let s : ((LabelWord.mul V₀).obj a).twist hG.sheaves D₀.functor (K (n + 1)) ⟶
              a.twist hG.sheaves D₀.functor (K n) :=
            (labelWords x hG.sheaves D₀.functor a.length).map (Prod.mkHom (Prod.mkHom
              (K (n + 1) ◁ Functor.OplaxMonoidal.δ D₀.functor V₀ a.labels.1 ≫ (α_ _ _ _).inv ≫
                (κ n).hom ▷ D₀.functor.obj a.labels.1) (𝟙 a.labels.2)) (𝟙 a.crystal))
          F.map s ≫ (θ (a := a) ha ha').hom =
            (θ (a := (LabelWord.mul V₀).obj a) hb hb').hom ≫ F'.map s := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  by_contra hn
  obtain ⟨t, ht⟩ := exists_hasLineDegree X.hom hθ
  obtain ⟨C, F, _, _, _, ψ, δ, hψ, hδ⟩ := exists_functionField X
  obtain ⟨I, _, C₀, _, b, n, U, r, j₀, hev, hC₀, hj₀, hj₀', hb, hβ⟩ :=
    exists_deepTypes hG hdual hμ hα h₀ h hlμ
  obtain ⟨β⟩ := hβ (t • ∑ᶠ β ∈ P.toBorelTorus.positiveCoroots, (β : Λ →+ ℤ))
  obtain ⟨L', S', coeff', c', e', hL', hS', hcoeff', hc₁, hc₂, ⟨adj'⟩, key⟩ :=
    exists_leviTransfer hG hGd hdual hη hθ hθω hL hS hcoeff hc hc' adj hD hηM x hμ hμr hdual' hPd'
      hlr hα h₀ h hlμ hd hdμ hg ht hev U hψ hδ r hC₀ hj₀ hj₀' hb β
  refine hn ⟨L', S', coeff', c', e', hL', hS', hcoeff', hc₁, hc₂, ⟨adj'⟩, ?_⟩
  intro D₀ G' hR' R aR V₀ m hV₀ hs i₀ K k₀ κ i
  by_contra hn'
  let _ (R : Type u) [CommRing R] [Algebra k R] :
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) :=
    (DerivedCategory.nonempty_hasDerivedCategory _).some
  have hl : Pd.toBorelTorus.IsDominant l :=
    BorelTorus.isDominant_of_forall_simpleRoots hGd _ fun β hβ => by
      by_cases hβα : β = α
      · exact hβα ▸ h₀.le
      · exact (h β hβ hβα).ge
  obtain ⟨G, hR⟩ := exists_isRealisation hη
  obtain ⟨A, ⟨ν⟩⟩ := exists_leftAdjoint_comp_iso_tensorRight hG hGd hη hS hcoeff hc' adj
  obtain ⟨W₀, rfl, hW0, hW, hWD⟩ := HighestPart.exists_multiples hGd hl hD D₀ hd hdμ hg hV₀ hs i₀
  obtain ⟨R', ⟨aR'⟩, ⟨jR⟩⟩ := exists_rightAdjoint_colourPullback aR
  have hW₁ (n) : Simple (W₀ n).obj :=
    have : Simple (corestrictObj (graphHom (.id k Hd) 1).toCoalgHom (W₀ n).obj) := (hW n).2.1
    simple_of_corestrictObj (graphHom (.id k Hd) 1).toCoalgHom (W₀ n).obj
  let adj₁ : ofSheafColours _ ⋙ e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c ⋙ toSheafColours _ :=
    have : (toSheafColours (localSystems X BG)).IsEquivalence :=
      InfinityCat.Operators.isEquivalence_underlyingToColours (LanglandsSpectral.sheafTensor _)
    (toSheafColours _).asEquivalence.symm.toAdjunction.comp adj
  replace key := key D₀ hR hR' hV₀ hs (one_smul ℕ μ ▸ (hW 1).2.2.1) i₀ hW₁ (fun n => (hW n).1)
    (fun n => (hW n).2.2.1) adj₁ ν
  extract_lets V V' v v' S₀ e₀ e₀' 𝒪₀ at key
  obtain ⟨N, key⟩ := key
  extract_lets G₀ G₀' τ₀ τ₀' at key
  obtain ⟨W, W', adjW, w, μ₀, Λ', s', ω, T, hT, Rd, E, τ, hμ₀, hW', hω, hω', _, _, hRd, hτ, hP, hE₁,
    hE₂⟩ := key
  obtain ⟨π, Q, κ', χ, p, ε, hχ, ⟨j₁⟩, hQ, H₁⟩ := exists_wordSheaves (hm := hm) hG hGd hdual hη hθ
    hθω hL hS hcoeff hc hc' adj hD hηM D x hE hμ hα h₀ h hlμ hd hdμ hg ht hev U hψ hδ r hC₀ hj₀ hj₀'
    hb β D₀ hR hR' (eqToIso hW0) i₀ hW hWD ν aR' k₀ κ i
  obtain ⟨Φ, u, z, hΦ, hu, hu', hκ, hz, hS', hM⟩ := H₁ N
  -- half-twisted crystals that vanish below the strata
  let 𝒪 (d : ℕ) := vanishingHalfTwisted L (β.below (X := X) C δ (CurveField.genus k F) (N + d))
  have (d : ℕ) : (𝒪 d).IsStableUnderShift ℤ :=
    isStableUnderShift_vanishingHalfTwisted L (β.isOpenPart_below C δ _ _).of_hom
  have hN : Tendsto (N + ·) atTop atTop := tendsto_atTop_mono (Nat.le_add_left · N) tendsto_id
  have h𝒪 := hN.eventually (β.eventually_exists_triangle hψ hδ (hC₀ ▸ r) L)
  have h𝒪' (d b T) (hT : 𝒪 d T) := vanishingHalfTwisted_truncGT hG L
    (β.isOpenPart_below C δ _ _) hT b
  obtain ⟨Λ₀, _, _, ⟨t₀⟩⟩ := exists_tensorLeft_comp_iso s' j₁ p N
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh (localSystems X BG)) hc
  have := hGd.1
  obtain ⟨_, hA⟩ := isHomological_tensorRight_comp (hm := hm)
    (LanglandsSpectral.isPerfectArtinStack_localSystems hGd hη) A (-i)
  have := hA (ULift ℕ)
  let e₁ : ColoursQCoh hm (localSystems X BG) ⥤ HoHalfTwisted L := ofSheafColours _ ⋙ e
  let S₁ : HoHalfTwisted L ⥤ ColoursQCoh hm (localSystems X BG) :=
    StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c ⋙ CoarseFunctor.toColours hm _
  let _ : S₁.CommShift ℤ := inferInstanceAs ((StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c ⋙ CoarseFunctor.toColours hm _).CommShift ℤ)
  have : S₁.IsTriangulated := inferInstanceAs ((StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c ⋙ CoarseFunctor.toColours hm _).IsTriangulated)
  have : e₁.Additive := Adjunction.left_adjoint_additive (G := S₁) adj₁
  let e₂ : ColoursQCoh hm (localSystems X BM) ⥤ HoHalfTwisted L' := ofSheafColours _ ⋙ e'
  let 𝒥 := {j : ℕ × LabelWord x (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    Pd.torus)).FullSubcategory // (∃ (b : ℤ) (c : Fin j.2.length → ℤ),
      HasWeight (degreeCocharacter k Hd) b j.2.labels.1.obj ∧
        (∀ i, HasWeight (degreeCocharacter k Hd) (c i) (j.2.labels.2 i).obj) ∧
          b + ∑ i, c i = j.1 * m) ∧ compactCrystals X _ j.2.crystal}
  choose b₁ c₁ h₁ using fun j : 𝒥 => j.2.1
  have hE₃ (j : 𝒥) := hE₂ j.1.2 (h₁ j).1 (h₁ j).2.1 (h₁ j).2.2 j.2.2
  let a₀ : LabelWord x (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
    Pd.torus)).FullSubcategory :=
      ⟨0, (𝟙_ _, Fin.elim0), (shiftFunctor (ColoursQCoh hm (pointTuples X 0)) (-i)).obj (𝟙_ _)⟩
  have hV₁ : HasWeight (degreeCocharacter k Hd) 0 (a₀.labels.1).obj := by
    have := (hW 0).1
    rw [hW0, Nat.cast_zero, zero_mul] at this
    exact this
  let j₀ : 𝒥 := ⟨(0, a₀), ⟨0, Fin.elim0, hV₁, fun i => i.elim0, by simp⟩,
    compactCrystals_unit_shift (-i)⟩
  obtain ⟨θ, hθ⟩ := exists_addEquiv_of_twists (𝒥 := 𝒥) (𝒪 := 𝒪)
    (𝒮 := ColoursQCoh hm (localSystems X BG)) (S := S₁) (e := e₁) h𝒪 h𝒪' adj₁ ν
    (hN.eventually hW') w hμ₀ hω hω' hP (e' := e₂) s' τ
    (a := fun j n => (LabelWord.mul (W₀ n)).obj j.1.2) (fun j n => LabelWord.mulHom (π n) j.1.2)
    (wt := fun j => j.1.1) (fun j => (hE₃ j).mono fun _ h => h.1)
    (fun j => (hE₃ j).mono fun _ h => h.2) (j₀ := j₀) rfl
    (χ := fun d => χ (N + d)) (fun d => p (N + d))
    (N := fun j => j.1.2.twist hR'.sheaves D₀.functor (K j.1.1)) (fun j _ _ h => u h j.1.2)
    (fun j _ _ h => hu h j.1.2) t₀ (Q := fun d => Q (N + d)) (fun d => κ' (N + d)) hz
    (fun b => hN.eventually (hQ b)) hS' aR' (ε := fun d => ε (N + d)) (Φ := Φ) hΦ
    (fun j => j.2.1.elim fun b h => h.elim fun c h => hM j.1.2 h.1 h.2.1 h.2.2 j.2.2)
    (fun j => (exists_forall_le_sheavesWith hG hGd hdual hη hθω hL hS hcoeff hc hc' adj x hR W₀
      (W₀ N) j.1.2 j.2.2).imp fun _ h => .of_forall h)
    (fun j => (hE₃ j₀).mono fun d hd n _ =>
      hE₁ ((Nat.zero_add d).subst (motive := fun e => E e _) hd.1) _)
  -- back to the values in degree `i`
  obtain ⟨s₁⟩ := nonempty_leftAdjoint_unit_shift_iso (hm := hm) hc adj (-i)
  obtain ⟨s₂⟩ := nonempty_leftAdjoint_unit_shift_iso (hm := hm) hc₁ adj' (-i)
  obtain ⟨s₃⟩ := nonempty_labelWords_iso_shift (hm := hm) x hR'.sheaves D₀.functor
    (whiskerRightIso k₀ _ ≪≫ λ_ _ ≪≫ (Functor.Monoidal.εIso D₀.functor).symm) a₀.labels.2 (-i)
  obtain ⟨φ, hφ⟩ := exists_shiftedValueIso (G₀ := R' ⋙ e₁)
    (G := ofSheafColours (localSystems X BM) ⋙ R ⋙ e)
    (Functor.isoWhiskerRight jR e) (G' := e₂) s₁ (e₂.mapIso s₃ ≪≫ s₂)
    (N := fun j : 𝒥 => j.1.2.twist hR'.sheaves D₀.functor (K j.1.1)) θ
  refine hn' ⟨fun {n a} h h' => φ ⟨(n, a), h, h'⟩, ?_, ?_⟩
  · intro n a b i₁ ha hb ha' hb'
    refine hφ (j := ⟨(n, a), ha, ha'⟩) (j' := ⟨(n, b), hb, hb'⟩) (LabelWord.Hom.twist (K n) i₁)
      (hθ (j := ⟨(n, a), ha, ha'⟩) (j' := ⟨(n, b), hb, hb'⟩) _
        (Frequently.of_forall fun d n n' h₁ h₂ => ?_))
    obtain rfl : n = n' := Nat.add_left_cancel (h₁.trans h₂.symm)
    exact ⟨(LabelWord.mul (W₀ n)).map i₁, hu' h₁ i₁⟩
  · intro n a ha ha' hb hb'
    refine hφ (j := ⟨(n + 1, (LabelWord.mul (W₀ 1)).obj a), hb, hb'⟩) (j' := ⟨(n, a), ha, ha'⟩)
      (a.absorb hR'.sheaves D₀.functor (κ n)).hom
      (hθ (j := ⟨(n + 1, (LabelWord.mul (W₀ 1)).obj a), hb, hb'⟩) (j' := ⟨(n, a), ha, ha'⟩) _
        (Frequently.of_forall fun d n n' h₁ h₂ => ?_))
    obtain rfl : n' = n + 1 := by dsimp at h₁ h₂; omega
    exact hκ h₂ h₁ a

end SatakeTheory.MainEquivalence
