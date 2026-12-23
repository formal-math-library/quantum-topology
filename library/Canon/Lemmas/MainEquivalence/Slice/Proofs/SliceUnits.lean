import Canon.Lemmas.MainEquivalence.Families.ProductPoints
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.MemberCones
import Canon.Lemmas.MainEquivalence.Slice.FixedParameters
import Canon.Lemmas.MainEquivalence.Slice.LocalisedFamily
import Canon.Lemmas.MainEquivalence.Slice.Proofs.FamilyImages
import Canon.Lemmas.MainEquivalence.Slice.Proofs.SliceCones

/-!
# Slice families at members where the parameter is invertible

Let `Y` be a slice family over `R[a, b]`, `a b = s`. Over `R[1/s]` it has a retract `ρ`, the member
with `a = 1`. Suppose that the left adjoint `e` of the Langlands functor is bijective on the maps
from the structure sheaf to the direct images from the members over fields with `s = 0`. Then it is
bijective, up to torsion, on those to the direct image of the functions on `ρ`.

## Main results

* `SatakeTheory.MainEquivalence.exists_finset_of_sliceCone`: finitely many maps generate those to the
  value at the cone of a move of the family.
* `SatakeTheory.MainEquivalence.exists_isBijectiveUpToTorsion`: the theorem.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
  LanglandsStatement LanglandsTheory ClassicalLanglands HopfAlgebra MonoidalCategory LanglandsSpectral
  LanglandsSpectral.RankOne DerivedGeometry.Prestack Pretriangulated MainEquivalence
open SatakeTheory.CoarseFunctor hiding unitObject
open SatakeTheory.CoarseFunctor.Joint (HasFiniteCharts)
open Limits (PreservesColimitsOfShape)

namespace SatakeTheory.MainEquivalence

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftPullback
  isTriangulated_pullbackColourMap isTriangulatedColours hasCoproductsColours linearColours
  monoidalLinearColours linear_pullbackColourMap commShiftToColours isTriangulated_toColours

section

variable {k : Type u} [Field k] [CharZero k]

/-- The value of a function vanishes where its pullback does. -/
theorem hom_eq_zero_of_pointFunctions {T T' : Prestack k} {x : DiscretePoint T.proj}
    {a : End (CoarseFunctor.unitObject T)} {r : x.R} (hr : pointFunctions x a = r) {F : T' ⟶ T}
    (ha : pullFunction F a = 0) {x' : DiscretePoint T'.proj}
    {ε : Edge x.pt (x'.map (Hom.points F) (Hom.points_proj F)).pt} {φ : x.R ⟶ x'.R}
    (hφ : T.proj.app _ ε.edge = (discreteEdge φ).edge) : φ.hom r = 0 := by
  obtain rfl := DiscretePoint.hom_eq_of_edge (x := x)
    (y := x'.map (Hom.points F) (Hom.points_proj F)) hφ
  rw [← hr]
  refine (pointFunctions_pullFunction F ε a).symm.trans ?_
  rw [ha, map_zero]

end

section

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- Direct images along a projection with perfect fibres preserve coproducts. -/
theorem hasCocontinuousPush_snd {S : Prestack k} (hS : IsPerfectArtinStack S) (Y : Prestack k) :
    CoarseFunctor.HasCocontinuousPush hm (Prestack.prod.snd S Y) := by
  obtain ⟨G', adj', hG'⟩ := exists_cocontinuous_pushforward_prodSnd hm hS Y
  obtain ⟨G₁, ⟨a⟩, -⟩ := Operators.exists_adjunction_homotopyColours (C := qcohMonoidal hm Y)
    (D := qcohMonoidal hm (prod S Y)) (isSymMonFunctor_pullback hm (prod.snd S Y)) adj'
  exact ⟨G₁, ⟨a⟩, fun J => preservesCoproducts_colourRightAdjoint (C := qcohMonoidal hm Y)
    (D := qcohMonoidal hm (prod S Y)) (isSymMonFunctor_pullback hm (prod.snd S Y))
    (isCocomplete_qcoh _) adj' hG' a J⟩

/-- Direct images from the affines of points preserve coproducts. -/
theorem hasCocontinuousPush_toBase {V : Prestack k} (hV : HasAffineDiagonal V.proj)
    (v : V.points _⦋0⦌) : CoarseFunctor.HasCocontinuousPush hm (pointSlice.toBase V v) := by
  obtain ⟨G, ⟨a⟩⟩ := (isLeftAdjoint_pullbackColourMap_of_isStronglyInitial (hm := hm) hV
    (pointSlice.toBase V v) (HomInitial.isStronglyInitial_identity v)).exists_rightAdjoint
  exact ⟨G, ⟨a⟩, preservesCoproducts_affinePushforward (pointSlice.leftFibrations_points V v)
    (isAffineMorphism_forget_points (isEquivalence_toAnimated k) hV v) a⟩

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.BorelTorus k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L) (hS : IsSatakeMap P Pd η S)
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X BG).obj}
  {S₀ : Prestack k} {x₀ : DiscretePoint S₀.proj} (hx₀ : IsStronglyInitial x₀.pt)
  {s : x₀.R} (Y : SliceFamily Hd X s)

section

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {v : (Prestack.prod S₀ (localSystems X BG)).points _⦋0⦌}
  (hv : (Hom.points (Prestack.prod.snd S₀ (localSystems X BG))).app _ v =
    (localSystemPoint f Y.family).pt)
  {a : Edge x₀.pt ((Hom.points (Prestack.prod.fst S₀ (localSystems X BG))).app _ v)}
  (ha : S₀.proj.app _ a.edge = (discreteEdge (CommAlgCat.ofHom Y.param)).edge)
  {G : ColoursQCoh hm (pointSlice _ v) ⥤ ColoursQCoh hm (Prestack.prod S₀ (localSystems X BG))}
  (adjG : pullbackColourMap hm (pointSlice.toBase _ v) ⊣ G)
  {F : ColoursQCoh hm (Prestack.prod S₀ (localSystems X BG)) ⥤ ColoursQCoh hm (localSystems X BG)}
  (adjF : pullbackColourMap hm (Prestack.prod.snd S₀ (localSystems X BG)) ⊣ F)
  {ρ : x₀.R →ₐ[k] End (𝟙_ (ColoursQCoh hm S₀))} (hρ : Function.Surjective ρ)
  {h : pointSlice _ v ⟶ pointSlice _ v} (w : h ≫ pointSlice.toBase _ v = pointSlice.toBase _ v)
  {N : ColoursQCoh hm (Prestack.prod S₀ (localSystems X BG))} {p : G.obj (𝟙_ _) ⟶ N}
  {d : N ⟶ (G.obj (𝟙_ _))⟦(1 : ℤ)⟧}
  (hN : Triangle.mk (directImageMap adjG adjG h w - 𝟙 _) p d ∈ distTriang _)

include hG hGd hη hL hS hc hc' adj hx₀ hv ha hρ adjF hN in
/-- **Maps to the value at the cone** are generated by finitely many, over the parameters. -/
theorem exists_finset_of_sliceCone (hf : IsLocalSystemDictionary η f) [Algebra.Smooth k x₀.R]
    [Algebra.Smooth k Y.family.toBunPoint.algebra] {b₀ : ℤ}
    (hb₀ : ∀ E, connectiveHo (localSystems X BG) E → (halfTwistedTStructure hG L).le b₀ (e.obj E))
    {g : Multiplicative (ULift.{u} ℤ) →* Y.family.toBunPoint.algebra} {c₀ : k}
    (hg : g (.ofAdd ⟨1⟩) = algebraMap k _ c₀) (hc₀ : ∀ n : ℕ, 0 < n → c₀ ^ n ≠ 1)
    {γ : Edge v v} (hγ : (Hom.points (Prestack.prod.snd S₀ (localSystems X BG))).app _ γ.edge =
      f.left.app (op ⦋1⦌) (ComposableArrows.mk₁ (ObjectProperty.homMk (Y.move g (𝟙 _)) :
        (⟨Y.family, trivial⟩ : ObjectProperty.FullSubcategory _) ⟶ ⟨Y.family, trivial⟩)))
    (hh : (Hom.points h).app _ (pointSlice.identityPoint _ v) = altSlice.edgeVertex v γ)
    (hF : ∀ {N : StableHomotopy (isStableCategory_halfTwisted L)} (α : x₀.R →+* End N)
      (β : x₀.R →ₐ[k] End ((ofHalfTwisted L).obj N)), (∀ a, β a = (ofHalfTwisted L).map (α a)) →
        HasNoCodirection η S β → HasFiniteCharts β → ∀ i : ℤ,
          ∃ s : Finset ((e.obj (hoObj (structureSheaf (localSystems X BG))))⟦i⟧ ⟶ N),
            AddSubgroup.closure {g | ∃ f ∈ s, ∃ a, g = f ≫ α a} = ⊤) (i : ℤ) :
    ∃ t : Finset ((e.obj (hoObj (structureSheaf (localSystems X BG))))⟦i⟧ ⟶
        e.obj ((toColours hm _).inv.obj (F.obj N))),
      AddSubgroup.closure {g | ∃ f ∈ t, ∃ r : x₀.R,
        g = f ≫ e.map ((toColours hm _).inv.map (F.map ((fstAction ρ _ r).app N)))} = ⊤ := by
  have : IsNoetherianRing x₀.R := Algebra.FiniteType.isNoetherianRing k _
  let aE : toColours hm (localSystems X BG) ⊣ (toColours hm (localSystems X BG)).inv :=
    (toColours hm (localSystems X BG)).asEquivalence.toAdjunction
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh (localSystems X BG)) hc
  have := adjF.right_adjoint_additive
  have := aE.right_adjoint_additive
  have := adj.left_adjoint_additive
  have : F.Linear k := adjF.linear_rightAdjoint
  have : (toColours hm (localSystems X BG)).inv.Linear k := aE.linear_rightAdjoint
  have : e.Linear k := linear_leftAdjoint_of_hasLanglandsLaws hG hGd hη hL hS hc' adj
  let P₀ := F ⋙ (toColours hm (localSystems X BG)).inv ⋙ e
  let α : x₀.R →ₐ[k] End (P₀.obj N) :=
    (P₀.mapEndAlgHom N).comp ((CatCenter.toEnd N).comp (fstAction ρ _))
  let β : x₀.R →ₐ[k] End ((ofHalfTwisted L).obj (P₀.obj N)) :=
    ((ofHalfTwisted L).mapEndAlgHom (P₀.obj N)).comp α
  exact hF α.toRingHom β (fun _ => rfl)
    (hasNoCodirection_of_sliceCone hG hGd hη hL hS hc hc' adj hx₀ Y hv ha adjG adjF hρ w hN
      fun _ => rfl)
    (hasFiniteCharts_of_sliceCone hG hGd hη hL hS hc hc' adj hx₀ Y hv ha adjG adjF hρ w hN
      (fun _ => rfl) hf hb₀ hg hc₀ hγ hh) i

end

include hG hGd hη hL hS hc hc' adj hx₀

/-- **The member with `a = 1`**: the left adjoint of the Langlands functor is bijective on maps to
its functions, up to torsion, if it is so at the members with `s = 0`. -/
theorem exists_isBijectiveUpToTorsion (hf : IsLocalSystemDictionary η f) [Algebra.Smooth k x₀.R]
    [IsDomain x₀.R] (hs : s ≠ 0) [Algebra.Smooth k Y.family.toBunPoint.algebra] {m : Ideal x₀.R}
    (hm : m.IsMaximal) (hsm : s ∈ m) {b₀ : ℤ}
    (hb₀ : ∀ E, connectiveHo (localSystems X BG) E → (halfTwistedTStructure hG L).le b₀ (e.obj E))
    (hF : ∀ {N : StableHomotopy (isStableCategory_halfTwisted L)} (α : x₀.R →+* End N)
      (β : x₀.R →ₐ[k] End ((ofHalfTwisted L).obj N)), (∀ a, β a = (ofHalfTwisted L).map (α a)) →
        HasNoCodirection η S β → HasFiniteCharts β → ∀ i : ℤ,
          ∃ s : Finset ((e.obj (hoObj (structureSheaf (localSystems X BG))))⟦i⟧ ⟶ N),
            AddSubgroup.closure {g | ∃ f ∈ s, ∃ a, g = f ≫ α a} = ⊤)
    (hU : ∀ ρ (i : Y.family ⟶ ρ), IsField ρ.toBunPoint.algebra →
      i.toBunHom.map.hom (Y.param s) = 0 →
        pointImages (localSystems X BG) (localSystemPoint f ρ).pt ≤
          e.homBijectiveFrom (hoObj (structureSheaf (localSystems X BG)))) :
    ∃ (ρ : _) (l : Y.family ⟶ ρ),
      (letI := (l.toBunHom.map.hom.comp Y.param).toRingHom.toAlgebra;
        IsLocalization.Away s ρ.toBunPoint.algebra) ∧
      ∀ {Q} (_ : hoPull (localSystemMap f ρ) ⊣ Q), IsBijectiveUpToTorsion e
        (hoObj (structureSheaf (localSystems X BG))) Q (CoarseFunctor.unitObject _) := by
  have := quasicategory_dgAlgebra k
  let hq := isCoCartesianFamily_moduleFamilyProj k
  have : Algebra.Smooth k Hd := hGd.1
  have hLS := isPerfectArtinStack_localSystems (X := X) hGd hη
  have hS₀ : IsPerfectArtinStack S₀ :=
    (exists_isStronglyInitial_dgPoints_of_point (isEquivalence_toAnimated k) ⟨_, hx₀⟩).elim
      fun _ hy => isPerfectArtinStack_of_isStronglyInitial hy
  have hV := isPerfectArtinStack_prod hS₀ hLS
  -- the affine prestacks over `S₀ × LS` of the members
  let P' := classicalLocalSystems X Hd
  let f' : P'.animatedPoints ⟶ (localSystems X BG).obj := f
  let Φ : P'.obj ⥤ CommAlgCat.{u} k := P'.p
  obtain ⟨g₀, hg, ha⟩ := exists_familyPoints x₀ Φ (Over.w f')
  let g : Over.mk (nerveMap (StructuredArrow.proj x₀.R Φ ⋙ Φ) ≫
      animatedAlgebras.ofAlgebraFunctor k) ⟶ (Prestack.prod S₀ (localSystems X BG)).obj :=
    Over.homMk g₀ <| (congrArg (g₀ ≫ ·) (Hom.points_proj (prod.snd _ _)).symm).trans <|
      (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ (localSystems X BG).proj) hg).trans <|
        (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w f'))
  obtain ⟨F, ⟨adjF⟩, _⟩ := hasCocontinuousPush_snd hq hS₀ (localSystems X BG)
  choose G adjG hG' using fun A => hasCocontinuousPush_toBase hq hV.1.2.1 (memberPoint g A).pt
  -- a point of infinite order
  let z : Multiplicative (ULift.{u} ℤ) →* Y.family.toBunPoint.algebra :=
    (algebraMap k Y.family.toBunPoint.algebra : k →* _).comp ((Units.coeHom k).comp
      ((zpowersHom kˣ (Units.mk0 2 two_ne_zero)).comp
        AddEquiv.ulift.toAddMonoidHom.toMultiplicative))
  have hz : z (.ofAdd ⟨1⟩) = algebraMap k _ 2 := by
    refine congrArg (algebraMap k Y.family.toBunPoint.algebra) ?_
    change ((Units.mk0 (2 : k) two_ne_zero ^ (1 : ℤ) : kˣ) : k) = 2
    rw [zpow_one]
    rfl
  have h2 (n : ℕ) (hn : 0 < n) : (2 : k) ^ n ≠ 1 := by
    exact_mod_cast (Nat.one_lt_two_pow hn.ne').ne'
  obtain ⟨τ, ρ, l, γ, i, r, h₁, h₂, h₃, h₄, hτ, hρ⟩ := Y.exists_summand z
  refine ⟨ρ, l ≫ r, hρ, fun {Q} adjQ => ?_⟩
  let obj (B : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))))
      (b : x₀.R →ₐ[k] B.toBunPoint.algebra) : StructuredArrow x₀.R Φ :=
    StructuredArrow.mk (T := Φ) (Y := (⟨B, trivial⟩ : ObjectProperty.FullSubcategory _))
      (CommAlgCat.ofHom b : x₀.R ⟶ B.toBunPoint.algebra)
  let A := obj Y.family Y.param
  let A' := obj τ (l.toBunHom.map.hom.comp Y.param)
  let B := obj ρ ((l ≫ r).toBunHom.map.hom.comp Y.param)
  let φ' : A ⟶ A := StructuredArrow.homMk (ObjectProperty.homMk (Y.move z (𝟙 _)))
    (CommAlgCat.hom_ext (AlgHom.ext fun b => Y.move_param z (𝟙 _) b))
  let l' : A ⟶ A' := StructuredArrow.homMk (ObjectProperty.homMk l) rfl
  let γ' : A' ⟶ A' := StructuredArrow.homMk (ObjectProperty.homMk γ)
    (CommAlgCat.hom_ext (AlgHom.ext fun b =>
      (congrArg (fun m : Y.family ⟶ τ => m.toBunHom.map.hom (Y.param b)) h₁).symm.trans
        (congrArg l.toBunHom.map.hom (Y.move_param z (𝟙 _) b))))
  let i' : B ⟶ A' := StructuredArrow.homMk (ObjectProperty.homMk i)
    (CommAlgCat.hom_ext (AlgHom.ext fun b => h₄ b))
  let r' : A' ⟶ B := StructuredArrow.homMk (ObjectProperty.homMk r) rfl
  obtain ⟨hf₁, hf₂⟩ := Y.exists_param_of_move hz h2
  have : IsNoetherianRing x₀.R := Algebra.FiniteType.isNoetherianRing k _
  refine isBijectiveUpToTorsion_of_family (hm := hq) hLS hx₀ (f := f') (g := g) hg ha
    (fun A => (adjG A).some) adjF (isCocomplete_halfTwisted L) hc adj (φ := φ') (l := l') (γ := γ')
    (i := i') (r := r') ?_ ?_ ?_ hm hsm ?_ hf₁ hf₂ ?_ ?_ ?_ ?_ ?_ adjQ
  · exact StructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ h₁)
  · exact StructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ h₂)
  · exact StructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ h₃)
  · intro b hb
    let := ((l ≫ r).toBunHom.map.hom.comp Y.param).toRingHom.toAlgebra
    have hb' : b = 0 := IsLocalization.injective ρ.toBunPoint.algebra
      (powers_le_nonZeroDivisors_of_noZeroDivisors hs) (hb.trans (map_zero _).symm)
    exact hb' ▸ m.zero_mem
  · intro b hb
    let := l.toBunHom.map.hom.toRingHom.toAlgebra
    obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      (IsLocalization.map_eq_zero_iff (.powers (Y.param s)) τ.toBunPoint.algebra b).1 hb
    exact ⟨n, hn⟩
  · intro b
    let := l.toBunHom.map.hom.toRingHom.toAlgebra
    obtain ⟨⟨b', _, n, rfl⟩, hn⟩ :=
      IsLocalization.surj (.powers (Y.param s)) (show τ.toBunPoint.algebra from b)
    refine ⟨n, b', hn.symm.trans ((mul_comm _ _).trans (congrArg (· * _) ?_))⟩
    exact map_pow (algebraMap Y.family.toBunPoint.algebra τ.toBunPoint.algebra) _ _
  · let := l.toBunHom.map.hom.toRingHom.toAlgebra
    exact IsLocalization.Away.algebraMap_isUnit (S := τ.toBunPoint.algebra) (Y.param s)
  · intro Q₀ adj₀ a ha' M p d hM
    have := isLocalizing_unitBijective hLS (isCocomplete_halfTwisted L) hc adj
    have : IsNoetherianRing Y.family.toBunPoint.algebra := Algebra.FiniteType.isNoetherianRing k _
    refine prop_cone_of_members hLS adj₀ (fun B i j hB _ hj h₀ => hU B i hB ?_) hM
    obtain ⟨ε, hε⟩ := altSlice.exists_edge_identity
      ((nerve.edgeMk (ObjectProperty.homMk i : A.right ⟶ ⟨B, trivial⟩)).map f'.left)
    exact (hom_eq_zero_of_pointFunctions ha' h₀ (x' := pointSliceOrigin (localSystemPoint f B))
      (ε := ε.ofEq rfl hj.symm) (φ := i.toBunHom.map)
      ((congrArg ((localSystems X BG).proj.app _) hε).trans (hom_app_edgeMk f' _)) :)
  · intro h w hh N p d hN i
    obtain ⟨a, ha⟩ := ha A
    have h₅ : (Hom.points (Prestack.prod.snd S₀ (localSystems X BG))).app _ (memberPoint g A).pt =
      (localSystemPoint f Y.family).pt := snd_memberPoint hg A
    have h₆ : S₀.proj.app _ a.edge = (discreteEdge (CommAlgCat.ofHom Y.param :
      x₀.R ⟶ Y.family.toBunPoint.algebra)).edge := ha
    have h₇ : (nerveMap (StructuredArrow.proj x₀.R Φ)).app (op ⦋1⦌) (nerve.edgeMk φ').edge =
        (ComposableArrows.mk₁ (ObjectProperty.homMk (Y.move z (𝟙 _)) :
          (⟨Y.family, trivial⟩ : ObjectProperty.FullSubcategory _) ⟶ ⟨Y.family, trivial⟩)) :=
      (StructuredArrow.proj x₀.R Φ).nerveMap_app_edgeMk φ'
    have h₈ : Function.Surjective (functionsAt hq x₀ hx₀).toAlgHom :=
      (functionsAt hq x₀ hx₀).surjective
    exact exists_finset_of_sliceCone hG hGd hη hL hS hc hc' adj hx₀ Y h₅ h₆ (adjG A).some adjF h₈ w
      hN hf hb₀ hz h2 (γ := (nerve.edgeMk φ').map g.left) ((congrArg (fun g => g.app (op ⦋1⦌)
        (nerve.edgeMk φ').edge) hg).trans (congrArg (f.left.app (op ⦋1⦌)) h₇)) hh hF i

end SatakeTheory.MainEquivalence
