import Canon.Lemmas.MainEquivalence.AffineMaps.Proofs.EtaleCancellation
import Canon.Lemmas.MainEquivalence.EtaleSections.Proofs.PathPoints
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.PointValues
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.PulledFunctions

/-!
# Local systems with values in an affine family

Let `W` be an affine family over a stack `Z`.  Over an affine of local systems with values in `Z`
the lifts to local systems with values in `W` are an affine, and they are closed in the lifts of
their values at a point.  So a lift is closed among the local systems whose value at the point is
lifted.

## Main results

* `MainEquivalence.surjective_piZeroMap_value`: algebras.
* `DerivedGeometry.isStronglyInitial_app_of_isPullback`: base changes of equivalent affines.
* `MainEquivalence.isAffineMorphismWith_surjective_of_value`: families.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral LanglandsTheory
open SatakeTheory SatakeTheory.CoarseFunctor
open Limits (pullback pullback.fst pullback.snd)

noncomputable section

namespace DerivedGeometry

/-- A map between left fibrations corepresented by one vertex is an equivalence after each base
change. -/
theorem isStronglyInitial_app_of_isPullback {S A A' C P P' : SSet.{u}} [Quasicategory S]
    [Quasicategory C] {τ : A ⟶ S} {π : A' ⟶ S} (hτ : leftFibrations τ) (hπ : leftFibrations π)
    {g : A ⟶ A'} (hg : g ≫ π = τ) {w : A _⦋0⦌} (hw : IsStronglyInitial w)
    (hgw : IsStronglyInitial (g.app _ w)) {f : C ⟶ S} {a : P ⟶ A} {b : P ⟶ C}
    (h : IsPullback a b τ f) {a' : P' ⟶ A'} {b' : P' ⟶ C} (h' : IsPullback a' b' π f) {m : P ⟶ P'}
    (h₁ : m ≫ a' = a ≫ g) (h₂ : m ≫ b' = b) {c : P _⦋0⦌} (hc : IsStronglyInitial c) :
    IsStronglyInitial (m.app _ c) := by
  have := hτ.innerFibration
  have := hπ.innerFibration
  exact ((InfinityCat.IsEquivalence.isEquivalenceOver
    (leftFibrations.isEquivalence_of_isStronglyInitial hτ hπ g hg hw hgw)
    (leftFibrations.isCoCartesianFibration hτ) (leftFibrations.isCoCartesianFibration hπ)
    hg).isEquivalence_baseChange h h' h₁ h₂).isStronglyInitial_app hc

end DerivedGeometry

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [GeometricallyConnected X.hom] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
  [Nonempty X.left] {R R' T W Z : Prestack k} {v : W ⟶ Z}

attribute [local instance] RankOne.preadditiveColours in
/-- **The algebra of a local system is a quotient of that of its value at a point.** -/
theorem surjective_piZeroMap_value (x : point k ⟶ schemeDeRham X)
    (hv : leftFibrations (Hom.points v)) (ha : IsAffineMorphism (Hom.points v))
    {r : R ⟶ localSystems X W} {s : R ⟶ T} {q : T ⟶ localSystems X Z}
    (sq : IsPullback (Hom.points r) (Hom.points s) (Hom.points (localSystemsMap X v))
      (Hom.points q)) {r' : R' ⟶ W} {s' : R' ⟶ T} (sq' : IsPullback (Hom.points r')
      (Hom.points s') (Hom.points v) (Hom.points (q ≫ evaluationAt x Z))) {ρ : R ⟶ R'}
    (hr : ρ ≫ r' = r ≫ evaluationAt x W) (hs : ρ ≫ s' = s) {y : T.points _⦋0⦌}
    (hy : IsStronglyInitial y) {c : R.points _⦋0⦌} (hc : IsStronglyInitial c) {c' : R'.points _⦋0⦌}
    (e : SSet.Edge c' ((Hom.points ρ).app _ c)) :
    Function.Surjective (animatedAlgebras.piZeroMap (R'.proj.app _ e.edge)) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_points T
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hT := isEquivalence_dgPoints_fst (isEquivalence_toAnimated k) T
  obtain ⟨w, κ, hκ⟩ := hT.exists_edge_to_app y
  obtain ⟨J⟩ := hκ.nonempty_invStruct
  refine surjective_piZeroMap_of_pullFunction (fun g => ?_) hc e
  obtain ⟨b, hb⟩ := exists_map_value_eq x hv ha sq sq' hr hs
    (hT.isStronglyInitial_of_app (hy.of_invStruct J)) (colourFunction hm _ g)
  refine ⟨(colourFunction hm _).symm b, (colourFunction hm _).injective ?_⟩
  rw [colourFunction_pullFunction, RingEquiv.apply_symm_apply]
  exact hb

variable {B E E' F Q Y : Prestack k}

/-- **A local system is closed among those with the same value at a point**, in a family. -/
theorem isAffineMorphismWith_surjective_of_value (x : point k ⟶ schemeDeRham X)
    (hv : leftFibrations (Hom.points v)) (hva : IsAffineMorphism (Hom.points v))
    {q : Y ⟶ localSystems X Z} {φ : Y ⟶ B} {j : B ⟶ Z} (hqj : q ≫ evaluationAt x Z = φ ≫ j)
    {r : Q ⟶ localSystems X W} {s : Q ⟶ Y} (sqQ : IsPullback (Hom.points r) (Hom.points s)
      (Hom.points (localSystemsMap X v)) (Hom.points q)) {r' : E' ⟶ W} {s' : E' ⟶ B}
    (sqE : IsPullback (Hom.points r') (Hom.points s') (Hom.points v) (Hom.points j)) {ρ : Q ⟶ E'}
    (hr : ρ ≫ r' = r ≫ evaluationAt x W) (hs : ρ ≫ s' = s ≫ φ) {c : Q.points _⦋0⦌}
    (hc : IsStronglyInitial c) (hρ : IsStronglyInitial ((Hom.points ρ).app _ c)) {e : E ⟶ B}
    (he : leftFibrations (Hom.points e)) {a : F ⟶ E} {b : F ⟶ Y}
    (sq : IsPullback (Hom.points a) (Hom.points b) (Hom.points e) (Hom.points φ))
    {t : F.points _⦋0⦌} (ht : IsStronglyInitial ((Hom.points a).app _ t))
    (hb : (Hom.points b).app _ t = (Hom.points s).app _ c) :
    IsAffineMorphismWith F.proj {e | Function.Surjective (animatedAlgebras.piZeroMap e)}
      (Hom.points (pointSlice.toBase F t)) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_points Y
  have := quasicategory_points B
  have := quasicategory_points F
  have hE' : leftFibrations (Hom.points s') :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sqE hv
  have hQ : leftFibrations (Hom.points s) := MorphismProperty.of_isPullback
    (P := leftHornInclusions.rlp) sqQ (InfinityCat.mappingFibration.leftFibrations_postcomp hv)
  have hF : leftFibrations (Hom.points b) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq he
  have key {V W : Prestack k} {f g : V ⟶ W} (h : f = g) (w : V.points _⦋0⦌) :
      (Hom.points f).app _ w = (Hom.points g).app _ w := h ▸ rfl
  -- the local systems with their values in `E`
  obtain ⟨H, hH, hHε⟩ := exists_hom_app_eq he s' hρ ((Hom.points a).app _ t)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) t).trans
      ((congrArg ((Hom.points φ).app _) hb).trans (key hs.symm c)))
  obtain ⟨σ, hσ₁, hσ₂⟩ := exists_hom_of_isPullback sq (ρ ≫ H) s (by rw [Category.assoc, hH, hs])
  have hσc : (Hom.points σ).app _ c = t :=
    app_ext_of_isPullback sq ((key hσ₁ c).trans hHε) ((key hσ₂ c).trans hb.symm)
  obtain ⟨g, hg, hgc⟩ := exists_hom_app_eq (pointSlice.leftFibrations_points F t) σ hc
    (pointSlice.identityPoint F t) ((pointSlice.toBase_identityPoint F t).trans hσc.symm)
  let δ := Hom.points (pointSlice.toBase F t)
  have hδ : leftFibrations δ := pointSlice.leftFibrations_points F t
  have hcomp := piZeroMap_δ_one (k := k) (P := fun f => Function.Surjective f)
    RingHom.surjective_respectsIso RingHom.surjective_stableUnderComposition
  have hinv {a b : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge a b) (he : IsInvertibleEdge e) :=
    piZeroMap_of_isInvertibleEdge (k := k) (P := fun f => Function.Surjective f)
      RingHom.surjective_respectsIso (fun _ _ => Function.surjective_id) e he
  refine isAffineMorphismWith_of_forall hcomp hinv F.property
    (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hδ F.property) fun w => ?_
  -- families over an affine
  let y := (Hom.points b).app _ w
  let S := pointSlice Y y
  let m : S ⟶ Y := pointSlice.toBase Y y
  have := quasicategory_points S
  have hm : leftFibrations (Hom.points m) := pointSlice.leftFibrations_points Y y
  have hi : IsStronglyInitial (pointSlice.identityPoint Y y) :=
    HomInitial.isStronglyInitial_identity y
  have sqS := strictPullback.isPullback_points m s hQ
  have sqS' := strictPullback.isPullback_points (m ≫ φ) s' hE'
  obtain ⟨τ, hτ₁, hτ₂⟩ := exists_hom_of_isPullback sqS' (strictPullback.fst m s hQ)
    (strictPullback.snd m s hQ ≫ ρ) (by
      rw [Category.assoc, hs, ← Category.assoc, ← Category.assoc, strictPullback.condition])
  have hL : leftFibrations (Hom.points (localSystemsMap X v)) :=
    InfinityCat.mappingFibration.leftFibrations_postcomp hv
  have hp {V W : Prestack k} (f : V ⟶ W) : leftFibrations (Hom.points f ≫ W.proj) :=
    Hom.points_proj f ▸ V.property
  have hQS : leftFibrations (Hom.points (strictPullback.fst m s hQ)) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sqS.flip hQ
  have hES : leftFibrations (Hom.points (strictPullback.fst (m ≫ φ) s' hE')) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sqS'.flip hE'
  have sq₁ := sqS.flip.paste_horiz sqQ
  have sq₂ := sqS'.flip.paste_horiz sqE
  obtain ⟨i₂, hi₂⟩ := exists_isStronglyInitial_of_isAffineMorphism (W := Over.mk _)
    ((isAffineMorphism_localSystemsMap hv hva).of_isPullback_over hL (localSystems X Z).property
      (hp (m ≫ q)) sq₁) hi
  obtain ⟨i₁, hi₁⟩ := exists_isStronglyInitial_of_isAffineMorphism (W := Over.mk _)
    (hva.of_isPullback_over hv Z.property (hp ((m ≫ φ) ≫ j)) sq₂) hi
  obtain ⟨α⟩ := hi₁.nonempty_edge ((Hom.points τ).app _ i₂)
  have hα := surjective_piZeroMap_value x hv hva (r := strictPullback.snd m s hQ ≫ r) (q := m ≫ q)
    sq₁ (r' := strictPullback.snd (m ≫ φ) s' hE' ≫ r') (sq' := by
      rw [show (m ≫ q) ≫ evaluationAt x Z = (m ≫ φ) ≫ j by
        rw [Category.assoc, hqj, Category.assoc]]
      exact sq₂) (ρ := τ) (by rw [← Category.assoc, hτ₂, Category.assoc, hr, Category.assoc])
    hτ₁ hi hi₂ α
  -- local systems with their values in `E` over the affine
  let π := pullback.snd (Hom.points m) (Hom.points b)
  have hπ : leftFibrations π := MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hm
  have sqF := (IsPullback.of_hasPullback (Hom.points m) (Hom.points b)).flip
  have sqD := (IsPullback.of_hasPullback π δ).flip
  obtain ⟨κ, hκ₁, hκ₂⟩ := exists_hom_of_isPullback sq (strictPullback.snd (m ≫ φ) s' hE' ≫ H)
    (strictPullback.fst (m ≫ φ) s' hE' ≫ m) (by
      rw [Category.assoc, Category.assoc, hH, strictPullback.condition])
  let m₁ : (strictPullback (m ≫ φ) s' hE').points ⟶ pullback (Hom.points m) (Hom.points b) :=
    pullback.lift (Hom.points (strictPullback.fst (m ≫ φ) s' hE')) (Hom.points κ)
      (congrArg Hom.points hκ₂).symm
  have h₁ : m₁ ≫ π = Hom.points κ := pullback.lift_snd _ _ _
  have h₂ : m₁ ≫ pullback.fst _ _ = Hom.points (strictPullback.fst (m ≫ φ) s' hE') :=
    pullback.lift_fst _ _ _
  have hκ : τ ≫ κ = strictPullback.snd m s hQ ≫ σ := by
    refine prestackHom_ext (sq.hom_ext (congrArg Hom.points (?_ : (τ ≫ κ) ≫ a = (_ ≫ σ) ≫ a))
      (congrArg Hom.points (?_ : (τ ≫ κ) ≫ b = (_ ≫ σ) ≫ b)))
    · rw [Category.assoc, hκ₁, ← Category.assoc, hτ₂, Category.assoc, Category.assoc, hσ₁]
    · rw [Category.assoc, hκ₂, ← Category.assoc, hτ₁, Category.assoc, hσ₂, strictPullback.condition]
  let m₂ : (strictPullback m s hQ).points ⟶ pullback π δ :=
    pullback.lift (Hom.points τ ≫ m₁) (Hom.points (strictPullback.snd m s hQ ≫ g)) (by
      rw [Category.assoc, h₁]
      exact congrArg Hom.points (hκ.trans ((congrArg (_ ≫ ·) hg.symm).trans
        (Category.assoc _ _ _).symm)))
  have h₃ : m₂ ≫ pullback.fst π δ = Hom.points τ ≫ m₁ := pullback.lift_fst _ _ _
  have hm₁ : IsStronglyInitial (m₁.app _ i₁) :=
    isStronglyInitial_app_of_isPullback hE' he (congrArg Hom.points hH) hρ (hHε.symm ▸ ht) sqS'.flip
      (sqF.paste_horiz sq) (by rw [← Category.assoc, h₁]; exact congrArg Hom.points hκ₁) h₂ hi₁
  have hm₂ : IsStronglyInitial (m₂.app _ i₂) :=
    isStronglyInitial_app_of_isPullback hQ
      (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hδ hF) (g := Hom.points g)
      (congrArg Hom.points (show g ≫ pointSlice.toBase F t ≫ b = s by
        rw [← Category.assoc, hg, hσ₂])) hc (hgc.symm ▸ HomInitial.isStronglyInitial_identity t)
      sqS.flip (sqD.paste_vert sqF) (m := m₂) (pullback.lift_snd _ _ _)
      (by rw [← Category.assoc, h₃, Category.assoc, h₂]; exact congrArg Hom.points hτ₁) hi₂
  have hπF := MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hπ F.property
  have hfst : leftFibrations (pullback.fst π δ) :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) _ _ hδ
  have h₄ : m₁ ≫ π ≫ F.proj = (strictPullback (m ≫ φ) s' hE').proj := by
    rw [← Category.assoc, h₁, Hom.points_proj]
  have h₅ : (strictPullback (m ≫ φ) s' hE').proj.app _ α.edge =
      (π ≫ F.proj).app _ (m₁.app _ α.edge) := (congrArg (fun f => f.app _ α.edge) h₄).symm
  replace hα := (congrArg (fun e => Function.Surjective (animatedAlgebras.piZeroMap e)) h₅).mp hα
  have h := isAffineMorphismWith_piZeroMap_of_isStronglyInitial
    (P := fun f => Function.Surjective f) RingHom.surjective_respectsIso
    RingHom.surjective_stableUnderComposition (fun _ _ => Function.surjective_id) hπF hfst
    (isAffineMorphism_of_isStronglyInitial (animatedAlgebras.hasPushouts k) _ hπF
      (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hfst hπF) ⟨_, hm₂⟩ ⟨_, hm₁⟩)
    RingHom.surjective_isStableUnderBaseChange hm₁ hm₂
    ((α.map m₁).ofEq rfl (congrArg (fun f => f.app _ i₂) h₃).symm) hα
  obtain ⟨w', -, hw'⟩ := LeftClass.exists_pullback_vertex (f := Hom.points m) (g := Hom.points b)
    (pointSlice.identityPoint Y y) w (pointSlice.toBase_identityPoint Y y)
  have := h.exists_of_pullback hcomp hinv F.property hδ hπ w'
  rwa [hw'] at this

end MainEquivalence
