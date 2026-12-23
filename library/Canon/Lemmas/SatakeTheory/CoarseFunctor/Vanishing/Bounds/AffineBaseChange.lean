import Canon.Lemmas.DerivedGeometry.AffineMorphism.With
import Canon.Lemmas.DerivedGeometry.BaseChange.StrictPullback
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothBaseChanges
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.LevelSmooth
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# Base change of smooth affine morphisms

Affine left fibrations with base changes in a set of maps of algebras are stable under base change
along maps that are equivalences on the slices under vertices.  So the base change of a smooth
affine left fibration of prestacks along any map is smooth and affine on dg points.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.2, Section 4.

## Main results

* `SatakeTheory.CoarseFunctor.isAffineMorphismWith_of_isPullback`: base change.
* `SatakeTheory.CoarseFunctor.isAffineMorphismWith_dgPointsMap`: smooth affine left fibrations.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- **Base change** of affine left fibrations with base changes in `S`. -/
theorem isAffineMorphismWith_of_isPullback {B B₁ A W X Q : SSet.{u}} [Quasicategory B]
    [Quasicategory B₁] [Quasicategory X] [Quasicategory Q] {q : W ⟶ B} {p : A ⟶ B₁} {F : B₁ ⟶ B}
    {S : Set (B _⦋1⦌)} (hcomp : ∀ t : B _⦋2⦌, B.δ 2 t ∈ S → B.δ 0 t ∈ S → B.δ 1 t ∈ S)
    (hinv : ∀ {a b : B _⦋0⦌} (e : Edge a b), IsInvertibleEdge e → e.edge ∈ S)
    (hq : leftFibrations q) (hp : leftFibrations p) {e : X ⟶ W} (he : leftFibrations e)
    (hS : IsAffineMorphismWith q S e) {G : A ⟶ W} (hG : G ≫ q = p ≫ F) {G' : Q ⟶ X} {e' : Q ⟶ A}
    (hQ : IsPullback G' e' e G)
    (h : ∀ a : A _⦋0⦌, ∃ (T T' : SSet.{u}) (π : T ⟶ A) (π' : T' ⟶ W) (k : T ⟶ T') (s : T _⦋0⦌),
      leftFibrations π ∧ leftFibrations π' ∧ k ≫ π' = π ≫ G ∧ IsEquivalence k ∧
        IsStronglyInitial s ∧ π.app _ s = a) :
    IsAffineMorphismWith p {ε | F.app _ ε ∈ S} e' := by
  have := hq.innerFibration
  have : Quasicategory W := quasicategory_of_innerFibration q
  have : MorphismProperty.IsStableUnderBaseChange leftFibrations.{u} := by
    unfold leftFibrations
    infer_instance
  have : MorphismProperty.IsStableUnderComposition leftFibrations.{u} := by
    unfold leftFibrations
    infer_instance
  refine isAffineMorphismWith_of_forall (S := {ε | F.app _ ε ∈ S}) (fun t h₂ h₀ => ?_)
    (fun ε hε => hinv (ε.map F) (hε.map F)) hp
    (MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isPullback hQ he) hp) fun a => ?_
  · have := hcomp (F.app _ t)
    simp only [Set.mem_ofPred_eq, ← SSet.δ_naturality_apply] at this h₂ h₀ ⊢
    exact this h₂ h₀
  obtain ⟨T, T', π, π', k, s, hπ, hπ', hk, hke, hs, hsa⟩ := h a
  have hks := hke.isStronglyInitial_app hs
  obtain ⟨v', e₀, hv', he₀⟩ := hS.exists_edge_pullback hcomp hinv hq hπ' hks
  let m : pullback (π ≫ G) e ⟶ pullback π' e :=
    pullback.map (π ≫ G) e π' e k (𝟙 X) (𝟙 W) (by simp [hk]) (by simp)
  have hm : IsEquivalence m := isEquivalence_pullback_map_fst he hk hke
  obtain ⟨v, hv⟩ := (exists_isStronglyInitial_iff_of_isEquivalence hm).2 ⟨v', hv'⟩
  have hmv := hm.isStronglyInitial_app hv
  obtain ⟨ω⟩ := hv'.nonempty_edge (m.app _ v)
  let i := ((IsPullback.of_hasPullback π e').flip.paste_horiz hQ).flip.isoPullback
  have hi : (pullback.fst π e').app _ (i.inv.app _ v) = (pullback.fst (π ≫ G) e).app _ v := by
    rw [show (pullback.fst π e').app _ (i.inv.app _ v) =
      (i.inv ≫ pullback.fst π e').app _ v from rfl, IsPullback.isoPullback_inv_fst]
  obtain ⟨ε⟩ := hs.nonempty_edge ((pullback.fst π e').app _ (i.inv.app _ v))
  have hkv : k.app _ ((pullback.fst π e').app _ (i.inv.app _ v)) =
      (pullback.fst π' e).app _ (m.app _ v) := by
    rw [hi, show (pullback.fst π' e).app _ (m.app _ v) = (m ≫ pullback.fst π' e).app _ v from rfl,
      pullback.lift_fst]
    rfl
  obtain ⟨t⟩ := hks.nonempty_compStruct e₀ (ω.map (pullback.fst π' e)) ((ε.map k).ofEq rfl hkv)
  have ht := hcomp ((t.map π').map q).simplex (by rw [((t.map π').map q).d₂]; exact he₀) (by
    rw [((t.map π').map q).d₀]
    exact hinv _ ((((hv'.isInvertibleEdge hmv ω).map (pullback.fst π' e)).map π').map q))
  rw [((t.map π').map q).d₁] at ht
  refine ⟨T, π, s, i.inv.app _ v, ε, hπ, hs, hsa,
    (isStronglyInitial_app_iff_of_isIso i.inv v).2 hv, (congrArg (· ∈ S) ?_).mp ht⟩
  have h₁ : k ≫ π' ≫ q = π ≫ p ≫ F := by rw [reassoc_of% hk, hG]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋1⦌)) ε.edge

/-- A map of prestacks is an equivalence from the affine of a point to that of its image. -/
theorem isEquivalence_slice_map {k : Type u} [CommRing k] {V X : Prestack k} (f : V ⟶ X)
    (y : V.points _⦋0⦌) : IsEquivalence (altSlice.postcomp (p := SSet.const y)
      (p' := SSet.const ((Hom.points f).app _ y)) (Hom.points f)
      (const_comp (X := (Δ[0] : SSet.{u + 1})) y _)) := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base V
  have := pointSlice.quasicategory_base X
  let t := altSlice.postcomp X.proj (p := SSet.const ((Hom.points f).app _ y))
    (const_comp (X := (Δ[0] : SSet.{u + 1})) ((Hom.points f).app _ y) X.proj)
  have ht : trivialFibrations t := altSlice.trivialFibrations_postcomp_vertex X.property _ _
  have h : trivialFibrations (altSlice.postcomp (Hom.points f ≫ X.proj)
      (const_comp (X := (Δ[0] : SSet.{u + 1})) y _)) :=
    altSlice.trivialFibrations_postcomp_vertex (Hom.points_proj f ▸ V.property) _ _
  refine .of_comp_right (F' := t)
    (isEquivalence_of_trivialFibration t fun _ => ht _ inferInstance) ?_
  rw [altSlice.postcomp_postcomp]
  exact isEquivalence_of_trivialFibration _ fun _ => h _ inferInstance

variable {k : Type u} [CommRing k] [Algebra ℚ k] {U V Y Z : Prestack k}

/-- **Base changes of smooth affine left fibrations** are smooth and affine on dg points. -/
theorem isAffineMorphismWith_dgPointsMap (hT : IsEquivalence (toAnimated k)) {g : U ⟶ V}
    (hg : leftFibrations (Hom.points g))
    (hS : IsAffineMorphismWith V.proj {e | animatedAlgebras.IsSmooth e} (Hom.points g))
    {a : Y ⟶ U} {f : Y ⟶ Z} {b : Z ⟶ V}
    (sq : IsPullback (Hom.points a) (Hom.points f) (Hom.points g) (Hom.points b)) :
    IsAffineMorphismWith (dgPoints.algebra Z)
      {e | animatedAlgebras.IsSmooth ((toAnimated k).app _ e)} (dgPointsMap f) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have := pointSlice.quasicategory_base U
  have := pointSlice.quasicategory_base V
  have := pointSlice.quasicategory_base Z
  have := quasicategory_dgPoints Y
  refine isAffineMorphismWith_of_isPullback (G := ((dgPoints Z).ι ≫ fst _ _) ≫ Hom.points b)
    isSmooth_δ_one animatedAlgebras.isSmooth_of_isInvertibleEdge V.property
    (leftFibrations_dgPointsAlgebra Z) hg hS ?_ ((isPullback_dgPointsMap f).paste_horiz sq)
    fun y => ?_
  · rw [Category.assoc, Hom.points_proj]
    exact (isPullback_dgPoints Z).w
  let h : altSlice (SSet.const y.1.1 : Δ[0] ⟶ Z.points) ⟶
      altSlice (SSet.const ((Hom.points b).app _ y.1.1) : Δ[0] ⟶ V.points) :=
    altSlice.postcomp (Hom.points b) (const_comp _ _)
  exact ⟨_, _, dgPointsMap (pointSlice.toBase Z y.1.1), altSlice.forget _,
    ((dgPoints (pointSlice Z y.1.1)).ι ≫ fst _ _) ≫ h, pointSlice.identityDGPoint Z y,
    pointSlice.leftFibrations_dgPointsMap Z _, altSlice.leftFibrations_forget _,
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (altSlice.postcomp_forget _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Hom.points b)
        (isPullback_dgPointsMap (pointSlice.toBase Z _)).w).trans (Category.assoc _ _ _)))),
    (isEquivalence_dgPoints_fst hT (pointSlice Z y.1.1)).comp (isEquivalence_slice_map b y.1.1),
    pointSlice.isStronglyInitial_identityDGPoint Z y hT, pointSlice.dgPointsMap_identityDGPoint Z y⟩

end SatakeTheory.CoarseFunctor

end
