import Canon.Lemmas.DerivedGeometry.EtaleLift.EtaleEdges
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedEtale
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ZeroHomologyIso
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Bounds.AffineBaseChange
import Mathlib.RingTheory.RingHom.FiniteType

/-!
# Families of finite type over noetherian algebras

Base changes of affine left fibrations are affine on dg points, with the same kind of maps of
algebras.  So the universal algebra of an affine family inherits the properties that these maps keep:
over a noetherian algebra, a family of finite type is noetherian.

## Main results

* `DerivedGeometry.Prestack.isAffineMorphismWith_dgPointsMap`: base changes on dg points.
* `DerivedGeometry.Prestack.holds_of_isPullback`: properties of the universal algebra of a family.
* `DerivedGeometry.isNoetherianRing_of_finiteType`: algebras of finite type over noetherian ones.
-/

universe u

open CategoryTheory InfinityCat Limits MonoidalCategory CartesianMonoidalCategory Opposite
  Simplicial SSet

noncomputable section

namespace DerivedGeometry.animatedAlgebras

variable {k : Type u} [CommRing k]

/-- Maps of finite type on `π₀` compose. -/
theorem finiteType_of_compStruct {A B C : (animatedAlgebras k) _⦋0⦌} {e₀₁ : Edge A B}
    {e₁₂ : Edge B C} {e₀₂ : Edge A C} (s : Edge.CompStruct e₀₁ e₁₂ e₀₂)
    (h₀₁ : (piZeroMap e₀₁.edge).FiniteType) (h₁₂ : (piZeroMap e₁₂.edge).FiniteType) :
    (piZeroMap e₀₂.edge).FiniteType := by
  have h {A B : (animatedAlgebras k) _⦋0⦌} (e : Edge A B) :=
    homEquiv_map_piZero_iff (P := fun f => f.FiniteType) RingHom.finiteType_respectsIso e
  refine (h e₀₂).1 ?_
  rw [← nerve.homEquiv_comp (s.map (piZero k))]
  exact ((h e₁₂).2 h₁₂).comp ((h e₀₁).2 h₀₁)

/-- Maps of finite type on `π₀` compose, for a simplex. -/
theorem finiteType_δ_one (t : (animatedAlgebras k) _⦋2⦌)
    (h₂ : (piZeroMap ((animatedAlgebras k).δ 2 t)).FiniteType)
    (h₀ : (piZeroMap ((animatedAlgebras k).δ 0 t)).FiniteType) :
    (piZeroMap ((animatedAlgebras k).δ 1 t)).FiniteType := by
  let a := (animatedAlgebras k).δ 1 ((animatedAlgebras k).δ 2 t)
  let b := (animatedAlgebras k).δ 0 ((animatedAlgebras k).δ 2 t)
  let c := (animatedAlgebras k).δ 0 ((animatedAlgebras k).δ 0 t)
  exact finiteType_of_compStruct
    (e₀₁ := (Edge.mk ((animatedAlgebras k).δ 2 t) rfl rfl : Edge a b))
    (e₁₂ := (Edge.mk ((animatedAlgebras k).δ 0 t)
      (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) t).symm rfl : Edge b c))
    (e₀₂ := (Edge.mk ((animatedAlgebras k).δ 1 t)
      (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl t).symm
      (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl t).symm : Edge a c))
    (Edge.CompStruct.mk t rfl rfl rfl) h₂ h₀

/-- Invertible maps are of finite type on `π₀`. -/
theorem finiteType_of_isInvertibleEdge {A B : (animatedAlgebras k) _⦋0⦌} (e : Edge A B)
    (he : IsInvertibleEdge e) : (piZeroMap e.edge).FiniteType := by
  have := (isInvertibleEdge_iff_isIso_homEquiv _).1 (he.map (piZero k))
  exact .of_surjective _ ((bijective_homEquiv_map_piZero_iff e).1
    (ConcreteCategory.bijective_of_isIso (nerve.homEquiv (e.map (piZero k))))).2

end DerivedGeometry.animatedAlgebras

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {U V Y Z : Prestack k}

/-- **Base changes of affine left fibrations** on dg points. -/
theorem isAffineMorphismWith_dgPointsMap (hT : InfinityCat.IsEquivalence (toAnimated k))
    {S : Set ((animatedAlgebras k) _⦋1⦌)}
    (hcomp : ∀ t : (animatedAlgebras k) _⦋2⦌, (animatedAlgebras k).δ 2 t ∈ S →
      (animatedAlgebras k).δ 0 t ∈ S → (animatedAlgebras k).δ 1 t ∈ S)
    (hinv : ∀ {a b : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge a b), IsInvertibleEdge e → e.edge ∈ S)
    {g : U ⟶ V} (hg : leftFibrations (Hom.points g))
    (hS : IsAffineMorphismWith V.proj S (Hom.points g))
    {a : Y ⟶ U} {f : Y ⟶ Z} {b : Z ⟶ V}
    (sq : IsPullback (Hom.points a) (Hom.points f) (Hom.points g) (Hom.points b)) :
    IsAffineMorphismWith (dgPoints.algebra Z) {e | (toAnimated k).app _ e ∈ S} (dgPointsMap f) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have := pointSlice.quasicategory_base U
  have := pointSlice.quasicategory_base V
  have := pointSlice.quasicategory_base Z
  have := quasicategory_dgPoints Y
  refine SatakeTheory.CoarseFunctor.isAffineMorphismWith_of_isPullback
    (G := ((dgPoints Z).ι ≫ fst _ _) ≫ Hom.points b) hcomp hinv V.property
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
    (isEquivalence_dgPoints_fst hT (pointSlice Z y.1.1)).comp
      (SatakeTheory.CoarseFunctor.isEquivalence_slice_map b y.1.1),
    pointSlice.isStronglyInitial_identityDGPoint Z y hT, pointSlice.dgPointsMap_identityDGPoint Z y⟩

end DerivedGeometry.Prestack

/-- Isomorphic rings are noetherian together. -/
theorem RingEquiv.isNoetherianRing_iff {R S : Type*} [CommRing R] [CommRing S] (i : R ≃+* S) :
    IsNoetherianRing R ↔ IsNoetherianRing S :=
  ⟨fun _ => isNoetherianRing_of_ringEquiv _ i, fun _ => isNoetherianRing_of_ringEquiv _ i.symm⟩

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- An animated algebra with noetherian `π₀`. -/
def HasNoetherianPiZero (A : (animatedAlgebras k) _⦋0⦌) : Prop :=
  IsNoetherianRing ((animatedAlgebras.piZeroChain A).obj (0 : Fin 1))

/-- The first algebra of an edge is that of its source. -/
theorem isNoetherianRing_piZeroChain_source {A B : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge A B) :
    IsNoetherianRing ((animatedAlgebras.piZeroChain e.edge).obj (0 : Fin 2)) ↔
      HasNoetherianPiZero A := by
  obtain ⟨a, -, -⟩ := animatedAlgebras.exists_iso_homEquiv_map_piZero e
  exact (CommAlgCat.algEquivOfIso a).symm.toRingEquiv.isNoetherianRing_iff

/-- The second algebra of an edge is that of its target. -/
theorem isNoetherianRing_piZeroChain_target {A B : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge A B) :
    IsNoetherianRing ((animatedAlgebras.piZeroChain e.edge).obj (1 : Fin 2)) ↔
      HasNoetherianPiZero B := by
  obtain ⟨-, a, -⟩ := animatedAlgebras.exists_iso_homEquiv_map_piZero e
  exact (CommAlgCat.algEquivOfIso a).toRingEquiv.isNoetherianRing_iff

/-- `π₀` of the animated algebra of a dg algebra is its homology in degree zero. -/
theorem isNoetherianRing_zeroHomology_iff [Algebra ℚ k]
    (A : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    IsNoetherianRing A.1.zeroHomology ↔
      HasNoetherianPiZero ((toAnimated k).app _ (algebraVertex A)) :=
  (zeroHomologyEquiv (algebraVertex A) 0).toRingEquiv.isNoetherianRing_iff

end DerivedGeometry

/-- Both ways around a commutative square agree on vertices. -/
theorem SSet.app_app_eq {P A B C : SSet.{u}} {p : P ⟶ A} {p' : P ⟶ B} {q : A ⟶ C} {q' : B ⟶ C}
    (h : p ≫ q = p' ≫ q') (v : P _⦋0⦌) : q.app _ (p.app _ v) = q'.app _ (p'.app _ v) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) v

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Algebras of finite type over noetherian ones are noetherian. -/
theorem isNoetherianRing_of_finiteType {A B : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge A B)
    (he : (animatedAlgebras.piZeroMap e.edge).FiniteType) (hA : HasNoetherianPiZero A) :
    HasNoetherianPiZero B := by
  have := (isNoetherianRing_piZeroChain_source e).2 hA
  let : Algebra _ _ := (animatedAlgebras.piZeroMap e.edge).toAlgebra
  have : Algebra.FiniteType ((animatedAlgebras.piZeroChain e.edge).obj (0 : Fin 2))
    ((animatedAlgebras.piZeroChain e.edge).obj (1 : Fin 2)) := he
  exact (isNoetherianRing_piZeroChain_target e).1
    (Algebra.FiniteType.isNoetherianRing ((animatedAlgebras.piZeroChain e.edge).obj (0 : Fin 2)) _)

namespace Prestack

variable [Algebra ℚ k] {U V Y Z : Prestack k}

/-- A property of algebras that maps in `S` keep passes to the universal algebra of an affine family
with base changes in `S`. -/
theorem holds_of_isPullback (hT : InfinityCat.IsEquivalence (toAnimated k))
    {S : Set ((animatedAlgebras k) _⦋1⦌)}
    (hcomp : ∀ t : (animatedAlgebras k) _⦋2⦌, (animatedAlgebras k).δ 2 t ∈ S →
      (animatedAlgebras k).δ 0 t ∈ S → (animatedAlgebras k).δ 1 t ∈ S)
    (hinv : ∀ {a b : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge a b), IsInvertibleEdge e → e.edge ∈ S)
    {N : (animatedAlgebras k) _⦋0⦌ → Prop}
    (hN : ∀ {a b : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge a b), e.edge ∈ S → N a → N b)
    {g : U ⟶ V} (hg : leftFibrations (Hom.points g))
    (hS : IsAffineMorphismWith V.proj S (Hom.points g)) {a : Y ⟶ U} {f : Y ⟶ Z} {b : Z ⟶ V}
    (sq : IsPullback (Hom.points a) (Hom.points f) (Hom.points g) (Hom.points b))
    {x : (dgPoints Z : SSet.{u + 1}) _⦋0⦌} (hx : IsStronglyInitial x)
    (hB : N ((toAnimated k).app _ ((dgPoints.algebra Z).app _ x)))
    {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y) :
    N ((toAnimated k).app _ ((dgPoints.algebra Y).app _ y)) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have := quasicategory_dgPoints Y
  have := quasicategory_dgPoints Z
  have h := isAffineMorphismWith_dgPointsMap hT hcomp hinv hg hS sq
  obtain ⟨v, e, hv, he⟩ := h.exists_edge_pullback (T := (dgPoints Z : SSet.{u + 1})) (π := 𝟙 _)
    (fun t h₂ h₀ => by
      have := hcomp ((toAnimated k).app _ t)
      simp only [Set.mem_ofPred_eq, ← SSet.δ_naturality_apply] at this h₂ h₀ ⊢
      exact this h₂ h₀)
    (fun ε hε => hinv (ε.map (toAnimated k)) (hε.map _))
    (leftFibrations_dgPointsAlgebra Z) (MorphismProperty.id_mem leftHornInclusions.rlp _) hx
  have hv' := (isStronglyInitial_app_iff_of_isIso (pullback.snd (𝟙 _) (dgPointsMap f)) v).2 hv
  obtain ⟨i⟩ := hv'.nonempty_edge y
  have h₂ := hN (e.map (dgPoints.algebra Z ≫ toAnimated k)) he hB
  refine hN (i.map (dgPoints.algebra Y ≫ toAnimated k))
    (hinv _ ((hv'.isInvertibleEdge hy i).map _)) ?_
  have h₃ : pullback.fst (𝟙 _) (dgPointsMap f) ≫ dgPoints.algebra Z ≫ toAnimated k =
      pullback.snd (𝟙 _) (dgPointsMap f) ≫ dgPoints.algebra Y ≫ toAnimated k :=
    (congrArg (· ≫ dgPoints.algebra Z ≫ toAnimated k) ((Category.comp_id _).symm.trans
      pullback.condition)).trans ((Category.assoc _ _ _).trans (congrArg (pullback.snd _ _ ≫ ·)
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ toAnimated k) (dgPointsMap_algebra f)))))
  exact (congrArg N (SSet.app_app_eq h₃ v)).mp h₂

end Prestack

end DerivedGeometry
