import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.DGTransports
import Canon.Lemmas.SatakeTheory.DisjointAction.PulledValues
import Canon.Lemmas.SatakeTheory.Existence.Middle.ConstantSections
import Canon.Lemmas.SatakeTheory.Existence.Middle.FibreProductCube
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.PulledUniversal
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.UniversalValues

/-!
# Universal values pull back along maps of spaces

Let a map of spaces over the operations carry the transports of its source along a map of operations
to those of its target, and let the square of transports be a homotopy pullback.  Then sections with
a universal value over this map pull back to such sections.

## Main results

* `SatakeTheory.isPointwiseEquivalence_lift_of_section`: sections of a strict base change.
* `SatakeTheory.isUniversalValue_comp_map_of_lift`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  SatakeTheory.DisjointAction
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

section FibreProducts

open DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- The path of a map to the fibre product given by a strict square is constant. -/
theorem fibreProductLift_homotopy {A B C D : Prestack k} {p : B ⟶ C} {r : D ⟶ C} (x : A ⟶ B)
    (y : A ⟶ D) (w : x ≫ p = y ≫ r) :
    Hom.points (fibreProduct.lift x y w) ▷ Δ[1] ≫
      InfinityCat.pathFibreProduct.homotopy p.hom r.hom = fst _ _ ≫ Hom.points (x ≫ p) := by
  have h := congrArg (fun m => m ▷ Δ[1] ≫ VerticalPath.ev C.obj.hom) (fibreProduct.lift_path x y w)
  refine ((comp_whiskerRight_assoc _ _ _ _).symm.trans h).trans ?_
  refine (comp_whiskerRight_assoc _ _ _ _).trans ?_
  rw [VerticalPath.refl, VerticalPath.whiskerRight_curry_ev, whiskerRight_fst]

variable {k : Type u} [Field k] [CharZero k] {B C B' C' : Prestack k} {p : B ⟶ C} {p' : B' ⟶ C'}
  {b : B' ⟶ B} {c : C' ⟶ C}

/-- **Sections of a strict base change form a homotopy pullback.** -/
theorem isPointwiseEquivalence_lift_of_section (hc : leftFibrations c.hom.left)
    (sq : IsPullback b.hom.left p'.hom.left p.hom.left c.hom.left) {s : B ⟶ B'} {t : C ⟶ C'}
    (hs : s ≫ b = 𝟙 B) (ht : t ≫ c = 𝟙 C) (w : s ≫ p' = p ≫ t) :
    IsPointwiseEquivalence (fibreProduct.lift s p w) := by
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFibration_moduleFamilyProj k).1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have w₀ : 𝟙 B ≫ p = p ≫ 𝟙 C := (Category.id_comp p).trans (Category.comp_id p).symm
  have h₁ : leftFibrations (𝟙 C : C ⟶ C).hom.left := MorphismProperty.rlp_of_isIso _ (𝟙 _)
  have sq₁ : IsPullback (𝟙 B : B ⟶ B).hom.left p.hom.left p.hom.left (𝟙 C : C ⟶ C).hom.left :=
    IsPullback.id_horiz _
  refine isPointwiseEquivalence_of_cube (r := 𝟙 C) (d := 𝟙 C) (a := 𝟙 B)
    (φ := fibreProduct.lift (𝟙 B) p w₀) (by rw [ht, Category.id_comp]) hc sq
    (isPointwiseEquivalence_lift_right h₁ sq₁ w₀) h₁ ?_ ?_ ?_
  · rw [fibreProduct.lift_snd, fibreProduct.lift_snd]
    exact sq₁
  · rw [fibreProduct.lift_fst_assoc, fibreProduct.lift_fst, hs, Category.id_comp]
  · have e : s ≫ p' ≫ c = 𝟙 B ≫ p := by rw [reassoc_of% w, ht, Category.comp_id, Category.id_comp]
    rw [fibreProductLift_homotopy]
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (fibreProductLift_homotopy s p w))).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun m => fst _ _ ≫ Hom.points m) ((Category.assoc _ _ _).trans e)).trans ?_
    exact (whiskerRight_fst_assoc (Hom.points (𝟙 B)) Δ[1] _).symm

end FibreProducts

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}}
  {W M : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {ω' : M ⟶ nerve (Operation π)} {a' : M ⟶ animatedAlgebras k} {g : M ⟶ W}
  (hω : g ≫ ω = ω') (ha : g ≫ a = a') (hW : SSet.leftFibrations (lift ω a))
  (hM : SSet.leftFibrations (lift ω' a'))
  {G : pullback a' (toAnimated k) ⟶ pullback a (toAnimated k)}
  (hG : G ≫ pullback.fst a (toAnimated k) = pullback.fst a' (toAnimated k) ≫ g)
  (hGω : G ≫ pullback.fst a (toAnimated k) ≫ ω = pullback.fst a' (toAnimated k) ≫ ω')
  (hGa : G ≫ pullback.snd a (toAnimated k) = pullback.snd a' (toAnimated k))
  {n : ℕ} {σ : ComposableArrows O n} {x y : SubOperation π σ} {f : x ⟶ y}
  (hy : (SubOperation.toFinPtd σ).obj y = FinPtd.of 1)
  {T' : PartTransport ω' a' f} {T : PartTransport ω a f} (hT : IsTransportOver hω T' T)
  (hU : Prestack.IsUniversallyLeftAdjointable (targetMap hW T))
  {s : partPoints (pullback.fst a (toAnimated k) ≫ ω) σ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
    (moduleFamilyProj k) σ s)

include hG hGa hT in
omit [CharZero k] in
/-- Transports on dg points lie over those below when the transports do. -/
theorem isTransportOver_dgTransport : IsTransportOver hGω (dgTransport T') (dgTransport T) := by
  have hf : operationPointsMap hGω ((SubOperation.toOperation σ).obj x) ≫ partForget ω a x =
      partForget ω' a' x ≫ operationPointsMap hω _ := by
    refine pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    rw [Category.assoc, Category.assoc, operationDGPointsForget_snd, operationPointsMap_snd,
      operationPointsMap_snd_assoc, operationDGPointsForget_snd_assoc, hG]
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hG).trans
      ((pullback.lift_fst_assoc _ _ _ _).trans ?_))
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm
    rw [Category.assoc, hT, ← comp_whiskerRight_assoc, ← hf, comp_whiskerRight_assoc]
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hGa).trans
      ((dgTransport T').path_base.trans ?_))
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (dgTransport T).path_base)).symm
    rw [whiskerRight_fst_assoc, operationPointsMap_base hGω hGa]

include hω ha hM hG hT hy hU in
/-- **Universal values pull back along maps of spaces** whose square of transports is a homotopy
pullback. -/
theorem isUniversalValue_comp_map_of_lift
    (w : operationPrestackMap hω ha hW hM _ ≫ targetMap hW T =
      targetMap hM T' ≫ operationPrestackMap hω ha hW hM _)
    (hl : Prestack.IsPointwiseEquivalence (Prestack.fibreProduct.lift
      (operationPrestackMap hω ha hW hM _) (targetMap hM T') w))
    (hu : IsUniversalValue hs f (𝟙 _)) :
    IsUniversalValue (hs.comp_map (moduleFamilyProj k) G hGω hGa) f (𝟙 _) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  let Φ := partPoints.map G hGω σ
  have hΦ : Φ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap (𝟭 _) := pullback.lift_fst _ _ _
  have hΦβ : Φ ≫ pullback.snd _ _ ≫ pullback.snd a (toAnimated k) =
      pullback.snd _ _ ≫ pullback.snd a' (toAnimated k) :=
    (pullback.lift_snd_assoc _ _ _ _).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hGa))
  have hs' := hs.comp_map (moduleFamilyProj k) G hGω hGa
  have hmk := fun z => congrArg
    (HomotopyCategory.mk : _ → PartSections _ _ (moduleFamilyProj k) z)
    (partValue_partChange Φ (𝟭 _) hΦ hΦβ rfl hs' hs rfl z)
  have hv := operationDGPointsIso_hom_map hω ha hW hM hGω hGa hG
  have hp : partsPoints (partEdge f) (dgTransport T').path (dgTransport T').path_toOperation ≫
      Φ ≫ pullback.snd _ _ = partChange Φ (𝟭 _) hΦ x ▷ Δ[1] ≫ (dgTransport T).path := by
    refine (congrArg (partsPoints _ _ _ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ G) (pullback.lift_snd _ _ _)).trans
      ((isTransportOver_dgTransport hω hG hGω hGa hT).trans ?_)
    rw [partChange_map]
  exact ⟨dgTransport T', isUniversalOver_of_lift hU w hl hy
    (operationDGPointsIso_hom_base hW _) (operationDGPointsIso_hom_base hW _)
    (operationDGPointsIso_hom_base hM _) (operationDGPointsIso_hom_base hM _)
    (dgTransport T).target_base (operationDGPointsIso_hom_dgTarget hW T)
    (dgTransport T').target_base (operationDGPointsIso_hom_dgTarget hM T')
    (partChange_base Φ (𝟭 _) hΦ hΦβ x)
    ((congrArg ((operationDGPointsIso hM _).hom ≫ ·) (partChange_map hGω x)).trans (hv _))
    (partChange_base Φ (𝟭 _) hΦ hΦβ y)
    ((congrArg ((operationDGPointsIso hM _).hom ≫ ·) (partChange_map hGω y)).trans (hv _))
    ((dgTransport T).isHomLift_valueHom hs)
    (hu.forall_transport hs (isCoCartesianFamily_moduleFamilyProj k).1 (leftFibrations_dgLift hW)
      (dgTransport T)) (hmk x).symm (hmk y).symm
    (valueHom_partChange Φ (𝟭 _) hΦ hΦβ rfl hs' hs rfl (dgTransport T') (dgTransport T) hp) (𝟙 _)
    fun i => ⟨i, rfl⟩⟩

end SatakeTheory

end
