import Canon.Lemmas.LanglandsTheory.Kashiwara.OfScheme
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceDGPoints
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.Descent
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.Gluing

/-!
# Maps of crystals on two affine parts

Let two affine parts of a prestack in groupoids contain all its points over fields.  Two maps of
crystals that agree on both parts are equal, if on the second part there are no maps from the source
to loops of crystals that vanish where the target does.

## Main results

* `SatakeTheory.eq_of_map_eq_of_map_eq`: the case of triangulated categories.
* `SatakeTheory.eq_of_two_restrictPoints`: maps of crystals.
* `SatakeTheory.HasChartBound.pullback_of_cutOut`: bounds of such crystals.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  DerivedGeometry InfinityCat InfinityFoundations LanglandsStatement LanglandsTheory
open DerivedGeometry.Prestack hiding deRhamMap
open DerivedGeometry.ClassicalPrestack (restrictPoints restrictPointsι dmodPullback classicalPointAt
  deRhamMap)
open LanglandsTheory.Kashiwara (CutOut deRhamSet)

noncomputable section

namespace SatakeTheory

section

variable {𝒯 𝒰 𝒰' : Type*} [Category* 𝒯] [Category* 𝒰] [Category* 𝒰'] [HasZeroObject 𝒯]
  [HasZeroObject 𝒰'] [HasShift 𝒯 ℤ] [HasShift 𝒰' ℤ] [Preadditive 𝒯] [Preadditive 𝒰]
  [Preadditive 𝒰'] [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [∀ n : ℤ, (shiftFunctor 𝒰' n).Additive]
  [Pretriangulated 𝒯] [Pretriangulated 𝒰'] {j : 𝒯 ⥤ 𝒰} [j.Additive] {j' : 𝒯 ⥤ 𝒰'}
  [j'.CommShift ℤ] [j'.IsTriangulated]

/-- **Maps are seen by two functors**, one on maps to the third object of a triangle and the other
on maps to the first one. -/
theorem eq_of_map_eq_of_map_eq {M A N C : 𝒯} {a : A ⟶ N} {b : N ⟶ C} {c : C ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk a b c ∈ distTriang 𝒯) (hj : Function.Injective (j.map : (M ⟶ C) → _))
    (hj' : Function.Injective (j'.map : (M ⟶ A) → _))
    {C' : 𝒰'} (i : C'⟦(1 : ℤ)⟧ ≅ j'.obj C) (h₀ : Subsingleton (j'.obj M ⟶ C')) {f g : M ⟶ N}
    (e : j.map f = j.map g) (e' : j'.map f = j'.map g) : f = g := by
  have hb : (f - g) ≫ b = 0 := hj (by
    rw [j.map_comp, j.map_sub, sub_eq_zero.2 e, zero_comp, j.map_zero])
  obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₂ _ hT (f - g) hb
  have hx' : j'.map x ≫ j'.map a = 0 :=
    (j'.map_comp _ _).symm.trans ((congrArg j'.map hx.symm).trans ((j'.map_sub).trans
      (sub_eq_zero.2 e')))
  obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₁ _ (j'.map_distinguished _ hT) ((j'.map x)⟦(1 : ℤ)⟧' )
    ((Functor.map_comp _ _ _).symm.trans ((congrArg _ hx').trans (Functor.map_zero _ _ _)))
  obtain ⟨z, hz⟩ := (shiftFunctor 𝒰' (1 : ℤ)).map_surjective (y ≫ i.inv)
  have hy₀ : y = 0 := (cancel_mono i.inv).1 (hz.symm.trans ((congrArg _ (h₀.elim z 0)).trans
    ((Functor.map_zero _ _ _).trans zero_comp.symm)))
  have hx₀ : j'.map x = 0 := (shiftFunctor 𝒰' (1 : ℤ)).map_injective
    (hy.trans ((congrArg (· ≫ _) hy₀).trans (zero_comp.trans (Functor.map_zero _ _ _).symm)))
  exact sub_eq_zero.1 (hx.trans ((congrArg (· ≫ a) (hj' (hx₀.trans (j'.map_zero _ _).symm))).trans
    zero_comp))

end

variable {k : Type u} [Field k] [CharZero k] {P : ClassicalPrestack k}

/-- Maps to a crystal that vanishes on a locus are seen on the complementary affine part. -/
theorem eq_of_restrictPoints {S O : Set P.obj} (h : CutOut P S O)
    (haff : IsAffineMorphism (dgPointsMap (subprestackMap P.deRham
      (subprestack.preimage_closed h.deRhamSet_open_closed (𝟙 P.deRham)))))
    (hO : ∀ {a b : P.obj}, (a ⟶ b) → a ∈ O → b ∈ O) {M N : qcohHo.obj (op P.deRham)}
    (hN : Tori.AcyclicOver (𝟙 P.deRham) S N) {f g : M ⟶ N}
    (e : (sheafPullback (deRhamMap (restrictPointsι P (· ∈ O) hO))).map f =
      (sheafPullback (deRhamMap (restrictPointsι P (· ∈ O) hO))).map g) : f = g := by
  obtain ⟨_, _, _, _, _, _, -, _, -⟩ := exists_triangulated_qcohHo (k := k)
  obtain ⟨i, hi⟩ := exists_iso_deRham_restrictPoints @hO h.deRhamSet_open_closed
  have key : ∀ F : qcohHo.obj (op P.deRham) ⥤ _,
      F = sheafPullback (deRhamMap (restrictPointsι P (· ∈ O) hO)) ⋙ sheafPullback i.inv →
        F.map f = F.map g := by
    rintro _ rfl
    exact congrArg (sheafPullback i.inv).map e
  exact (bijective_map_open h haff hN M).1
    (key _ ((congrArg sheafPullback ((Iso.eq_inv_comp i).2 hi)).trans (sheafPullback_comp _ _)))

open Tori (AcyclicOver)

section

variable [iH : ∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
  [iP : ∀ T : Prestack k, Preadditive (qcohHo.obj (op T))]
  [iZ : ∀ T : Prestack k, HasZeroObject (qcohHo.obj (op T))]
  [iA : ∀ (T : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op T)) n).Additive]
  [iT : ∀ T : Prestack k, Pretriangulated (qcohHo.obj (op T))]

/-- **The triangle of a cut-out locus**: the third crystal vanishes on the locus and wherever the
given one does. -/
theorem exists_triangle_homologyVanishes {S O : Set P.obj} (h : CutOut P S O)
    (hψ : ∀ T : Prestack k,
      letI : HasShift (hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ := iH T
      ∃ ψ : SuspensionIso (QCoh T : SSet.{u + 1})
        (shiftFunctor (hoFunctor.obj (QCoh T : SSet.{u + 1})) (1 : ℤ)),
        ∀ K : Triangle (qcohHo.obj (op T)),
          K ∈ (distTriang (qcohHo.obj (op T))) ↔ IsCofiberTriangle ψ K)
    (N : qcohHo.obj (op P.deRham)) :
    ∃ (A C : qcohHo.obj (op P.deRham)) (a : A ⟶ N) (b : N ⟶ C) (c : C ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk a b c ∈ distTriang (qcohHo.obj (op P.deRham)) ∧ AcyclicOver (𝟙 P.deRham) O A ∧
      AcyclicOver (𝟙 P.deRham) S C ∧ ∀ y : (dgPoints P.deRham : SSet.{u + 1}) _⦋0⦌,
        classicalPointAt y ∈ S ∨ classicalPointAt y ∈ O → ∀ n,
          (∀ i, ((valueTuple P.deRham N.as.as y).obj i).toDGModule.HomologyVanishes n) →
            ∀ i, ((valueTuple P.deRham C.as.as y).obj i).toDGModule.HomologyVanishes n := by
  let _ : HasShift (hoFunctor.obj (QCoh P.deRham : SSet.{u + 1})) ℤ := iH P.deRham
  let _ : Preadditive (hoFunctor.obj (QCoh P.deRham : SSet.{u + 1})) := iP P.deRham
  have : HasZeroObject (hoFunctor.obj (QCoh P.deRham : SSet.{u + 1})) := iZ P.deRham
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj (QCoh P.deRham : SSet.{u + 1})) n).Additive :=
    iA P.deRham
  let _ : Pretriangulated (hoFunctor.obj (QCoh P.deRham : SSet.{u + 1})) := iT P.deRham
  obtain ⟨ψ, hdist⟩ := hψ P.deRham
  obtain ⟨T, hT, rfl, hN, hC, -, hC'⟩ := h.exists_triangle (𝟙 P.deRham) ψ hdist N
  exact ⟨T.obj₁, T.obj₃, T.mor₁, T.mor₂, T.mor₃, hT, hN, hC, fun y hy n hv =>
    hy.elim (fun hy => hC y hy n) fun hy => (hC' y hy n).2 hv⟩

omit iZ iA iT iP in
/-- Suspensions of crystals are shifts. -/
theorem nonempty_shift_iso_qcohHo {T : Prestack k}
    (hψ : letI : HasShift (hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ := iH T
      Nonempty (SuspensionIso (QCoh T : SSet.{u + 1})
        (shiftFunctor (hoFunctor.obj (QCoh T : SSet.{u + 1})) (1 : ℤ))))
    {C C' : qcohHo.obj (op T)}
    (h : InfinityCat.IsSuspension (QCoh T : SSet.{u + 1}) C'.as.as C.as.as) :
    Nonempty (C'⟦(1 : ℤ)⟧ ≅ C) := by
  let _ : HasShift (hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ := iH T
  exact nonempty_shift_iso_of_isSuspension hψ.some h

end

/-- **Maps are seen on two affine parts**: two maps of crystals that agree on both are equal, if on
the second part there are no maps from the source to loops of crystals that vanish where the target
does. -/
theorem eq_of_two_restrictPoints {S O S' O' : Set P.obj} (h : CutOut P S O) (h' : CutOut P S' O')
    (hS : S' ⊆ O)
    (haff : IsAffineMorphism (dgPointsMap (subprestackMap P.deRham
      (subprestack.preimage_closed h.deRhamSet_open_closed (𝟙 P.deRham)))))
    (haff' : IsAffineMorphism (dgPointsMap (subprestackMap P.deRham
      (subprestack.preimage_closed h'.deRhamSet_open_closed (𝟙 P.deRham)))))
    (hO : ∀ {a b : P.obj}, (a ⟶ b) → a ∈ O → b ∈ O)
    (hO' : ∀ {a b : P.obj}, (a ⟶ b) → a ∈ O' → b ∈ O') {M N : qcohHo.obj (op P.deRham)}
    (hMN : ∀ C C' : qcohHo.obj (op P.deRham),
      (∀ y : (dgPoints P.deRham : SSet.{u + 1}) _⦋0⦌, classicalPointAt y ∈ S ∨
        classicalPointAt y ∈ O → ∀ n,
          (∀ i, ((valueTuple P.deRham N.as.as y).obj i).toDGModule.HomologyVanishes n) →
            ∀ i, ((valueTuple P.deRham C.as.as y).obj i).toDGModule.HomologyVanishes n) →
      InfinityCat.IsSuspension (QCoh P.deRham : SSet.{u + 1}) C'.as.as C.as.as → Subsingleton
        ((sheafPullback (deRhamMap (restrictPointsι P (· ∈ O') hO'))).obj M ⟶
          (sheafPullback (deRhamMap (restrictPointsι P (· ∈ O') hO'))).obj C'))
    {f g : M ⟶ N}
    (e : (sheafPullback (deRhamMap (restrictPointsι P (· ∈ O) hO))).map f =
      (sheafPullback (deRhamMap (restrictPointsι P (· ∈ O) hO))).map g)
    (e' : (sheafPullback (deRhamMap (restrictPointsι P (· ∈ O') hO'))).map f =
      (sheafPullback (deRhamMap (restrictPointsι P (· ∈ O') hO'))).map g) : f = g := by
  obtain ⟨iH, iP, iZ, iA, iT, iC, -, iE, -, -, hψ⟩ := exists_triangulated_qcohHo (k := k)
  obtain ⟨A, C, a, b, c, hT, hA, hC, hC'⟩ := exists_triangle_homologyVanishes h hψ N
  obtain ⟨C', hC''⟩ := exists_isSuspension_to (isStableCategory_qcoh P.deRham) C.as.as
  obtain ⟨i⟩ := nonempty_shift_iso_qcohHo (T := P.deRham) (C := C) (C' := hoObj C')
    ⟨(hψ P.deRham).choose⟩ hC''
  let F := sheafPullback (deRhamMap (restrictPointsι P (· ∈ O') hO'))
  exact eq_of_map_eq_of_map_eq (j := sheafPullback (deRhamMap (restrictPointsι P (· ∈ O) hO)))
    (j' := F) hT
    (fun _ _ => eq_of_restrictPoints h haff @hO hC) (fun _ _ => eq_of_restrictPoints h' haff' @hO'
      fun y hy n => hA y (hS hy) n) (((F.commShiftIso (1 : ℤ)).app _).symm ≪≫ F.mapIso i)
      (hMN C (hoObj C') hC' hC'') e e'

/-- Bounds at charts after pullback pass to crystals that vanish where the given one does. -/
theorem HasChartBound.pullback_of_cutOut [IsAlgClosed k] {S O : Set P.obj} (h : CutOut P S O)
    {D : ClassicalPrestack k} (T : D.toBasedCategory ⥤ᵇ P.toBasedCategory)
    {N C : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} {b : ℤ}
    (hN : HasChartBound D b ((dmodPullback T).app _ N))
    (hC : ∀ y : (dgPoints P.deRham : SSet.{u + 1}) _⦋0⦌, classicalPointAt y ∈ S ∨
      classicalPointAt y ∈ O → ∀ n,
        (∀ i, ((valueTuple P.deRham N y).obj i).toDGModule.HomologyVanishes n) →
          ∀ i, ((valueTuple P.deRham C y).obj i).toDGModule.HomologyVanishes n) :
    HasChartBound D b ((dmodPullback T).app _ C) :=
  hN.of_cutOut (Kashiwara.CutOut.preimage h T) fun y hy n => by
    have hv (F) : valueTuple D.deRham ((dmodPullback T).app _ F) y = valueTuple P.deRham F
      ((dgPointsMap (deRhamMap T)).app _ y) := valueTuple_pullback _ _ _
    rw [hv, hv]
    refine hC _ ?_ n
    rwa [classicalPointAt_dgPointsMap]

end SatakeTheory
