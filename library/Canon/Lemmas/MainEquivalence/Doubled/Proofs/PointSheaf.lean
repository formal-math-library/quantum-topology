import Canon.Lemmas.LanglandsStatement.LanglandsFunctorLaws
import Canon.Lemmas.MainEquivalence.Action.Proofs.LinearLanglands
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.Values
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.DiagramImages
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.LocalSystemPoints
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.PointSheafImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FunctionScalars

/-!
# The sheaf of a point over the ground field

The sheaf of a point of a stack is the direct image of the structure sheaf of its spectrum.  If the
point lies over the ground field, the sections of its sheaf have dimension one and the other
cohomology vanishes.  So an exact functor is bijective on the maps from the structure sheaf to all
direct images from the point, if the maps between the values are the multiples of one section.

## Main results

* `SatakeTheory.MainEquivalence.exists_isPointSheaf`: local systems have sheaves.
* `SatakeTheory.MainEquivalence.exists_smul_ofSection`: their sections.
* `SatakeTheory.MainEquivalence.pointImages_le_of_isPointSheaf`: the left adjoints of Langlands
  functors.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack

noncomputable section

/-- Maps to the image of an object with scalar endomorphisms by a right adjoint are proportional, if
they come from an object over it. -/
theorem CategoryTheory.Adjunction.exists_eq_smul {k C D : Type*} [Field k] [Category* C]
    [Category* D] [Preadditive C] [Preadditive D] [Linear k C] [Linear k D] {F : C ⥤ D}
    [F.Additive] [F.Linear k] {G : D ⥤ C} (adj : F ⊣ G) {X N : C} {W : D} (hX : F.obj X = W)
    (hW : ∀ g : End W, ∃ c : k, g = c • 1) (i : N ≅ G.obj W) {v : X ⟶ N} (hv : v ≠ 0)
    (w : X ⟶ N) : ∃ c : k, w = c • v := by
  subst hX
  let t (w : X ⟶ N) : End (F.obj X) := (adj.homEquiv _ _).symm (w ≫ i.hom)
  have ht : Function.Injective t := fun w w' h =>
    (cancel_mono i.hom).1 ((adj.homEquiv _ _).symm.injective h)
  have ht' (c : k) (w) : t (c • w) = c • t w := by
    simp [t, Adjunction.homEquiv_counit]
  obtain ⟨c, hc⟩ := hW (t v)
  obtain ⟨c', hc'⟩ := hW (t w)
  have hc₀ : c ≠ 0 := by
    rintro rfl
    refine hv (ht (hc.trans ?_))
    rw [zero_smul, ← zero_smul k v, ht', zero_smul]
  exact ⟨c' / c, ht (by rw [ht', hc, hc', smul_smul, div_mul_cancel₀ _ hc₀])⟩

namespace SatakeTheory

open CoarseFunctor SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra

section

variable {k : Type u} [Field k] [CharZero k]

/-- Functions on the spectrum of an algebra that is the ground field are constants. -/
theorem exists_eq_smul_one {Y : Prestack k} {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {A : CommAlgCat.{u} k} (hv : IsStronglyInitial v) (h : IsOverResolution v A)
    (hA : Function.Surjective (algebraMap k A)) (g : End (unitObject Y)) : ∃ c : k, g = c • 1 := by
  obtain ⟨c, hc⟩ := hA (functionAt h g)
  refine ⟨c, (bijective_functionAt hv h).1 (hc.symm.trans ?_)⟩
  rw [functionAt_smul, map_one]
  exact (Algebra.algebraMap_eq_smul_one c)

namespace IsResolvedLift

variable {J : Type (u + 1)} [Category.{u} J] {D : J ⥤ CommAlgCat.{u} k} {Y : Prestack k}
  {x : (nerve J : SSet.{u + 1}) ⟶ Y.points}
  {s : (nerve J : SSet.{u + 1}) ⟶ (dgPoints Y : SSet.{u + 1})}
  (h : IsResolvedLift (nerveMap D) x s) (hY : IsPerfectArtinStack Y) {j : J}

include h

include hY in
/-- **Points have sheaves.** -/
theorem exists_isPointSheaf (j : J) :
    ∃ N, IsPointSheaf Y (x.app (op ⦋0⦌) (nerveEquiv.symm j)) N := by
  obtain ⟨V, -, -, hV'⟩ := h.exists_pointSlice_functor (j := j) rfl
  obtain ⟨G, adj, _⟩ := exists_rightAdjoint_pointValue hY (h.algebra_app j)
  obtain ⟨a⟩ := hV' adj
  exact ⟨_, _, a, ⟨Iso.refl _⟩⟩

variable {N : StableHomotopy (isStableCategory_qcoh Y)}
  (hN : IsPointSheaf Y (x.app (op ⦋0⦌) (nerveEquiv.symm j)) N)

include hN

/-- The sheaf of a point is the direct image of its algebra. -/
theorem nonempty_iso_of_isPointSheaf
    {G : StableHomotopy (isStableCategory_moduleCategory (resolvedObj k (D.obj j))) ⥤
      StableHomotopy (isStableCategory_qcoh Y)} (adj : h.value j ⊣ G) :
    Nonempty (N ≅ G.obj (freeModule (resolvedObj k (D.obj j)))) := by
  obtain ⟨G', a', ⟨i⟩⟩ := hN
  obtain ⟨V, -, hV, hV'⟩ := h.exists_pointSlice_functor (j := j) rfl
  obtain ⟨a⟩ := hV' adj
  exact ⟨i ≪≫ (a'.rightAdjointUniq a).app _ ≪≫ eqToIso (congrArg G.obj hV)⟩

include hY

/-- The cohomology of the sheaf of a point vanishes but for the sections. -/
theorem eq_zero_of_isPointSheaf {n : ℤ} (hn : n ≠ 0) (f : unitObject Y ⟶ N⟦n⟧) : f = 0 := by
  obtain ⟨G, adj, _, _, -⟩ := exists_rightAdjoint_pointValue hY (h.algebra_app j)
  obtain ⟨i⟩ := h.nonempty_iso_of_isPointSheaf hN adj
  let U := freeModule (resolvedObj k (D.obj j))
  have hU (g : U ⟶ U⟦n⟧) : g = 0 := by
    refine (shiftFunctor _ (-n)).map_injective ?_
    rw [Functor.map_zero,
      ← cancel_mono ((shiftFunctorCompIsoId _ n (-n) (add_neg_cancel n)).hom.app _), zero_comp]
    exact hom_shift_freeModule_eq_zero (D.obj j) (neg_ne_zero.2 hn) _
  have key {V : StableHomotopy (isStableCategory_moduleCategory (resolvedObj k (D.obj j)))}
      (hV : V = U) (g : V ⟶ U⟦n⟧) : g = 0 := by
    subst hV
    exact hU g
  let e : N⟦n⟧ ≅ G.obj (U⟦n⟧) :=
    (shiftFunctor _ n).mapIso i ≪≫ ((G.commShiftIso n).app U).symm
  refine (cancel_mono e.hom).1 ((adj.homEquiv _ _).symm.injective ?_)
  have hu : (h.value j).obj (unitObject Y) = U :=
    congrArg hoObj (pointValue_structureSheaf (h.algebra_app j))
  exact (key hu _).trans (key hu _).symm

omit hY in
/-- **The sections of the sheaf of a point over the ground field** have dimension at most one. -/
theorem exists_eq_smul_of_isPointSheaf (hj : Function.Surjective (algebraMap k (D.obj j)))
    {v : unitObject Y ⟶ N} (hv : v ≠ 0) (w : unitObject Y ⟶ N) : ∃ c : k, w = c • v := by
  obtain ⟨ε, hε⟩ := h.exists_edge j
  obtain ⟨a, ha, hav⟩ := exists_isStronglyInitial_pointSlice ε hε
  have ha' : (dgPoints.algebra _).app (op ⦋0⦌) a = algebraVertex (resolvedObj k (D.obj j)) := by
    rw [← h.algebra_app j, ← hav, ← dgPointsMap_algebra (pointSlice.toBase Y _)]
    rfl
  have ha' : IsOverResolution a (D.obj j) := ha'.trans (CoherentNerve.eq_vertexOf_obj
    ((resolvedPoints k).app (op ⦋0⦌) (nerveEquiv.symm (D.obj j)))).symm
  obtain ⟨G, adj, ⟨i⟩⟩ := hN
  exact adj.exists_eq_smul (hoPull_obj_unitObject _) (exists_eq_smul_one ha ha' hj) i hv w

include hY

/-- **An exact functor is bijective on the maps from the structure sheaf** to the direct images from
a point over the ground field, if the maps from its value to that of the sheaf of the point are the
multiples of one section. -/
theorem pointImages_le_of_forall_exists_smul_eq (hj : Function.Surjective (algebraMap k (D.obj j)))
    {C : Type*} [Category* C] [Preadditive C] [Linear k C] [HasShift C ℤ]
    {e : StableHomotopy (isStableCategory_qcoh Y) ⥤ C} [e.Additive] [e.Linear k] [e.CommShift ℤ]
    [(e.homBijectiveFrom (unitObject Y)).IsLocalizing.{u}] {v : unitObject Y ⟶ N}
    (hv : e.map v ≠ 0) (h₀ : ∀ a : e.obj (unitObject Y) ⟶ e.obj N, ∃ c : k, c • e.map v = a)
    (h₁ : ∀ n : ℤ, n ≠ 0 → ∀ a : e.obj (unitObject Y) ⟶ (e.obj N)⟦n⟧, a = 0) :
    pointImages Y (x.app (op ⦋0⦌) (nerveEquiv.symm j)) ≤ e.homBijectiveFrom (unitObject Y) := by
  obtain ⟨G, adj, ⟨i⟩⟩ := id hN
  refine pointImages_le_of_structureSheaf hY adj ((e.homBijectiveFrom _).prop_of_iso i fun n => ?_)
  obtain rfl | hn := eq_or_ne n 0
  · refine e.map_bijective_of_iso (Iso.refl _) ((shiftFunctorZero _ ℤ).app N).symm
      ⟨(injective_iff_map_eq_zero (e.mapAddHom (X := unitObject Y) (Y := N))).2 fun w hw => ?_,
        fun a => ?_⟩
    · have hv' : v ≠ 0 := fun hv' => hv (by rw [hv', e.map_zero])
      obtain ⟨c, rfl⟩ := h.exists_eq_smul_of_isPointSheaf hN hj hv' w
      rw [e.coe_mapAddHom, e.map_smul, smul_eq_zero_iff_left hv] at hw
      rw [hw, zero_smul]
    · obtain ⟨c, rfl⟩ := h₀ a
      exact ⟨c • v, e.map_smul _ _⟩
  · have h₂ (a : e.obj (unitObject Y) ⟶ e.obj (N⟦n⟧)) : a = 0 :=
      (cancel_mono ((e.commShiftIso n).hom.app N)).1 ((h₁ n hn _).trans zero_comp.symm)
    exact ⟨fun f g _ => (h.eq_zero_of_isPointSheaf hY hN hn f).trans
      (h.eq_zero_of_isPointSheaf hY hN hn g).symm, fun a => ⟨0, (h₂ _).trans (h₂ a).symm⟩⟩

end IsResolvedLift

end

namespace MainEquivalence

open AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (D : LanglandsDatum X P Pd)
  {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    D.LS.obj}

/-- The left adjoint of a Langlands functor is additive. -/
theorem LanglandsDatum.additive : D.e.Additive := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted D.L) (hD := isStableCategory_qcoh D.LS)
    D.preservesSmallColimits
  exact D.adj.left_adjoint_additive

variable [ConnectedSpace (PrimeSpectrum Hd)]

include hGd

/-- **Local systems have sheaves** on their stack. -/
theorem exists_isPointSheaf (A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))) :
    ∃ N : D.Sheaves, IsPointSheaf D.LS (localSystemPoint f A).pt N := by
  obtain ⟨s, hs⟩ := exists_isResolvedLift (D := nerveMap (localSystemAlgebras X Hd)) (Over.w f)
  have : Algebra.Smooth k Hd := hGd.1
  exact hs.exists_isPointSheaf (isPerfectArtinStack_localSystems hGd D.isClassifyingStack)
    ⟨A, trivial⟩

include hG

variable [ConnectedSpace (PrimeSpectrum H)]
  {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))}
  (hA : Function.Bijective (algebraMap k A.toBunPoint.algebra)) {N : D.Sheaves}
  (hN : IsPointSheaf D.LS (localSystemPoint f A).pt N)

include hA hN

/-- **The values of the sections** at a point over the ground field are proportional. -/
theorem exists_smul_ofSection {v : D.unit ⟶ N} (hv : LanglandsDatum.ofSection v ≠ 0)
    (w : D.unit ⟶ N) : ∃ c : k, LanglandsDatum.ofSection w = c • LanglandsDatum.ofSection v := by
  obtain ⟨s, hs⟩ := exists_isResolvedLift (D := nerveMap (localSystemAlgebras X Hd)) (Over.w f)
  have := linear_leftAdjoint_of_hasLanglandsLaws hG hGd D.isClassifyingStack D.isDetLine
    D.isSatakeMap D.hasLanglandsLaws D.adj
  have := D.additive
  have hv' : v ≠ 0 := by
    rintro rfl
    exact hv ((congrArg (· ≫ _) (D.e.map_zero _ _)).trans zero_comp)
  obtain ⟨c, rfl⟩ := hs.exists_eq_smul_of_isPointSheaf (j := ⟨A, trivial⟩) hN hA.2 hv' w
  exact ⟨c, by rw [LanglandsDatum.ofSection, D.e.map_smul, Linear.smul_comp]⟩

/-- **The left adjoint is bijective on the maps from the structure sheaf** to direct images from a
point over the ground field, if the values at the sheaf of the point are the multiples of that of
one section. -/
theorem pointImages_le_of_isPointSheaf {v : D.unit ⟶ N} (hv : LanglandsDatum.ofSection v ≠ 0)
    (h₀ : ∀ a : D.Value N 0, ∃ c : k, c • LanglandsDatum.ofSection v = a)
    (h : ∀ i ≠ 0, ∀ a : D.Value N i, a = 0) :
    pointImages D.LS (localSystemPoint f A).pt ≤ D.e.homBijectiveFrom D.unit := by
  obtain ⟨s, hs⟩ := exists_isResolvedLift (D := nerveMap (localSystemAlgebras X Hd)) (Over.w f)
  have := linear_leftAdjoint_of_hasLanglandsLaws hG hGd D.isClassifyingStack D.isDetLine
    D.isSatakeMap D.hasLanglandsLaws D.adj
  have := D.additive
  have : Algebra.Smooth k Hd := hGd.1
  have hY := isPerfectArtinStack_localSystems (X := X) hGd D.isClassifyingStack
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted D.L) (hD := isStableCategory_qcoh D.LS)
    D.preservesSmallColimits
  let := D.adj.leftAdjointCommShift ℤ
  have := isLocalizing_unitBijective hY (isCocomplete_halfTwisted D.L) D.preservesSmallColimits
    D.adj
  refine hs.pointImages_le_of_forall_exists_smul_eq (j := ⟨A, trivial⟩) hY hN hA.2 (e := D.e)
    (v := v) (fun hv' => hv ((congrArg (· ≫ _) hv').trans zero_comp)) (fun a => ?_) h
  obtain ⟨c, hc⟩ := h₀ (a ≫ (shiftFunctorZero D.Crystals ℤ).inv.app _)
  exact ⟨c, (cancel_mono ((shiftFunctorZero D.Crystals ℤ).inv.app _)).1
    ((Linear.smul_comp _ _ _ _ _ _).trans hc)⟩

end MainEquivalence

end SatakeTheory

end
