import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FunctionValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PullbackValues

/-!
# Sections of pullbacks as columns

Let the value of a sheaf at a dg point `b` be the module of the columns of a torsor.  Then a section
of a pullback of the sheaf has a column, that of its value at an initial dg point over `b`.  This is
linear over the functions and natural.  Sheaves on a classifying stack whose values at the torsors
are their columns have such values at all dg points that come from torsors.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.sectionColumn`: the column of a section.
* `SatakeTheory.CoarseFunctor.sectionColumn_comp`: linearity.
* `SatakeTheory.CoarseFunctor.sectionColumn_pullSection`: pullbacks of sections.
* `SatakeTheory.CoarseFunctor.valueColumns`: the values at dg points that come from torsors.
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry InfinityCat DerivedGeometry.Prestack
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {M : RingModule k}
  {T : LocallyTrivialTorsor k H} {n : ℕ} {c : Fin n → Fin n → H} (φ : M ⟶ (torsorColumns c).obj T)

/-- The column of an element of a module. -/
def elementColumn : M.module →+ columnSections c T.torsor :=
  φ.map

/-- The columns are linear. -/
theorem elementColumn_smul (r : M.ring) (m : M.module) :
    elementColumn φ (r • m) = (show T.base from φ.ring.hom r) • elementColumn φ m :=
  φ.map_smul r m

/-- Isomorphic modules have the same elements. -/
theorem bijective_elementColumn (hφ : IsIso φ) : Function.Bijective (elementColumn φ) :=
  Function.bijective_iff_has_inverse.2 ⟨(inv φ).map,
    fun m => congrArg (fun φ => RingModule.Hom.map φ m) (IsIso.hom_inv_id φ),
      fun m => congrArg (fun φ => RingModule.Hom.map φ m) (IsIso.inv_hom_id φ)⟩

end

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {B : Prestack k} {n : ℕ} {c : Fin n → Fin n → H}

section Sections

variable {T : LocallyTrivialTorsor k H} {Y : Prestack k} (g : Y ⟶ B)
  (K : StableHomotopy (isStableCategory_qcoh B)) {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  {b : (dgPoints B : SSet.{u + 1}) _⦋0⦌} (e : (dgPointsMap g).app (op ⦋0⦌) v = b)
  (ψ : sheafValue K b ⟶ (torsorColumns c).obj T)

/-- **The column of a section** of a pullback. -/
def sectionColumn : (unitObject Y ⟶ (hoPull g).obj K) →+ columnSections c T.torsor :=
  (elementColumn ψ).comp (pullbackValue g K e)

/-- At a strongly initial point the sections are the columns. -/
theorem bijective_sectionColumn (hψ : IsIso ψ) (hv : IsStronglyInitial v) :
    Function.Bijective (sectionColumn g K e ψ) :=
  (bijective_elementColumn ψ hψ).comp (bijective_pullbackValue g K e hv)

/-- **The columns are linear** over the functions. -/
theorem sectionColumn_comp (hψ : ∀ (h : IsOverResolution b T.base) (r : (sheafValue K b).ring),
      ψ.ring.hom r = resolvedRing K h r) (h : IsOverResolution v T.base) (a : End (unitObject Y))
    (x : unitObject Y ⟶ (hoPull g).obj K) :
    sectionColumn g K e ψ (a ≫ x) = functionAt h a • sectionColumn g K e ψ x := by
  have h' : IsOverResolution b T.base :=
    (congrArg ((dgPoints.algebra B).app (op ⦋0⦌)) e).symm.trans ((ConcreteCategory.congr_hom
      (NatTrans.congr_app (dgPointsMap_algebra g) (op ⦋0⦌)) v).trans h)
  have h₁ := hψ h' ((eqToHom (sheafValue_pullback_eq g K e)).ring.hom (functionValue _ v a))
  have h₂ := resolvedRing_eqToHom_ring h h' (sheafValue_pullback_eq g K e) (functionValue _ v a)
  refine (congrArg (elementColumn ψ) (pullbackValue_comp g e a x)).trans ?_
  refine (elementColumn_smul ψ _ _).trans ?_
  exact congrArg (fun r : T.base => r • sectionColumn g K e ψ x)
    (h₁.trans (h₂.trans (resolvedRing_functionValue _ h a)))

variable {K} in
/-- **The columns of pullbacks of sections.** -/
theorem sectionColumn_pullSection {Y' : Prestack k} {j : Y' ⟶ Y} {g' : Y' ⟶ B} (w : j ≫ g = g')
    {v' : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌} {b' : (dgPoints B : SSet.{u + 1}) _⦋0⦌}
    (e' : (dgPointsMap g').app (op ⦋0⦌) v' = b') (E : SSet.Edge v ((dgPointsMap j).app (op ⦋0⦌) v'))
    (e₁ : (dgPointsMap g).app (op ⦋0⦌) ((dgPointsMap j).app (op ⦋0⦌) v') = b')
    {T' : LocallyTrivialTorsor k H} {ψ' : sheafValue K b' ⟶ (torsorColumns c).obj T'} {t : T ⟶ T'}
    (h : sheafValueMap K ((E.map (dgPointsMap g)).ofEq e e₁) ≫ ψ' = ψ ≫ (torsorColumns c).map t)
    (x : unitObject Y ⟶ (hoPull g).obj K) :
    sectionColumn g' K e' ψ' (pullSection j x ≫ (hoPullComp w).hom.app K) =
      ((torsorColumns c).map t).map (sectionColumn g K e ψ x) :=
  (congrArg (elementColumn ψ') (pullbackValue_pullSection g e w e' E e₁ x)).trans
    (congrArg (fun φ => RingModule.Hom.map φ (pullbackValue g K e x)) h)

end Sections

section Torsors

variable {J : Type (u + 1)} [Category.{u} J] {F : nerve J ⟶ (dgPoints B : SSet.{u + 1})}
  {T : J ⥤ LocallyTrivialTorsor k H}
  {s : nerve (LocallyTrivialTorsor k H) ⟶ (dgPoints B : SSet.{u + 1})}
  (θ : nerveToHo ⋙ mapHo F ≅ T ⋙ nerveToHo ⋙ mapHo s)
  {K : StableHomotopy (isStableCategory_qcoh B)}
  (τ : nerveToHo ⋙ mapHo s ⋙ sheafPointHomology K.as.as ≅ torsorColumns c)

/-- **The values of a sheaf at dg points that come from torsors** are the columns of the torsors. -/
def valueColumns (q : J) :
    sheafValue K (F.app (op ⦋0⦌) (nerveEquiv.symm q)) ⟶ (torsorColumns c).obj (T.obj q) :=
  (sheafPointHomology K.as.as).map (θ.hom.app q) ≫ τ.hom.app (T.obj q)

theorem isIso_valueColumns (q : J) : IsIso (valueColumns θ τ q) := by
  have h := Functor.map_isIso (sheafPointHomology K.as.as) (θ.hom.app q)
  exact IsIso.comp_isIso' h (NatIso.hom_app_isIso τ (T.obj q))

/-- The identification is natural. -/
theorem valueColumns_naturality {q q' : J} (m : q ⟶ q') :
    sheafValueMap K ((nerve.edgeMk m).map F) ≫ valueColumns θ τ q' =
      valueColumns θ τ q ≫ (torsorColumns c).map (T.map m) := by
  have h := congrArg (sheafPointHomology K.as.as).map (θ.hom.naturality m)
  rw [Functor.map_comp, Functor.map_comp] at h
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ τ.hom.app (T.obj q')) h).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg ((sheafPointHomology K.as.as).map (θ.hom.app q) ≫ ·) (τ.hom.naturality (T.map m))

/-- The identification along an edge of dg points over a map of torsors. -/
theorem sheafValueMap_valueColumns {q : J} {b : (dgPoints B : SSet.{u + 1}) _⦋0⦌}
    (E : Edge b (F.app (op ⦋0⦌) (nerveEquiv.symm q))) {T₀ : LocallyTrivialTorsor k H}
    (c₀ : Edge b (s.app (op ⦋0⦌) (nerveEquiv.symm T₀))) (t : T₀ ⟶ T.obj q)
    (h : HomotopyCategory.homMk E.toTruncated ≫ θ.hom.app q =
      HomotopyCategory.homMk c₀.toTruncated ≫ (mapHo s).map (nerveToHo.map t)) :
    sheafValueMap K E ≫ valueColumns θ τ q =
      sheafValueMap K c₀ ≫ τ.hom.app T₀ ≫ (torsorColumns c).map t := by
  have h' := ((sheafPointHomology K.as.as).map_comp _ _).symm.trans ((congrArg
    (sheafPointHomology K.as.as).map h).trans ((sheafPointHomology K.as.as).map_comp _ _))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ τ.hom.app (T.obj q)) h').trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (sheafValueMap K c₀ ≫ ·) (τ.hom.naturality t))

/-- On the rings it is the identification of the ring of a value. -/
theorem ring_valueColumns
    (hs : s ≫ dgPoints.algebra B = nerveMap (LocallyTrivialTorsor.forget k H) ≫ resolvedPoints k)
    (hθ : ∀ q, ∃ h, (mapHo (dgPoints.algebra B)).map (θ.hom.app q) = eqToHom h) (q : J)
    (h : IsOverResolution (F.app (op ⦋0⦌) (nerveEquiv.symm q)) (T.obj q).base)
    (r : (sheafValue K (F.app (op ⦋0⦌) (nerveEquiv.symm q))).ring) :
    (valueColumns θ τ q).ring.hom r = resolvedRing K h r :=
  (ring_torsorColumns_iso hs τ (T.obj q) _).trans
    (resolvedRing_map K h (isOverResolution_torsor hs (T.obj q)) (θ.hom.app q) (hθ q) r)

/-- The columns of pullbacks of sections, in terms of the values of the sections. -/
theorem sectionColumn_pullSection_eq {Y Y' : Prestack k} {g : Y ⟶ B} {j : Y' ⟶ Y} {g' : Y' ⟶ B}
    (w : j ≫ g = g') {z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {v : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌} {b : (dgPoints B : SSet.{u + 1}) _⦋0⦌}
    (e : (dgPointsMap g').app (op ⦋0⦌) v = b) (d : Edge z ((dgPointsMap j).app (op ⦋0⦌) v))
    (e₁ : (dgPointsMap g).app (op ⦋0⦌) ((dgPointsMap j).app (op ⦋0⦌) v) = b)
    {T₀ T' : LocallyTrivialTorsor k H} {ψ : sheafValue K b ⟶ (torsorColumns c).obj T'}
    {c₀ : Edge ((dgPointsMap g).app (op ⦋0⦌) z) (s.app (op ⦋0⦌) (nerveEquiv.symm T₀))}
    {t : T₀ ⟶ T'} (h : sheafValueMap K ((d.map (dgPointsMap g)).ofEq rfl e₁) ≫ ψ =
      sheafValueMap K c₀ ≫ τ.hom.app T₀ ≫ (torsorColumns c).map t)
    (r : unitObject Y ⟶ (hoPull g).obj K) :
    sectionColumn g' K e ψ (pullSection j r ≫ (hoPullComp w).hom.app K) =
      ((torsorColumns c).map t).map ((τ.hom.app T₀).map ((sheafValueMap K c₀).map
        ((eqToHom (sheafValue_pullback g K z)).map (sectionValue _ z r)))) :=
  sectionColumn_pullSection g rfl (sheafValueMap K c₀ ≫ τ.hom.app T₀) w e d e₁
    (h.trans (Category.assoc _ _ _).symm) r

end Torsors

end SatakeTheory.CoarseFunctor

end
