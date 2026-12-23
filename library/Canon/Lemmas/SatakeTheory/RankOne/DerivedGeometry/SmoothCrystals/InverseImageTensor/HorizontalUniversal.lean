import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Coherent.Quasicoherent.Multilinear.Exists
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.InverseImageTensor.TensorConnection

/-!
# Universal horizontal multilinear maps

Along a map of smooth schemes over a field of characteristic zero, K-flat complexes of D-modules
have a universal multilinear map to such a complex which is horizontal: the tensor product of the
inverse images with the product connection.  A multilinear map out of targets of universal
horizontal maps is horizontal if its composite with them is.

## Main results

* `DerivedGeometry.exists_isUniversal_horizontal`.
* `DerivedGeometry.isHorizontalMultilinear_of_comp`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne _root_.DerivedGeometry
open _root_.AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry CategoryTheory Opposite
  TopologicalSpace
open _root_.AlgebraicGeometry.Scheme (GradedSection ComplexMultilinearMap DegreeMultilinearMap
  isKFlatQuasicoherent)
open _root_.AlgebraicGeometry.Scheme.Modules

attribute [local instance] sectionsAlgebra

/-- Being a K-flat complex of quasi-coherent sheaves is invariant under isomorphism. -/
theorem isKFlatQuasicoherent_of_iso {S : Scheme.{u}} {A B : CochainComplex S.Modules ℤ}
    (e : A ≅ B) (hA : isKFlatQuasicoherent S A) : isKFlatQuasicoherent S B :=
  ⟨fun n => (SheafOfModules.isQuasicoherent S.ringCatSheaf).prop_of_iso
      ((HomologicalComplex.eval _ _ n).mapIso e) (hA.1 n),
    fun U hU => CochainComplex.IsKFlat.of_iso (hA.2 U hU)
      (((toPresheafOfModules S ⋙ PresheafOfModules.evaluation _ (op U)).mapHomologicalComplex
        (ComplexShape.up ℤ)).mapIso e)⟩

/-- A multilinear map followed by a map of complexes. -/
def mapTarget {S S' : Scheme.{u}} {f : S' ⟶ S} {ι : Type} [Fintype ι] [LinearOrder ι]
    {K : ι → CochainComplex S.Modules ℤ} {T T' : CochainComplex S'.Modules ℤ}
    (u : ComplexMultilinearMap f K T) (φ : T ⟶ T') : ComplexMultilinearMap f K T' where
  app U x n := (φ.f n).app (f ⁻¹ᵁ U) (u.app U x n)
  app_eq_zero U x n h := by rw [u.app_eq_zero U x n h, map_zero]
  map_add U x a m v w n := by rw [u.map_add U x a m v w n, map_add]
  map_smul U x a m r v n := by rw [u.map_smul U x a m r v n, Hom.app_smul]
  naturality i x n := (res_app (φ.f n) (f.preimage_mono i.le) _).trans
    (congrArg _ (u.naturality i x n))
  leibniz U x n := by
    have h : (T'.d n (n + 1)).app (f ⁻¹ᵁ U) ((φ.f n).app (f ⁻¹ᵁ U) (u.app U x n)) =
        (φ.f (n + 1)).app (f ⁻¹ᵁ U) ((T.d n (n + 1)).app (f ⁻¹ᵁ U) (u.app U x n)) := by
      rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, φ.comm, Hom.comp_app,
        ConcreteCategory.comp_apply]
    rw [h, u.leibniz]
    exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun a _ => map_zsmul _ _ _)

/-- A universal map followed by an isomorphism is universal. -/
theorem isUniversal_mapTarget {S S' : Scheme.{u}} {f : S' ⟶ S} {ι : Type} [Fintype ι]
    [LinearOrder ι] {K : ι → CochainComplex S.Modules ℤ} {T T' : CochainComplex S'.Modules ℤ}
    {u : ComplexMultilinearMap f K T} (hu : u.IsUniversal) (e : T ≅ T') :
    (mapTarget u e.hom).IsUniversal := by
  intro n G φ
  obtain ⟨H, hH, huniq⟩ := hu n G φ
  refine ⟨e.inv.f n ≫ H, fun U x => ?_, fun H' hH' => ?_⟩
  · change (e.inv.f n ≫ H).app _ ((e.hom.f n).app _ (u.app U x n)) = _
    rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, ← Category.assoc,
      ← HomologicalComplex.comp_f, e.hom_inv_id, HomologicalComplex.id_f, Category.id_comp, hH]
  · have h := huniq (e.hom.f n ≫ H') fun U x => by
      rw [Hom.comp_app, ConcreteCategory.comp_apply]
      exact hH' U x
    rw [← h, ← Category.assoc, ← HomologicalComplex.comp_f, e.inv_hom_id,
      HomologicalComplex.id_f, Category.id_comp]

variable {k : Type u} [Field k] [CharZero k]

section Construction

variable {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] {f : Y ⟶ X}
  {ι : Type} [Fintype ι] [LinearOrder ι]
  {K : ι → CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}
  {T : CochainComplex Y.left.Modules ℤ}
  {u : ComplexMultilinearMap f.left (fun a => (forgetActionComplex X).obj (K a)) T}
  (hu : u.IsUniversal)

/-- The differential of the complex of D-modules. -/
def liftD (n : ℤ) :
    (inverseImageConnection hu n).toDModule ⟶ (inverseImageConnection hu (n + 1)).toDModule :=
  (inverseImageConnection hu n).mapDModule (inverseImageConnection hu (n + 1)) (T.d n (n + 1))
    (map_inverseImageConnection hu n)

/-- The complex of D-modules of the connection on a universal target. -/
def liftComplex : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Y)) ℤ :=
  CochainComplex.of (fun n => (inverseImageConnection hu n).toDModule) (liftD hu) fun n => by
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ?_)
    refine ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
    exact congr(($(T.d_comp_d n (n + 1) (n + 1 + 1))).app U.unop t)

/-- Its underlying complex is the universal target. -/
def liftComplexIso : (forgetActionComplex Y).obj (liftComplex hu) ≅ T :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (inverseImageConnection hu n).forgetIso)
    fun i j (hij : i + 1 = j) => by
      subst hij
      refine (FlatConnection.forget_map_mapDModule _ _ (T.d i (i + 1))
        (map_inverseImageConnection hu i)).symm.trans ?_
      refine congrArg (fun φ => (forgetAction Y).map φ ≫ _) ?_
      exact
        (CochainComplex.of_d (fun n => (inverseImageConnection hu n).toDModule) (liftD hu) i).symm

/-- The universal map to the complex of D-modules is horizontal. -/
theorem isHorizontalMultilinear_lift :
    IsHorizontalMultilinear (L := liftComplex hu) (mapTarget u (liftComplexIso hu).inv) := by
  intro U x n r c m hm U' h v hv
  change (inverseImageConnection hu n).act v ((T.X n).res h (u.app U x n)) = _
  rw [(inverseImageConnection hu n).act_vectorField hv, inverseImageConnection_value hu n h hv x,
    multilinearDeriv_eq_leibnizSum u h hv x n c m hm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
    ((inverseImageConnection hu n).act_mulOn _ _).symm

end Construction

/-- K-flat complexes of D-modules have universal horizontal multilinear maps to such a
complex. -/
theorem exists_isUniversal_horizontal {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [Smooth Y.hom] (f : Y ⟶ X) {ι : Type} [Fintype ι] [LinearOrder ι]
    (K : ι → CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)
    (hK : ∀ a, isKFlatDModuleComplex X (K a)) :
    ∃ (L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Y)) ℤ)
      (u : ComplexMultilinearMap f.left (fun a => (forgetActionComplex X).obj (K a))
        ((forgetActionComplex Y).obj L)),
      isKFlatDModuleComplex Y L ∧ u.IsUniversal ∧ IsHorizontalMultilinear u := by
  obtain ⟨T, u, hT, hu⟩ := Scheme.ComplexMultilinearMap.exists_isUniversal f.left
    (fun a => (forgetActionComplex X).obj (K a)) hK
  exact ⟨liftComplex hu, mapTarget u (liftComplexIso hu).inv,
    isKFlatQuasicoherent_of_iso (liftComplexIso hu).symm hT,
    isUniversal_mapTarget hu (liftComplexIso hu).symm, isHorizontalMultilinear_lift hu⟩

section Factor

variable {X Y Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom]
  {f : Y ⟶ X} {g : Z ⟶ Y} {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]
  {σ : κ → Type} [∀ j, Fintype (σ j)] [∀ j, LinearOrder (σ j)]
  {K : ι → CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}
  {M : κ → CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Y)) ℤ}
  {N : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Z)) ℤ}

/-- A vector field on an open acting on the sections of a D-module inside it. -/
def fieldAction (A : SheafOfModules.{u} (differentialOperatorSheaf Z)) {W : Z.left.Opens}
    (v : differentialOperatorsOn Z W) (W' : Z.left.Opens) (h : W' ≤ W) :
    Γ((forgetAction Z).obj A, W') →+ Γ((forgetAction Z).obj A, W') :=
  AddMonoidHom.mk' (fun s => operatorSMul A (restrictOperators Z h v) s) fun s s' =>
    smul_add (A := DSections A W')
      (show (differentialOperatorSheaf Z).obj.obj (op W') from restrictOperators Z h v) s s'

omit [CharZero k] [Smooth Z.hom] in
theorem fieldAction_res (A : SheafOfModules.{u} (differentialOperatorSheaf Z))
    {W : Z.left.Opens} (v : differentialOperatorsOn Z W) {W₁ W₂ : Z.left.Opens} (h : W₁ ≤ W)
    (h' : W₂ ≤ W₁) (s : Γ((forgetAction Z).obj A, W₁)) :
    fieldAction A v W₂ (h'.trans h) (((forgetAction Z).obj A).res h' s) =
      ((forgetAction Z).obj A).res h' (fieldAction A v W₁ h s) :=
  (restrictDSection_operatorSMul (M := A) h' (restrictOperators Z h v) s).symm

omit [CharZero k] [Smooth Z.hom] in
/-- A map out of a universal target commutes with vector fields if it does on the values over
coordinate opens. -/
theorem map_operatorSMul_of_values {n : ℤ}
    {L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Z)) ℤ} {h₀ : Z ⟶ X}
    {w : ComplexMultilinearMap h₀.left (fun a => (forgetActionComplex X).obj (K a))
      ((forgetActionComplex Z).obj L)} (hw : w.IsUniversal)
    {B : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    (H : (forgetAction Z).obj (L.X n) ⟶ (forgetAction Z).obj B)
    (hval : ∀ (U : X.left.Opens) (_ : IsAffineOpen U) (d : ℕ)
      (_ : CoordinateSystem k Γ(X.left, U) (Fin d)) (W : Z.left.Opens) (h : W ≤ h₀.left ⁻¹ᵁ U)
      (v : differentialOperatorsOn Z W), IsVectorField v → ∀ y : SectionTuple K U,
        H.app W (operatorSMul (L.X n) v (restrictDSection (L.X n) h (w.app U y n))) =
          operatorSMul B v (restrictDSection B h (H.app (h₀.left ⁻¹ᵁ U) (w.app U y n))))
    (W : Z.left.Opens) {v : differentialOperatorsOn Z W} (hv : IsVectorField v)
    (t : Γ((forgetAction Z).obj (L.X n), W)) :
    H.app W (operatorSMul (L.X n) v t) = operatorSMul B v (H.app W t) := by
  have e := eq_of_values (G := (forgetAction Z).obj B) hw
    (fun W' h' => (H.app W').hom.comp (fieldAction (L.X n) v W' h'))
    (fun W' h' => (fieldAction B v W' h').comp (H.app W').hom)
    (fun {W₁ W₂} h h' t => ?_) (fun {W₁ W₂} h h' t => ?_) (fun W' h a t => ?_)
    (fun U W' hV hU x _ => ?_) W le_rfl t
  · exact e
  · exact (congrArg (H.app W₂).hom (fieldAction_res (L.X n) v h h' t)).trans
      (res_app H h' _).symm
  · exact (congrArg (fieldAction B v W₂ (h'.trans h)) (res_app H h' t).symm).trans
      (fieldAction_res B v h h' _)
  · let s : Γ((forgetAction Z).obj (L.X n), W') := t
    change H.app W' (fieldAction (L.X n) v W' h (a • s)) -
        fieldAction B v W' h (H.app W' (a • s)) =
      a • (H.app W' (fieldAction (L.X n) v W' h s) - fieldAction B v W' h (H.app W' s))
    have hleib : ∀ A (s : Γ((forgetAction Z).obj A, W')),
        fieldAction A v W' h (a • s) = v.1 ⟨W', h⟩ a • s + a • fieldAction A v W' h s :=
      fun A s => (hv.restrict h).operatorSMul_functionSMul A a s
    rw [hleib, map_add, Hom.app_smul, Hom.app_smul, Hom.app_smul, hleib]
    module
  · refine ext_preimage_coordinates h₀ hU fun U₂ hle hU₂ d cs W'' hW h'' => ?_
    let y : SectionTuple K U₂ := fun a => (x a).restrict (homOfLE hle)
    let s : Γ((forgetAction Z).obj (L.X n), W') :=
      ((forgetAction Z).obj (L.X n)).res hU (w.app U x n)
    have hwy : ((forgetAction Z).obj (L.X n)).res hW s =
        ((forgetAction Z).obj (L.X n)).res h'' (w.app U₂ y n) :=
      (res_res hU hW _).trans ((res_res (h₀.left.preimage_mono hle) h'' _).symm.trans
        (congrArg _ (w.naturality (homOfLE hle) x n)))
    change ((forgetAction Z).obj B).res hW (H.app W' (fieldAction (L.X n) v W' hV s)) =
      ((forgetAction Z).obj B).res hW (fieldAction B v W' hV (H.app W' s))
    rw [res_app, ← fieldAction_res, ← fieldAction_res, res_app, hwy]
    exact (hval U₂ hU₂ d cs W'' h'' _ (hv.restrict (hW.trans hV)) y).trans
      (congrArg (fieldAction B v W'' (hW.trans hV)) (res_app H h'' (w.app U₂ y n)))

/-- A multilinear map out of universal horizontal targets is horizontal if the composite is. -/
theorem isHorizontalMultilinear_of_comp (hM : ∀ j, isKFlatDModuleComplex Y (M j))
    (e : (Σ j, σ j) ≃ ι) (he : ∀ j, StrictMono fun a => e ⟨j, a⟩)
    (φ : ∀ j, ComplexMultilinearMap f.left
      (fun a : σ j => (forgetActionComplex X).obj (K (e ⟨j, a⟩)))
      ((forgetActionComplex Y).obj (M j)))
    (hu : ∀ j, (φ j).IsUniversal)
    (hφ : ∀ j, IsHorizontalMultilinear (K := fun a : σ j => K (e ⟨j, a⟩)) (φ j))
    (ψ : ComplexMultilinearMap g.left (fun j => (forgetActionComplex Y).obj (M j))
      ((forgetActionComplex Z).obj N))
    (hψ : IsHorizontalMultilinear (f := g ≫ f)
      (ComplexMultilinearMap.comp (K := fun a => (forgetActionComplex X).obj (K a)) e he φ ψ)) :
    IsHorizontalMultilinear ψ := by
  obtain ⟨L, v₀, -, hv₀, hv₀'⟩ := exists_isUniversal_horizontal g M hM
  let w : ComplexMultilinearMap (g ≫ f).left (fun a => (forgetActionComplex X).obj (K a))
      ((forgetActionComplex Z).obj L) :=
    ComplexMultilinearMap.comp (K := fun a => (forgetActionComplex X).obj (K a)) e he φ v₀
  let z : ComplexMultilinearMap (g ≫ f).left (fun a => (forgetActionComplex X).obj (K a))
      ((forgetActionComplex Z).obj N) :=
    ComplexMultilinearMap.comp (K := fun a => (forgetActionComplex X).obj (K a)) e he φ ψ
  have hw : w.IsUniversal := ComplexMultilinearMap.isUniversal_comp hu he hv₀
  have hw' : IsHorizontalMultilinear (f := g ≫ f) w :=
    isHorizontalMultilinear_comp e he φ v₀ hφ hv₀'
  choose H hH using fun n => (hv₀ n _ (DegreeMultilinearMap.ofMap ψ n)).exists
  have hHv : ∀ n V (y : SectionTuple M V),
      (H n).app (g.left ⁻¹ᵁ V) (v₀.app V y n) = ψ.app V y n :=
    fun n V y => (hH n V y).trans (DegreeMultilinearMap.ofMap_app ψ n V y)
  have hsign : ∀ {A B : Type u} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (ε : ℤˣ)
      {a : A} {b : B}, φ a = b → φ (ε • a) = ε • b := fun φ ε a b h => by
    rw [Units.smul_def, Units.smul_def, map_zsmul, h]
  have hHw : ∀ n U x, (H n).app ((g ≫ f).left ⁻¹ᵁ U) (w.app U x n) = z.app U x n := fun n U x =>
    hsign (A := Γ(((forgetActionComplex Z).obj L).X n, g.left ⁻¹ᵁ (f.left ⁻¹ᵁ U)))
      (B := Γ(((forgetActionComplex Z).obj N).X n, g.left ⁻¹ᵁ (f.left ⁻¹ᵁ U)))
      ((H n).app (g.left ⁻¹ᵁ (f.left ⁻¹ᵁ U))).hom _
      (hHv n (f.left ⁻¹ᵁ U) (ComplexMultilinearMap.innerValues e φ U x))
  have key : ∀ n (W : Z.left.Opens) (v : differentialOperatorsOn Z W), IsVectorField v →
      ∀ t : Γ((forgetAction Z).obj (L.X n), W),
        (H n).app W (operatorSMul (L.X n) v t) = operatorSMul (N.X n) v ((H n).app W t) := by
    intro n W v hv t
    refine map_operatorSMul_of_values hw (B := N.X n) (H n)
      (fun U hU d cs W' h v' hv' y => ?_) W hv t
    have hm := fun a => representsDerivative_coordinate ((K a).X (y a).1) hU cs (y a).2
    refine Eq.trans ?_ (congrArg (fun t => operatorSMul (N.X n) v' (restrictDSection (N.X n) h t))
      (hHw n U y)).symm
    refine ((congrArg ((H n).app W').hom (hw' U y n _ _ _ hm W' h v' hv')).trans ?_).trans
      (hψ U y n _ _ _ hm W' h v' hv').symm
    refine (map_sum ((H n).app W').hom _ _).trans (Finset.sum_congr rfl fun a _ =>
      (map_sum ((H n).app W').hom _ _).trans (Finset.sum_congr rfl fun i _ => ?_))
    exact ((H n).app_smul _ _).trans (congrArg (functionSMul _ _)
      ((res_app (H n) h _).symm.trans (congrArg _ (hHw n U _))))
  intro U y n r c m hm U' h v hv
  have hy : ∀ y' : SectionTuple M U,
      restrictDSection (N.X n) h (ψ.app U y' n) =
        (H n).app U' (restrictDSection (L.X n) h (v₀.app U y' n)) := fun y' =>
    (congrArg _ (hHv n U y').symm).trans (res_app (H n) h _)
  rw [hy]
  refine (key n U' v hv _).symm.trans ((congrArg ((H n).app U').hom
    (hv₀' U y n r c m hm U' h v hv)).trans ?_)
  exact (map_sum ((H n).app U').hom _ _).trans (Finset.sum_congr rfl fun a _ =>
    (map_sum ((H n).app U').hom _ _).trans (Finset.sum_congr rfl fun i _ =>
      ((H n).app_smul _ _).trans (congrArg (functionSMul _ _) (hy _).symm)))

end Factor

end SatakeTheory.RankOne.DerivedGeometry
