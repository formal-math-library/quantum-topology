import Canon.Lemmas.MainEquivalence.Action.GeneratorReduction
import Canon.Lemmas.MainEquivalence.ConstantRank.AdjointIdempotents
import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.LocalSystemMembers

/-!
# Members of a family over fields

The residue fields of a noetherian ring generate its derived category.  So the direct images of the
sheaves from a family of points of a prestack lie in each localizing subcategory with the direct
images from the members of the family over fields.

Let the family be over a domain, and let an exact functor `e` be bijective on the maps from the
structure sheaf `O` to these direct images.  Then an idempotent of `e O` kills the maps to the
images from all members of the family, or from none.

## Main results

* `SatakeTheory.MainEquivalence.forall_of_residueFields`: residue fields generate.
* `SatakeTheory.IsResolvedLift.pointImages_le_of_fields`: members over fields suffice.
* `SatakeTheory.IsResolvedLift.comp_eq_zero_of_members`: idempotents.
* `SatakeTheory.MainEquivalence.pointImages_le_of_isField`: families of local systems.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat Pretriangulated AlgebraicGeometry
  DerivedGeometry DerivedGeometry.Prestack CommDGAlgCat SatakeTheory.MainEquivalence

noncomputable section

namespace SatakeTheory

attribute [local instance] DivisionRing.toRatAlgebra

namespace MainEquivalence

/-- A residue field as a module comes from the field. -/
theorem nonempty_residueField_iso {k : Type u} [Field k] {B C : CommAlgCat.{u} k} {p : Ideal B}
    [p.IsPrime] {φ : B ⟶ C} (i : CommAlgCat.of k p.ResidueField ≅ C)
    (hi : CommAlgCat.ofHom (IsScalarTower.toAlgHom k B p.ResidueField) ≫ i.hom = φ) :
    Nonempty ((ModuleCat.restrictScalars φ.hom.toRingHom).obj (ModuleCat.of C C) ≅
      ModuleCat.of B p.ResidueField) := by
  subst hi
  let e : p.ResidueField ≃ₗ[B] (ModuleCat.restrictScalars (CommAlgCat.ofHom
      (IsScalarTower.toAlgHom k B p.ResidueField) ≫ i.hom).hom.toRingHom).obj (ModuleCat.of C C) :=
    { (CommAlgCat.algEquivOfIso i).toAddEquiv with
      map_smul' := fun r v =>
        (congrArg i.hom.hom (Algebra.smul_def r v)).trans (map_mul i.hom.hom _ _) }
  exact ⟨e.symm.toModuleIso⟩

variable {k : Type u} [Field k] [CharZero k]

section

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- An algebra with a domain as homology in degree zero has no idempotents but zero and one. -/
theorem eq_zero_or_eq_id_freeModule [IsDomain (zeroHomology R.1)] {r : freeModule R ⟶ freeModule R}
    (hr : r ≫ r = r) : r = 0 ∨ r = 𝟙 _ := by
  obtain ⟨r, rfl⟩ := bijective_smul_id_freeModule.2 r
  have h : r * r = r := bijective_smul_id_freeModule.1 (by
    simpa [Linear.comp_smul, Linear.smul_comp, smul_smul] using hr)
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 h with rfl | rfl
  · exact .inl (zero_smul _ _)
  · exact .inr (one_smul _ _)

/-- An algebra with homology in degree zero is not zero as a module. -/
theorem id_freeModule_ne_zero [Nontrivial (zeroHomology R.1)] : 𝟙 (freeModule R) ≠ 0 := fun h =>
  one_ne_zero (bijective_smul_id_freeModule.1 (((one_smul _ _).trans h).trans (zero_smul _ _).symm))

end

/-- **Residue fields generate** the derived category of a noetherian ring. -/
theorem forall_of_residueFields {B : CommAlgCat.{u} k} [IsNoetherianRing B]
    (Q : ObjectProperty (StableHomotopy (isStableCategory_moduleCategory (resolvedObj k B))))
    [Q.IsLocalizing.{u}] (hκ : ∀ (p : Ideal B) [p.IsPrime],
      Q ((ordinaryModules B).obj (ModuleCat.of _ p.ResidueField))) (M) : Q M := by
  let R := resolvedObj k B
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_moduleCategory R)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
      (fun K hK p => moduleCategory_exists_isColimitCocone R K hK p)
  have hc (n : ℤ) : Triangulated.CompactLocalizing.finitelySupported.{u}
      (StableHomotopy (isStableCategory_moduleCategory R)) ((freeModule R)⟦n⟧) := by
    let := hoPreadditive (isStableCategory_moduleCategory R)
    have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory R)) :=
      inferInstanceAs (HasBinaryBiproducts (StableHomotopy (isStableCategory_moduleCategory R)))
    obtain ⟨i⟩ := nonempty_shift_freeModule_iso R n
    exact Triangulated.CompactLocalizing.finitelySupported_of_factorsFiniteSums
      ((Triangulated.CompactThick.factorsFiniteSums.{u} _).prop_of_iso i.symm
        (factorsFiniteSums_shift_unit R n))
  obtain ⟨E, hE⟩ := exists_elements (B := B)
  let z := (shiftFunctorZero _ ℤ).app (freeModule R)
  let l (V : ModuleCat.{u} B) : ((freeModule R)⟦(0 : ℤ)⟧ ⟶ (ordinaryModules B).obj V) ≃+
      (freeModule R ⟶ (ordinaryModules B).obj V) :=
    { toFun := fun f => z.inv ≫ f
      invFun := fun f => z.hom ≫ f
      left_inv := fun f => z.hom_inv_id_assoc f
      right_inv := fun f => z.inv_hom_id_assoc f
      map_add' := fun f g => Preadditive.comp_add _ _ _ _ f g }
  have := preservesCoproducts_of_heart (Φ := ordinaryModules B)
    (fun _ => isZero_of_forall_hom_eq_zero) (fun V => (l V).trans (E V))
    (fun f a => (congrArg (E _) (Category.assoc _ _ _).symm).trans (hE _ _ f _))
    (fun _ hn V f => hom_shift_ordinaryModules_eq_zero hn V f) hc
  obtain ⟨i⟩ := nonempty_freeModule_iso B
  refine prop_of_freeModule Q (Q.prop_of_iso i.symm ?_) M
  exact prop_obj_of_residueField Q (fun _ : PUnit.{u + 1} => hc)
    (fun _ h => isZero_of_forall_hom_eq_zero (h PUnit.unit)) (ordinaryModules B)
    exists_triangle_ordinaryModules
    (fun _ _ hn V f => hom_shift_ordinaryModules_eq_zero hn V f) hκ _

end MainEquivalence

namespace IsResolvedLift

variable {k : Type u} [Field k] [CharZero k] {J : Type (u + 1)} [Category.{u} J]
  {D : J ⥤ CommAlgCat.{u} k} {Y : Prestack k} {x : (nerve J : SSet.{u + 1}) ⟶ Y.points}
  {s : (nerve J : SSet.{u + 1}) ⟶ (dgPoints Y : SSet.{u + 1})}
  (h : IsResolvedLift (nerveMap D) x s) {c : J}
  {G : StableHomotopy (isStableCategory_moduleCategory (resolvedObj k (D.obj c))) ⥤
    StableHomotopy (isStableCategory_qcoh Y)} (adj : h.value c ⊣ G)

include h adj

/-- Modules over the target of an arrow have direct images from the target. -/
theorem pointImages_restrictScalars {a : J} (φ : c ⟶ a) (W : ModuleCat.{u} (D.obj a)) :
    pointImages Y (x.app (op ⦋0⦌) (nerveEquiv.symm a)) (G.obj ((ordinaryModules _).obj
      ((ModuleCat.restrictScalars (D.map φ).hom.toRingHom).obj W))) := by
  obtain ⟨H, adjH, ⟨b⟩⟩ := h.exists_adjunction φ adj
  obtain ⟨i⟩ := nonempty_restrict_ordinaryModules (D.map φ) adjH
  exact (h.pointImages_iff a).2 ⟨H ⋙ G, b, _, ⟨G.mapIso (i.app W).symm⟩⟩

/-- **Members over fields suffice** for the direct images from a family over a noetherian ring. -/
theorem pointImages_le_of_fields [IsNoetherianRing (D.obj c)] [G.CommShift ℤ] [G.IsTriangulated]
    [∀ I : Type u, PreservesColimitsOfShape (Discrete I) G]
    (Q : ObjectProperty (StableHomotopy (isStableCategory_qcoh Y))) [Q.IsLocalizing.{u}]
    (hc : ∀ (K : CommAlgCat.{u} k) (g : D.obj c ⟶ K), IsField K →
      ∃ (a : J) (φ : c ⟶ a) (i : K ≅ D.obj a), g ≫ i.hom = D.map φ ∧
        pointImages Y (x.app (op ⦋0⦌) (nerveEquiv.symm a)) ≤ Q) :
    pointImages Y (x.app (op ⦋0⦌) (nerveEquiv.symm c)) ≤ Q := by
  intro N hN
  obtain ⟨G', adj', M, ⟨a⟩⟩ := (h.pointImages_iff c).1 hN
  refine Q.prop_of_iso (a ≪≫ (adj'.rightAdjointUniq adj).app M).symm ?_
  have := Q.isLocalizing_inverseImage G
  refine forall_of_residueFields (Q.inverseImage G) (fun p _ => ?_) M
  obtain ⟨a, φ, i, hi, ha⟩ := hc (.of k p.ResidueField)
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (D.obj c) p.ResidueField)) (Field.toIsField _)
  obtain ⟨e⟩ := nonempty_residueField_iso i hi
  exact Q.prop_of_iso (G.mapIso ((ordinaryModules _).mapIso e))
    (ha _ (h.pointImages_restrictScalars adj φ _))

/-- **Idempotents kill the values at all members** of a family over a domain, or at none. -/
theorem comp_eq_zero_of_members {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive]
    {e : StableHomotopy (isStableCategory_qcoh Y) ⥤ C} [e.CommShift ℤ] [e.Additive]
    [IsDomain (D.obj c)] [G.CommShift ℤ] [G.Additive]
    (hc : pointImages Y (x.app (op ⦋0⦌) (nerveEquiv.symm c)) ≤
      e.homBijectiveFrom (hoObj (structureSheaf Y))) {a b : J} (α : c ⟶ a) (β : c ⟶ b)
    [Nontrivial (D.obj a)] {p : e.obj (hoObj (structureSheaf Y)) ⟶ e.obj (hoObj (structureSheaf Y))}
    (hp : p ≫ p = p) (ha : ∀ N, pointImages Y (x.app (op ⦋0⦌) (nerveEquiv.symm a)) N →
      ∀ g : e.obj (hoObj (structureSheaf Y)) ⟶ e.obj N, p ≫ g = 0)
    {N : StableHomotopy (isStableCategory_qcoh Y)}
    (hN : pointImages Y (x.app (op ⦋0⦌) (nerveEquiv.symm b)) N) {i : ℤ}
    (g : e.obj (hoObj (structureSheaf Y)) ⟶ (e.obj N)⟦i⟧) : p ≫ g = 0 := by
  have he (M) : Function.Bijective (e.map : (hoObj (structureSheaf Y) ⟶ G.obj M) → _) :=
    e.map_bijective_of_iso (Iso.refl _) ((shiftFunctorZero _ ℤ).app _)
      (hc _ ((h.pointImages_iff c).2 ⟨G, adj, M, ⟨Iso.refl _⟩⟩) 0)
  have h𝒪 (j : J) : (h.value j).obj (hoObj (structureSheaf Y)) =
      freeModule (resolvedObj k (D.obj j)) :=
    congrArg hoObj (pointValue_structureSheaf (h.algebra_app j))
  have hO : ∀ r : (h.value c).obj (hoObj (structureSheaf Y)) ⟶
      (h.value c).obj (hoObj (structureSheaf Y)), r ≫ r = r → r = 0 ∨ r = 𝟙 _ := by
    rw [h𝒪]
    have : IsDomain (zeroHomology (resolvedObj k (D.obj c)).1) :=
      (resolvedZeroHomologyEquiv (D.obj c)).toMulEquiv.isDomain _
    exact fun r => eq_zero_or_eq_id_freeModule
  rcases comp_eq_zero_or_comp_eq_self adj he hO hp with h₀ | h₁
  · obtain ⟨G', adj', M, ⟨j⟩⟩ := (h.pointImages_iff c).1 (h.pointImages_le β adj N hN)
    let ε : (e.obj N)⟦i⟧ ≅ e.obj (G.obj (M⟦i⟧)) :=
      (shiftFunctor C i).mapIso (e.mapIso (j ≪≫ (adj'.rightAdjointUniq adj).app M)) ≪≫
        (e.commShiftIso i).symm.app _ ≪≫ e.mapIso ((G.commShiftIso i).symm.app M)
    exact (cancel_mono ε.hom).1 ((Category.assoc _ _ _).trans ((h₀ _ _).trans zero_comp.symm))
  · obtain ⟨H, -, ⟨adj'⟩⟩ := h.exists_adjunction α adj
    let u := adj'.unit.app (hoObj (structureSheaf Y))
    have hu : e.map u = 0 := (h₁ _ _).symm.trans (ha _ ((h.pointImages_iff a).2
      ⟨_, adj', _, ⟨Iso.refl _⟩⟩) _)
    have hu : u = 0 := (he _).1 (hu.trans (e.map_zero _ _).symm)
    have h₂ := id_eq_zero_of_unit_eq_zero adj' hu
    rw [h𝒪] at h₂
    have := (resolvedZeroHomologyEquiv (D.obj a)).toEquiv.nontrivial
    exact (id_freeModule_ne_zero h₂).elim

end IsResolvedLift

namespace MainEquivalence

open ClassicalLanglands LanglandsStatement LanglandsSpectral

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {BG : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj}
  {f : Over.mk (nerveMap (localSystemAlgebras X H) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X BG).obj}

/-- **Members over fields suffice** for the direct images from a family of local systems. -/
theorem pointImages_le_of_isField (hH : HopfAlgebra.IsReductive k H)
    (hη : IsClassifyingStack k H η)
    {C : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    [IsNoetherianRing C.toBunPoint.algebra]
    (Q : ObjectProperty (StableHomotopy (isStableCategory_qcoh (localSystems X BG))))
    [Q.IsLocalizing.{u}]
    (h : ∀ A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))),
      IsField A.toBunPoint.algebra → Nonempty (C ⟶ A) →
        pointImages (localSystems X BG) (localSystemPoint f A).pt ≤ Q) :
    pointImages (localSystems X BG) (localSystemPoint f C).pt ≤ Q := by
  obtain ⟨s, hs⟩ := exists_isResolvedLift (D := nerveMap (localSystemAlgebras X H)) (Over.w f)
  have : Algebra.Smooth k H := hH.1
  have hY := isPerfectArtinStack_localSystems (X := X) hH hη
  obtain ⟨G, adj, _, _, _⟩ := exists_rightAdjoint_pointValue hY (hs.algebra_app ⟨C, trivial⟩)
  have : IsNoetherianRing ((localSystemAlgebras X H).obj ⟨C, trivial⟩) := ‹_›
  refine hs.pointImages_le_of_fields (c := ⟨C, trivial⟩) adj Q fun K g hK => ?_
  obtain ⟨A, m, i, hi⟩ := exists_hom_of_algebra (A := C) (S := K)
    (P := fun {S} g' => ∃ i : K ≅ S, g ≫ i.hom = g') ⟨Iso.refl K, Category.comp_id g⟩
  exact ⟨⟨A, trivial⟩, ObjectProperty.homMk m, i, hi,
    h A ((CommAlgCat.algEquivOfIso i).symm.isField hK) ⟨m⟩⟩

end MainEquivalence

end SatakeTheory
