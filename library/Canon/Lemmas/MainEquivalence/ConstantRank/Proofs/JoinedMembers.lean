import Canon.Lemmas.MainEquivalence.ConstantRank.JoinedFibres
import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.ClosedMembers

/-!
# Members of a family over a curve

Let a functor `e` be finite on the direct images from a family of points over a smooth curve, and
let the classes of first-order deformations act by zero.  If `e` is bijective on the maps from the
structure sheaf to the direct images from one member of the family over the ground field, or from
the whole family up to torsion, then it is so for each member at which it does not kill these maps.

## Main results

* `SatakeTheory.IsResolvedLift.finrank_of_pointImages_le`: the rank, from one member.
* `SatakeTheory.IsResolvedLift.finrank_of_isBijectiveUpToTorsion`: the rank, from the whole family.
* `SatakeTheory.IsResolvedLift.pointImages_le_of_finrank`: the rank decides.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat Pretriangulated

noncomputable section

namespace SatakeTheory

open DerivedGeometry DerivedGeometry.Prestack CommDGAlgCat MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra

/-- There are no maps from the first shift of an algebra to an ordinary module. -/
theorem MainEquivalence.hom_shift_one_eq_zero {k : Type u} [Field k] [CharZero k]
    {B : CommAlgCat.{u} k} (M : ModuleCat.{u} B)
    (f : ((ordinaryModules B).obj (ModuleCat.of B B))⟦(1 : ℤ)⟧ ⟶ (ordinaryModules B).obj M) :
    f = 0 := by
  obtain ⟨j⟩ := nonempty_freeModule_iso B
  exact (cancel_epi ((shiftFunctor _ (1 : ℤ)).map j.hom)).1
    ((hom_shift_ordinaryModules_eq_zero one_ne_zero M _).trans comp_zero.symm)

/-- Finiteness of the maps to the image of the algebra, as an ordinary module. -/
theorem MainEquivalence.IsFiniteFrom.finite_ordinaryModules {k : Type u} [Field k] [CharZero k]
    {B : CommAlgCat.{u} k} {C : Type*} [Category* C] [Preadditive C]
    {F : StableHomotopy (isStableCategory_moduleCategory (resolvedObj k B)) ⥤ C} [F.Additive]
    {Z : C} (hF : IsFiniteFrom F Z (freeModule _)) :
    Module.Finite B ((homFunctor B (ordinaryModules _ ⋙ F) Z).obj (ModuleCat.of B B)) := by
  obtain ⟨j⟩ := nonempty_freeModule_iso B
  refine (hF.of_iso (F' := ordinaryModules _ ⋙ F) (F.mapIso j) fun f => ?_).finite_homFunctor
    fun f => ⟨f.hom 1, ModuleCat.hom_ext (LinearMap.ext_ring (mul_one _).symm)⟩
  obtain ⟨f', hf'⟩ := (ordinaryModules _).map_surjective (j.inv ≫ f ≫ j.hom)
  refine ⟨f', ?_⟩
  change _ = F.map j.hom ≫ F.map ((ordinaryModules _).map f')
  rw [hf', ← F.map_comp, j.hom_inv_id_assoc, F.map_comp]
  rfl

variable {k : Type u} [Field k] [CharZero k] {J : Type (u + 1)} [Category.{u} J]
  {D : J ⥤ CommAlgCat.{u} k} {Y : Prestack k} {x : (nerve J : SSet.{u + 1}) ⟶ Y.points}
  {s : (nerve J : SSet.{u + 1}) ⟶ (dgPoints Y : SSet.{u + 1})}
  (h : IsResolvedLift (nerveMap D) x s)

namespace IsResolvedLift

include h in
/-- The maps from the value of the structure sheaf at a member of a diagram to an ordinary module
are its elements. -/
theorem exists_hom_equiv (c : J) :
    ∃ l : ∀ V : ModuleCat.{u} (D.obj c),
        ((h.value c).obj (hoObj (structureSheaf Y)) ⟶ (ordinaryModules _).obj V) ≃+ V,
      ∀ (V W : ModuleCat.{u} (D.obj c)) (f : V ⟶ W) (a),
        l W (a ≫ (ordinaryModules _).map f) = f (l V a) := by
  obtain ⟨E, hE⟩ := exists_elements (B := D.obj c)
  let s : (h.value c).obj (hoObj (structureSheaf Y)) ≅ freeModule (resolvedObj k (D.obj c)) :=
    eqToIso (congrArg hoObj (pointValue_structureSheaf (h.algebra_app c)))
  let l (V : ModuleCat.{u} (D.obj c)) : ((h.value c).obj (hoObj (structureSheaf Y)) ⟶
      (ordinaryModules _).obj V) ≃+ (freeModule _ ⟶ (ordinaryModules _).obj V) :=
    { toFun := fun f => s.inv ≫ f
      invFun := fun f => s.hom ≫ f
      left_inv := fun f => s.hom_inv_id_assoc f
      right_inv := fun f => s.inv_hom_id_assoc f
      map_add' := fun f g => Preadditive.comp_add _ _ _ _ f g }
  exact ⟨fun V => (l V).trans (E V), fun V W f a =>
    (congrArg (E W) (Category.assoc _ _ _).symm).trans (hE V W f _)⟩

/-- There are no maps of other degrees. -/
theorem hom_structureSheaf_eq_zero (c : J) (i : ℤ) (hi : i ≠ 0) (V : ModuleCat.{u} (D.obj c))
    (f : (h.value c).obj (hoObj (structureSheaf Y)) ⟶ ((ordinaryModules _).obj V)⟦i⟧) : f = 0 := by
  have h𝒪 : (h.value c).obj (hoObj (structureSheaf Y)) = freeModule (resolvedObj k (D.obj c)) :=
    congrArg hoObj (pointValue_structureSheaf (h.algebra_app c))
  exact (cancel_epi (eqToHom h𝒪.symm)).1 ((hom_to_shift_eq_zero (add_neg_cancel i)
    (hom_shift_ordinaryModules_eq_zero (neg_ne_zero.2 hi) V) _).trans comp_zero.symm)

variable {C : Type*} [Category.{u + 1} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (e : StableHomotopy (isStableCategory_qcoh Y) ⥤ C) [e.CommShift ℤ] [e.IsTriangulated] {c : J}
  {G : StableHomotopy (isStableCategory_moduleCategory (resolvedObj k (D.obj c))) ⥤
    StableHomotopy (isStableCategory_qcoh Y)} (adj : h.value c ⊣ G) [G.CommShift ℤ]
  [G.IsTriangulated]

include adj in
/-- **The rank from the whole family**: the maps from `e O` to the direct image of the ring have the
rank of the ring if `e` is bijective on the maps from `O` up to torsion. -/
theorem finrank_of_isBijectiveUpToTorsion [IsDomain (D.obj c)]
    (hu : IsBijectiveUpToTorsion e (hoObj (structureSheaf Y)) G (freeModule _)) (i : ℤ) :
    Module.finrank (D.obj c) ((homFunctor (D.obj c) (ordinaryModules _ ⋙ G ⋙ e)
      ((e.obj (hoObj (structureSheaf Y)))⟦i⟧)).obj (ModuleCat.of _ (D.obj c))) =
        if i = 0 then 1 else 0 := by
  obtain ⟨l, hl⟩ := h.exists_hom_equiv c
  obtain ⟨j⟩ := nonempty_freeModule_iso (D.obj c)
  refine MainEquivalence.finrank_of_isBijectiveUpToTorsion (ordinaryModules _) adj e l hl
    (h.hom_structureSheaf_eq_zero c) (hu.of_iso (G.mapIso j) fun f hf => ?_) i
  refine ⟨j.inv ≫ f ≫ j.hom, fun h₁ => hf ?_, ?_⟩
  · rw [← cancel_epi j.inv, ← cancel_mono j.hom, Category.assoc, h₁, comp_zero, zero_comp]
  · exact (G.map_comp _ _).symm.trans
      ((congrArg G.map (j.hom_inv_id_assoc _).symm).trans (G.map_comp _ _))

omit [CharZero k] in
/-- Arrows to the ground field are surjective, with maximal kernel. -/
theorem surjective_map {a : J} (α : c ⟶ a) (ha : Function.Bijective (algebraMap k (D.obj a))) :
    Function.Surjective (D.map α).hom ∧ (RingHom.ker (D.map α).hom).IsMaximal := by
  have hs : Function.Surjective (D.map α).hom := fun y => by
    obtain ⟨r, rfl⟩ := ha.2 y
    exact ⟨algebraMap k _ r, (D.map α).hom.commutes r⟩
  let := ((RingEquiv.ofBijective _ ha).symm.toMulEquiv.isField (Field.toIsField k)).toField
  exact ⟨hs, RingHom.ker_isMaximal_of_surjective (D.map α).hom.toRingHom hs⟩

variable [IsAlgClosed k] [IsDedekindDomain (D.obj c)] [Algebra.FiniteType k (D.obj c)] {t : D.obj c}
  {δ : Derivation k (D.obj c) (D.obj c)} (hδ : δ t = 1)
  (hG : ∀ i : ℤ, IsFiniteFrom (G ⋙ e) ((e.obj (hoObj (structureSheaf Y)))⟦i⟧) (freeModule _))
  (hjet : ∀ (δ : Derivation k (D.obj c) (D.obj c)) (I : Ideal (D.obj c)) (d),
    Triangle.mk ((ordinaryModules _).map (jetSequence δ I).f)
      ((ordinaryModules _).map (jetSequence δ I).g) d ∈ distTriang _ →
    ∀ (i : ℤ) (g : (e.obj (hoObj (structureSheaf Y)))⟦i⟧ ⟶ (G ⋙ e).obj
      ((ordinaryModules _).obj (ModuleCat.of _ (D.obj c ⧸ I)))), g ≫ (G ⋙ e).map d = 0)

include adj hδ hG hjet

/-- **The rank from one member**: the maps from `e O` to the direct image of the ring have the rank
of the ring if `e` is bijective on the maps from `O` to the direct images from one member over the
ground field. -/
theorem finrank_of_pointImages_le {a : J} (α : c ⟶ a)
    (ha : Function.Bijective (algebraMap k (D.obj a)))
    (hx : pointImages Y (x.app (op ⦋0⦌) (nerveEquiv.symm a)) ≤
      e.homBijectiveFrom (hoObj (structureSheaf Y))) (i : ℤ) :
    Module.finrank (D.obj c) ((homFunctor (D.obj c) (ordinaryModules _ ⋙ G ⋙ e)
      ((e.obj (hoObj (structureSheaf Y)))⟦i⟧)).obj (ModuleCat.of _ (D.obj c))) =
        if i = 0 then 1 else 0 := by
  obtain ⟨hs, _⟩ := surjective_map α ha
  obtain ⟨l, hl⟩ := h.exists_hom_equiv c
  refine finrank_of_homBijectiveFrom (ordinaryModules _) adj e l hl (h.hom_structureSheaf_eq_zero c)
    hδ hom_shift_one_eq_zero exists_triangle_ordinaryModules hjet
    (fun i => (hG i).finite_ordinaryModules) (m := RingHom.ker (D.map α).hom)
    (hx _ (h.pointImages_of_ker α adj hs _ fun b hb v => ?_)) i
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ hb)

variable [(e.homBijectiveFrom (hoObj (structureSheaf Y))).IsLocalizing.{u}]

/-- **The rank decides**: if the maps from `e O` to the direct image of the ring have the rank of
the ring, then `e` is bijective on the maps from `O` to the direct images from each member over the
ground field at which it does not kill them. -/
theorem pointImages_le_of_finrank
    (hn : ∀ i : ℤ, Module.finrank (D.obj c) ((homFunctor (D.obj c) (ordinaryModules _ ⋙ G ⋙ e)
      ((e.obj (hoObj (structureSheaf Y)))⟦i⟧)).obj (ModuleCat.of _ (D.obj c))) =
        if i = 0 then 1 else 0)
    {b : J} (β : c ⟶ b) (hb : Function.Bijective (algebraMap k (D.obj b)))
    {G' : StableHomotopy (isStableCategory_moduleCategory (resolvedObj k (D.obj b))) ⥤
      StableHomotopy (isStableCategory_qcoh Y)} (adj' : h.value b ⊣ G') [G'.CommShift ℤ]
    [G'.IsTriangulated] [∀ I : Type u, PreservesColimitsOfShape (Discrete I) G']
    (hunit : (∀ g : hoObj (structureSheaf Y) ⟶ G'.obj (freeModule _), e.map g = 0) →
      ∀ g : e.obj (hoObj (structureSheaf Y)) ⟶ e.obj (G'.obj (freeModule _)), g = 0) :
    pointImages Y (x.app (op ⦋0⦌) (nerveEquiv.symm b)) ≤
      e.homBijectiveFrom (hoObj (structureSheaf Y)) := by
  obtain ⟨hs, _⟩ := surjective_map β hb
  obtain ⟨l, hl⟩ := h.exists_hom_equiv c
  obtain ⟨j⟩ := h.nonempty_image_freeModule_iso β adj hs adj'
  have key := homBijectiveFrom_of_finrank (ordinaryModules _) adj e l hl
    (h.hom_structureSheaf_eq_zero c) hδ hom_shift_one_eq_zero exists_triangle_ordinaryModules hjet
    (fun i => (hG i).finite_ordinaryModules) (m := RingHom.ker (D.map β).hom) hn fun hg g => ?_
  · intro N hN
    obtain ⟨G₁, adj₁, M, ⟨a⟩⟩ := (h.pointImages_iff b).1 hN
    refine (e.homBijectiveFrom _).prop_of_iso (a ≪≫ (adj₁.rightAdjointUniq adj').app M).symm ?_
    have : ((e.homBijectiveFrom (hoObj (structureSheaf Y))).inverseImage G').IsLocalizing.{u} :=
      { isClosedUnderCoproducts := fun _ => ⟨fun _ ⟨p⟩ => (e.homBijectiveFrom _).prop_of_isColimit
          (isColimitOfPreserves G' p.isColimit) fun j => p.prop_diag_obj j⟩ }
    exact prop_of_freeModule ((e.homBijectiveFrom (hoObj (structureSheaf Y))).inverseImage G')
      ((e.homBijectiveFrom _).prop_of_iso j.symm key) M
  · refine (cancel_mono (e.map j.inv)).1 ((hunit (fun g' => ?_) _).trans zero_comp.symm)
    refine (cancel_mono (e.map j.hom)).1 ?_
    exact (e.map_comp _ _).symm.trans ((hg _).trans zero_comp.symm)

omit adj hδ hG hjet in
include h in
/-- **Constant rank** carries bijectivity from one member to another. -/
theorem pointImages_le_of_constant_rank {a b : J} (α : c ⟶ a) (β : c ⟶ b)
    (ha : Function.Bijective (algebraMap k (D.obj a)))
    (hb : Function.Bijective (algebraMap k (D.obj b))) (hδ : δ t = 1) (adj : h.value c ⊣ G)
    {G' : StableHomotopy (isStableCategory_moduleCategory (resolvedObj k (D.obj b))) ⥤
      StableHomotopy (isStableCategory_qcoh Y)} (adj' : h.value b ⊣ G') [G'.CommShift ℤ]
    [G'.IsTriangulated] [∀ I : Type u, PreservesColimitsOfShape (Discrete I) G']
    (hG : ∀ i : ℤ, IsFiniteFrom (G ⋙ e) ((e.obj (hoObj (structureSheaf Y)))⟦i⟧) (freeModule _))
    (hjet : ∀ (δ : Derivation k (D.obj c) (D.obj c)) (I : Ideal (D.obj c)) (d),
      Triangle.mk ((ordinaryModules _).map (jetSequence δ I).f)
        ((ordinaryModules _).map (jetSequence δ I).g) d ∈ distTriang _ →
      ∀ (i : ℤ) (g : (e.obj (hoObj (structureSheaf Y)))⟦i⟧ ⟶ (G ⋙ e).obj
        ((ordinaryModules _).obj (ModuleCat.of _ (D.obj c ⧸ I)))), g ≫ (G ⋙ e).map d = 0)
    (hunit : (∀ g : hoObj (structureSheaf Y) ⟶ G'.obj (freeModule _), e.map g = 0) →
      ∀ g : e.obj (hoObj (structureSheaf Y)) ⟶ e.obj (G'.obj (freeModule _)), g = 0)
    (hx : pointImages Y (x.app (op ⦋0⦌) (nerveEquiv.symm a)) ≤
      e.homBijectiveFrom (hoObj (structureSheaf Y))) :
    pointImages Y (x.app (op ⦋0⦌) (nerveEquiv.symm b)) ≤
      e.homBijectiveFrom (hoObj (structureSheaf Y)) :=
  h.pointImages_le_of_finrank e adj hδ hG hjet
    (h.finrank_of_pointImages_le e adj hδ hG hjet α ha hx) β hb adj' hunit

end IsResolvedLift

end SatakeTheory
