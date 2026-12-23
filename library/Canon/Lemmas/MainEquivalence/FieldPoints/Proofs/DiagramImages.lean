import Canon.Lemmas.MainEquivalence.ConstantRank.FiniteFrom
import Canon.Lemmas.MainEquivalence.ConstantRank.UpToTorsion
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.OrdinaryModules
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.PointImages
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.ResolvedDiagrams
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.RestrictionAdjoint

/-!
# Direct images along a diagram of points

Let a diagram of ordinary algebras have points in a prestack.  Direct images from the target of an
arrow are direct images from its source, and the direct images of the modules that come from the
target are those from the target.

## Main results

* `SatakeTheory.IsResolvedLift.pointImages_iff`
* `SatakeTheory.IsResolvedLift.pointImages_le`
* `SatakeTheory.IsResolvedLift.pointImages_of_ker`
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat

noncomputable section

namespace SatakeTheory.IsResolvedLift

open DerivedGeometry DerivedGeometry.Prestack MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {J : Type (u + 1)} [Category.{u} J]
  {D : J ⥤ CommAlgCat.{u} k} {Y : Prestack k} {x : (nerve J : SSet.{u + 1}) ⟶ Y.points}
  {s : (nerve J : SSet.{u + 1}) ⟶ (dgPoints Y : SSet.{u + 1})}
  (h : IsResolvedLift (nerveMap D) x s)

/-- The value of sheaves at a member of the diagram. -/
abbrev value (j : J) : StableHomotopy (isStableCategory_qcoh Y) ⥤
    StableHomotopy (isStableCategory_moduleCategory (resolvedObj k (D.obj j))) :=
  StableHomotopy.map _ _ (pointValue (h.algebra_app j))

include h

/-- Direct images are images of modules. -/
theorem pointImages_iff (j : J) {N : StableHomotopy (isStableCategory_qcoh Y)} :
    pointImages Y (x.app (op ⦋0⦌) (nerveEquiv.symm j)) N ↔
      ∃ (G : _ ⥤ _) (_ : h.value j ⊣ G) (M : _), Nonempty (N ≅ G.obj M) := by
  obtain ⟨ε, hε⟩ := h.exists_edge j
  exact MainEquivalence.pointImages_iff ε hε (h.algebra_app j)

/-- Direct images from the spectrum of a member of the diagram, in terms of modules. -/
theorem exists_pointSlice_functor {j : J} {y : Y.points _⦋0⦌}
    (hy : y = x.app (op ⦋0⦌) (nerveEquiv.symm j)) :
    ∃ V : StableHomotopy (isStableCategory_qcoh (pointSlice Y y)) ⥤
        StableHomotopy (isStableCategory_moduleCategory (resolvedObj k (D.obj j))),
      V.IsEquivalence ∧
      V.obj (hoObj (structureSheaf (pointSlice Y y))) = freeModule (resolvedObj k (D.obj j)) ∧
        ∀ {G : StableHomotopy (isStableCategory_moduleCategory (resolvedObj k (D.obj j))) ⥤
            StableHomotopy (isStableCategory_qcoh Y)}, (h.value j ⊣ G) → Nonempty
          (StableHomotopy.map _ _ (underlyingPullback (pointSlice.toBase Y y)) ⊣ V ⋙ G) := by
  subst hy
  obtain ⟨ε, hε⟩ := h.exists_edge j
  obtain ⟨V, _, hV, hV'⟩ := exists_pointSlice_equivalence ε hε (h.algebra_app j)
  exact ⟨V, inferInstance, hV, fun adj => ⟨((adj.ofNatIsoLeft (eqToIso hV'.symm)).comp
    V.asEquivalence.symm.toAdjunction).ofNatIsoLeft (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ V.asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor _)⟩⟩

/-- Finiteness on the spectrum of a member of the diagram, in terms of modules. -/
theorem isFiniteFrom_value {C : Type*} [Category* C] [Preadditive C]
    {e : StableHomotopy (isStableCategory_qcoh Y) ⥤ C} {Z : C} {j : J} {y : Y.points _⦋0⦌}
    (hy : y = x.app (op ⦋0⦌) (nerveEquiv.symm j))
    (hZ : ∀ (Q : StableHomotopy (isStableCategory_qcoh (pointSlice Y y)) ⥤
        StableHomotopy (isStableCategory_qcoh Y))
      (_ : StableHomotopy.map _ _ (underlyingPullback (pointSlice.toBase Y y)) ⊣ Q),
        IsFiniteFrom (Q ⋙ e) Z (hoObj (structureSheaf (pointSlice Y y))))
    {G : StableHomotopy (isStableCategory_moduleCategory (resolvedObj k (D.obj j))) ⥤
      StableHomotopy (isStableCategory_qcoh Y)} (adj : h.value j ⊣ G) :
    IsFiniteFrom (G ⋙ e) Z (freeModule (resolvedObj k (D.obj j))) := by
  obtain ⟨V, -, hV, hV'⟩ := h.exists_pointSlice_functor hy
  obtain ⟨a⟩ := hV' adj
  rw [← hV]
  exact (hZ _ a).of_iso (F' := G ⋙ e) (Iso.refl _) fun f => ⟨V.map f,
    (Category.comp_id _).trans (Category.id_comp _).symm⟩

/-- Bijectivity up to torsion on the spectrum of a member of the diagram, in terms of modules. -/
theorem isBijectiveUpToTorsion_value {C : Type*} [Category* C] [Limits.HasZeroMorphisms C]
    {e : StableHomotopy (isStableCategory_qcoh Y) ⥤ C}
    {Z : StableHomotopy (isStableCategory_qcoh Y)} {j : J} {y : Y.points _⦋0⦌}
    (hy : y = x.app (op ⦋0⦌) (nerveEquiv.symm j))
    {Q : StableHomotopy (isStableCategory_qcoh (pointSlice Y y)) ⥤
      StableHomotopy (isStableCategory_qcoh Y)}
    (adjQ : StableHomotopy.map _ _ (underlyingPullback (pointSlice.toBase Y y)) ⊣ Q)
    (hQ : IsBijectiveUpToTorsion e Z Q (hoObj (structureSheaf (pointSlice Y y))))
    {G : StableHomotopy (isStableCategory_moduleCategory (resolvedObj k (D.obj j))) ⥤
      StableHomotopy (isStableCategory_qcoh Y)} (adj : h.value j ⊣ G) :
    IsBijectiveUpToTorsion e Z G (freeModule (resolvedObj k (D.obj j))) := by
  obtain ⟨V, _, hV, hV'⟩ := h.exists_pointSlice_functor hy
  obtain ⟨a⟩ := hV' adj
  rw [← hV]
  refine hQ.of_iso ((adjQ.rightAdjointUniq a).app _) fun f hf => ⟨V.map f, fun h₁ => hf ?_,
    (adjQ.rightAdjointUniq a).hom.naturality f⟩
  exact V.map_injective (h₁.trans (V.map_zero _ _).symm)

variable {i j : J} (m : i ⟶ j)
  {G : StableHomotopy (isStableCategory_moduleCategory (resolvedObj k (D.obj i))) ⥤
    StableHomotopy (isStableCategory_qcoh Y)} (adj : h.value i ⊣ G)

include m adj

/-- Direct images from the target are those of restricted modules. -/
theorem exists_adjunction : ∃ (H : _ ⥤ _) (_ : extendScalars (R := resolvedObj k (D.obj i))
    (S := resolvedObj k (D.obj j)) (resolutionMap ((degreeZeroAlgebras k).map (D.map m))) ⊣ H),
      Nonempty (h.value j ⊣ H ⋙ G) := by
  have := isLeftAdjoint_extendScalars (R := resolvedObj k (D.obj i))
    (S := resolvedObj k (D.obj j)) (resolutionMap ((degreeZeroAlgebras k).map (D.map m)))
  let a := Adjunction.ofIsLeftAdjoint (extendScalars (R := resolvedObj k (D.obj i))
    (S := resolvedObj k (D.obj j)) (resolutionMap ((degreeZeroAlgebras k).map (D.map m))))
  obtain ⟨e⟩ := h.nonempty_pointValue_iso m
  exact ⟨_, a, ⟨(adj.comp a).ofNatIsoLeft e.symm⟩⟩

/-- **Direct images from the target of an arrow** are direct images from its source. -/
theorem pointImages_le : pointImages Y (x.app (op ⦋0⦌) (nerveEquiv.symm j)) ≤
    pointImages Y (x.app (op ⦋0⦌) (nerveEquiv.symm i)) := by
  intro N hN
  obtain ⟨G', adj', M, ⟨a⟩⟩ := (h.pointImages_iff j).1 hN
  obtain ⟨H, _, ⟨b⟩⟩ := h.exists_adjunction m adj
  exact (h.pointImages_iff i).2 ⟨G, adj, H.obj M, ⟨a ≪≫ (adj'.rightAdjointUniq b).app M⟩⟩

/-- **Modules over the target of a surjective arrow** have direct images from the target. -/
theorem pointImages_of_ker (hm : Function.Surjective (D.map m).hom) (V : ModuleCat.{u} (D.obj i))
    (hV : ∀ a, (D.map m).hom a = 0 → ∀ v : V, a • v = 0) :
    pointImages Y (x.app (op ⦋0⦌) (nerveEquiv.symm j)) (G.obj ((ordinaryModules _).obj V)) := by
  let φ : D.obj i →+* D.obj j := (D.map m).hom.toRingHom
  have hφ : Module.IsTorsionBySet (D.obj i) V (RingHom.ker φ : Set (D.obj i)) :=
    fun v a => hV a a.2 v
  let := hφ.module
  let e : D.obj j ≃+* D.obj i ⧸ RingHom.ker φ := (RingHom.quotientKerEquivOfSurjective hm).symm
  have he (a : D.obj i) : e (φ a) = Ideal.Quotient.mk _ a := e.symm.injective
    ((e.symm_apply_apply _).trans (RingHom.quotientKerEquivOfSurjective_apply_mk hm a).symm)
  let W := (ModuleCat.restrictScalars e.toRingHom).obj (ModuleCat.of (D.obj i ⧸ RingHom.ker φ) V)
  let f : (ModuleCat.restrictScalars φ).obj W ≃ₗ[D.obj i] V :=
    { AddEquiv.refl V with
      map_smul' := fun a v => (congrArg (· • (show V from v)) (he a)).trans
        (Module.IsTorsionBySet.mk_smul hφ a (show V from v)) }
  obtain ⟨H, adjH, ⟨b⟩⟩ := h.exists_adjunction m adj
  obtain ⟨c⟩ := nonempty_restrict_ordinaryModules (D.map m) adjH
  exact (h.pointImages_iff j).2 ⟨H ⋙ G, b, (ordinaryModules _).obj W,
    ⟨G.mapIso ((ordinaryModules _).mapIso f.toModuleIso.symm ≪≫ (c.app W).symm)⟩⟩

/-- The direct image of the structure sheaf from the target of a surjective arrow. -/
theorem nonempty_image_freeModule_iso (hm : Function.Surjective (D.map m).hom)
    {G' : StableHomotopy (isStableCategory_moduleCategory (resolvedObj k (D.obj j))) ⥤
      StableHomotopy (isStableCategory_qcoh Y)} (adj' : h.value j ⊣ G') :
    Nonempty (G'.obj (freeModule _) ≅ G.obj ((ordinaryModules _).obj
      (ModuleCat.of _ (D.obj i ⧸ RingHom.ker (D.map m).hom)))) := by
  obtain ⟨H, adjH, ⟨a⟩⟩ := h.exists_adjunction m adj
  obtain ⟨b⟩ := nonempty_freeModule_iso (D.obj j)
  obtain ⟨c⟩ := nonempty_restrict_ordinaryModules (D.map m) adjH
  have c : H.obj ((ordinaryModules _).obj (ModuleCat.of _ (D.obj j))) ≅ (ordinaryModules _).obj
    ((ModuleCat.restrictScalars (D.map m).hom.toRingHom).obj (ModuleCat.of _ (D.obj j))) := c.app _
  let L := LinearMap.toSpanSingleton (D.obj i) ((ModuleCat.restrictScalars
    (D.map m).hom.toRingHom).obj (ModuleCat.of _ (D.obj j))) (1 : D.obj j)
  have hL (r : D.obj i) : L r = (D.map m).hom r := mul_one ((D.map m).hom r)
  let q := (Submodule.quotEquivOfEq (RingHom.ker (D.map m).hom) (LinearMap.ker L)
    (Submodule.ext fun r => by rw [LinearMap.mem_ker, hL]; rfl)).trans
      (L.quotKerEquivOfSurjective fun x => (hm x).imp fun r hr => (hL r).trans hr)
  exact ⟨(adj'.rightAdjointUniq a).app _ ≪≫
    G.mapIso (H.mapIso b ≪≫ c ≪≫ (ordinaryModules _).mapIso q.symm.toModuleIso)⟩

end SatakeTheory.IsResolvedLift
