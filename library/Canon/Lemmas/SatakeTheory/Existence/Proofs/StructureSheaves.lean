import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.TrivialSheaf
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.SheafTensor
import Canon.Lemmas.SatakeTheory.Existence.UnitTensor
import Canon.Lemmas.SatakeTheory.Existence.VertexObjects
import Canon.Lemmas.SatakeTheory.Unique.Proofs.RepresentationClass

/-!
# Structure sheaves on spaces over the operations

The structure sheaf on the points over a tuple has the algebra of each point as its module.  At each
position it is the unit of quasi-coherent sheaves, so tensor products with it change nothing.

## Main definitions and results

* `SatakeTheory.IsStructureSheaf`: a sheaf over a tuple is the structure sheaf.
* `SatakeTheory.IsStructureSheaf.exists_iso_sheafTensor`: tensor products with structure sheaves.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat InfinityCat.MarkedPair LanglandsSpectral LanglandsTheory
  LanglandsStatement
open LanglandsTheory.Sections (toParts positionBase)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k]

section Positions

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W L : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}

/-- A sheaf on the points over a tuple *is the structure sheaf* if its modules are the algebras. -/
def IsStructureSheaf (x : (operationSheaves ω a) _⦋0⦌) : Prop :=
  AreNaturallyEquivalentOver (moduleFamilyProj k) x.2.1
    (partPoints.base (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) x.1 ≫
      UnitPower.section_ k)

/-- **Structure sheaves pull back to structure sheaves.** -/
theorem IsStructureSheaf.pullback {x : (operationSheaves ω a) _⦋0⦌} (hx : IsStructureSheaf x)
    {M : SSet.{u + 1}} {ω' : M ⟶ nerve (Operation π)} {a' : M ⟶ animatedAlgebras k}
    {g : Limits.pullback a' (toAnimated k) ⟶ Limits.pullback a (toAnimated k)}
    (hω : g ≫ pullback.fst a (toAnimated k) ≫ ω = pullback.fst a' (toAnimated k) ≫ ω')
    (ha : g ≫ pullback.snd a (toAnimated k) = pullback.snd a' (toAnimated k)) :
    IsStructureSheaf ((correspondenceFamily.pullback (moduleFamilyProj k) g hω ha).app _ x) := by
  have h := CatTransfer.areNaturallyEquivalentOver_comp_left (partPoints.map g hω x.1) hx
  rw [← Category.assoc, partPoints.map_base g hω ha] at h
  exact h

variable [CharZero k] (hW : SSet.leftFibrations (lift ω a)) {σ₀ : ComposableArrows O 0}

/-- **Families of sheaves over a tuple are equivalent** when they are at each position. -/
theorem areNaturallyEquivalent_of_positionSheaf {s t : L ⟶ sheavesOver ω a σ₀}
    (h : ∀ r, AreNaturallyEquivalent (s ≫ positionSheaf hW σ₀ r) (t ≫ positionSheaf hW σ₀ r)) :
    AreNaturallyEquivalent s t := by
  obtain ⟨G, hG⟩ := exists_hom_positionSheaf hW (σ₀ := σ₀) fun r =>
    Pi.π (fun r => (Prestack.QCoh (positionPrestack hW σ₀ r) : SSet.{u + 1})) r
  have key (s : L ⟶ sheavesOver ω a σ₀) :
      Pi.lift (fun r => s ≫ positionSheaf hW σ₀ r) ≫ G = s :=
    positionSheaf_hom_ext hW fun r => by rw [Category.assoc, hG, Pi.lift_π]
  have := (AreNaturallyEquivalent.pi_lift h).comp_right G
  rwa [key, key] at this

/-- The modules of the sheaf at a position. -/
theorem toPositionPrestack_sectionMap (s : (sheavesOver ω a σ₀) _⦋0⦌)
    (r : Fin (π.obj (σ₀.obj 0)).card) :
    toPositionPrestack hW r ≫ Prestack.sectionMap _ ((positionSheaf hW σ₀ r).app _ s) =
      toParts _ σ₀ r ≫ LanglandsTheory.sectionValue s := by
  have e := congrArg LanglandsTheory.sectionValue (ConcreteCategory.congr_hom
    (NatTrans.congr_app (positionSheaf_ofPositionSheaf hW r) (op ⦋0⦌)) s)
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, valueAt, sectionValue_restriction] at e
  rw [Prestack.sectionMap_eq_qcohFamily]
  exact (sectionValue_positionSections (toPositionPrestack hW r) (toPositionPrestack_base hW r)
    _).symm.trans e

/-- **The structure sheaf is the unit** at each position. -/
theorem IsStructureSheaf.isUnitVertex {s : (sheavesOver ω a σ₀) _⦋0⦌}
    (hs : IsStructureSheaf ((toFamily _ _ (moduleFamilyProj k) σ₀).app _ s))
    (r : Fin (π.obj (σ₀.obj 0)).card) :
    IsUnitVertex (Prestack.qcohProj (positionPrestack hW σ₀ r))
      ((positionSheaf hW σ₀ r).app _ s).1 := by
  have := quasicategory_dgAlgebra k
  have hO : toParts (pullback.fst a (toAnimated k) ≫ ω) σ₀ r ≫
      vertexBase (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) σ₀ ≫
        UnitPower.section_ k = toPositionPrestack hW r ≫
          Prestack.sectionMap _ (Prestack.structureSheaf _) := by
    have e : Prestack.sectionMap (positionPrestack hW σ₀ r) (Prestack.structureSheaf _) =
        Prestack.dgPoints.algebra _ ≫ unitSection k :=
      (InfinityCat.homVertexEquiv _ _).symm_apply_apply _
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ UnitPower.section_ k)
      (comp_lift_eq_positionBase (toPositionPrestack hW r)
        (toPositionPrestack_base hW r)).symm).trans ?_)
    rw [e, ← pt_one_section_eq_unitSection, Category.assoc,
      ← Category.assoc (Prestack.dgPoints.algebra _), comp_lift, Category.comp_id, SSet.comp_const]
  have e := (congrArg₂ (AreNaturallyEquivalentOver (moduleFamilyProj k))
    ((congrArg (toParts _ σ₀ r ≫ ·) (toFibre_app_vertex s)).trans
      (toPositionPrestack_sectionMap hW s r).symm) hO).mp
        (CatTransfer.areNaturallyEquivalentOver_comp_left (toParts _ σ₀ r) hs)
  replace e := CatTransfer.areNaturallyEquivalentOver_comp_left (inv (toPositionPrestack hW r)) e
  rw [IsIso.inv_hom_id_assoc, IsIso.inv_hom_id_assoc] at e
  obtain ⟨i⟩ := Prestack.sheafClass_eq_iff.1 (sheafClass_eq_of_sectionMap e)
  have hY := Prestack.isSymmetricMonoidal_qcoh (positionPrestack hW σ₀ r)
  obtain ⟨f, hf⟩ := Operators.exists_isInvertibleEdge_of_iso (C := ⟨_, _, hY⟩) i
  exact IsUnitVertex.of_isInvertibleEdge hY.isCoCartesianFibration.1
    (Prestack.isUnitVertex_structureSheaf _) hf

end Positions

section Tensor

variable [CharZero k] {W : SSet.{u + 1}} {ω : W ⟶ nerve FactorisationOperation.{u + 1}}
  {a : W ⟶ animatedAlgebras k}

/-- **Tensor products with the structure sheaf change nothing.** -/
theorem IsStructureSheaf.exists_iso_sheafTensor [Quasicategory (sheafFamily ω a)]
    {x : (sheafFamily ω a) _⦋0⦌} (hx : IsStructureSheaf x) (hW : SSet.leftFibrations (lift ω a))
    (τ : PointwiseTensor (moduleFamilyProj k))
    {z : (Limits.pullback (sheafFamily.proj ω a) (sheafFamily.proj ω a)) _⦋0⦌}
    (h₁ : (pullback.fst (sheafFamily.proj ω a) (sheafFamily.proj ω a)).app _ z = x)
    {y : (sheafFamily ω a) _⦋0⦌}
    (h₂ : (pullback.snd (sheafFamily.proj ω a) (sheafFamily.proj ω a)).app _ z = y)
    {c : FactorisationOperad.{u + 1}} (hc : (sheafFamily.proj ω a).app _ y = nerveEquiv.symm c) :
    ∃ e : HomotopyCategory.mk ((sheafTensor ω a τ).app _ z) ≅ HomotopyCategory.mk y,
      (indexFunctor (sheafFamily.proj ω a)).IsHomLift (𝟙 c) e.hom := by
  have := quasicategory_dgAlgebra k
  have hx₁ : (sheafFamily.proj ω a).app _ x = nerveEquiv.symm c := by
    rw [← hc, ← h₁, ← h₂]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := sheafFamily.proj ω a) (g := sheafFamily.proj ω a)) (op ⦋0⦌)) z
  obtain ⟨s, hs⟩ := exists_toFamily_eq (p := moduleFamilyProj k) hx₁
  obtain ⟨t, ht⟩ := exists_toFamily_eq (p := moduleFamilyProj k) hc
  obtain ⟨u, hu₁, hu₂⟩ := exists_sheafTensor hW τ (SSet.const s : Δ[0] ⟶ _) (SSet.const t)
  have hut : AreNaturallyEquivalent u (SSet.const t) :=
    areNaturallyEquivalent_of_positionSheaf hW fun r => by
      obtain ⟨x, pr, v, h⟩ := hu₂ r
      exact IsPointwiseTensorOf.areNaturallyEquivalent_of_unit_left h
        (Prestack.isSymmetricMonoidal_qcoh _) (IsStructureSheaf.isUnitVertex hW (hs ▸ hx) r)
        (by rw [Matrix.cons_val_zero, SSet.const_comp]; exact areNaturallyEquivalent_refl _)
  have hz : (SSet.const s : Δ[0] ⟶ _) ≫ toFamily _ _ (moduleFamilyProj k) _ =
      SSet.const z ≫ pullback.fst (sheafFamily.proj ω a) (sheafFamily.proj ω a) := by
    rw [SSet.const_comp, SSet.const_comp, h₁]
    exact congrArg SSet.const hs
  have hz' : (SSet.const t : Δ[0] ⟶ _) ≫ toFamily _ _ (moduleFamilyProj k) _ =
      SSet.const z ≫ pullback.snd (sheafFamily.proj ω a) (sheafFamily.proj ω a) := by
    rw [SSet.const_comp, SSet.const_comp, h₂]
    exact congrArg SSet.const ht
  have e : pullback.lift _ _ ((congrArg (· ≫ sheafFamily.proj ω a) hz).trans
      ((congrArg (SSet.const z ≫ ·) pullback.condition).trans
        (congrArg (· ≫ sheafFamily.proj ω a) hz').symm)) = SSet.const z :=
    pullback.hom_ext ((pullback.lift_fst _ _ _).trans hz) ((pullback.lift_snd _ _ _).trans hz')
  refine exists_iso_of_areNaturallyEquivalent (p := sheafFamily.proj ω a)
    (F := toFamily _ _ (moduleFamilyProj k) _) (toFamily_proj _ _ _ _) hut
    (stdSimplex.obj₀Equiv.symm 0) ?_ ((congrArg _ (InitialVertex.const_app_zero _ _)).trans ht)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app ((hu₁ _).symm.trans
    (congrArg (· ≫ sheafTensor ω a τ) e)) (op ⦋0⦌)) _).trans
      (congrArg ((sheafTensor ω a τ).app _) (InitialVertex.const_app_zero _ _))

end Tensor

end SatakeTheory

end
