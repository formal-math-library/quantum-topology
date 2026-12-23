/-
The labels of Turaev's modular functor are the simple objects.
-/
import Canon.DefectTQFT.Proofs.RT.Uniqueness.Theory
import Canon.Lemmas.Bordism.SphereTorus.Glueing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.TuraevColours
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.TuraevExistence

/-!
# When Turaev's construction applies

A modular functor of Turaev's construction counts its labels by the space of the torus, which
depends on the category alone.  So the colours of its labels, which are simple and pairwise not
isomorphic, are all the simple objects.  Conversely a modular category has such a functor for every
list of its simple objects.

## Main results

* `FarTopology.ConformalBlocks.IsTuraevModularFunctor.existsUnique_colour`: the simple objects.
* `FarTopology.ConformalBlocks.exists_isTuraevModularFunctor_iff`: existence.
-/

open BordismB BordismB.MarkedSurface CategoryTheory DGGPR MonoidalCategory
open scoped Manifold DirectSum

noncomputable section

namespace FarTopology.ConformalBlocks

section Torus

variable {Λ : Type} [ModularFunctor.LabelSet Λ] [Finite Λ] (V : BordismB.ModularFunctor Λ)

/-- **A torus has as many dimensions as there are labels**, being the glueing of a sphere at its two
marked points. -/
theorem finrank_obj_markedTorus
    (r : Manifold.FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2)))
    (l : (SphereTorus.markedTorusWith ∅ r).points → Λ) :
    Module.finrank ℂ (V.obj (Labeled.mk (SphereTorus.markedTorusWith ∅ r) l)) = Nat.card Λ := by
  let r₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    Module.RaySpace (EuclideanSpace ℝ (Fin 2)) := fun _ => planeRay 0
  let G := SphereTorus.torusGlueing 0 ∅ r₀ ∅ r rfl (fun y => by simp)
    (fun y hy => absurd hy (by simp))
  have hall : ∀ z : (SphereTorus.markedPoleSphere 0 ∅ r₀).points,
      z = SphereTorus.northPoint 0 ∅ r₀ ∨ z = SphereTorus.southPoint 0 ∅ r₀ := fun z =>
    ((SphereTorus.mem_points_markedPoleSphere 0 ∅ r₀).1 z.2).elim
      (fun hz => (SphereTorus.mem_poles.1 hz).imp Subtype.ext Subtype.ext)
      fun hz => absurd hz (Finset.notMem_empty _)
  have h1 : ∀ a : Λ, Module.finrank ℂ
      (V.obj (Labeled.mk (SphereTorus.markedPoleSphere 0 ∅ r₀) (G.label l a))) = 1 := fun a =>
    (V.finrank_sphere_two _ _ (G.label l a) _ _
      (fun h => SphereTorus.north_ne_south (congrArg Subtype.val h)) hall).1
        (by rw [G.label_left, G.label_right, ModularFunctor.LabelSet.dual_dual])
  cases nonempty_fintype Λ
  rw [(V.glueIso G l).finrank_eq, Module.finrank_directSum, Finset.sum_congr rfl fun a _ => h1 a]
  simp [Nat.card_eq_fintype_card]

end Torus

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] [Linear ℂ C] {Λ : Type} [ModularFunctor.LabelSet Λ]
  [Finite Λ] {θ : 𝟭 C ≅ 𝟭 C} {D : ℂ} {col : Λ → C} {V : BordismB.ModularFunctor Λ}

/-- The colours are simple objects. -/
theorem IsTuraevModularFunctor.simple_colour (hV : IsTuraevModularFunctor θ D col V) (a : Λ) :
    Simple (col a) := by
  have := hV.isModular_and_sq_eq.1.1.1
  exact (isSimpleObject_iff_simple_of_isSemisimple ℂ (col a)).1 (hV.isSimpleObject_colour a)

/-- The functors of Turaev's construction for one category have equally many labels. -/
theorem IsTuraevModularFunctor.card_eq {Λ' : Type} [ModularFunctor.LabelSet Λ'] [Finite Λ']
    {col' : Λ' → C} {W : BordismB.ModularFunctor Λ'} (hV : IsTuraevModularFunctor θ D col V)
    (hW : IsTuraevModularFunctor θ D col' W) : Nat.card Λ = Nat.card Λ' := by
  obtain ⟨hθ, hD⟩ := hV.isModular_and_sq_eq
  obtain ⟨obj, map, m, η, hZ, δ, e, -⟩ := hV
  obtain ⟨obj', map', m', η', hZ', δ', e', -⟩ := hW
  obtain ⟨rigid⟩ := hθ.1.1.rigid
  obtain ⟨_, rfl⟩ := hθ.1.1.abelian
  have := hθ.1.1.monoidalPreadditiveB
  have : MonoidalLinear ℂ C := hθ.1.1.monoidalLinear
  let : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  obtain ⟨Φ, -⟩ := DefectTQFT.RT.exists_monoidalIso hθ hD ⟨obj, map, m, η, hZ⟩
    ⟨obj', map', m', η', hZ'⟩
  let T := SphereTorus.markedTorusWith ∅ fun _ => planeRay 0
  have hT : IsEmpty T.points := ⟨fun p => absurd p.2 (Finset.notMem_empty _)⟩
  have h' : decorationOf δ col (Labeled.mk T isEmptyElim) =
      decorationOf δ' col' (Labeled.mk T isEmptyElim) := by
    simp only [decorationOf, SurfaceDecoration.decorate]
    congr 1
    exact (Set.image_eq_empty.2 (Set.univ_eq_empty_iff.2 hT)).trans
      (Set.image_eq_empty.2 (Set.univ_eq_empty_iff.2 hT)).symm
  rw [← finrank_obj_markedTorus V (fun _ => planeRay 0) isEmptyElim,
    ← finrank_obj_markedTorus W (fun _ => planeRay 0) isEmptyElim]
  exact ((e _).trans ((Φ _).toLinearEquiv.trans
    ((eqToIso (congrArg obj' h')).toLinearEquiv.trans (e' _).symm))).finrank_eq

/-- **The simple objects are numbered by the labels** of a functor of Turaev's construction. -/
theorem IsTuraevModularFunctor.existsUnique_colour (hV : IsTuraevModularFunctor θ D col V) (X : C)
    [Simple X] : ∃! a, Nonempty (X ≅ col a) := by
  classical
  have hs : ∀ a, Simple (col a) := hV.simple_colour
  obtain ⟨hθ, hD⟩ := hV.isModular_and_sq_eq
  have := hθ.1.1
  have := TensorCat.IsFusion.simple_unit ℂ C
  obtain ⟨_, -⟩ := hθ.2
  let σ : Fin (Nat.card (TensorCat.SimpleClass C)) ≃ TensorCat.SimpleClass C :=
    (Finite.equivFin _).symm
  let _ : ModularFunctor.LabelSet (Fin (Nat.card (TensorCat.SimpleClass C))) :=
    { dual := fun i => σ.symm (TensorCat.SimpleClass.dual ℂ (σ i))
      dual_dual := fun i => by simp [TensorCat.SimpleClass.dual_dual]
      one := σ.symm (TensorCat.SimpleClass.unit ℂ C)
      dual_one := by simp [TensorCat.SimpleClass.dual_unit] }
  obtain ⟨W, hW⟩ := exists_isTuraevModularFunctor_of_isModular (σ := σ) (col := fun i => (σ i).out)
    hθ hD (fun _ => ⟨Iso.refl _⟩)
    ((σ.apply_symm_apply (TensorCat.SimpleClass.unit ℂ C)).symm ▸
      TensorCat.SimpleClass.nonempty_out_mk_iso (𝟙_ C)) fun i => by
        obtain ⟨p⟩ := TensorCat.SimpleClass.nonempty_exactPairing_out_dual ℂ
          (TensorCat.SimpleClass.dual ℂ (σ i))
        rw [TensorCat.SimpleClass.dual_dual] at p
        exact (σ.apply_symm_apply (TensorCat.SimpleClass.dual ℂ (σ i))).symm ▸
          ⟨rightDualIso p inferInstance⟩
  have hf : Function.Bijective fun a => TensorCat.SimpleClass.mk (col a) := by
    refine Function.Injective.bijective_of_nat_card_le (fun a b h => ?_) ?_
    · obtain ⟨i⟩ := (TensorCat.SimpleClass.mk_eq_mk_iff _ _).1 h
      by_contra hab
      have h1 := (Linear.homCongr ℂ (Iso.refl (col a)) i).finrank_eq
      rw [hV.finrank_hom_colour, hV.finrank_hom_colour, if_pos rfl, if_neg hab] at h1
      exact one_ne_zero h1
    · rw [hV.card_eq hW, Nat.card_fin]
  obtain ⟨a, ha, hu⟩ := hf.existsUnique (TensorCat.SimpleClass.mk X)
  exact ⟨a, ((TensorCat.SimpleClass.mk_eq_mk_iff _ _).1 ha).map Iso.symm, fun b hb =>
    hu b ((TensorCat.SimpleClass.mk_eq_mk_iff _ _).2 (hb.map Iso.symm))⟩

open Classical in
/-- The invariants of the colour of a label. -/
theorem IsTuraevModularFunctor.finrank_unit_hom_colour (hV : IsTuraevModularFunctor θ D col V)
    (a : Λ) :
    Module.finrank ℂ (𝟙_ C ⟶ col a) = if a = ModularFunctor.LabelSet.one then 1 else 0 := by
  obtain ⟨hθ, hD⟩ := hV.isModular_and_sq_eq
  obtain ⟨obj, map, m, η, hZ, δ, e, -⟩ := hV
  obtain ⟨r⟩ := nonempty_equiv_tensorWord (col := col) hθ hD ⟨obj, map, m, η, hZ⟩ δ
    fun _ : Fin 1 => a
  have hs := V.finrank_sphere_one (standardPoints 1) (standardRay 1) (fun _ => a)
    (standardNumbering 1 0) fun z => by
      obtain ⟨i, rfl⟩ := (standardNumbering 1).surjective z
      exact congrArg _ (Subsingleton.elim i 0)
  refine ((Linear.homCongr ℂ (Iso.refl _) (ρ_ (col a)).symm).trans
    (r.symm.trans (e (standardLabeled fun _ : Fin 1 => a)).symm)).finrank_eq.trans ?_
  split_ifs with h
  · exact hs.1 h
  · exact hs.2 h

/-- **When Turaev's construction applies.**  There is a modular functor of the construction exactly
when the category is modular, `D` is a square root of its dimension and the colours of the labels
are the simple objects, each one once, with the unit for the label `0` and dual objects for dual
labels. -/
theorem exists_isTuraevModularFunctor_iff :
    (∃ V : BordismB.ModularFunctor Λ, IsTuraevModularFunctor θ D col V) ↔
      TensorCat.IsModular ℂ θ ∧ D ^ 2 = TensorCat.premodularDim ℂ θ ∧ (∀ a, Simple (col a)) ∧
        (∀ X : C, Simple X → ∃! a, Nonempty (X ≅ col a)) ∧
        Nonempty (col ModularFunctor.LabelSet.one ≅ 𝟙_ C) ∧
        ∀ a, Nonempty (col a ≅ (col (ModularFunctor.LabelSet.dual a))ᘁ) := by
  constructor
  · rintro ⟨V, hV⟩
    obtain ⟨hθ, hD⟩ := hV.isModular_and_sq_eq
    have := hθ.1.1
    have := TensorCat.IsFusion.simple_unit ℂ C
    refine ⟨hθ, hD, hV.simple_colour, fun X _ => hV.existsUnique_colour X, ?_, ?_⟩
    · obtain ⟨a, ⟨i⟩, -⟩ := hV.existsUnique_colour (𝟙_ C)
      have h := hV.finrank_unit_hom_colour a
      rw [← (Linear.homCongr ℂ i.symm (Iso.refl (col a))).finrank_eq, hV.finrank_hom_colour,
        if_pos rfl] at h
      obtain rfl : a = ModularFunctor.LabelSet.one := by
        by_contra h'
        rw [if_neg h'] at h
        exact one_ne_zero h
      exact ⟨i.symm⟩
    · obtain ⟨-, -, -, -, -, -, -, φ, -⟩ := hV
      exact fun a => ⟨φ a⟩
  · rintro ⟨hθ, hD, hs, hu, hone, hdual⟩
    let σ : Λ ≃ TensorCat.SimpleClass C := Equiv.ofBijective
      (fun a => TensorCat.SimpleClass.mk (col a)) ⟨fun a b h => ?_, fun s => ?_⟩
    · exact exists_isTuraevModularFunctor_of_isModular (σ := σ) hθ hD
        (fun a => (TensorCat.SimpleClass.nonempty_out_mk_iso (col a)).map Iso.symm) hone hdual
    · exact (hu (col a) (hs a)).unique ⟨Iso.refl _⟩ ((TensorCat.SimpleClass.mk_eq_mk_iff _ _).1 h)
    · obtain ⟨a, ⟨i⟩, -⟩ := hu s.out inferInstance
      exact ⟨a, ((TensorCat.SimpleClass.mk_eq_mk_iff _ _).2 ⟨i.symm⟩).trans
        (TensorCat.SimpleClass.mk_out s)⟩

end FarTopology.ConformalBlocks

end
