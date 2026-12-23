import Canon.Lemmas.LanglandsStatement.RankOne.JacobianTransport.JacobianTorsor
import Canon.Lemmas.MainEquivalence.Push.TypeDegree

/-!
# Torsors of diagonalisable groups and their lines

A character of a diagonalisable group sends a torsor to a line.  On a complete variety the torsor
has a section as soon as all these lines are trivial: a trivial line is an invertible function on
the total space, such functions are determined by the character up to a constant, and so they are
multiplicative in the character once they have the value one at a point.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_section_of_equivariant`: equivariant maps to the group.
* `MainEquivalence.exists_comp_characterMap_eq`: points of a diagonalisable group.
* `MainEquivalence.exists_section_of_lineClassAlong_eq_one`: torsors with trivial lines.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LanglandsStatement
open LanglandsTheory.BunPicard AlgebraicGeometry.SchemeTorsor
open AlgebraicGeometry.MultiplicativePoint
open SatakeTheory.Tori (lineClassAlong)
open scoped MonObj

/-- A torsor with an equivariant map to its group has a section. -/
theorem AlgebraicGeometry.SchemeTorsor.exists_section_of_equivariant {B : Scheme.{u}} {G Y : Over B}
    [GrpObj G] (P : SchemeTorsor G Y) {v : P.tot ⟶ G}
    (hv : P.act ≫ v = (fst _ _ ≫ v) * snd _ _) : ∃ s : Y ⟶ P.tot, s ≫ P.proj = 𝟙 Y := by
  obtain ⟨s, hs, -⟩ := P.existsUnique_desc (lift (𝟙 _) v⁻¹ ≫ P.act) (by
    have h := P.action.act_mul (fst P.tot G) (snd P.tot G) (P.act ≫ v⁻¹)
    rw [lift_fst_snd, Category.id_comp] at h
    rw [comp_lift_assoc, comp_lift_assoc, Category.comp_id, Category.comp_id, ← h,
      GrpObj.comp_inv, hv, mul_inv_rev, mul_inv_cancel_left, GrpObj.comp_inv])
  refine ⟨s, P.cancel_proj ?_⟩
  rw [reassoc_of% hs, P.act_proj, lift_fst_assoc, Category.id_comp, Category.comp_id]

namespace MainEquivalence

variable {k : Type u} [Field k]

section Points

variable {A : Type u} [AddCommGroup A] {W : Over (Spec (CommRingCat.of k))}

attribute [local instance] SplitTorus.globalAlgebra

/-- The function of the value of a character at a point. -/
theorem coordinate_comp_characterMap
    (v : W ⟶ (Spec (.of (AddMonoidAlgebra k A))).asOver (Spec (CommRingCat.of k))) (a : A) :
    coordinate (v ≫ characterMap k a) =
      (SplitTorus.charactersEquiv A W v (.ofAdd a) : Γ(W.left, ⊤)) := by
  obtain ⟨χ, rfl⟩ := (SplitTorus.charactersEquiv A W).symm.surjective v
  rw [MulEquiv.apply_symm_apply]
  have h : (SplitTorus.charactersEquiv A W).symm χ ≫ characterMap k a =
      ofAlgHom (WithConv.toConv ((SplitTorus.convEquiv k _ χ).ofConv.comp
        (AddMonoidAlgebra.mapDomainBialgHom k (zmultiplesHom A a) :
          AddMonoidAlgebra k ℤ →ₐ[k] AddMonoidAlgebra k A))) :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (algHomEquivSpec_comp _ _).symm)
  rw [h, coordinate_ofAlgHom]
  change (SplitTorus.convEquiv k _ χ).ofConv (AddMonoidAlgebra.mapDomain _ _) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  simp [SplitTorus.convEquiv]

/-- Characters add. -/
theorem characterMap_add (a b : A) :
    characterMap k (a + b) = characterMap k a * characterMap k b := coordinate_injective (by
  rw [coordinate_mul, ← Category.id_comp (characterMap k a), ← Category.id_comp (characterMap k b),
    ← Category.id_comp (characterMap k (a + b)), coordinate_comp_characterMap,
    coordinate_comp_characterMap, coordinate_comp_characterMap, ofAdd_add, map_mul, Units.val_mul])

/-- Points of a diagonalisable group are determined by the values of the characters. -/
theorem eq_of_comp_characterMap
    {v w : W ⟶ (Spec (.of (AddMonoidAlgebra k A))).asOver (Spec (CommRingCat.of k))}
    (h : ∀ a : A, v ≫ characterMap k a = w ≫ characterMap k a) : v = w := by
  refine (SplitTorus.charactersEquiv A W).injective (MonoidHom.ext fun a => Units.ext ?_)
  rw [← ofAdd_toAdd a, ← coordinate_comp_characterMap, ← coordinate_comp_characterMap, h]

/-- **Invertible functions that are multiplicative in the character** are the values of the
characters at a point of a diagonalisable group. -/
theorem exists_comp_characterMap_eq (u : Multiplicative A →* (W ⟶ lineUnits k)) :
    ∃ v : W ⟶ (Spec (.of (AddMonoidAlgebra k A))).asOver (Spec (CommRingCat.of k)),
      ∀ a, v ≫ characterMap k a = u (.ofAdd a) := by
  let c : Multiplicative A →* Γ(W.left, ⊤) :=
    { toFun a := coordinate (u a)
      map_one' := by rw [map_one, coordinate_one]
      map_mul' a b := by rw [map_mul, coordinate_mul] }
  refine ⟨(SplitTorus.charactersEquiv A W).symm c.toHomUnits, fun a => coordinate_injective ?_⟩
  rw [coordinate_comp_characterMap, MulEquiv.apply_symm_apply]
  rfl

end Points

/-- A torsor whose line along a character is trivial has an invertible function on which the group
acts by the character. -/
theorem exists_equivariant_of_lineClassAlong_eq_one {G Y : Over (Spec (CommRingCat.of k))}
    [GrpObj G] (χ : G ⟶ lineUnits k) [IsMonHom χ] {E : SchemeTorsor G Y}
    (h : lineClassAlong χ E = 1) :
    ∃ u : E.tot ⟶ lineUnits k, E.act ≫ u = (fst _ _ ≫ u) * (snd _ _ ≫ χ) := by
  obtain ⟨p, hp⟩ := (inducedAlong χ E).exists_point_of_pullback_eq_one (𝟙 Y)
    ((Scheme.LineClass.pullback_id _).trans h)
  obtain ⟨u, hu, -⟩ := (inducedAlong χ E).existsUnique_translation (E.proj ≫ p)
    (toInducedAlong χ E) (by rw [Category.assoc, hp, Category.comp_id, toInducedAlong_proj])
  refine ⟨u, ((inducedAlong χ E).existsUnique_translation (E.act ≫ E.proj ≫ p)
    (E.act ≫ toInducedAlong χ E) ?_).unique ?_ ?_⟩
  · rw [Category.assoc, Category.assoc, Category.assoc, hp, Category.comp_id, toInducedAlong_proj]
  · rw [← comp_lift_assoc, hu]
  · have e := (inducedAlong χ E).action.act_mul (fst E.tot G ≫ E.proj ≫ p) (fst _ _ ≫ u)
      (snd _ _ ≫ χ)
    rw [reassoc_of% E.act_proj, act_toInducedAlong, ← hu, comp_lift_assoc]
    exact e

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [UniversallyClosed X.hom]
  [LocallyOfFiniteType X.hom] [IsIntegral X.left]

/-- **Invertible functions on a complete variety are constant.** -/
theorem exists_eq_toUnit_comp (f : X ⟶ lineUnits k) : ∃ c, f = toUnit X ≫ c := by
  obtain ⟨t, ht⟩ := (bijective_appTop_of_universallyClosed X.hom).2 (coordinate f)
  obtain ⟨t', ht'⟩ := (bijective_appTop_of_universallyClosed X.hom).2 (coordinate f⁻¹)
  have h : t * t' = 1 := (bijective_appTop_of_universallyClosed X.hom).1 (by
    rw [map_mul, map_one, ht, ht', ← coordinate_mul, mul_inv_cancel, coordinate_one])
  obtain ⟨c, hc⟩ := exists_coordinate_eq (Z := 𝟙_ (Over (Spec (CommRingCat.of k))))
    ⟨t, t', h, (mul_comm _ _).trans h⟩
  refine ⟨c, coordinate_injective (ht.symm.trans ?_)⟩
  rw [coordinate_comp, hc]
  congr 3

/-- **A torsor of a diagonalisable group whose lines are all trivial has a section**, on a complete
variety. -/
theorem exists_section_of_lineClassAlong_eq_one {A : Type u} [AddCommGroup A]
    (E : SchemeTorsor ((Spec (.of (AddMonoidAlgebra k A))).asOver (Spec (CommRingCat.of k))) X)
    (h : ∀ a : A, lineClassAlong (characterMap k a) E = 1) :
    ∃ s : X ⟶ E.tot, s ≫ E.proj = 𝟙 X := by
  have := E.surjective
  have := E.locallyOfFinitePresentation
  have : LocallyOfFiniteType E.tot.hom := Over.w E.proj ▸ inferInstance
  obtain ⟨z, -⟩ := E.proj.left.surjective (Classical.arbitrary X.left)
  have : Nonempty E.tot.left := ⟨z⟩
  have : JacobsonSpace E.tot.left := LocallyOfFiniteType.jacobsonSpace E.tot.hom
  obtain ⟨x, hx⟩ : (closedPoints E.tot.left).Nonempty := by
    by_contra! h₀
    have h₁ := closure_closedPoints (X := E.tot.left)
    rw [h₀, closure_empty] at h₁
    exact Set.empty_ne_univ h₁
  let y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ E.tot :=
    Over.homMk (pointOfClosedPoint E.tot.hom x hx) (pointOfClosedPoint_comp _ _ _)
  -- invariant functions are constant
  have key (w : E.tot ⟶ lineUnits k) (hw : E.act ≫ w = fst _ _ ≫ w) (hy : y ≫ w = 1) : w = 1 := by
    obtain ⟨w, rfl, -⟩ := E.existsUnique_desc w hw
    obtain ⟨c, rfl⟩ := exists_eq_toUnit_comp w
    rw [← Category.assoc, ← Category.assoc, toUnit_unique ((y ≫ E.proj) ≫ toUnit X) (𝟙 _),
      Category.id_comp] at hy
    rw [hy, MonObj.comp_one, MonObj.comp_one]
  have hu (a : A) : ∃ u : E.tot ⟶ lineUnits k,
      E.act ≫ u = (fst _ _ ≫ u) * (snd _ _ ≫ characterMap k a) ∧ y ≫ u = 1 := by
    obtain ⟨u, hu⟩ := exists_equivariant_of_lineClassAlong_eq_one (characterMap k a) (h a)
    refine ⟨u * (toUnit _ ≫ y ≫ u)⁻¹, ?_, ?_⟩
    · rw [MonObj.comp_mul, MonObj.comp_mul, hu, GrpObj.comp_inv, GrpObj.comp_inv, mul_right_comm,
        ← Category.assoc, ← Category.assoc (fst _ _), toUnit_unique (E.act ≫ _) (fst _ _ ≫ _)]
    · rw [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, toUnit_unique (y ≫ _) (𝟙 _),
        Category.id_comp, mul_inv_cancel]
  choose u hu hy using hu
  let U : Multiplicative A →* (E.tot ⟶ lineUnits k) := MonoidHom.mk' (fun a => u a.toAdd) (by
    intro a b
    refine mul_inv_eq_one.1 (key _ ?_ ?_)
    · rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, GrpObj.comp_inv, MonObj.comp_mul,
        MonObj.comp_mul, hu, hu, hu, toAdd_mul, characterMap_add, MonObj.comp_mul, mul_mul_mul_comm,
        ← div_eq_mul_inv, ← div_eq_mul_inv, mul_div_mul_right_eq_div]
    · rw [MonObj.comp_mul, GrpObj.comp_inv, MonObj.comp_mul, hy, hy, hy, mul_one, inv_one, mul_one])
  obtain ⟨v, hv⟩ := exists_comp_characterMap_eq U
  refine E.exists_section_of_equivariant (eq_of_comp_characterMap fun a => ?_) (v := v)
  rw [Category.assoc, hv, MonObj.mul_comp, Category.assoc, hv]
  exact hu a

end MainEquivalence

end
