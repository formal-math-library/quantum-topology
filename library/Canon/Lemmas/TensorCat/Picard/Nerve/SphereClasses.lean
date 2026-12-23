/-
The classes of the composites and associativity isomorphisms around one object of a class.
-/
import Canon.CategoryTheory.Monoidal.CategoricalGroup.Sinh
import Canon.Lemmas.CategoricalGroup.Obstruction
import Canon.Lemmas.TensorCat.GradedExtension.PentagonComparison
import Canon.Lemmas.TensorCat.Picard.Nerve.Classes

/-!
# Classes attached to the spheres of the nerve

Let `S` be a closed class of bimodule categories presented by a categorical group `P`.

* `classOf`, `classOf_mul`, `exists_isComposite_iff`: objects up to allowed equivalence are
  `Skeleton P`, composites give the product.
* A composite `L₀` of `E` and `E` in `E` with an associativity isomorphism makes `E` the unit;
  `sphereAut` reads a composite of `E` and `E` in `E` against `L₀` as an automorphism of the
  unit, `sphereAut_mul`, `exists_sphereAut_eq`, `nonempty_assocIso_of_sphereAut_eq_one`.
* `AssocIso.exists_eq_smul`: two associativity isomorphisms with the same composites differ by
  a scalar.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory IsCategoricalGroup

universe w t v₁ u₁

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

namespace BimodClass

open FinBimodCat

/-- Two associativity isomorphisms between the same composites with invertible target differ by
a nonzero scalar. -/
theorem AssocIso.exists_eq_smul [IsAlgClosed k] [Simple (𝟙_ C.carrier)]
    {M₁ M₂ M₃ M₁₂ M₂₃ X : FinBimodCat k C C} {cP : Composite M₁ M₂ M₁₂}
    {cX : Composite M₁₂ M₃ X} {cQ : Composite M₂ M₃ M₂₃} {cY : Composite M₁ M₂₃ X}
    (hX : X.IsInvertible) (e e' : AssocIso cP cX cQ cY) :
    ∃ β : kˣ, ∀ m n x, (e'.iso m n x).hom = (β : k) • (e.iso m n x).hom := by
  obtain ⟨β, hβ⟩ := AssocIso.exists_change_scalar hX e' e _ cP.isInducedIso_refl _
    cX.isInducedIso_refl _ cQ.isInducedIso_refl _ cY.isInducedIso_refl
  refine ⟨β, fun m n x => ?_⟩
  have h : (e'.iso m n x).hom ≫ 𝟙 _ ≫ (cY.functor.functor.obj m).map (𝟙 _) =
      (β : k) • (𝟙 _ ≫ (cX.functor.functor.map (𝟙 ((cP.functor.functor.obj m).obj n))).app x ≫
        (e.iso m n x).hom) := hβ m n x
  simpa using h

variable {S : BimodClass.{w, w, w + 1, t} k C}

/-- The identity is an allowed equivalence. -/
theorem IsEquiv.refl (M : S.Obj) : S.IsEquiv (𝟙 (S.toBimod M)) :=
  ⟨S.isHom_id M, inferInstanceAs (𝟭 (S.toBimod M).carrier).IsEquivalence⟩

namespace GroupPresentation

variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P] [IsCategoricalGroup P]
variable (pres : S.GroupPresentation P)

/-- The class of an object. -/
def classOf (M : S.Obj) : Skeleton P :=
  toSkeleton (pres.exists_obj M).choose

variable {pres}

/-- The class of an object is that of any of its names. -/
theorem classOf_eq {M : S.Obj} {X : P} {F : pres.named X ⟶ S.toBimod M}
    (hF : S.IsEquiv F) : pres.classOf M = toSkeleton X := by
  obtain ⟨G, hG⟩ := (pres.exists_obj M).choose_spec
  obtain ⟨J, hJ, -, -⟩ := S.exists_inverse hF
  obtain ⟨f, -⟩ := pres.map_surjective (G ≫ J) (hG.comp hJ)
  exact _root_.Quotient.sound ⟨@asIso _ _ _ _ f (IsGroupoid.all_isIso f)⟩

/-- Every class is the class of an object. -/
theorem classOf_surjective : Function.Surjective pres.classOf := fun x => by
  obtain ⟨X, rfl⟩ : ∃ X, toSkeleton X = x := _root_.Quotient.exists_rep x
  exact ⟨pres.obj X, classOf_eq (IsEquiv.refl _)⟩

/-- **An allowed composite multiplies the classes.** -/
theorem classOf_mul {M N L : S.Obj}
    {c : Composite (S.toBimod M) (S.toBimod N) (S.toBimod L)} (hc : S.IsComposite c) :
    pres.classOf M * pres.classOf N = pres.classOf L := by
  obtain ⟨X, F, hF⟩ := pres.exists_obj M
  obtain ⟨Y, G, hG⟩ := pres.exists_obj N
  obtain ⟨Z, H, hH⟩ := pres.exists_obj L
  obtain ⟨f, -⟩ := exists_names hc hF hG hH
  rw [classOf_eq hF, classOf_eq hG, classOf_eq hH, ← Skeleton.toSkeleton_tensorObj]
  exact _root_.Quotient.sound ⟨@asIso _ _ _ _ f (IsGroupoid.all_isIso f)⟩

/-- An allowed composite exists when the classes multiply. -/
theorem exists_isComposite_of_classOf {M N L : S.Obj}
    (h : pres.classOf M * pres.classOf N = pres.classOf L) :
    ∃ c : Composite (S.toBimod M) (S.toBimod N) (S.toBimod L), S.IsComposite c := by
  obtain ⟨X, F, hF⟩ := pres.exists_obj M
  obtain ⟨Y, G, hG⟩ := pres.exists_obj N
  obtain ⟨Z, H, hH⟩ := pres.exists_obj L
  rw [classOf_eq hF, classOf_eq hG, classOf_eq hH,
    ← Skeleton.toSkeleton_tensorObj] at h
  obtain ⟨i⟩ := _root_.Quotient.exact h
  obtain ⟨c, hc, -⟩ := exists_composite_names hF hG hH i.hom
  exact ⟨c, hc⟩

variable {E : S.Obj} {L₀ : Composite (S.toBimod E) (S.toBimod E) (S.toBimod E)}

/-- An object with a composite of itself and itself in itself has trivial class. -/
theorem classOf_eq_one (hL : S.IsComposite L₀) : pres.classOf E = 1 := by
  have h := classOf_mul (pres := pres) hL
  exact (isUnit_skeleton (pres.classOf E)).mul_left_cancel (h.trans (mul_one _).symm)

/-- Such an object is named by the unit. -/
theorem exists_unitName (hL : S.IsComposite L₀) :
    ∃ F : pres.named (𝟙_ P) ⟶ S.toBimod E, S.IsEquiv F := by
  obtain ⟨X, G, hG⟩ := pres.exists_obj E
  have h := classOf_eq_one (pres := pres) hL
  rw [classOf_eq hG, Skeleton.one_eq] at h
  obtain ⟨i⟩ := _root_.Quotient.exact h
  exact ⟨pres.map i.inv ≫ G, (pres.map_isEquiv _).comp hG⟩

variable (hL : S.IsComposite L₀)
  {c : Composite (S.toBimod E) (S.toBimod E) (S.toBimod E)} (hc : S.IsComposite c)

variable (pres) in
/-- The name of the unit. -/
def unitName : pres.named (𝟙_ P) ⟶ S.toBimod E :=
  (exists_unitName (pres := pres) hL).choose

theorem isEquiv_unitName : S.IsEquiv (pres.unitName hL) :=
  (exists_unitName (pres := pres) hL).choose_spec

variable (pres) in
/-- The morphism named by a composite of `E` and `E` in `E`. -/
def unitHom : 𝟙_ P ⊗ 𝟙_ P ⟶ 𝟙_ P :=
  (exists_names hc (isEquiv_unitName (pres := pres) hL) (isEquiv_unitName hL)
    (isEquiv_unitName hL)).choose

theorem names_unitHom :
    pres.Names c (pres.unitName hL) (pres.unitName hL) (pres.unitName hL)
      (pres.unitHom hL hc) :=
  (exists_names hc (isEquiv_unitName (pres := pres) hL) (isEquiv_unitName hL)
    (isEquiv_unitName hL)).choose_spec

variable (pres) in
/-- A composite of `E` and `E` in `E`, as an automorphism of the unit. -/
def sphereAut : Aut (𝟙_ P) :=
  (@asIso _ _ _ _ (pres.unitHom hL hL) (IsGroupoid.all_isIso _)).symm ≪≫
    @asIso _ _ _ _ (pres.unitHom hL hc) (IsGroupoid.all_isIso _)

theorem unitHom_eq :
    pres.unitHom hL hc = pres.unitHom hL hL ≫ (pres.sphereAut hL hc).hom := by
  simp [sphereAut]

omit [IsCategoricalGroup P] in
/-- An automorphism of the unit passes through a morphism `𝟙 ⊗ 𝟙 ⟶ 𝟙`. -/
theorem whiskerRight_comp_unit (g : Aut (𝟙_ P)) (e : 𝟙_ P ⊗ 𝟙_ P ⟶ 𝟙_ P) :
    g.hom ▷ 𝟙_ P ≫ e = e ≫ g.hom := by
  conv_lhs => rw [← unitAct_unit g, unitAct_tensor, unitAct_naturality, unitAct_unit]

variable {c₁ c₂ c₄ : Composite (S.toBimod E) (S.toBimod E) (S.toBimod E)}
  (hc₁ : S.IsComposite c₁) (hc₂ : S.IsComposite c₂) (hc₄ : S.IsComposite c₄)

include hL in
/-- **An associativity isomorphism with one base composite multiplies the automorphisms.** -/
theorem sphereAut_mul (a₀ : AssocIso L₀ L₀ L₀ L₀) (a : AssocIso c₁ c₂ L₀ c₄) :
    pres.sphereAut hL hc₁ * pres.sphereAut hL hc₂ = pres.sphereAut hL hc₄ := by
  have hF := isEquiv_unitName (pres := pres) hL
  have h₀ := (nonempty_assocIso_iff hF.2 (names_unitHom (pres := pres) hL hL)
    (names_unitHom hL hL) (names_unitHom hL hL) (names_unitHom hL hL)).1 ⟨a₀⟩
  have h := (nonempty_assocIso_iff hF.2 (names_unitHom (pres := pres) hL hc₁)
    (names_unitHom hL hc₂) (names_unitHom hL hL) (names_unitHom hL hc₄)).1 ⟨a⟩
  rw [unitHom_eq hL hc₁, unitHom_eq hL hc₂, unitHom_eq hL hc₄, comp_whiskerRight,
    Category.assoc, reassoc_of% whiskerRight_comp_unit, reassoc_of% h₀] at h
  simp only [cancel_epi] at h
  refine Iso.ext ?_
  have hcomm := congrArg Iso.hom
    ((commGroupAutUnit (C := P)).mul_comm (pres.sphereAut hL hc₂) (pres.sphereAut hL hc₁))
  exact hcomm.symm.trans (h.symm) 

include hL in
/-- A composite with trivial automorphism has an associativity isomorphism with the base one. -/
theorem nonempty_assocIso_of_sphereAut_eq_one (a₀ : AssocIso L₀ L₀ L₀ L₀)
    (h : pres.sphereAut hL hc = 1) : Nonempty (AssocIso c L₀ L₀ L₀) := by
  have hF := isEquiv_unitName (pres := pres) hL
  have h₀ := (nonempty_assocIso_iff hF.2 (names_unitHom (pres := pres) hL hL)
    (names_unitHom hL hL) (names_unitHom hL hL) (names_unitHom hL hL)).1 ⟨a₀⟩
  refine (nonempty_assocIso_iff hF.2 (names_unitHom (pres := pres) hL hc)
    (names_unitHom hL hL) (names_unitHom hL hL) (names_unitHom hL hL)).2 ?_
  rw [unitHom_eq hL hc, h]
  exact h₀.trans (congrArg (· ▷ 𝟙_ P ≫ _) (Category.comp_id _).symm)

/-- Every automorphism of the unit comes from a composite. -/
theorem exists_sphereAut_eq (g : Aut (𝟙_ P)) :
    ∃ (c : Composite (S.toBimod E) (S.toBimod E) (S.toBimod E)) (hc : S.IsComposite c),
      pres.sphereAut hL hc = g := by
  have hF := isEquiv_unitName (pres := pres) hL
  obtain ⟨c, hc, hn⟩ := exists_composite_names hF hF hF (pres.unitHom hL hL ≫ g.hom)
  refine ⟨c, hc, Iso.ext ?_⟩
  have h := Names.unique hF.2 (names_unitHom (pres := pres) hL hc) hn
  rw [unitHom_eq hL hc, cancel_epi] at h
  exact h

end GroupPresentation

end BimodClass

end TensorCat

end
