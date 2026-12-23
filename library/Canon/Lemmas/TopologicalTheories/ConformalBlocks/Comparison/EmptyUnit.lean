/-
The unit of an empty surface in a modular functor.
-/
import Canon.Bordism.ModularFunctor
import Canon.Lemmas.Bordism.EmptyUnion
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Transport

/-!
# The unit of an empty surface

The space of an empty labelled marked surface is a line, and it holds one vector which is the
unit for disjoint union: adding the empty surface with this vector changes nothing, on either
side.  A morphism of empty surfaces multiplies the units by the factor by which its integer
alone acts on any surface.  All this follows from the axioms of a modular functor.

## Main definitions and results

* `FarTopology.ConformalBlocks.Comparison.sumHom`: disjoint unions of labelled morphisms.
* `FarTopology.ConformalBlocks.Comparison.weightHom`: the identity with an integer.
* `FarTopology.ConformalBlocks.Comparison.exists_unit`: the units exist.
* `FarTopology.ConformalBlocks.Comparison.map_unit`: morphisms of empty surfaces on units.
-/

noncomputable section

open CategoryTheory AlgebraicTopology BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped TensorProduct Manifold ContDiff

namespace FarTopology.ConformalBlocks.Comparison

variable {Λ : Type}

/-- The disjoint union of two morphisms of labelled marked surfaces. -/
def sumHom {A A' B B' : Labeled Λ} (f : A ⟶ A') (g : B ⟶ B') : A.sum B ⟶ A'.sum B' :=
  ⟨Morphism.sum f.toMorphism g.toMorphism, by
    obtain ⟨⟨c, s⟩, hf⟩ := f
    obtain ⟨⟨d, t⟩, hg⟩ := g
    induction c using Quot.ind with | mk φ => ?_
    induction d using Quot.ind with | mk ψ => ?_
    refine Morphism.preservesLabels_of_mk (φ.sum ψ) rfl ?_
    rintro ⟨(a | b), h⟩
    · exact hf φ rfl ⟨a, Finset.inl_mem_disjSum.1 h⟩
    · exact hg ψ rfl ⟨b, Finset.inr_mem_disjSum.1 h⟩⟩

/-- The identity diffeomorphism of a marked surface. -/
abbrev idDiffeo (S : MarkedSurface) : Morphism.MarkedDiffeo S S :=
  ⟨Diffeomorph.refl (𝓡 2) S.surface.carrier ∞, Morphism.isMarkedDiffeo_refl S⟩

/-- A pure tensor of nonzero vectors is not zero. -/
theorem tmul_ne_zero_of_ne_zero {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] {a : M} {b : N} (ha : a ≠ 0) (hb : b ≠ 0) : a ⊗ₜ[ℂ] b ≠ 0 := by
  intro h
  obtain ⟨f, hf⟩ : ∃ f : M →ₗ[ℂ] ℂ, f a ≠ 0 := by
    by_contra hf
    exact ha ((Module.forall_dual_apply_eq_zero_iff ℂ a).1 fun f => by_contra fun h => hf ⟨f, h⟩)
  obtain ⟨g, hg⟩ : ∃ g : N →ₗ[ℂ] ℂ, g b ≠ 0 := by
    by_contra hg
    exact hb ((Module.forall_dual_apply_eq_zero_iff ℂ b).1 fun g => by_contra fun h => hg ⟨g, h⟩)
  have h' := congrArg (TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ f g)) h
  rw [TensorProduct.lift.tmul, map_zero] at h'
  exact mul_ne_zero hf hg h'

/-- The identity of a labelled marked surface with an integer. -/
def weightHom (X : Labeled Λ) (w : ℤ) : X ⟶ X :=
  ⟨⟨(Morphism.id X.toMarkedSurface).isotopyClass, w⟩,
    (Morphism.preservesLabels_id X.toMarkedSurface X.label :)⟩

/-- The disjoint union of two diffeomorphisms which carry the Lagrangian subgroups over carries
the direct sum over. -/
theorem push_sum {S S' T T' : MarkedSurface} (φ : Morphism.MarkedDiffeo S S')
    (ψ : Morphism.MarkedDiffeo T T')
    (hφ : Morphism.push (Quot.mk _ φ) S.lagrangian = S'.lagrangian)
    (hψ : Morphism.push (Quot.mk _ ψ) T.lagrangian = T'.lagrangian) :
    Morphism.push (Quot.mk _ (φ.sum ψ)) (S.union T).lagrangian = (S'.union T').lagrangian := by
  refine Submodule.ext fun z => and_congr ?_ ?_
  · show singularCohomologyB.map ℤ ℤ 1 _ (singularCohomologyB.map ℤ ℤ 1 _ z) ∈ S.lagrangian ↔
      singularCohomologyB.map ℤ ℤ 1 _ z ∈ S'.lagrangian
    rw [← hφ]
    show _ ↔ singularCohomologyB.map ℤ ℤ 1 _ (singularCohomologyB.map ℤ ℤ 1 _ z) ∈ S.lagrangian
    erw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, ← LinearMap.comp_apply,
      ← singularCohomologyB.map_comp]
    rfl
  · show singularCohomologyB.map ℤ ℤ 1 _ (singularCohomologyB.map ℤ ℤ 1 _ z) ∈ T.lagrangian ↔
      singularCohomologyB.map ℤ ℤ 1 _ z ∈ T'.lagrangian
    rw [← hψ]
    show _ ↔ singularCohomologyB.map ℤ ℤ 1 _ (singularCohomologyB.map ℤ ℤ 1 _ z) ∈ T.lagrangian
    erw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, ← LinearMap.comp_apply,
      ← singularCohomologyB.map_comp]
    rfl

/-- The morphism which forgets an empty surface after a labelled marked surface. -/
theorem exists_rightHom (X R : Labeled Λ) [IsEmpty R.toMarkedSurface.surface.carrier] :
    ∃ (r : X.sum R ⟶ X) (φ : Morphism.MarkedDiffeo (X.sum R).toMarkedSurface X.toMarkedSurface),
      r.toMorphism = ⟨Quot.mk _ φ, 0⟩ ∧ (∀ a, φ.1 (Sum.inl a) = a) ∧
        Morphism.push r.toMorphism.isotopyClass (X.sum R).toMarkedSurface.lagrangian =
          X.toMarkedSurface.lagrangian := by
  obtain ⟨φ, hφ⟩ := exists_markedDiffeo_union_empty (R := R.toMarkedSurface) X.toMarkedSurface
  refine ⟨⟨⟨Quot.mk _ φ, 0⟩, Morphism.preservesLabels_of_mk φ rfl ?_⟩, φ, rfl, hφ,
    push_union_empty φ hφ⟩
  rintro ⟨(a | b), h⟩
  · exact congrArg X.label (Subtype.ext (hφ a))
  · exact (IsEmpty.false (α := R.toMarkedSurface.surface.carrier) b).elim

/-- The morphism which forgets an empty surface before a labelled marked surface. -/
theorem exists_leftHom (R X : Labeled Λ) [IsEmpty R.toMarkedSurface.surface.carrier] :
    ∃ (r : R.sum X ⟶ X) (φ : Morphism.MarkedDiffeo (R.sum X).toMarkedSurface X.toMarkedSurface),
      r.toMorphism = ⟨Quot.mk _ φ, 0⟩ ∧ (∀ a, φ.1 (Sum.inr a) = a) ∧
        Morphism.push r.toMorphism.isotopyClass (R.sum X).toMarkedSurface.lagrangian =
          X.toMarkedSurface.lagrangian := by
  obtain ⟨φ, hφ⟩ := exists_markedDiffeo_empty_union (R := R.toMarkedSurface) X.toMarkedSurface
  refine ⟨⟨⟨Quot.mk _ φ, 0⟩, Morphism.preservesLabels_of_mk φ rfl ?_⟩, φ, rfl, hφ,
    push_empty_union φ hφ⟩
  rintro ⟨(a | b), h⟩
  · exact (IsEmpty.false (α := R.toMarkedSurface.surface.carrier) a).elim
  · exact congrArg X.label (Subtype.ext (hφ b))

/-- Composites of morphisms with the same diffeomorphism and the same integer are equal. -/
theorem hom_ext {A B : Labeled Λ} {f g : A ⟶ B}
    (φ ψ : Morphism.MarkedDiffeo A.toMarkedSurface B.toMarkedSurface)
    (hf : f.toMorphism.isotopyClass = Quot.mk _ φ) (hg : g.toMorphism.isotopyClass = Quot.mk _ ψ)
    (h : ∀ x, φ.1 x = ψ.1 x) (hw : f.toMorphism.weight = g.toMorphism.weight) : f = g :=
  Labeled.Hom.ext (Morphism.ext (hf.trans ((congrArg (Quot.mk _)
    (Subtype.ext (Diffeomorph.ext h))).trans hg.symm)) hw)

/-- The integer of a composite whose second morphism keeps the Lagrangian subgroup. -/
theorem weight_comp {A B C : Labeled Λ} (f : A ⟶ B) (g : B ⟶ C)
    (h : Morphism.push g.toMorphism.isotopyClass B.toMarkedSurface.lagrangian =
      C.toMarkedSurface.lagrangian) :
    (f ≫ g).toMorphism.weight = g.toMorphism.weight + f.toMorphism.weight :=
  Morphism.comp_weight_of_push_eq g.toMorphism f.toMorphism h

variable [LabelSet Λ] [Finite Λ] (V : BordismB.ModularFunctor Λ)

/-- The vector `u` of an empty surface `R` is a **unit**: adding it on either side of any surface,
along every morphism which forgets `R` and keeps the integer, changes nothing. -/
def IsUnit (R : Labeled Λ) (u : V.obj R) : Prop :=
  (∀ (X : Labeled Λ) (r : X.sum R ⟶ X)
    (φ : Morphism.MarkedDiffeo (X.sum R).toMarkedSurface X.toMarkedSurface),
    r.toMorphism = ⟨Quot.mk _ φ, 0⟩ → (∀ a, φ.1 (Sum.inl a) = a) →
    ∀ x, V.map r ((V.unionIso X R).symm (x ⊗ₜ u)) = x) ∧
  ∀ (X : Labeled Λ) (r : R.sum X ⟶ X)
    (φ : Morphism.MarkedDiffeo (R.sum X).toMarkedSurface X.toMarkedSurface),
    r.toMorphism = ⟨Quot.mk _ φ, 0⟩ → (∀ a, φ.1 (Sum.inr a) = a) →
    ∀ x, V.map r ((V.unionIso R X).symm (u ⊗ₜ x)) = x

/-- The value of a disjoint union of morphisms on a pure tensor. -/
theorem map_sumHom_tmul {A A' B B' : Labeled Λ} (f : A ⟶ A') (g : B ⟶ B') (a : V.obj A)
    (b : V.obj B) :
    V.map (sumHom f g) ((V.unionIso A B).symm (a ⊗ₜ b)) =
      (V.unionIso A' B').symm (V.map f a ⊗ₜ V.map g b) := by
  refine (V.unionIso A' B').injective ?_
  rw [V.unionIso_map f g (sumHom f g) rfl, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  rfl

/-- Moving the brackets of a pure tensor of three. -/
theorem map_sumAssoc_tmul (A B C : Labeled Λ) (a : V.obj A) (b : V.obj B) (c : V.obj C) :
    V.map (Labeled.sumAssoc A B C)
        ((V.unionIso (A.sum B) C).symm ((V.unionIso A B).symm (a ⊗ₜ b) ⊗ₜ c)) =
      (V.unionIso A (B.sum C)).symm (a ⊗ₜ (V.unionIso B C).symm (b ⊗ₜ c)) := by
  refine (V.unionIso A (B.sum C)).injective ?_
  have h := V.unionIso_assoc A B C
    ((V.unionIso (A.sum B) C).symm ((V.unionIso A B).symm (a ⊗ₜ b) ⊗ₜ c))
  simp only [LinearEquiv.apply_symm_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
    LinearEquiv.coe_coe, TensorProduct.assoc_tmul] at h
  rw [LinearEquiv.apply_symm_apply]
  set e := TensorProduct.congr (LinearEquiv.refl ℂ (V.obj A)) (V.unionIso B C) with he
  refine e.injective ?_
  rw [he, TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearEquiv.apply_symm_apply]
  exact h.symm

/-- **The units exist.** -/
theorem exists_unit (R : Labeled Λ) [IsEmpty R.toMarkedSurface.surface.carrier] :
    ∃ u : V.obj R, u ≠ 0 ∧ IsUnit V R u := by
  obtain ⟨r, φ, hr, hφ, hpush⟩ := exists_rightHom R R
  have hfin := V.finrank_empty R inferInstance
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.1 hfin
  -- the product of the vector with itself
  set y := V.map r ((V.unionIso R R).symm (v ⊗ₜ v)) with hy
  obtain ⟨c, hc⟩ := hspan y
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    have h1 : (V.unionIso R R).symm (v ⊗ₜ v) = 0 :=
      (bijective_map V r).injective (hc.symm.trans (map_zero (V.map r).hom.hom).symm)
    rw [LinearEquiv.map_eq_zero_iff] at h1
    exact tmul_ne_zero_of_ne_zero hv hv h1
  have hu : c⁻¹ • v ≠ 0 := smul_ne_zero (inv_ne_zero hc0) hv
  have huu : V.map r ((V.unionIso R R).symm ((c⁻¹ • v) ⊗ₜ (c⁻¹ • v))) = c⁻¹ • v := by
    rw [TensorProduct.smul_tmul_smul, map_smul]
    change (V.map r).hom.hom ((c⁻¹ * c⁻¹) • _) = _
    rw [map_smul]
    change (c⁻¹ * c⁻¹) • y = _
    rw [← hc, smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
  set u := c⁻¹ • v
  have hRe : IsEmpty R.1.surface.carrier := ‹_›
  have : IsEmpty (R.sum R).toMarkedSurface.surface.carrier :=
    ⟨fun z => Sum.elim (fun a => IsEmpty.false a) (fun a => IsEmpty.false a) z⟩
  refine ⟨u, hu, fun X q ψ hq hψ x => ?_, fun X q ψ hq hψ x => ?_⟩
  · obtain ⟨g, χ, hg, hχ, hgp⟩ := exists_rightHom X (R.sum R)
    have hqp : Morphism.push q.toMorphism.isotopyClass (X.sum R).toMarkedSurface.lagrangian =
        X.toMarkedSurface.lagrangian := by
      rw [hq]
      exact push_union_empty ψ hψ
    have e1 : sumHom (𝟙 X) r ≫ q = g := by
      refine hom_ext ⟨_, ((idDiffeo X.toMarkedSurface).sum φ).2.trans ψ.2⟩ χ ?_ (by rw [hg]) ?_ ?_
      · change Morphism.compClass q.toMorphism.isotopyClass
          (Morphism.sum (Morphism.id X.toMarkedSurface) r.toMorphism).isotopyClass = _
        rw [hq, hr]
        rfl
      · rintro (a | b)
        · exact (hψ a).trans (hχ a).symm
        · exact isEmptyElim (α := (R.sum R).toMarkedSurface.surface.carrier) b
      · rw [weight_comp _ _ hqp, hq, hg]
        change (0 : ℤ) + (0 + r.toMorphism.weight) = 0
        rw [hr]
        rfl
    have e2 : sumHom q (𝟙 R) ≫ q = Labeled.sumAssoc X R R ≫ g := by
      refine hom_ext ⟨_, ((ψ.sum (idDiffeo R.toMarkedSurface)).2.trans ψ.2)⟩
        ⟨_, ((isMarkedDiffeo_sumAssoc X.toMarkedSurface R.toMarkedSurface
          R.toMarkedSurface).trans χ.2)⟩ ?_ ?_ ?_ ?_
      · change Morphism.compClass q.toMorphism.isotopyClass
          (Morphism.sum q.toMorphism (Morphism.id R.toMarkedSurface)).isotopyClass = _
        rw [hq]
        rfl
      · change Morphism.compClass g.toMorphism.isotopyClass _ = _
        rw [hg]
        rfl
      · rintro ((a | b) | b)
        · exact ((hψ _).trans (hψ a)).trans (hχ a).symm
        · exact isEmptyElim (α := R.toMarkedSurface.surface.carrier) b
        · exact isEmptyElim (α := R.toMarkedSurface.surface.carrier) b
      · rw [weight_comp _ _ hqp, weight_comp _ _ hgp, hq, hg]
        change (0 : ℤ) + (q.toMorphism.weight + 0) = 0 + 0
        rw [hq]
        rfl
    have hid : ∀ (A : Labeled Λ) (a : V.obj A), V.map (𝟙 A) a = a := fun A a => by
      rw [V.map_id]
      rfl
    set x₁ := V.map q ((V.unionIso X R).symm (x ⊗ₜ u)) with hx₁
    have key : V.map q ((V.unionIso X R).symm (x₁ ⊗ₜ u)) = x₁ := by
      conv_lhs => rw [hx₁]
      rw [← hid R u, ← map_sumHom_tmul, ← map_comp_apply, e2, map_comp_apply, hid,
        map_sumAssoc_tmul,
        ← e1, map_comp_apply, map_sumHom_tmul, hid, huu, hx₁]
    have inj : Function.Injective fun a : V.obj X => V.map q ((V.unionIso X R).symm (a ⊗ₜ u)) := by
      intro a b hab
      have h := (V.unionIso X R).symm.injective ((bijective_map V q).injective hab)
      by_contra hne
      apply tmul_ne_zero_of_ne_zero (sub_ne_zero.2 hne) hu
      rw [TensorProduct.sub_tmul, h, sub_self]
    exact inj key
  · obtain ⟨g, χ, hg, hχ, hgp⟩ := exists_leftHom (R.sum R) X
    have hqp : Morphism.push q.toMorphism.isotopyClass (R.sum X).toMarkedSurface.lagrangian =
        X.toMarkedSurface.lagrangian := by
      rw [hq]
      exact push_empty_union ψ hψ
    have e1 : sumHom r (𝟙 X) ≫ q = g := by
      refine hom_ext ⟨_, ((φ.sum (idDiffeo X.toMarkedSurface)).2.trans ψ.2)⟩ χ ?_ (by rw [hg]) ?_ ?_
      · change Morphism.compClass q.toMorphism.isotopyClass
          (Morphism.sum r.toMorphism (Morphism.id X.toMarkedSurface)).isotopyClass = _
        rw [hq, hr]
        rfl
      · rintro (a | b)
        · exact isEmptyElim (α := (R.sum R).toMarkedSurface.surface.carrier) a
        · exact (hψ b).trans (hχ b).symm
      · rw [weight_comp _ _ hqp, hq, hg]
        change (0 : ℤ) + (r.toMorphism.weight + 0) = 0
        rw [hr]
        rfl
    have e2 : Labeled.sumAssoc R R X ≫ sumHom (𝟙 R) q ≫ q = g := by
      refine hom_ext ⟨_, ((isMarkedDiffeo_sumAssoc R.toMarkedSurface R.toMarkedSurface
          X.toMarkedSurface).trans
        (((idDiffeo R.toMarkedSurface).sum ψ).2.trans ψ.2))⟩ χ ?_ (by rw [hg]) ?_ ?_
      · change Morphism.compClass (Morphism.compClass q.toMorphism.isotopyClass
          (Morphism.sum (Morphism.id R.toMarkedSurface) q.toMorphism).isotopyClass) _ = _
        rw [hq]
        rfl
      · rintro ((a | a) | b)
        · exact isEmptyElim (α := R.toMarkedSurface.surface.carrier) a
        · exact isEmptyElim (α := R.toMarkedSurface.surface.carrier) a
        · exact ((hψ _).trans (hψ b)).trans (hχ b).symm
      · have hsp : Morphism.push (sumHom (𝟙 R) q).toMorphism.isotopyClass
            (R.sum (R.sum X)).toMarkedSurface.lagrangian =
            (R.sum X).toMarkedSurface.lagrangian := by
          change Morphism.push (Morphism.sum (Morphism.id R.toMarkedSurface)
            q.toMorphism).isotopyClass _ = _
          rw [hq]
          exact push_sum _ ψ (Morphism.push_oneClass _) (push_empty_union ψ hψ)
        rw [← Category.assoc, weight_comp _ _ hqp, weight_comp _ _ hsp, hq, hg]
        change (0 : ℤ) + (0 + q.toMorphism.weight + 0) = 0
        rw [hq]
        rfl
    have hid : ∀ (A : Labeled Λ) (a : V.obj A), V.map (𝟙 A) a = a := fun A a => by
      rw [V.map_id]
      rfl
    set x₁ := V.map q ((V.unionIso R X).symm (u ⊗ₜ x)) with hx₁
    have key : V.map q ((V.unionIso R X).symm (u ⊗ₜ x₁)) = x₁ := by
      conv_lhs => rw [hx₁]
      rw [← hid R u, ← map_sumHom_tmul, hid, ← map_sumAssoc_tmul, ← map_comp_apply,
        ← map_comp_apply, e2, ← e1, map_comp_apply, map_sumHom_tmul, huu, hid, hx₁]
    have inj : Function.Injective fun a : V.obj X => V.map q ((V.unionIso R X).symm (u ⊗ₜ a)) := by
      intro a b hab
      have h := (V.unionIso R X).symm.injective ((bijective_map V q).injective hab)
      by_contra hne
      apply tmul_ne_zero_of_ne_zero hu (sub_ne_zero.2 hne)
      rw [TensorProduct.tmul_sub, h, sub_self]
    exact inj key

/-- **A morphism of empty surfaces** multiplies the units by the factor by which its integer
alone acts on every surface. -/
theorem map_weightHom_of_map_unit {R R' : Labeled Λ}
    [IsEmpty R.toMarkedSurface.surface.carrier] [IsEmpty R'.toMarkedSurface.surface.carrier]
    {u : V.obj R} {u' : V.obj R'} (hu : IsUnit V R u) (hu' : IsUnit V R' u') (f : R ⟶ R') {a : ℂ}
    (hf : V.map f u = a • u') (X : Labeled Λ) (x : V.obj X) :
    V.map (weightHom X f.toMorphism.weight) x = a • x := by
  obtain ⟨r, φ, hr, hφ, -⟩ := exists_rightHom X R
  obtain ⟨r', φ', hr', hφ', hr'p⟩ := exists_rightHom X R'
  obtain ⟨ψ, hψ⟩ := Quot.exists_rep f.toMorphism.isotopyClass
  have e : sumHom (𝟙 X) f ≫ r' = r ≫ weightHom X f.toMorphism.weight := by
    refine hom_ext ⟨_, ((idDiffeo X.toMarkedSurface).sum ψ).2.trans φ'.2⟩
      ⟨_, φ.2.trans (idDiffeo X.toMarkedSurface).2⟩ ?_ ?_ ?_ ?_
    · change Morphism.compClass r'.toMorphism.isotopyClass
        (Morphism.sum (Morphism.id X.toMarkedSurface) f.toMorphism).isotopyClass = _
      rw [hr']
      simp only [Morphism.sum, ← hψ]
      rfl
    · change Morphism.compClass (Morphism.id X.toMarkedSurface).isotopyClass
        r.toMorphism.isotopyClass = _
      rw [hr]
      rfl
    · rintro (a | b)
      · exact (hφ' a).trans (hφ a).symm
      · exact (IsEmpty.false (α := R.toMarkedSurface.surface.carrier) b).elim
    · rw [weight_comp _ _ hr'p,
        weight_comp r (weightHom X f.toMorphism.weight) (Morphism.push_oneClass _), hr, hr']
      change (0 : ℤ) + (0 + f.toMorphism.weight) = f.toMorphism.weight + 0
      simp only [zero_add, add_zero]
  have h : V.map r' (V.map (sumHom (𝟙 X) f) ((V.unionIso X R).symm (x ⊗ₜ u))) =
      V.map (weightHom X f.toMorphism.weight) (V.map r ((V.unionIso X R).symm (x ⊗ₜ u))) := by
    rw [← map_comp_apply, e, map_comp_apply]
  rw [hu.1 X r φ hr hφ, map_sumHom_tmul, hf, TensorProduct.tmul_smul, map_smul] at h
  refine h.symm.trans (((V.map r').hom.hom.map_smul a _).trans (congrArg (a • ·) ?_))
  refine (hu'.1 X r' φ' hr' hφ' _).trans ?_
  rw [V.map_id]
  rfl

end FarTopology.ConformalBlocks.Comparison
