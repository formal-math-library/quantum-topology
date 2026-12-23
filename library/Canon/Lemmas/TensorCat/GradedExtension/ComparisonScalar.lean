/-
Two comparisons with the tensor product of an extension differ by a scalar.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Comparison
import Canon.Lemmas.TensorCat.GradedExtension.CompositeFamily
import Canon.Lemmas.TensorCat.Picard.ScalarAutomorphisms

/-!
# Scalars between comparisons

* `TensorCat.GradedExtension.Comparison.smul`: a comparison multiplied by a nonzero scalar.
* `TensorCat.GradedExtension.Comparison.exists_eq_smul`: over an algebraically closed field and
  with simple unit, two comparisons of the same composite, with invertible target, differ by a
  scalar.
* `TensorCat.GradedExtension.Comparison.assocMap_smul`: the associativity isomorphism given by
  multiplied comparisons.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w t

/-- Isomorphisms that satisfy the same square with isomorphic sides commute with the morphism
between their sources. -/
private theorem comp_div_eq {A : Type*} [Category A] {X X' Y Y' W : A} {x : X ⟶ X'}
    {a a' : X' ≅ Y} {b b' : X ≅ Y'} {l : Y ⟶ W} {r : Y' ⟶ W} [IsIso l] [IsIso r]
    (h : x ≫ a.hom ≫ l = b.hom ≫ r) (h' : x ≫ a'.hom ≫ l = b'.hom ≫ r) :
    x ≫ a'.hom ≫ a.inv = (b'.hom ≫ b.inv) ≫ x := by
  have hx : x = b.hom ≫ r ≫ inv l ≫ a.inv := by rw [← reassoc_of% h]; simp
  have hx' : x ≫ a'.hom = b'.hom ≫ r ≫ inv l := by rw [← reassoc_of% h']; simp
  rw [reassoc_of% hx']
  conv_rhs => rw [hx]
  simp

namespace GradedExtension.Comparison

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  {E : GradedExtension C G} {M N Q : FinBimodCat k C C} {c : FinBimodCat.Composite M N Q}
  {a : M ⟶ E.toBimod} {b : N ⟶ E.toBimod} {q : Q ⟶ E.toBimod}

/-- A comparison multiplied by a nonzero scalar. -/
def smul (r : kˣ) (κ : Comparison c a b q) : Comparison c a b q where
  iso u v :=
    { hom := (r : k) • (κ.iso u v).hom
      inv := ((r⁻¹ : kˣ) : k) • (κ.iso u v).inv }
  naturality_left f v := by
    simp only [Linear.comp_smul, Linear.smul_comp, κ.naturality_left f v]
  naturality_right u {_ _} f := by
    simp only [Linear.comp_smul, Linear.smul_comp, κ.naturality_right u f]
  balancing u β v := by
    simp only [Linear.comp_smul, Linear.smul_comp, κ.balancing u β v]
  left d u v := by
    simp only [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp, κ.left d u v]
  right u v d := by
    simp only [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp,
      κ.right u v d]

@[simp]
theorem smul_iso_hom (r : kˣ) (κ : Comparison c a b q) (u : M.carrier) (v : N.carrier) :
    ((κ.smul r).iso u v).hom = (r : k) • (κ.iso u v).hom :=
  rfl

theorem natural (κ : Comparison c a b q) {u u' : M.carrier} {v v' : N.carrier} (f : u ⟶ u')
    (f' : v ⟶ v') :
    (intoTotal q).map ((c.functor.functor.map f).app v ≫ (c.functor.functor.obj u').map f') ≫
        (κ.iso u' v').hom =
      (κ.iso u v).hom ≫ ((intoTotal a).map f ⊗ₘ (intoTotal b).map f') := by
  rw [(intoTotal q).map_comp, Category.assoc, κ.naturality_right,
    reassoc_of% κ.naturality_left, MonoidalCategory.tensorHom_def]

/-- Two comparisons of the same composite with invertible target differ by a nonzero scalar. -/
theorem exists_eq_smul [IsAlgClosed k] [Simple (𝟙_ C.carrier)] [(intoTotal q).Full]
    [(intoTotal q).Faithful] (hQ : Q.IsInvertible) (κ κ' : Comparison c a b q) :
    ∃ r : kˣ, ∀ u v, (κ'.iso u v).hom = (r : k) • (κ.iso u v).hom := by
  let θ : ∀ (u : M.carrier) (v : N.carrier),
      (c.functor.functor.obj u).obj v ≅ (c.functor.functor.obj u).obj v :=
    fun u v => (intoTotal q).preimageIso (κ'.iso u v ≪≫ (κ.iso u v).symm)
  have hθ : ∀ u v, (intoTotal q).map (θ u v).hom = (κ'.iso u v).hom ≫ (κ.iso u v).inv :=
    fun u v => by simp [θ]
  have hi : c.IsInducedIso c (𝟙 M) (𝟙 N) (𝟙 Q) θ := by
    refine ⟨fun {u u' v v'} f g => ?_, fun u β v => ?_, fun d u v => ?_, fun u v d => ?_⟩
    · change ((c.functor.functor.map f).app v ≫ (c.functor.functor.obj u').map g) ≫
          (θ u' v').hom =
        (θ u v).hom ≫ (c.functor.functor.map f).app v ≫ (c.functor.functor.obj u').map g
      apply (intoTotal q).map_injective
      rw [(intoTotal q).map_comp _ (θ u' v').hom, (intoTotal q).map_comp (θ u v).hom, hθ, hθ,
        reassoc_of% κ'.natural f g,
        Category.assoc]
      refine congrArg ((κ'.iso u v).hom ≫ ·) ?_
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, κ.natural f g]
    · change (c.functor.balancing u β v).hom ≫ (θ u (β ⊙ₗ v)).hom ≫
          (c.functor.functor.obj u).map (𝟙 _) =
        (θ (u ⊙ᵣ β) v).hom ≫ (c.functor.functor.map (𝟙 _)).app v ≫
          (c.functor.balancing u β v).hom
      simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id,
        Category.id_comp]
      apply (intoTotal q).map_injective
      rw [Functor.map_comp, Functor.map_comp, hθ, hθ]
      exact comp_div_eq (κ.balancing u β v) (κ'.balancing u β v)
    · change δₗ (c.functor.functor.flip.obj v) d u ≫ 𝟙 _ ≫ d ⊴ₗ (θ u v).hom =
        (θ (d ⊙ₗ u) v).hom ≫ (c.functor.functor.map (𝟙 _)).app v ≫
          δₗ (c.functor.functor.flip.obj v) d u
      simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
      apply (intoTotal q).map_injective
      rw [Functor.map_comp, Functor.map_comp, hθ,
        ← cancel_mono (leftLineator q d ((c.functor.functor.obj u).obj v)), Category.assoc,
        Category.assoc]
      erw [leftLineator_naturality q d (θ u v).hom]
      rw [hθ, whiskerLeft_comp]
      have h := comp_div_eq
        (a := whiskerLeftIso _ (κ.iso u v)) (a' := whiskerLeftIso _ (κ'.iso u v))
        (x := (intoTotal q).map (δₗ (c.functor.functor.flip.obj v) d u) ≫
          leftLineator q d ((c.functor.functor.obj u).obj v))
        (l := 𝟙 _) (b := κ.iso (d ⊙ₗ u) v) (b' := κ'.iso (d ⊙ₗ u) v)
        (r := leftLineator a d u ▷ (intoTotal b).obj v ≫ (α_ _ _ _).hom)
        (by simp only [whiskerLeftIso_hom, Category.comp_id, Category.assoc]; exact κ.left d u v)
        (by simp only [whiskerLeftIso_hom, Category.comp_id, Category.assoc]; exact κ'.left d u v)
      simp only [whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc] at h ⊢
      exact h
    · change δᵣ (c.functor.functor.obj u) v d ≫ 𝟙 _ ≫ (θ u v).hom ⊵ᵣ d =
        (θ u (v ⊙ᵣ d)).hom ≫ (c.functor.functor.obj u).map (𝟙 _) ≫
          δᵣ (c.functor.functor.obj u) v d
      simp only [CategoryTheory.Functor.map_id, Category.id_comp]
      apply (intoTotal q).map_injective
      rw [Functor.map_comp, Functor.map_comp, hθ,
        ← cancel_mono (rightLineator q ((c.functor.functor.obj u).obj v) d), Category.assoc,
        Category.assoc]
      erw [rightLineator_naturality q (θ u v).hom d]
      rw [hθ, comp_whiskerRight]
      have h := comp_div_eq
        (a := whiskerRightIso (κ.iso u v) _) (a' := whiskerRightIso (κ'.iso u v) _)
        (x := (intoTotal q).map (δᵣ (c.functor.functor.obj u) v d) ≫
          rightLineator q ((c.functor.functor.obj u).obj v) d)
        (l := 𝟙 _) (b := κ.iso u (v ⊙ᵣ d)) (b' := κ'.iso u (v ⊙ᵣ d))
        (r := (intoTotal a).obj u ◁ rightLineator b v d ≫ (α_ _ _ _).inv)
        (by simp only [whiskerRightIso_hom, Category.comp_id, Category.assoc]; exact κ.right u v d)
        (by simp only [whiskerRightIso_hom, Category.comp_id, Category.assoc]
            exact κ'.right u v d)
      simp only [whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc] at h ⊢
      exact h
  obtain ⟨η, hη⟩ := c.isInducedIso_refl.exists_hom hi (𝟙 (𝟙 M)) (𝟙 (𝟙 N))
  obtain ⟨s, hs⟩ := hQ.exists_eq_smul_id η
  have key : ∀ u v, (κ.iso u v).hom = s • (κ'.iso u v).hom := fun u v => by
    have h := hη u v
    change η.1.app _ ≫ (θ u v).hom = 𝟙 _ ≫ (c.functor.functor.map (𝟙 u)).app v ≫
      (c.functor.functor.obj u).map (𝟙 v) at h
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id] at h
    have h' : s • (θ u v).hom = 𝟙 ((c.functor.functor.obj u).obj v) := by
      refine Eq.trans ?_ h
      rw [show η.1.app ((c.functor.functor.obj u).obj v) = s • 𝟙 _ from hs _]
      exact ((Linear.smul_comp _ _ _ s (𝟙 ((c.functor.functor.obj u).obj v)) _).trans
        (congrArg (s • ·) (Category.id_comp _))).symm
    obtain ⟨-, hl, -⟩ := q.isRightExactLinear
    have h'' := congrArg (intoTotal q).map h'
    rw [show (intoTotal q).map (s • (θ u v).hom) = s • (intoTotal q).map (θ u v).hom from
      hl.map_smul _ _, hθ, CategoryTheory.Functor.map_id] at h''
    rw [← Category.id_comp (κ.iso u v).hom]
    erw [← h'']
    rw [Linear.smul_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  obtain ⟨x, hx⟩ := hQ.exists_not_isZero
  obtain ⟨u, v, π, hπ⟩ := c.exists_epi_pure x
  have huv : ¬ IsZero ((c.functor.functor.obj u).obj v) := fun h => hx (IsZero.of_epi π h)
  have hne : s ≠ 0 := fun h => huv <| (IsZero.iff_id_eq_zero _).2 <|
    (intoTotal q).map_injective <| by
      erw [(intoTotal q).map_id, ← (κ.iso u v).hom_inv_id, key u v, h, zero_smul, zero_comp]
      obtain ⟨_, -, -⟩ := q.isRightExactLinear
      exact ((intoTotal q).map_zero _ _).symm
  exact ⟨(Units.mk0 s hne)⁻¹, fun u v => by
    rw [key u v, smul_smul, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ hne,
      one_smul]⟩

variable {M₁ M₂ M₃ M₁₂ M₂₃ X : FinBimodCat k C C}
  {cP : FinBimodCat.Composite M₁ M₂ M₁₂} {cX : FinBimodCat.Composite M₁₂ M₃ X}
  {cQ : FinBimodCat.Composite M₂ M₃ M₂₃} {cY : FinBimodCat.Composite M₁ M₂₃ X}
  {a₁ : M₁ ⟶ E.toBimod} {a₂ : M₂ ⟶ E.toBimod} {a₃ : M₃ ⟶ E.toBimod}
  {aP : M₁₂ ⟶ E.toBimod} {aQ : M₂₃ ⟶ E.toBimod} {f : X ⟶ E.toBimod}
  {kP kP' : Comparison cP a₁ a₂ aP} {kX kX' : Comparison cX aP a₃ f}
  {kQ kQ' : Comparison cQ a₂ a₃ aQ} {kY kY' : Comparison cY a₁ aQ f}
  [(intoTotal f).Full] [(intoTotal f).Faithful]

/-- The associativity isomorphism given by multiplied comparisons is multiplied by the quotient
of the scalars. -/
theorem assocMap_of_eq_smul {rP rX rQ rY : kˣ}
    (hP : ∀ u v, (kP'.iso u v).hom = (rP : k) • (kP.iso u v).hom)
    (hX : ∀ u v, (kX'.iso u v).hom = (rX : k) • (kX.iso u v).hom)
    (hQ : ∀ u v, (kQ'.iso u v).hom = (rQ : k) • (kQ.iso u v).hom)
    (hY : ∀ u v, (kY'.iso u v).hom = (rY : k) • (kY.iso u v).hom)
    (u : M₁.carrier) (v : M₂.carrier) (x : M₃.carrier) :
    (assocMap kP' kX' kQ' kY' u v x).hom =
      ((rP * rX * (rQ * rY)⁻¹ : kˣ) : k) • (assocMap kP kX kQ kY u v x).hom := by
  obtain ⟨_, hl, -⟩ := f.isRightExactLinear
  apply (intoTotal f).map_injective
  rw [show (intoTotal f).map (((rP * rX * (rQ * rY)⁻¹ : kˣ) : k) •
    (assocMap kP kX kQ kY u v x).hom) = _ • (intoTotal f).map _ from hl.map_smul _ _,
    ← cancel_mono ((kY'.iso u _).hom ≫ (intoTotal a₁).obj u ◁ (kQ'.iso v x).hom), map_assocMap]
  simp only [hP, hX, hQ, hY, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.comp_smul, Linear.smul_comp, smul_smul]
  erw [Linear.smul_comp, map_assocMap, smul_smul]
  congr 1
  simp only [Units.val_mul, Units.val_inv_eq_inv_val]
  field_simp

end GradedExtension.Comparison

end TensorCat

end
