/-
Averaging functors between half-braided objects of twisted graded 2-vector spaces.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentreEquivariant
import Canon.Lemmas.TopologicalTheories.Fusion.LiftHom.Averaging

/-!
# Averaging 1-morphisms

For finite `G`, a family of pairs of summands of equal degree in two half-braided objects of
`2Vect_G^ω` averages to a 1-morphism of the centre, with a basis vector for each pair and element
of `G`.  If the order of `G` is invertible and the moved pairs reach every summand of the target,
the counit of its adjunction to the transpose has a section in the centre.

## Main results

* `TwistedCentre.averaged`: the averaged datum.
* `TwistedCentre.exists_adjunction_splitCounit`: the adjunction.
-/

universe u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion.TwistedCentre

open HigherFusion HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type} [Group G] [Fintype G] {ω : (Fin 4 → G) → kˣ}
  {hω : IsNormalizedCocycle ω} {a a' : GradedTwoVect k G}
  (h : TwoHalfBraiding (monoidal ω hω) a) (h' : TwoHalfBraiding (monoidal ω hω) a')

/-- The functor with a basis vector at each pair of a family and each of its translates. -/
@[implicit_reducible]
def averagedHom {B : Type} [Fintype B] (s : B → a.ι) (t : B → a'.ι)
    (hd : ∀ b, a'.deg (t b) = a.deg (s b)) : a ⟶ a' :=
  ⟨G × B, fun p => perm h p.1 (s p.2), fun p => perm h' p.1 (t p.2),
    fun p => by rw [deg_perm', deg_perm', hd]⟩

/-- **The averaged datum.** -/
def averaged {B : Type} [Fintype B] (s : B → a.ι) (t : B → a'.ι)
    (hd : ∀ b, a'.deg (t b) = a.deg (s b)) : Equivariant h h' (averagedHom h h' s t hd) where
  act g := (Equiv.mulRight g).prodCongr (Equiv.refl B)
  scalar g p := Units.mk0 _ (coeff_ne_zero' h p.1 g (s p.2)) /
    Units.mk0 _ (coeff_ne_zero' h' p.1 g (t p.2))
  act_mul g g' p := Prod.ext (mul_assoc p.1 g g').symm rfl
  src_act g p := perm_mul h p.1 g (s p.2)
  tgt_act g p := perm_mul h' p.1 g (t p.2)
  scalar_mul g g' p := by
    obtain ⟨g₀, b⟩ := p
    simp only [Units.val_div_eq_div_val, Units.val_mk0]
    change coeff h' g g' (perm h' g₀ (t b)) * (coeff h g₀ g (s b) / coeff h' g₀ g (t b) *
        (coeff h (g₀ * g) g' (s b) / coeff h' (g₀ * g) g' (t b))) =
      coeff h g₀ (g * g') (s b) / coeff h' g₀ (g * g') (t b) * coeff h g g' (perm h g₀ (s b))
    have e₁ := coeff_cocycle h g₀ g g' (s b)
    have e₂ := coeff_cocycle h' g₀ g g' (t b)
    rw [hd] at e₂
    have := coeff_ne_zero' h' g₀ g (t b)
    have := coeff_ne_zero' h' (g₀ * g) g' (t b)
    have := coeff_ne_zero' h' g₀ (g * g') (t b)
    field_simp
    grind

omit [Group G] [Fintype G] in
/-- The counit of a transposition has a section when the functor reaches every summand. -/
theorem exists_counit_section {f : a ⟶ a'} (hf : Function.Surjective f.tgt) :
    ∃ σ : 𝟙 a' ⟶ GradedTwoVect.transpose f ≫ f, σ ≫ transposeCounit f = 𝟙 (𝟙 a') := by
  choose c hc using hf
  refine ⟨⟨fun j p => if p.fst = c j ∧ p.snd = c j then 1 else 0, fun j p hne => if_neg fun e =>
    hne ⟨((congrArg f.tgt e.1).trans (hc j)).symm, ((congrArg f.tgt e.2).trans (hc j)).symm⟩⟩, ?_⟩
  ext j j'
  refine (comp_mat _ _ _ _).trans ((Finset.sum_eq_single
    (Meet.mk (c j) (c j) rfl : (GradedTwoVect.transpose f ≫ f).basis)
    (fun p _ hp => mul_eq_zero_of_left (if_neg fun e => hp (Meet.ext e.1 e.2)) _)
    fun hm => absurd (Finset.mem_univ _) hm).trans ?_)
  change (if c j = c j ∧ c j = c j then (1 : k) else 0) *
    (if c j = c j ∧ f.tgt (c j) = j' then (1 : k) else 0) = if j = j' then 1 else 0
  simp [hc]

/-- A datum that reaches every summand of the target gives an adjunction with split counit. -/
theorem Equivariant.exists_section {f : a ⟶ a'} (E : Equivariant h h' f)
    (hG : (Fintype.card G : k) ≠ 0) (hf : Function.Surjective f.tgt) :
    ∃ σ : 𝟙 (⟨a', h'⟩ : HalfBraided (monoidal ω hω)) ⟶
        E.transpose.toHalfBraidedHom ≫ E.toHalfBraidedHom,
      σ ≫ E.adjunction.counit = 𝟙 (𝟙 _) := by
  obtain ⟨σ₀, h₀⟩ := exists_counit_section hf
  let F : TwoHalfBraiding.Hom h' h' := 𝟙 (⟨a', h'⟩ : HalfBraided (monoidal ω hω))
  let H : TwoHalfBraiding.Hom h' h' := E.transpose.toHalfBraidedHom ≫ E.toHalfBraidedHom
  let ε : {η : H.hom ⟶ F.hom // CellCompatible H.cell F.cell η} := E.adjunction.counit
  refine ⟨(⟨FarTopology.Fusion.PointConjugation.average F H σ₀,
    FarTopology.Fusion.PointConjugation.cellCompatible_average (F := F) (H := H) σ₀⟩ :
      {η : F.hom ⟶ H.hom // CellCompatible F.cell H.cell η}), ?_⟩
  apply Subtype.ext
  exact (FarTopology.Fusion.PointConjugation.average_comp_right (F := F) (H := H) (K := F)
      σ₀ ε.2).symm.trans
    ((congrArg _ h₀).trans (FarTopology.Fusion.PointConjugation.average_eq_self hG
      (CellCompatible.id F.cell)))

/-- **The averaged adjunction.**  When every summand of `a'` is the translate of a target of the
family, the counit of the averaged 1-morphism splits in the centre. -/
theorem exists_adjunction_splitCounit (hG : (Fintype.card G : k) ≠ 0) {B : Type} [Fintype B]
    (s : B → a.ι) (t : B → a'.ι) (hd : ∀ b, a'.deg (t b) = a.deg (s b))
    (ht : ∀ j, ∃ g b, perm h' g (t b) = j) :
    ∃ (l : (⟨a, h⟩ : HalfBraided (monoidal ω hω)) ⟶ ⟨a', h'⟩)
      (r : (⟨a', h'⟩ : HalfBraided (monoidal ω hω)) ⟶ ⟨a, h⟩) (adj : Bicategory.Adjunction l r)
      (σ : 𝟙 (⟨a', h'⟩ : HalfBraided (monoidal ω hω)) ⟶ r ≫ l),
      σ ≫ adj.counit = 𝟙 (𝟙 _) :=
  ⟨_, _, _, (averaged h h' s t hd).exists_section h h' hG fun j =>
    let ⟨g, b, e⟩ := ht j
    ⟨(g, b), e⟩⟩

end FarTopology.Fusion.TwistedCentre

end
