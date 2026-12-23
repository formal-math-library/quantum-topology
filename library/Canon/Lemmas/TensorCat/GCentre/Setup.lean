import Canon.Lemmas.SemisimpleAbelian.Schur
import Canon.Lemmas.TensorCat.GCentre.Anchor
import Canon.Lemmas.TensorCat.Grading
import Canon.Lemmas.TensorCat.PivotalTrace
import Canon.TensorCat.GFusion

/-!
# Semisimplicity of a fusion graded category

* `Grading.IsGFusion.simples`: a chosen representative family of each component; these objects
  form a Schur class that covers every object, so idempotents split and all morphisms are
  regular.
* `Grading.IsGFusion.anchor`: in the pivotal case each component has an anchor, since a simple
  object has non-zero dimension.
-/

universe w w' v u

noncomputable section

namespace TensorCat.Grading.IsGFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {γ : Grading G C} (hγ : γ.IsGFusion k)

/-- The number of simple objects of degree `g`. -/
def rank (g : G) : ℕ :=
  (hγ.exists_simples g).choose

/-- A representative family of the simple objects of degree `g`. -/
def simples (g : G) : Fin (hγ.rank g) → C :=
  (hγ.exists_simples g).choose_spec.choose

theorem rank_pos (g : G) : 0 < hγ.rank g :=
  (hγ.exists_simples g).choose_spec.choose_spec.nonempty

theorem isRepresentativeSimples (g : G) :
    γ.IsRepresentativeSimples k g (hγ.simples g) :=
  (hγ.exists_simples g).choose_spec.choose_spec

/-- The chosen simple objects of all degrees. -/
def IsChosenSimple (X : C) : Prop :=
  ∃ (g : G) (i : Fin (hγ.rank g)), hγ.simples g i = X

theorem simples_id_ne_zero (g : G) (i : Fin (hγ.rank g)) : 𝟙 (hγ.simples g i) ≠ 0 := fun h => by
  have hinj := ((hγ.isRepresentativeSimples g).end_scalar i).1
  have h01 : algebraMap k (End (hγ.simples g i)) 1 = algebraMap k (End (hγ.simples g i)) 0 := by
    rw [map_one, map_zero]
    exact h
  exact one_ne_zero (hinj h01)

theorem end_eq_smul (g : G) (i : Fin (hγ.rank g)) (f : hγ.simples g i ⟶ hγ.simples g i) :
    ∃ c : k, f = c • 𝟙 (hγ.simples g i) := by
  obtain ⟨c, hc⟩ := ((hγ.isRepresentativeSimples g).end_scalar i).2 f
  exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩

/-- A non-zero morphism between chosen simple objects is an isomorphism. -/
theorem schur {S T : C} (hS : hγ.IsChosenSimple S) (hT : hγ.IsChosenSimple T) (t : S ⟶ T)
    (ht : t ≠ 0) : IsIso t := by
  obtain ⟨g, i, rfl⟩ := hS
  obtain ⟨h, j, rfl⟩ := hT
  by_cases hgh : g = h
  · subst hgh
    by_cases hij : i = j
    · subst hij
      obtain ⟨c, rfl⟩ := hγ.end_eq_smul g i t
      have hc : c ≠ 0 := fun h0 => ht (by rw [h0, zero_smul])
      exact ⟨⟨c⁻¹ • 𝟙 _, by simp [smul_smul, hc], by simp [smul_smul, hc]⟩⟩
    · exact absurd ((hγ.isRepresentativeSimples g).eq_zero i j hij t) ht
  · exact absurd (γ.eq_zero_of_ne hgh ((hγ.isRepresentativeSimples g).mem i)
      ((hγ.isRepresentativeSimples h).mem j) t) ht

/-- Every object is covered by finitely many chosen simple objects. -/
theorem exists_cover (X : C) :
    ∃ (n : ℕ) (S : Fin n → C) (ι : ∀ a, S a ⟶ X) (π : ∀ a, X ⟶ S a),
      (∀ a, hγ.IsChosenSimple (S a)) ∧ ∑ a, π a ≫ ι a = 𝟙 X := by
  classical
  obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  choose m s b' hb' e' using fun i =>
    (hγ.isRepresentativeSimples (d i)).exists_decomposition (Y i) (hY i)
  let E := (Fintype.equivFin (Σ i, Fin (m i))).symm
  refine ⟨_, fun a => hγ.simples (d (E a).1) (s _ (E a).2),
    fun a => (b' _).ι (E a).2 ≫ (e' (E a).1).some.inv ≫ b.ι (E a).1 ≫ e.inv,
    fun a => e.hom ≫ b.π (E a).1 ≫ (e' (E a).1).some.hom ≫ (b' _).π (E a).2,
    fun a => ⟨_, _, rfl⟩, ?_⟩
  rw [Equiv.sum_comp E (fun p : Σ i, Fin (m i) =>
      (e.hom ≫ b.π p.1 ≫ (e' p.1).some.hom ≫ (b' p.1).π p.2) ≫
        (b' p.1).ι p.2 ≫ (e' p.1).some.inv ≫ b.ι p.1 ≫ e.inv), Fintype.sum_sigma]
  have h : ∀ i, ∑ l, (e.hom ≫ b.π i ≫ (e' i).some.hom ≫ (b' i).π l) ≫
      (b' i).ι l ≫ (e' i).some.inv ≫ b.ι i ≫ e.inv = e.hom ≫ (b.π i ≫ b.ι i) ≫ e.inv := fun i => by
    calc _ = e.hom ≫ b.π i ≫ (e' i).some.hom ≫ (∑ l, (b' i).π l ≫ (b' i).ι l) ≫
          (e' i).some.inv ≫ b.ι i ≫ e.inv := by
          simp [Preadditive.sum_comp, Preadditive.comp_sum]
      _ = _ := by rw [IsBilimit.total (hb' i).some]; simp
  simp only [h, ← Preadditive.comp_sum, ← Preadditive.sum_comp, IsBilimit.total hb,
    Category.id_comp, Iso.hom_inv_id]

include hγ in
/-- Idempotents split in a fusion graded category. -/
theorem isIdempotentComplete : IsIdempotentComplete C := by
  have := hγ.hasFiniteBiproducts
  have := hasZeroObject_of_hasFiniteBiproducts C
  have := hasBinaryBiproducts_of_finite_biproducts C
  exact SemisimpleAbelian.isIdempotentComplete_of_schur C hγ.IsChosenSimple
    (fun hS hT => hγ.schur hS hT) hγ.exists_cover

include hγ in
/-- Every morphism of a fusion graded category is von Neumann regular. -/
theorem exists_regular {X Y : C} (f : X ⟶ Y) : ∃ g : Y ⟶ X, f ≫ g ≫ f = f :=
  SemisimpleAbelian.exists_regular_of_schur hγ.IsChosenSimple (fun hS hT => hγ.schur hS hT)
    hγ.exists_cover f

section Dim

variable [MonoidalPreadditive C] [MonoidalLinear k C]

include hγ in
/-- A simple object with a two-sided dual has a non-zero loop. -/
theorem rightTrace_id_ne_zero (V V' : C) [ExactPairing V V'] [ExactPairing V' V]
    (hV : 𝟙 V ≠ 0) (hend : ∀ f : V ⟶ V, ∃ c : k, f = c • 𝟙 V) :
    Pivotal.rightTrace V V' (𝟙 V) ≠ 0 := by
  intro h0
  obtain ⟨r, hr⟩ := hγ.exists_regular (η_ V V')
  have hη : η_ V V' ≠ 0 := fun h => hV (by
    have z := ExactPairing.evaluation_coevaluation V V'
    rw [h, MonoidalPreadditive.zero_whiskerRight, zero_comp] at z
    calc 𝟙 V = (λ_ V).inv ≫ ((λ_ V).hom ≫ (ρ_ V).inv) ≫ (ρ_ V).hom := by simp
      _ = 0 := by rw [← z]; simp)
  obtain ⟨c, hc⟩ := hend ((ρ_ V).inv ≫ V ◁ η_ V' V ≫ (α_ V V' V).inv ≫ r ▷ V ≫ (λ_ V).hom)
  have hr' : r = c • ε_ V' V := by
    calc r = 𝟙 _ ⊗≫ V ◁ (η_ V' V ▷ V' ⊗≫ V' ◁ ε_ V' V) ⊗≫ r ⊗≫ 𝟙 _ := by
          rw [ExactPairing.evaluation_coevaluation'']; monoidal
      _ = 𝟙 _ ⊗≫ V ◁ η_ V' V ▷ V' ⊗≫ ((V ⊗ V') ◁ ε_ V' V ≫ r ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
      _ = ((ρ_ V).inv ≫ V ◁ η_ V' V ≫ (α_ V V' V).inv ≫ r ▷ V ≫ (λ_ V).hom) ▷ V' ≫ ε_ V' V := by
          rw [whisker_exchange]; monoidal
      _ = _ := by rw [hc]; simp
  apply hη
  simp only [Pivotal.rightTrace, id_whiskerRight, Category.id_comp] at h0
  rw [← hr, hr', ← Category.assoc, Linear.comp_smul, h0, smul_zero, zero_comp]

/-- An anchor of each degree: a chosen simple object. -/
def anchor (g : G) : Anchor k γ g :=
  letI := PivotalCategoryB.leftDualPairing (hγ.simples g ⟨0, hγ.rank_pos g⟩)
  haveI hne := hγ.rightTrace_id_ne_zero (hγ.simples g ⟨0, hγ.rank_pos g⟩)
    ((hγ.simples g ⟨0, hγ.rank_pos g⟩)ᘁ : C) (hγ.simples_id_ne_zero g _) (hγ.end_eq_smul g _)
  haveI hex := hγ.unit_end.2 (Pivotal.rightTrace (hγ.simples g ⟨0, hγ.rank_pos g⟩)
    ((hγ.simples g ⟨0, hγ.rank_pos g⟩)ᘁ : C) (𝟙 _))
  { V := hγ.simples g ⟨0, hγ.rank_pos g⟩
    V' := ((hγ.simples g ⟨0, hγ.rank_pos g⟩)ᘁ : C)
    mem := (hγ.isRepresentativeSimples g).mem _
    pair := inferInstance
    pair' := inferInstance
    d := hex.choose
    d_ne_zero := fun h => hne (by
      refine hex.choose_spec.symm.trans ?_
      rw [h, map_zero])
    loop := hex.choose_spec.symm.trans (Algebra.algebraMap_eq_smul_one _) }

end Dim

end TensorCat.Grading.IsGFusion
