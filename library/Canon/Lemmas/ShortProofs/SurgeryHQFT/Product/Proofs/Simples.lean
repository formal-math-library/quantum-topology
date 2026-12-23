/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Semisimple.FullImage
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Product.Span
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Product.Proofs.Value
import Canon.Lemmas.TensorCat.GCentre.Extend
import Canon.Lemmas.TensorCat.GFusion.NonDegenerate

/-!
# The simple objects of the `G`-centre of a modular crossed category

The products of representatives represent the simple objects of the `G`-centre. The unit is
isomorphic and not equal to the product of two units, so it replaces that one member.

## Main definitions

* `ShortProofs.SurgeryHQFT.prodSimples`: the products with the unit in its place.

## Main results

* `ShortProofs.SurgeryHQFT.isRepresentativeSet_prodSimples`
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple MonoidalCategory TensorCat
  DefectTQFT
open CategoryTheory.PivotalCategoryB (scalarDim scalarDim_eq_scalarTrace_id scalarTrace_zero)

universe w w' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C]

section Unit

variable (S : BraidedGCrossed k G C) {N : G → ℕ} (R : ∀ g, Fin (N g) → C) {N₁ : ℕ}
  (I : Fin N₁ → C) (hI : ∀ i, S.grading.component 1 (I i)) {u : Fin (N 1)} {u' : Fin N₁}
  (hu : R 1 u = 𝟙_ C) (hu' : I u' = 𝟙_ C)

open Classical in
/-- The products of representatives, with the unit in place of the product of two units. -/
def prodSimples (u : Fin (N 1)) (u' : Fin N₁) (g : G) (i : Fin (N g * N₁)) : S.grading.GCentre :=
  if (⟨g, i⟩ : Σ g, Fin (N g * N₁)) = ⟨1, finProdFinEquiv (u, u')⟩ then 𝟙_ S.grading.GCentre
  else prodReps S R I hI g i

include hu hu' in
theorem prodReps_unit :
    Nonempty (prodReps S R I hI 1 (finProdFinEquiv (u, u')) ≅ 𝟙_ S.grading.GCentre) := by
  have key : ∀ {U Y : C} (hY : S.grading.component 1 Y), U = 𝟙_ C → Y = 𝟙_ C →
      Nonempty (prodObj S U Y hY ≅ 𝟙_ S.grading.GCentre) := by
    rintro _ _ hY rfl rfl
    exact ⟨(prodUnit S hY).symm⟩
  exact key _ (by simp [hu]) (by simp [hu'])

include hu hu' in
/-- Each member is isomorphic to the product of representatives of its place. -/
theorem nonempty_prodSimples_iso (g : G) (i : Fin (N g * N₁)) :
    Nonempty (prodSimples S R I hI u u' g i ≅ prodReps S R I hI g i) := by
  unfold prodSimples
  split_ifs with h
  · obtain rfl : g = 1 := congrArg Sigma.fst h
    obtain rfl : i = finProdFinEquiv (u, u') := eq_of_heq (Sigma.mk.inj_iff.1 h).2
    exact (prodReps_unit S R I hI hu hu').map Iso.symm
  · exact ⟨Iso.refl _⟩

theorem prodSimples_unit : prodSimples S R I hI u u' 1 (finProdFinEquiv (u, u')) =
    𝟙_ S.grading.GCentre :=
  if_pos rfl

end Unit

variable [MonoidalPreadditive C] [MonoidalLinear k C] {S : BraidedGCrossed k G C}

/-- The products of morphisms of two pairs of objects without morphisms vanish. -/
theorem eq_zero_of_mem_prodSpan {U U' Y Y' : C} {hY : S.grading.component 1 Y}
    {hY' : S.grading.component 1 Y'} (h : ∀ (a : U ⟶ U') (b : Y ⟶ Y'), a = 0 ∨ b = 0)
    {f : prodObj S U Y hY ⟶ prodObj S U' Y' hY'} (hf : f ∈ prodSpan S hY hY') : f = 0 := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hx
    refine Grading.GCentre.hom_ext ?_
    rcases h a b with rfl | rfl <;> simp [MonoidalCategory.tensorHom_def] <;> rfl
  | zero => rfl
  | add x y _ _ hx hy => rw [hx, hy, add_zero]
  | smul c x _ hx => rw [hx, smul_zero]

variable [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsAlgClosed k]
  (hS : S.IsGModular)

include hS in
/-- A product of simple objects has only scalar endomorphisms. -/
theorem exists_eq_smul_prod {g : G} {U Y : C} (hU : S.grading.component g U)
    (hY : S.grading.component 1 Y) (hU' : ∀ f : U ⟶ U, ∃ c : k, f = c • 𝟙 U)
    (hY' : ∀ f : Y ⟶ Y, ∃ c : k, f = c • 𝟙 Y) (f : prodObj S U Y hY ⟶ prodObj S U Y hY) :
    ∃ c : k, f = c • 𝟙 (prodObj S U Y hY) := by
  induction mem_prodSpan hS hU hU hY hY f using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hx
    obtain ⟨c, rfl⟩ := hU' a
    obtain ⟨d, rfl⟩ := hY' b
    refine ⟨c * d, Grading.GCentre.hom_ext ?_⟩
    simp [MonoidalCategory.tensorHom_def, smul_smul, mul_comm c d]
    rfl
  | zero => exact ⟨0, (zero_smul k (𝟙 _)).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hy
    exact ⟨c + d, (add_smul c d _).symm⟩
  | smul r x _ hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ⟨r * c, smul_smul r c _⟩

variable {N : G → ℕ} {R : ∀ g, Fin (N g) → C}
  (hR : ∀ g, S.grading.IsRepresentativeSimples k g (R g)) {N₁ : ℕ} {I : Fin N₁ → C}
  (hI : S.grading.IsRepresentativeSimples k 1 I) {u : Fin (N 1)} {u' : Fin N₁}
  (hu : R 1 u = 𝟙_ C) (hu' : I u' = 𝟙_ C)

include hS hR in
theorem prodReps_end (g : G) (i : Fin (N g * N₁))
    (f : prodReps S R I hI.mem g i ⟶ prodReps S R I hI.mem g i) :
    ∃ c : k, f = c • 𝟙 (prodReps S R I hI.mem g i) := by
  refine exists_eq_smul_prod hS ((hR g).mem _) (hI.mem _) (fun f => ?_) (fun f => ?_) f
  · obtain ⟨c, hc⟩ := ((hR g).end_scalar _).2 f
    exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩
  · obtain ⟨c, hc⟩ := (hI.end_scalar _).2 f
    exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩

omit [IsAlgClosed k] in
include hS hR in
theorem prodReps_id_ne_zero (g : G) (i : Fin (N g * N₁)) :
    𝟙 (prodReps S R I hI.mem g i) ≠ 0 := fun h => by
  let _ := Grading.GCentre.rightRigid S.grading
  let _ := Grading.GCentre.pivotal S.grading
  have hs : ∀ {X : C}, Function.Bijective (algebraMap k (End X)) → scalarDim k X ≠ 0 :=
    fun hX => hS.1.scalarDim_ne_zero (Grading.id_ne_zero_of_end_bijective hX) fun f => by
      obtain ⟨c, hc⟩ := hX.2 f
      exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩
  refine mul_ne_zero (hs ((hR g).end_scalar (finProdFinEquiv.symm i).1))
    (hs (hI.end_scalar (finProdFinEquiv.symm i).2)) ?_
  rw [← scalarDim_prodObj S hS.1 _ _ (hI.mem _), scalarDim_eq_scalarTrace_id]
  exact (congrArg _ h).trans (scalarTrace_zero k _)

include hS hR in
theorem prodReps_eq_zero (g : G) (i j : Fin (N g * N₁)) (hij : i ≠ j)
    (f : prodReps S R I hI.mem g i ⟶ prodReps S R I hI.mem g j) : f = 0 := by
  refine eq_zero_of_mem_prodSpan (fun a b => ?_)
    (mem_prodSpan hS ((hR g).mem _) ((hR g).mem _) (hI.mem _) (hI.mem _) f)
  by_cases h : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
  · exact .inr (hI.eq_zero _ _
      (fun h' => hij (finProdFinEquiv.symm.injective (Prod.ext h h'))) b)
  · exact .inl ((hR g).eq_zero _ _ h a)

variable [IsIdempotentComplete C]

include hS hR hu hu' in
/-- **The products of representatives**, with the unit in its place, form a representative set
of the `G`-centre. -/
theorem isRepresentativeSet_prodSimples :
    (Grading.GCentre.grading S.grading).IsRepresentativeSet k (fun g => N g * N₁)
      (prodSimples S R I hI.mem u u') := by
  let e := fun g i => (nonempty_prodSimples_iso S R I hI.mem hu hu' g i).some
  have hend : ∀ g i (f : prodSimples S R I hI.mem u u' g i ⟶ prodSimples S R I hI.mem u u' g i),
      ∃ c : k, f = c • 𝟙 (prodSimples S R I hI.mem u u' g i) := fun g i f => by
    obtain ⟨c, hc⟩ := prodReps_end hS hR hI g i ((e g i).inv ≫ f ≫ (e g i).hom)
    refine ⟨c, (cancel_epi (e g i).inv).1 ((cancel_mono (e g i).hom).1 ?_)⟩
    simp [hc]
  have horth : ∀ g i j, i ≠ j → ∀ f : prodSimples S R I hI.mem u u' g i ⟶
      prodSimples S R I hI.mem u u' g j, f = 0 := fun g i j hij f => by
    refine (cancel_epi (e g i).inv).1 ((cancel_mono (e g j).hom).1 ?_)
    simp [prodReps_eq_zero hS hR hI g i j hij ((e g i).inv ≫ f ≫ (e g j).hom)]
  refine Grading.isRepresentativeSet_of_components (fun g => Nat.mul_pos (hR g).nonempty hI.nonempty)
    ⟨_, prodSimples_unit S R I hI.mem⟩ (fun g i => ?_) (fun g i => ⟨fun a b hab => ?_, fun f => ?_⟩)
    horth fun g Z hZ => ?_
  · exact (S.grading.component g).prop_of_iso
      ((Grading.GCentre.forget S.grading).mapIso (e g i).symm)
      (prodReps_mem S R I hI.mem (fun g => (hR g).mem) g i)
  · refine smul_left_injective k (fun h => prodReps_id_ne_zero hS hR hI g i ?_)
      ((Algebra.algebraMap_eq_smul_one a).symm.trans
        (hab.trans (Algebra.algebraMap_eq_smul_one b)))
    rw [← (e g i).inv_hom_id, ← Category.id_comp (e g i).hom]
    exact (congrArg ((e g i).inv ≫ · ≫ (e g i).hom) h).trans (by simp)
  · obtain ⟨c, rfl⟩ := hend g i f
    exact ⟨c, Algebra.algebraMap_eq_smul_one c⟩
  · obtain ⟨n, A, B, hA, hB, p, q, hpq⟩ := exists_split_prod hS Z hZ
    have dA := fun i => ((hR g).nonempty_decomposition (hA i)).some
    have dB := fun i => (hI.nonempty_decomposition (hB i)).some
    let T := Σ i, Fin (dA i).n × Fin (dB i).n
    let idx : T → Fin (N g * N₁) := fun t =>
      finProdFinEquiv ((dA t.1).idx t.2.1, (dB t.1).idx t.2.2)
    have hidx : ∀ t : T, prodObj S (R g ((dA t.1).idx t.2.1)) (I ((dB t.1).idx t.2.2))
        (hI.mem _) = prodReps S R I hI.mem g (idx t) := fun t => by
      simp [idx, prodReps]
    have hsum : ∑ t : T, (p t.1 ≫ prodMap S (hB t.1) (hI.mem _) ((dA t.1).π t.2.1)
          ((dB t.1).π t.2.2) ≫ eqToHom (hidx t) ≫ (e g (idx t)).inv) ≫
        (e g (idx t)).hom ≫ eqToHom (hidx t).symm ≫
          prodMap S (hI.mem _) (hB t.1) ((dA t.1).ι t.2.1) ((dB t.1).ι t.2.2) ≫ q t.1 = 𝟙 Z := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, prodMap_comp_assoc]
      rw [← hpq, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type]
      refine Eq.trans ?_ (congrArg (p i ≫ ·) (Category.id_comp (q i)))
      rw [← prodMap_id S (hB i), ← (dA i).total, ← (dB i).total, prodMap_sum]
      simp only [Preadditive.sum_comp, Preadditive.comp_sum]
    obtain ⟨D⟩ := Decomposition.nonempty_of_sum_comp_eq_id (k := k)
      (fun i j hij => ⟨fun a b => (horth g i j hij a).trans (horth g i j hij b).symm⟩) (hend g)
      idx _ _ hsum
    let b : Bicone fun l => prodSimples S R I hI.mem u u' g (D.idx l) :=
      { pt := Z
        π := D.π
        ι := D.ι
        ι_π := fun l l' => by
          by_cases h : l = l'
          · subst h
            simpa using D.ι_π l
          · rw [dif_neg h]
            exact D.ι_π_ne l l' h }
    exact ⟨D.n, D.idx, b, ⟨isBilimitOfTotal b D.total⟩, ⟨Iso.refl Z⟩⟩

end ShortProofs.SurgeryHQFT

end
