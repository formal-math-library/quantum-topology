/-
Ends and coefficients of natural isomorphisms of graded 2-vector spaces.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Coefficients

/-!
# Ends and coefficients

An isomorphism between 1-morphisms of graded 2-vector spaces matches the ends of their basis
vectors, so an equivalence has one basis vector at each summand, and a monomial isomorphism has
nonzero coefficients.

(These facts are kept here, as the modules of the centre of `2Vect` that also have them cannot be
imported together with the recognition of pointed fusion 2-categories.)

* `FarTopology.Fusion.exists_ends`, `FarTopology.Fusion.bijective_of_equivalence`.
* `FarTopology.Fusion.coeff_eq_of_monoHom_eq`, `FarTopology.Fusion.coeff_ne_zero`.
-/

universe u v

open CategoryTheory Bicategory HigherFusion HigherFusion.GradedTwoVect
open scoped Classical

noncomputable section

namespace FarTopology.Fusion

variable {k : Type u} [Field k]

section Ends

variable {G : Type v} {X Y : GradedTwoVect k G} {f g : X ⟶ Y}

/-- An isomorphism matches every basis vector with one of the same ends. -/
theorem exists_ends (e : f ≅ g) (b : f.basis) :
    ∃ c, g.src c = f.src b ∧ g.tgt c = f.tgt b := by
  by_contra h
  have h1 : (e.hom ≫ e.inv).mat b b = (1 : k) := by rw [e.hom_inv_id, id_mat, if_pos rfl]
  rw [comp_mat, Finset.sum_eq_zero fun c _ => ?_] at h1
  · exact zero_ne_one h1
  · rw [e.hom.mat_eq_zero b c fun he => h ⟨c, he.1.symm, he.2.symm⟩, zero_mul]

/-- Isomorphic 1-morphisms have one basis vector for each pair of ends together. -/
theorem ends_injective (e : f ≅ g) (hf : Function.Injective fun b => (f.src b, f.tgt b)) :
    Function.Injective fun c => (g.src c, g.tgt c) := by
  have key : ∀ c, ∃ b, e.inv.mat c b ≠ 0 ∧ e.hom.mat b c ≠ 0 := fun c => by
    by_contra h
    have h1 : (e.inv ≫ e.hom).mat c c = (1 : k) := by rw [e.inv_hom_id, id_mat, if_pos rfl]
    rw [comp_mat, Finset.sum_eq_zero fun b _ => ?_] at h1
    · exact zero_ne_one h1
    · by_contra hne
      exact h ⟨b, left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩
  intro c d hcd
  by_contra hne
  obtain ⟨b, hb, -⟩ := key c
  obtain ⟨b', -, hb'⟩ := key d
  obtain ⟨hb₁, hb₂⟩ := e.inv.ends hb
  obtain ⟨hb'₁, hb'₂⟩ := e.hom.ends hb'
  have hbb' : b' = b := hf (Prod.ext
    ((hb'₁.trans (congrArg Prod.fst hcd).symm).trans hb₁)
    ((hb'₂.trans (congrArg Prod.snd hcd).symm).trans hb₂))
  have h0 : (e.inv ≫ e.hom).mat c d = (0 : k) := by rw [e.inv_hom_id, id_mat, if_neg hne]
  rw [comp_mat, Finset.sum_eq_single b (fun b₂ _ hb₂' => ?_) (by simp)] at h0
  · exact mul_ne_zero hb (hbb' ▸ hb') h0
  · by_contra hne'
    obtain ⟨h₁, h₂⟩ := e.inv.ends (left_ne_zero_of_mul hne')
    exact hb₂' (hf (Prod.ext (h₁.symm.trans hb₁) (h₂.symm.trans hb₂)))

/-- A 1-morphism isomorphic to an identity has one basis vector at each summand, none between
two different ones. -/
theorem ends_of_iso_id {P : X ⟶ X} (e : 𝟙 X ≅ P) :
    (∀ p, P.src p = P.tgt p) ∧ Function.Bijective P.src := by
  have hd : ∀ p, P.src p = P.tgt p := fun p => by
    obtain ⟨x, hx₁, hx₂⟩ := exists_ends e.symm p
    exact hx₁.symm.trans hx₂
  refine ⟨hd, fun p q h => ends_injective e (fun _ _ h => congrArg Prod.fst h)
      (Prod.ext h ((hd p).symm.trans (h.trans (hd q)))), fun x => ?_⟩
  obtain ⟨p, hp, -⟩ := exists_ends e x
  exact ⟨p, hp⟩

/-- An equivalence has one basis vector at each summand of either end. -/
theorem bijective_of_equivalence (e : Bicategory.Equivalence X Y) :
    Function.Bijective e.hom.src ∧ Function.Bijective e.hom.tgt := by
  obtain ⟨hd, hi, hs⟩ := ends_of_iso_id e.unit
  obtain ⟨hd', hi', hs'⟩ := ends_of_iso_id e.counit.symm
  have ex : ∀ φ : e.hom.basis, ∃ ψ : e.inv.basis, e.hom.tgt φ = e.inv.src ψ := fun φ => by
    obtain ⟨p, hp⟩ := hs' (e.hom.tgt φ)
    exact ⟨p.fst, hp.symm⟩
  refine ⟨⟨fun φ φ' h => ?_, fun x => ?_⟩, ⟨fun φ φ' h => ?_, fun y => ?_⟩⟩
  · obtain ⟨ψ, hψ⟩ := ex φ
    obtain ⟨ψ', hψ'⟩ := ex φ'
    exact congrArg Meet.fst (hi (a₁ := Meet.mk φ ψ hψ) (a₂ := Meet.mk φ' ψ' hψ') h)
  · obtain ⟨p, hp⟩ := hs x
    exact ⟨p.fst, hp⟩
  · obtain ⟨ψ, hψ⟩ := ex φ
    refine congrArg Meet.fst (hi (a₁ := Meet.mk φ ψ hψ) (a₂ := Meet.mk φ' ψ (h.symm.trans hψ)) ?_)
    exact (hd (Meet.mk φ ψ hψ)).trans (hd (Meet.mk φ' ψ (h.symm.trans hψ))).symm
  · obtain ⟨p, hp⟩ := hs' y
    exact ⟨p.snd, ((hd' p).symm.trans hp)⟩

end Ends

section Coefficients

variable {G : Type v} {X Y : GradedTwoVect k G} {f g : X ⟶ Y}

/-- Equal monomial matrices have equal coefficients where one of them does not vanish. -/
theorem coeff_eq_of_monoHom_eq {e e' : f.basis ≃ g.basis} {c c' : f.basis → k} {hs ht hs' ht'}
    (h : monoHom e c hs ht = monoHom e' c' hs' ht') (b : f.basis) (hb : c b ≠ 0) :
    c b = c' b := by
  have h' : c b = (monoHom e' c' hs' ht').mat b (e b) := by
    rw [← h, monoHom_mat_apply]
  change c b = ite _ _ _ at h'
  split_ifs at h' with he
  · exact h'
  · exact absurd h' hb

/-- The coefficients of a monomial isomorphism are nonzero. -/
theorem coeff_ne_zero {e : f.basis ≃ g.basis} {c : f.basis → k} {hs ht} (φ : f ≅ g)
    (h : φ.hom = monoHom e c hs ht) (b : f.basis) : c b ≠ 0 := by
  intro hc
  have h1 : (φ.hom ≫ φ.inv).mat b b = (1 : k) := by rw [φ.hom_inv_id, id_mat, if_pos rfl]
  rw [h, monoHom_comp_mat, hc, zero_mul] at h1
  exact zero_ne_one h1

end Coefficients

end FarTopology.Fusion

end
