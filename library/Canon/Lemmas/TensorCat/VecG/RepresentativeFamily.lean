import Canon.TensorCat.GFusion
import Canon.Lemmas.TensorCat.GradingDual
import Canon.Lemmas.TensorCat.VecG.Grading
import Canon.Lemmas.TensorCat.VecG.Pivotal

/-!
# Representative families of the components of a grading of `Vec_G^ω`

For the grading of `TensorCat.VecG k ω` along a homomorphism `φ : G →* Z`, a family representing
the simple objects of the component of `z` (`TensorCat.Grading.IsRepresentativeSimples`) is, up
to a bijection of the indices, the family of the lines of the elements of the fibre over `z`.

* `TensorCat.VecG.isRepresentativeSimples_fibre`, `TensorCat.VecG.isGFusion_gradingOfHom`: the lines
  over a fibre represent its component, so that a surjection from a finite group gives a fusion
  graded category.
* `TensorCat.VecG.subsingleton_ι_of_end_scalar`: an object with scalar endomorphisms has at most
  one basis vector.
* `TensorCat.VecG.exists_equiv_fibre`: the bijection with the fibre.
-/

universe u v w

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat.VecG

variable {k : Type u} [Field k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {Z : Type w} [Group Z]

/-- An object with scalar endomorphisms has at most one basis vector. -/
theorem subsingleton_ι_of_end_scalar {X : VecG k ω}
    (h : Function.Surjective (algebraMap k (End X))) : Subsingleton X.ι := by
  refine ⟨fun i j => by_contra fun hij => ?_⟩
  obtain ⟨c, hc⟩ := h (proj X i ≫ incl X i)
  rw [Algebra.algebraMap_eq_smul_one] at hc
  have hi : c * mat (𝟙 X) i i = mat (proj X i ≫ incl X i) i i :=
    congrArg (fun f => mat f i i) hc
  have hj : c * mat (𝟙 X) j j = mat (proj X i ≫ incl X i) j j :=
    congrArg (fun f => mat f j j) hc
  rw [mat_proj_comp_incl, if_pos rfl, if_pos rfl] at hi
  rw [mat_proj_comp_incl, if_neg (Ne.symm hij)] at hj
  rw [mat_id_apply_self, mul_one] at hi hj
  exact one_ne_zero (hi.symm.trans hj)

/-- A representative family of the component of `z` in `Vec_G^ω` graded along `φ` corresponds
to the fibre of `φ` over `z`: every member has one basis vector, of the degree of the
corresponding element. -/
theorem exists_equiv_fibre (φ : G →* Z) (z : Z) {n : ℕ} {S : Fin n → VecG k ω}
    (h : (gradingOfHom (k := k) (ω := ω) φ).IsRepresentativeSimples k z S) :
    ∃ e : Fin n ≃ {g : G // φ g = z},
      ∀ i, (∃ a : (S i).ι, ∀ b, b = a) ∧ ∀ a : (S i).ι, (S i).deg a = (e i).1 := by
  have hne : ∀ i, Nonempty (S i).ι := fun i => nonempty_ι_of_not_isZero fun hz =>
    one_ne_zero ((h.end_scalar i).1 (hz.eq_of_src (algebraMap k (End (S i)) 1) _))
  have hsub : ∀ i, Subsingleton (S i).ι := fun i =>
    subsingleton_ι_of_end_scalar (h.end_scalar i).2
  choose a ha using fun i => (hne i).elim fun a => (⟨a, fun b => (hsub i).elim b a⟩ :
    ∃ a : (S i).ι, ∀ b, b = a)
  let d : Fin n → {g : G // φ g = z} := fun i => ⟨(S i).deg (a i), h.mem i (a i)⟩
  have hinj : Function.Injective d := fun i j hd => by
    by_contra hij
    have hd' : (S i).deg (a i) = (S j).deg (a j) := congrArg Subtype.val hd
    have h0 := h.eq_zero i j hij
      (proj (S i) (a i) ≫ eqToHom (congrArg (single k ω) hd') ≫ incl (S j) (a j))
    have h1 := congrArg (fun f => incl (S i) (a i) ≫ f ≫ proj (S j) (a j)) h0
    simp only [Category.assoc, incl_proj, Category.comp_id, comp_zero, zero_comp] at h1
    rw [← Category.assoc, incl_proj, Category.id_comp] at h1
    exact id_single_ne_zero ((S i).deg (a i))
      (calc 𝟙 (single k ω ((S i).deg (a i)))
          = eqToHom (congrArg (single k ω) hd') ≫ eqToHom (congrArg (single k ω) hd').symm :=
            ((eqToHom_trans _ _).trans (eqToHom_refl _ rfl)).symm
        _ = 0 := by rw [h1, zero_comp])
  have hsurj : Function.Surjective d := fun g => by
    obtain ⟨m, s, b, ⟨hb⟩, ⟨e⟩⟩ := h.exists_decomposition (single k ω g.1) (fun _ => g.2)
    by_contra hne'
    have hz : ∀ t, e.hom ≫ b.π t = 0 := fun t => hom_ext fun _ c =>
      mat_eq_zero _ fun hg => hne' ⟨s t, Subtype.ext (by
        change (S (s t)).deg (a (s t)) = g.1
        rw [← ha (s t) c]
        exact hg.symm)⟩
    refine id_single_ne_zero (k := k) (ω := ω) g.1 ?_
    calc 𝟙 (single k ω g.1) = e.hom ≫ (∑ t, b.π t ≫ b.ι t) ≫ e.inv := by
          rw [IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id]
      _ = 0 := by simp [Preadditive.comp_sum, Preadditive.sum_comp, reassoc_of% hz]
  exact ⟨Equiv.ofBijective d ⟨hinj, hsurj⟩,
    fun i => ⟨⟨a i, ha i⟩, fun b => congrArg (S i).deg (ha i b)⟩⟩

/-- The lines over a fibre have scalar endomorphisms, are orthogonal and sum to every object of
that degree. -/
theorem fibre_component (φ : G →* Z) (z : Z) {n : ℕ} (e : {g : G // φ g = z} ≃ Fin n) :
    (∀ i, Function.Bijective (algebraMap k (End (single k ω (e.symm i).1)))) ∧
    (∀ i j, i ≠ j → ∀ f : single k ω (e.symm i).1 ⟶ single k ω (e.symm j).1, f = 0) ∧
    ∀ X, (gradingOfHom (k := k) (ω := ω) φ).component z X → ∃ (m : ℕ) (s : Fin m → Fin n)
      (b : Bicone fun a => single k ω (e.symm (s a)).1),
        Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  refine ⟨fun i => ?_,
    fun i j hij f => single_hom_eq_zero (fun h => hij (e.symm.injective (Subtype.ext h))) f,
    fun X hX => ?_⟩
  · rw [show ⇑(algebraMap k (End (single k ω (e.symm i).1))) =
      ⇑(singleEndEquiv (ω := ω) (e.symm i).1).symm from
        funext fun a => Algebra.algebraMap_eq_smul_one a]
    exact (singleEndEquiv _).symm.bijective
  · obtain ⟨m, g, b, hg, hb, hX'⟩ := exists_decomposition_single X
    have hz : ∀ a, φ (g a) = z := fun a => by
      obtain ⟨i, hi⟩ := hg a
      rw [hi]; exact hX i
    refine ⟨m, fun a => e ⟨g a, hz a⟩, ?_⟩
    have he : (fun a => single k ω (e.symm (e ⟨g a, hz a⟩)).1) = fun a => single k ω (g a) :=
      funext fun a => by rw [Equiv.symm_apply_apply]
    rw [he]
    exact ⟨b, hb, hX'⟩

/-- The lines over all fibres of a surjection from a finite group form a representative set. -/
theorem isRepresentativeSet_fibres [Finite G] (φ : G →* Z) (hφ : Function.Surjective φ) :
    (gradingOfHom (k := k) (ω := ω) φ).IsRepresentativeSet k
      (fun z => Nat.card {g : G // φ g = z})
      fun z i => single k ω ((Finite.equivFin {g : G // φ g = z}).symm i).1 :=
  Grading.isRepresentativeSet_of_components
    (fun z => (hφ z).elim fun g hg => Fin.pos (Finite.equivFin {g : G // φ g = z} ⟨g, hg⟩))
    ⟨Finite.equivFin _ ⟨1, map_one φ⟩, by rw [Equiv.symm_apply_apply]; rfl⟩
    (fun z i _ => ((Finite.equivFin {g : G // φ g = z}).symm i).2)
    (fun z => (fibre_component φ z _).1) (fun z => (fibre_component φ z _).2.1)
    (fun z => (fibre_component φ z _).2.2)

/-- Where the grading is along a surjection from a finite group, the lines over a fibre are the
part of that degree of a representative set. -/
theorem isRepresentativeSimples_fibre [Finite G] (φ : G →* Z) (hφ : Function.Surjective φ)
    (z : Z) {n : ℕ} (e : {g : G // φ g = z} ≃ Fin n) :
    (gradingOfHom (k := k) (ω := ω) φ).IsRepresentativeSimples k z
      (fun i => single k ω (e.symm i).1) :=
  (isRepresentativeSet_fibres φ hφ).isRepresentativeSimples_of_component
    ((hφ z).elim fun g hg => Fin.pos (e ⟨g, hg⟩))
    (fun hz => ⟨e ⟨1, by rw [map_one, hz]⟩, by rw [Equiv.symm_apply_apply]; rfl⟩)
    (fun i _ => (e.symm i).2) (fibre_component φ z e).1 (fibre_component φ z e).2.1
    (fibre_component φ z e).2.2

/-- `Vec_G^ω` graded along a surjection from a finite group is fusion graded. -/
theorem isGFusion_gradingOfHom [Finite G] (φ : G →* Z) (hφ : Function.Surjective φ) :
    (gradingOfHom (k := k) (ω := ω) φ).IsGFusion k :=
  ⟨VecG.instMonoidalLinear k ω, (gradingOfHom φ).dual_mem, inferInstance, _, _,
    isRepresentativeSet_fibres φ hφ⟩

end TensorCat.VecG
