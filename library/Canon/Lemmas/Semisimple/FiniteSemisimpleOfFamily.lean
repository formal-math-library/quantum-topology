/-
A category with a finite Hom-orthogonal family of which every object is a sum is finite
semisimple.
-/
import Canon.CategoryTheory.Monoidal.Fusion.GlobalDimension
import Canon.Lemmas.Semisimple.FullImage

/-!
# Finite semisimple categories from a finite family

A linear category with finite biproducts and finite-dimensional morphism spaces is finite
semisimple when a finite Hom-orthogonal family of non-zero objects with scalar endomorphisms has
every object as a finite direct sum.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple

universe w v u u'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C] {k : Type w} [Field k] [Linear k C]

/-- A linear category with finite biproducts is finite semisimple when it has
finite-dimensional morphism spaces and a finite Hom-orthogonal family of non-zero objects with
scalar endomorphisms of which every object is a finite direct sum.  Idempotents split: the image
of one is the direct sum of an orthonormal system through members of the family. -/
theorem isFiniteSemisimpleCategory_of_family [HasFiniteBiproducts C]
    (hfin : ∀ A B : C, FiniteDimensional k (A ⟶ B)) {I : Type u'} [Finite I] {X : I → C}
    (o : HomOrthogonal X) (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hdec : ∀ A : C, Nonempty (Decomposition X A)) : IsFiniteSemisimpleCategory C k := by
  classical
  obtain ⟨-, hsimple, -, hall⟩ := isSemisimple_of_forall_decomposition o hs h0 hdec
  refine
    { isSemisimpleObject := fun A => ?_
      comp_ne_zero := fun {A B D} hA hB hD f g hf hg => ?_
      out := HasFiniteBiproducts.out
      idempotents_split := fun A q hq => ?_
      finiteDimensional_hom := hfin
      finite_simpleClasses := ?_ }
  · obtain ⟨D⟩ := hdec A
    obtain ⟨b, hb, hbil⟩ := D.exists_bicone
    exact ⟨D.n, fun j => X (D.idx j), b, fun j => hsimple _, hbil, ⟨eqToIso hb⟩⟩
  · intro h
    obtain ⟨i, ⟨a⟩⟩ := hall A hA
    obtain ⟨j, ⟨b⟩⟩ := hall B hB
    have hne : a.inv ≫ f ≫ b.hom ≠ 0 := fun h' => hf (by
      simpa using congrArg (fun t => a.hom ≫ t ≫ b.inv) h')
    obtain rfl : i = j := by
      by_contra hij
      exact hne (o.eq_zero hij _)
    obtain ⟨c, hc⟩ := hs i (a.inv ≫ f ≫ b.hom)
    have hc0 : c ≠ 0 := fun hc0 => hne (by rw [hc, hc0, zero_smul])
    have hf' : f = c • (a.hom ≫ b.inv) := by
      simpa using congrArg (fun t => a.hom ≫ t ≫ b.inv) hc
    rw [hf', Linear.smul_comp, smul_eq_zero, or_iff_right hc0] at h
    exact hg (by simpa using congrArg (fun t => b.hom ≫ a.inv ≫ t) h)
  · obtain ⟨D⟩ := hdec A
    obtain ⟨T, hT, idx, a, b, hab, hab', hsum⟩ :=
      exists_orthonormal_of_sum_comp_of_finset o hs D.idx Finset.univ q (fun j => q ≫ D.π j)
        (fun j => D.ι j ≫ q) hq (by
          rw [show ∑ j, (q ≫ D.π j) ≫ D.ι j ≫ q = q ≫ (∑ j, D.π j ≫ D.ι j) ≫ q by
            simp [Preadditive.sum_comp, Preadditive.comp_sum], D.total, Category.id_comp, hq])
    refine ⟨⨁ fun t => X (idx t), biproduct.desc a, biproduct.lift b, ?_, ?_⟩
    · refine biproduct.hom_ext' _ _ fun t => biproduct.hom_ext _ _ fun s => ?_
      rw [biproduct.ι_desc_assoc, Category.comp_id, Category.assoc, biproduct.lift_π,
        biproduct.ι_π]
      by_cases h : t = s
      · subst h
        simp [hab]
      · simp [hab' t s h, h]
    · rw [biproduct.lift_desc, hsum]
  · refine Finite.of_surjective
      (fun i => (⟨⟦X i⟧, ?_⟩ : {x : Quotient (isIsomorphicSetoid C) // Simple x.out})) ?_
    · have := hsimple i
      exact Simple.of_iso (Quotient.mk_out (s := isIsomorphicSetoid C) (X i)).some
    · rintro ⟨x, hx⟩
      obtain ⟨i, ⟨e⟩⟩ := hall x.out hx
      exact ⟨i, Subtype.ext ((Quotient.sound (show (isIsomorphicSetoid C).r _ _ from ⟨e.symm⟩)).trans
        (Quotient.out_eq x))⟩

end CategoryTheory
