import Canon.Other.Proofs.Lemmas.Category.RegularSemisimple
import Canon.Other.Proofs.Lemmas.Category.Split.Abelian
import Canon.Other.Proofs.Lemmas.Category.Split.Semisimple

/-!
# Categories split by a family are semisimple abelian

In a linear category split by a family of absolutely simple objects every morphism has a
generalised inverse: it is chosen on the spaces of morphisms from each member of the family. An
idempotent complete such category with finite biproducts is therefore abelian and semisimple.
-/

open CategoryTheory CategoryTheory.Limits Module

namespace Canon

universe v u w

variable {k : Type*} [Field k]

/-- A linear map of vector spaces has a generalised inverse. -/
theorem LinearMap.exists_comp_comp_eq_self {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (L : V →ₗ[k] W) : ∃ g : W →ₗ[k] V, L ∘ₗ g ∘ₗ L = L := by
  obtain ⟨r, hr⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨q, hq⟩ := (LinearMap.range L).subtype.exists_leftInverse_of_injective
    (LinearMap.range L).ker_subtype
  refine ⟨r ∘ₗ q, LinearMap.ext fun x => ?_⟩
  have h1 : q (L x) = L.rangeRestrict x := LinearMap.congr_fun hq (L.rangeRestrict x)
  have h2 := congrArg Subtype.val (LinearMap.congr_fun hr (L.rangeRestrict x))
  simpa [h1] using h2

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] {ι : Type w} {s : ι → C}

/-- In a category split by a family every morphism has a generalised inverse. -/
theorem IsSplittingFamily.exists_generalisedInverse (h : IsSplittingFamily k s) {X Y : C}
    (f : X ⟶ Y) : ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  classical
  choose gi hgi using fun i =>
    LinearMap.exists_comp_comp_eq_self (Linear.rightComp k (s i) f)
  have nat : ∀ i j (a : s i ⟶ s j) (b : s j ⟶ Y), a ≫ gi j b = gi i (a ≫ b) := by
    intro i j a b
    by_cases hij : i = j
    · subst hij
      obtain ⟨c, rfl⟩ := h.exists_smul i a
      simp
    · simp [h.eq_zero i j hij a]
  obtain ⟨n, idx, u, v, huv⟩ := h.exists_sum_eq_id Y
  let g : Y ⟶ X := ∑ a, u a ≫ gi (idx a) (v a)
  have hg : ∀ i (w : s i ⟶ Y), w ≫ g = gi i w := fun i w => by
    conv_rhs => rw [← Category.comp_id w, ← huv]
    simp only [g, Preadditive.comp_sum, map_sum, ← Category.assoc, nat]
  refine ⟨g, ?_⟩
  obtain ⟨m, idx', u', v', huv'⟩ := h.exists_sum_eq_id X
  have key : ∀ a, v' a ≫ f ≫ g ≫ f = v' a ≫ f := fun a => by
    have h1 := hg _ (v' a ≫ f)
    have h2 := LinearMap.congr_fun (hgi (idx' a)) (v' a)
    change gi _ (v' a ≫ f) ≫ f = v' a ≫ f at h2
    rw [← h1] at h2
    simpa only [Category.assoc] using h2
  calc f ≫ g ≫ f = (∑ a, u' a ≫ v' a) ≫ f ≫ g ≫ f := by rw [huv', Category.id_comp]
    _ = (∑ a, u' a ≫ v' a) ≫ f := by simp [Preadditive.sum_comp, key]
    _ = f := by rw [huv', Category.id_comp]

/-- The spaces of morphisms of a category split by a family are finite-dimensional. -/
theorem IsSplittingFamily.finite_hom_all (h : IsSplittingFamily k s) (X Y : C) :
    Module.Finite k (X ⟶ Y) := by
  have := fun i => h.finite_hom i Y
  obtain ⟨n, idx, u, v, huv⟩ := h.exists_sum_eq_id X
  let Φ : (∀ a, s (idx a) ⟶ Y) →ₗ[k] (X ⟶ Y) :=
    ∑ a, (Linear.leftComp k Y (u a)).comp (LinearMap.proj a)
  refine Module.Finite.of_surjective Φ fun f => ⟨fun a => v a ≫ f, ?_⟩
  simp [Φ, ← Category.assoc, ← Preadditive.sum_comp, huv]

/-- An idempotent complete linear category with finite biproducts which is split by a family is
abelian. -/
@[instance_reducible]
noncomputable def IsSplittingFamily.abelian [IsIdempotentComplete C] [HasFiniteBiproducts C]
    (h : IsSplittingFamily k s) : Abelian C :=
  abelianOfGeneralisedInverse C fun f => h.exists_generalisedInverse f

/-- A category with a splitting family is semisimple. -/
theorem IsSplittingFamily.isSemisimpleCategory (h : IsSplittingFamily k s) :
    IsSemisimpleCategory C where
  isSemisimpleObject X := by
    obtain ⟨n, idx, b, hb, rfl⟩ := h.exists_fin_bicone X
    exact ⟨n, fun a => s (idx a), fun a => h.simple (idx a), b, hb, ⟨Iso.refl _⟩⟩
  isIso_of_ne_zero {X Y} _ _ {f} hf := by
    obtain ⟨i, ⟨e⟩⟩ := h.exists_iso_of_simple X
    obtain ⟨j, ⟨e'⟩⟩ := h.exists_iso_of_simple Y
    have hf' : e.inv ≫ f ≫ e'.hom ≠ 0 := fun h0 => hf (by
      simpa using congrArg (fun g => e.hom ≫ g ≫ e'.inv) h0)
    obtain rfl : i = j := by_contra fun hij => hf' (h.eq_zero i j hij _)
    obtain ⟨c, hc⟩ := h.exists_smul i (e.inv ≫ f ≫ e'.hom)
    have hc0 : c ≠ 0 := fun h0 => hf' (by rw [hc, h0, zero_smul])
    have : IsIso (e.inv ≫ f ≫ e'.hom) := by
      rw [hc]
      exact ⟨c⁻¹ • 𝟙 (s i), by simp [smul_smul, hc0], by simp [smul_smul, hc0]⟩
    have : f = e.hom ≫ (e.inv ≫ f ≫ e'.hom) ≫ e'.inv := by simp
    rw [this]
    infer_instance

/-- A category split by a finite family has finitely many classes of simple objects. -/
theorem IsSplittingFamily.finite_simpleClass [Finite ι] (h : IsSplittingFamily k s) :
    Finite (SimpleClass C) := by
  refine Finite.of_surjective (fun i => haveI := h.simple i; SimpleClass.mk (s i)) fun c => ?_
  obtain ⟨X, hX, rfl⟩ := c.mk_surjective
  obtain ⟨i, ⟨e⟩⟩ := h.exists_iso_of_simple X
  have := h.simple i
  exact ⟨i, SimpleClass.mk_eq_mk_iff.2 ⟨e.symm⟩⟩

end Canon
