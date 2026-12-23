import Canon.Lemmas.LanglandsTheory.Kashiwara.OfEquations

/-!
# The locus where one point is mapped to another

Let `Z` be a prestack. If finitely many functions tell where one point of `Z` is mapped to another
one, then the points of a prestack `W` on which two maps to `Z` agree are a closed part of `W`. This
may be checked after restriction to closed subschemes.

## Main results

* `MainEquivalence.exists_closed_point`: the restriction of a point to a closed subscheme.
* `MainEquivalence.cutOut_avoiding_hom`: the closed part where two maps agree.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry
open LanglandsTheory.Kashiwara (CutOut avoiding cutOut_avoiding)

namespace MainEquivalence

variable {k : Type u} [CommRing k] {W Z : ClassicalPrestack k}

/-- **Points restrict to closed subschemes**, and maps along which the equations vanish factor
through the restriction. -/
theorem exists_closed_point (b : Z.obj) (t : Set (Z.p.obj b)) :
    ∃ (c : Z.obj) (ψ : b ⟶ c), Function.Surjective (Z.p.map ψ).hom ∧
      (∀ x ∈ t, (Z.p.map ψ).hom x = 0) ∧ ∀ {b' : Z.obj} (β : b ⟶ b'),
        (∀ x ∈ t, (Z.p.map β).hom x = 0) → ∃ χ : c ⟶ b', ψ ≫ χ = β := by
  let q : Z.p.obj b ⟶ CommAlgCat.of k ((Z.p.obj b : Type u) ⧸ Ideal.span t) :=
    CommAlgCat.ofHom (Ideal.Quotient.mkₐ k _)
  obtain ⟨c, ψ, hψ⟩ := Z.exists_lift b q
  have hc : Z.p.obj c = _ := IsHomLift.codomain_eq Z.p q ψ
  have h₁ (x : Z.p.obj b) : (Z.p.map ψ).hom x = (eqToHom hc.symm).hom (q.hom x) :=
    congrArg (fun f => f.hom x) ((IsHomLift.fac' Z.p q ψ).trans (Category.id_comp _))
  have h₂ := ConcreteCategory.bijective_of_isIso (eqToHom hc.symm)
  have hs : Function.Surjective (Z.p.map ψ).hom := fun y => by
    obtain ⟨y, rfl⟩ := h₂.2 y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨x, h₁ x⟩
  have hI (x : Z.p.obj b) : (Z.p.map ψ).hom x = 0 ↔ x ∈ Ideal.span t := by
    rw [h₁]
    exact (map_eq_zero_iff (eqToHom hc.symm).hom h₂.1).trans Ideal.Quotient.eq_zero_iff_mem
  refine ⟨c, ψ, hs, fun x hx => (hI x).2 (Ideal.subset_span hx), fun {b'} β hβ => ?_⟩
  have hle : Ideal.span t ≤ RingHom.ker (Z.p.map β).hom := Ideal.span_le.2 hβ
  obtain ⟨χ, hχ, -⟩ := ClassicalPrestack.existsUnique_factor Z ψ β (CommAlgCat.ofHom
    ((Z.p.map ψ).hom.liftOfSurjective hs (Z.p.map β).hom fun x hx => hle ((hI x).1 hx)))
    (CommAlgCat.hom_ext (AlgHom.liftOfSurjective_comp ..))
  exact ⟨χ, hχ.2⟩

/-- **The locus where one point is mapped to another** is closed if it lies in a closed locus and is
closed there. -/
theorem exists_finset_hom_of_closed {a b : Z.obj} (i : Z.p.obj a ⟶ Z.p.obj b)
    (t₀ : Finset (Z.p.obj b))
    (h₀ : ∀ {b' : Z.obj} (β : b ⟶ b') (f : a ⟶ b'), Z.p.map f = i ≫ Z.p.map β →
      ∀ x ∈ t₀, (Z.p.map β).hom x = 0)
    (h₁ : ∀ {c : Z.obj} (ψ : b ⟶ c), (∀ x ∈ t₀, (Z.p.map ψ).hom x = 0) →
      ∃ t : Finset (Z.p.obj c), ∀ {b' : Z.obj} (β : c ⟶ b'),
        (∃ f : a ⟶ b', Z.p.map f = (i ≫ Z.p.map ψ) ≫ Z.p.map β) ↔
          ∀ x ∈ t, (Z.p.map β).hom x = 0) :
    ∃ t : Finset (Z.p.obj b), ∀ {b' : Z.obj} (β : b ⟶ b'),
      (∃ f : a ⟶ b', Z.p.map f = i ≫ Z.p.map β) ↔ ∀ x ∈ t, (Z.p.map β).hom x = 0 := by
  classical
  obtain ⟨c, ψ, hs, hψ, hf⟩ := exists_closed_point b (t₀ : Set (Z.p.obj b))
  obtain ⟨t, ht⟩ := h₁ ψ hψ
  choose r hr using hs
  refine ⟨t₀ ∪ t.image r, fun {b'} β => ?_⟩
  have key (χ : c ⟶ b') (hχ : ψ ≫ χ = β) : (∃ f : a ⟶ b', Z.p.map f = i ≫ Z.p.map β) ↔
      ∀ x ∈ t, (Z.p.map β).hom (r x) = 0 := by
    subst hχ
    rw [Functor.map_comp, ← Category.assoc, ht χ]
    refine forall₂_congr fun x _ => ?_
    conv_lhs => rw [← hr x]
    rfl
  constructor
  · rintro ⟨f, hf'⟩ x hx
    have h := h₀ β f hf'
    obtain ⟨χ, hχ⟩ := hf β h
    obtain hx | hx := Finset.mem_union.1 hx
    · exact h x hx
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact (key χ hχ).1 ⟨f, hf'⟩ y hy
  · intro h
    obtain ⟨χ, hχ⟩ := hf β fun x hx => h x (Finset.mem_union_left _ hx)
    exact (key χ hχ).2 fun x hx => h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem r hx))

/-- **The part where two maps agree is closed.** -/
theorem cutOut_avoiding_hom (u v : W.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (h : ∀ (a b : Z.obj) (i : Z.p.obj a ⟶ Z.p.obj b), ∃ t : Finset (Z.p.obj b),
      ∀ {b' : Z.obj} (β : b ⟶ b'),
        (∃ f : a ⟶ b', Z.p.map f = i ≫ Z.p.map β) ↔ ∀ x ∈ t, (Z.p.map β).hom x = 0) :
    CutOut W {w | ∃ f : u.obj w ⟶ v.obj w, Z.p.IsHomLift (𝟙 (W.p.obj w)) f}
      (avoiding W {w | ∃ f : u.obj w ⟶ v.obj w, Z.p.IsHomLift (𝟙 (W.p.obj w)) f}) := by
  classical
  refine cutOut_avoiding fun w => ?_
  obtain ⟨t, ht⟩ := h (u.obj w) (v.obj w) (eqToHom ((u.w_obj w).trans (v.w_obj w).symm))
  refine ⟨t.image (eqToHom (v.w_obj w)).hom, fun w' φ => ?_⟩
  have hu : Z.p.map (u.map φ) = eqToHom (u.w_obj w) ≫ W.p.map φ ≫ eqToHom (u.w_obj w').symm :=
    Functor.congr_hom u.w φ
  have hv : Z.p.map (v.map φ) = eqToHom (v.w_obj w) ≫ W.p.map φ ≫ eqToHom (v.w_obj w').symm :=
    Functor.congr_hom v.w φ
  refine Iff.trans ⟨?_, ?_⟩ ((ht (v.map φ)).trans ?_)
  · rintro ⟨f, hf⟩
    refine ⟨u.map φ ≫ f, ?_⟩
    rw [Functor.map_comp, hu, hv, IsHomLift.fac' Z.p (𝟙 (W.p.obj w')) f]
    simp
  · rintro ⟨f, hf⟩
    obtain ⟨χ, ⟨hχ, -⟩, -⟩ := ClassicalPrestack.existsUnique_factor Z (u.map φ) f
      (eqToHom ((u.w_obj w').trans (v.w_obj w').symm)) (by rw [hf, hu, hv]; simp)
    exact ⟨χ, IsHomLift.of_fac' Z.p _ χ (u.w_obj w') (v.w_obj w') (by rw [hχ]; simp)⟩
  · have h₁ (x : Z.p.obj (v.obj w)) : (Z.p.map (v.map φ)).hom x =
        (eqToHom (v.w_obj w').symm).hom ((W.p.map φ).hom ((eqToHom (v.w_obj w)).hom x)) :=
      congrArg (fun f => f.hom x) hv
    have h₂ := (ConcreteCategory.bijective_of_isIso (eqToHom (v.w_obj w').symm)).1
    simp only [Finset.forall_mem_image, h₁]
    exact forall₂_congr fun x _ => map_eq_zero_iff (eqToHom (v.w_obj w').symm).hom h₂

end MainEquivalence

end
