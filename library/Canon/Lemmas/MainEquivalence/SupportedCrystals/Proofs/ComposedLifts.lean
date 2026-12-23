import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.ClosedLifts

/-!
# Composites of maps that lift on closed loci

Let a morphism of prestacks in groupoids be a composite whose second map is faithful.  If finitely
many functions decide whether maps lift along both parts, they do so for the composite.

## Main results

* `MainEquivalence.exists_reduced_restriction`: reduced loci of finitely many functions.
* `MainEquivalence.HasClosedLifts.comp`
-/

universe u

open CategoryTheory DerivedGeometry

noncomputable section

namespace MainEquivalence

section

variable {k : Type u} [CommRing k] {C D E : ClassicalPrestack k}

/-- **Points restrict to the reduced locus of finitely many functions.** -/
theorem exists_reduced_restriction (y : C.obj) (t : Finset (C.p.obj y)) :
    ∃ (y' : C.obj) (q : y ⟶ y'), IsReduced (C.p.obj y') ∧ Function.Surjective (C.p.map q).hom ∧
      (∀ r ∈ t, (C.p.map q).hom r = 0) ∧ ∀ {z : C.obj} (g : y ⟶ z), IsReduced (C.p.obj z) →
        (∀ r ∈ t, (C.p.map g).hom r = 0) → ∃ g' : y' ⟶ z, q ≫ g' = g := by
  let I := (Ideal.span (t : Set (C.p.obj y))).radical
  obtain ⟨y', q, e, hq⟩ := C.exists_lift_iso y (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I))
  have hq' (a) : (C.p.map q).hom a = e.hom.hom (Ideal.Quotient.mk I a) :=
    congrArg (fun g => g.hom a) hq
  refine ⟨y', q, ?_, fun b => ?_, fun r hr => ?_, fun {z} g hz hg => ?_⟩
  · have : IsReduced (C.p.obj y ⧸ I) :=
      (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
    exact isReduced_of_injective (CommAlgCat.algEquivOfIso e).symm
      (CommAlgCat.algEquivOfIso e).symm.injective
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (e.inv.hom b)
    exact ⟨a, (hq' a).trans ((congrArg e.hom.hom ha).trans
      ((CommAlgCat.algEquivOfIso e).apply_symm_apply b))⟩
  · exact (hq' r).trans ((congrArg e.hom.hom (Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.le_radical (Ideal.subset_span hr)))).trans (map_zero _))
  · have hI (a) (ha : a ∈ I) : (C.p.map g).hom a = 0 := by
      obtain ⟨N, hN⟩ := ha
      exact IsNilpotent.eq_zero ⟨N, (map_pow _ a N).symm.trans
        ((Ideal.span_le (I := RingHom.ker (C.p.map g).hom)).2 hg hN)⟩
    obtain ⟨g', -, hg'⟩ := C.exists_factor q g
      (e.inv ≫ CommAlgCat.ofHom (Ideal.Quotient.liftₐ I (C.p.map g).hom hI)) (by
        rw [hq, Category.assoc, Iso.hom_inv_id_assoc]
        rfl)
    exact ⟨g', hg'⟩

/-- Isomorphic morphisms have the same closed lifts. -/
theorem HasClosedLifts.congr {U U' : C.toBasedCategory ⥤ᵇ D.toBasedCategory} (h : HasClosedLifts U)
    (θ : U ⟶ U') : HasClosedLifts U' := by
  intro x y m hx hy
  let τ (z : C.obj) : U.obj z ⟶ U'.obj z := θ.app z
  have (z : C.obj) : IsIso (τ z) :=
    LanglandsTheory.BunPicard.isIso_of_isHomLift_id D (θ.app z) (R := C.p.obj z)
  have nat {z w : C.obj} (f : z ⟶ w) : U.map f ≫ τ w = τ z ≫ U'.map f := θ.naturality f
  obtain ⟨t, ht⟩ := h (τ x ≫ m ≫ inv (τ y)) hx hy
  refine ⟨t, fun z g hz => (exists_congr fun f => ?_).trans (ht z g hz)⟩
  rw [← cancel_epi (τ x), ← nat, ← cancel_mono (τ z)]
  simp only [Category.assoc, nat, IsIso.inv_hom_id_assoc]

variable {U₁ : C.toBasedCategory ⥤ᵇ D.toBasedCategory} {U₂ : D.toBasedCategory ⥤ᵇ E.toBasedCategory}

/-- **Composites have closed lifts** if both parts do and the second one is faithful. -/
theorem HasClosedLifts.comp (h₁ : HasClosedLifts U₁) (h₂ : HasClosedLifts U₂)
    (hU₂ : ∀ {a b : D.obj}, Function.Injective (U₂.map : (a ⟶ b) → _)) :
    HasClosedLifts (U₁.comp U₂) := by
  classical
  intro x y (m : U₂.obj (U₁.obj x) ⟶ U₂.obj (U₁.obj y)) hx hy
  obtain ⟨t, ht⟩ := h₂ (x := U₁.obj x) (y := U₁.obj y) m (by rwa [U₁.w_obj]) (by rwa [U₁.w_obj])
  let t' := t.image (eqToHom (U₁.w_obj y)).hom
  have ht' {z : C.obj} (g : y ⟶ z) (hz : IsReduced (C.p.obj z)) :
      (∃ f : U₁.obj x ⟶ U₁.obj z, U₂.map f = m ≫ U₂.map (U₁.map g)) ↔
        ∀ r ∈ t', (C.p.map g).hom r = 0 := by
    refine (ht _ (U₁.map g) (by rwa [U₁.w_obj])).trans ?_
    rw [Finset.forall_mem_image]
    refine forall₂_congr fun r _ => ?_
    rw [show D.p.map (U₁.map g) = _ from Functor.congr_hom U₁.w g]
    exact map_eq_zero_iff (CommAlgCat.algEquivOfIso (eqToIso (U₁.w_obj z).symm))
      (CommAlgCat.algEquivOfIso (eqToIso (U₁.w_obj z).symm)).injective
  obtain ⟨y', q, hy', hq, hq₀, hfac⟩ := exists_reduced_restriction y t'
  obtain ⟨f₁, hf₁⟩ := (ht' q hy').2 hq₀
  obtain ⟨s, hs⟩ := h₁ f₁ hx hy'
  choose l hl using hq
  refine ⟨t' ∪ s.image l, fun z g hz => ?_⟩
  have key (g' : y' ⟶ z) (hg : q ≫ g' = g) (r) : (C.p.map g).hom (l r) = (C.p.map g').hom r := by
    rw [← hg, C.p.map_comp]
    exact congrArg (C.p.map g').hom (hl r)
  have hm (g' : y' ⟶ z) (hg : q ≫ g' = g) : m ≫ U₂.map (U₁.map g) = U₂.map (f₁ ≫ U₁.map g') := by
    rw [← hg, U₁.map_comp, U₂.map_comp, U₂.map_comp, hf₁, Category.assoc]
  refine ⟨fun ⟨f, hf⟩ r hr => ?_, fun h => ?_⟩
  · have h₀ := (ht' g hz).1 ⟨U₁.map f, hf⟩
    obtain ⟨g', hg⟩ := hfac g hz h₀
    obtain hr | hr := Finset.mem_union.1 hr
    · exact h₀ r hr
    · obtain ⟨r', hr', rfl⟩ := Finset.mem_image.1 hr
      exact (key g' hg r').trans ((hs z g' hz).1 ⟨f, hU₂ (Eq.trans hf (hm g' hg))⟩ r' hr')
  · obtain ⟨g', hg⟩ := hfac g hz fun r hr => h r (Finset.mem_union_left _ hr)
    obtain ⟨f, hf⟩ := (hs z g' hz).2 fun r hr => (key g' hg r).symm.trans
      (h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem l hr)))
    exact ⟨f, (congrArg U₂.map hf).trans (hm g' hg).symm⟩

end

end MainEquivalence
