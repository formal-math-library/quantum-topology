import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.SphereCount

/-!
# The parts of a given degree modulo the dotted relations

The pictures of each dotted relation have one degree, so the combinations of surfaces of a given
degree split off, modulo the relations, from all others.

## Main results

* `Canon.ClarkMorrisonWalker.exists_degree_eq_of_mem_dottedDisorientedRelations`;
* `Canon.ClarkMorrisonWalker.exists_degreePart_of_homogeneous`, `exists_degreePart`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory BarNatan Sum ComponentData DisorientedSurface LocalPictures

variable {S T M : DisorientedSmoothing}

/-- The degree of a surface is read on its components. -/
theorem DisorientedSurface.degree_eq_components (Y : DisorientedSurface S T) :
    Y.degree = (Y.components.map ComponentData.degree).sum / 4 -
      2 * (Y.components.map ComponentData.dots).sum := by
  classical
  have hlinks : (Y.seamLinks.map ComponentData.degree).sum = 0 ∧
      (Y.seamLinks.map ComponentData.dots).sum = 0 := by
    simp [seamLinks]
  have hd : (Y.components.map ComponentData.degree).sum =
      (Y.regions.map ComponentData.degree).sum := by
    rw [components, linked, Multiset.map_map,
      show (amalgamate (Y.regions + Y.seamLinks)).map (ComponentData.degree ∘ comap Y.labelAtom) =
        (amalgamate (Y.regions + Y.seamLinks)).map ComponentData.degree from rfl,
      ← Cobordism.degree_sum, sum_amalgamate, Cobordism.degree_sum, Multiset.map_add,
      Multiset.sum_add, hlinks.1, add_zero]
  have hk : (Y.components.map ComponentData.dots).sum =
      (Y.regions.map ComponentData.dots).sum := by
    rw [components, linked, Multiset.map_map,
      show (amalgamate (Y.regions + Y.seamLinks)).map (ComponentData.dots ∘ comap Y.labelAtom) =
        (amalgamate (Y.regions + Y.seamLinks)).map ComponentData.dots from rfl,
      ← Cobordism.dots_sum, sum_amalgamate, Cobordism.dots_sum, Multiset.map_add,
      Multiset.sum_add, hlinks.2, add_zero]
  rw [hd, hk]
  rfl

/-- A picture glued beside a diagram keeps its degree. -/
theorem degree_insertPicture (U : DisorientedSmoothing)
    (P : DisorientedSurface M DisorientedSmoothing.empty) :
    (insertPicture U P).degree = P.degree := by
  have he : ((DisorientedSurface.refl U).sideBySide P).eulerChar = P.eulerChar := by
    have h : 4 * ((DisorientedSurface.refl U).sideBySide P).eulerChar =
        4 * (DisorientedSurface.refl U).eulerChar + 4 * P.eulerChar := by
      rw [four_mul_eulerChar, four_mul_eulerChar, four_mul_eulerChar]
      simp [sideBySide, Function.comp_def]
    rw [eulerChar_refl] at h
    omega
  have h0 : ((DisorientedSurface.refl U).regions.map ComponentData.dots).sum = 0 :=
    Multiset.sum_eq_zero fun n hn => by
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hn
      exact isUndotted_refl U p hp
  simp only [DisorientedSurface.eulerChar] at he
  simp only [insertPicture, DisorientedSurface.degree, DisorientedSurface.eulerChar,
    Multiset.map_map, Function.comp_def, ComponentData.map_degree, ComponentData.map_dots]
  rw [he]
  simp only [sideBySide, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def,
    ComponentData.map_dots, h0, zero_add]

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The pictures of each dotted relation have one degree. -/
theorem exists_degree_eq_of_mem_dottedDisorientedRelations {r : DisorientedPicture R}
    (hr : r ∈ dottedDisorientedRelations R ω) : ∃ d, ∀ Q ∈ r.2.support, Q.degree = d := by
  classical
  have single : ∀ {M : DisorientedSmoothing} (P : DisorientedSurface M DisorientedSmoothing.empty)
      (c : R) (Q), Q ∈ (Finsupp.single P c).support → Q = P := fun P c Q hQ =>
    Finset.mem_singleton.1 (Finsupp.support_single_subset hQ)
  have two : ∀ {M : DisorientedSmoothing} (P P' : DisorientedSurface M DisorientedSmoothing.empty)
      (c c' : R), P.degree = P'.degree →
        ∃ d, ∀ Q ∈ (Finsupp.single P c - Finsupp.single P' c').support, Q.degree = d :=
    fun P P' c c' h => ⟨P.degree, fun Q hQ => by
      rcases Finset.mem_union.1 (Finsupp.support_sub hQ) with hQ | hQ
      · rw [single _ _ _ hQ]
      · rw [single _ _ _ hQ, h]⟩
  simp only [dottedDisorientedRelations, dottedNeckRelations, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, fun Q hQ => congrArg DisorientedSurface.degree (single _ _ _ hQ)⟩
  · exact ⟨_, fun Q hQ => congrArg DisorientedSurface.degree (single _ _ _ hQ)⟩
  · refine two _ _ _ _ ?_
    obtain ⟨h₁, -, h₃⟩ := SphereCount.components_closedRegion 1
    rw [degree_eq_components, degree_eq_components, h₁, h₃]
    simp
  · refine ⟨(twoCircles true).degree, fun Q hQ => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := SphereCount.components_twoCircles
    rcases Finset.mem_union.1 (Finsupp.support_sub hQ) with hQ | hQ
    · rcases Finset.mem_union.1 (Finsupp.support_sub hQ) with hQ | hQ <;> rw [single _ _ _ hQ]
      rw [degree_eq_components, degree_eq_components, h₁, h₂]
      simp
    · rw [single _ _ _ hQ, degree_eq_components, degree_eq_components, h₁, h₃]
      simp
  iterate 2
    · refine two _ _ _ _ ?_
      rw [degree_eq_components, degree_eq_components, (SphereCount.components_seamDisc _).1,
        SphereCount.components_disc.1]
  · refine two _ _ _ _ ?_
    rw [degree_eq_components, degree_eq_components, SphereCount.components_fourMarks]
  all_goals
    refine two _ _ _ _ ?_
    rw [degree_eq_components, degree_eq_components, (SphereCount.components_seamDisc _).2.1,
      (SphereCount.components_seamDisc _).2.2]

/-- Modulo relations whose pictures have one degree each, every combination has a part of each
degree, linearly in it. -/
theorem exists_degreePart_of_homogeneous {rels : Set (DisorientedPicture R)}
    (hrels : ∀ r ∈ rels, ∃ d, ∀ Q ∈ r.2.support, Q.degree = d) (S T : DisorientedSmoothing)
    (n : ℤ) :
    ∃ P : ((DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶
        DisorientedLocalCob.of T) →ₗ[R]
        ((DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶
          DisorientedLocalCob.of T),
      ∀ Y : DisorientedSurface S T, P (DisorientedLocalCob.ofSurface Y) =
        if Y.degree = n then DisorientedLocalCob.ofSurface Y else 0 := by
  classical
  let deg : ∀ {S T : DisorientedSmoothing}, DottedDisorientedCobordism S T → ℤ := fun {S T} =>
    Quotient.lift DisorientedSurface.degree fun _ _ h => IsHomeomorphic.degree_eq h
  let mk : (Free.of R S ⟶ Free.of R T) →ₗ[R]
      ((DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) :=
    { toFun := (CategoryTheory.Quotient.functor (relationHom rels)).map
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective mk :=
    (CategoryTheory.Quotient.functor (relationHom rels)).map_surjective
  let keep : (Free.of R S ⟶ Free.of R T) →ₗ[R] (Free.of R S ⟶ Free.of R T) :=
    { toFun := fun x => Finsupp.filter (fun c => deg c = n) x
      map_add' := fun x y => Finsupp.filter_add
      map_smul' := fun c x => Finsupp.filter_smul }
  have hker : LinearMap.ker mk ≤ LinearMap.ker (mk ∘ₗ keep) := by
    intro z hz
    have hz' : z ∈ relationSubmodule rels _ _ := by
      have := (CategoryTheory.Quotient.functor_map_eq_iff (relationHom rels) z 0).1
        (hz.trans mk.map_zero.symm)
      simpa [relationHom] using this
    suffices H : keep z ∈ relationSubmodule rels _ _ by
      show mk (keep z) = 0
      refine ((CategoryTheory.Quotient.functor_map_eq_iff (relationHom rels) (keep z) 0).2 ?_).trans
        mk.map_zero
      simpa [relationHom] using H
    refine (Submodule.span_le (p := (relationSubmodule rels _ _).comap keep)).2 ?_ hz'
    rintro _ ⟨r, hr, U, f, g, rfl⟩
    show keep (f ≫ glueRelation U r ≫ g) ∈ relationSubmodule rels _ _
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f f' hf hf' => rw [Preadditive.add_comp, _root_.map_add]; exact add_mem hf hf'
    | single a c =>
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add g g' hg hg' =>
        rw [Preadditive.comp_add, Preadditive.comp_add, _root_.map_add]; exact add_mem hg hg'
      | single b e =>
        obtain ⟨d, hd⟩ := hrels r hr
        obtain ⟨a, rfl⟩ : ∃ a' : DisorientedSurface S (DisorientedSmoothing.disjointUnion U r.1),
            DottedDisorientedCobordism.mk a' = a := Quotient.exists_rep a
        obtain ⟨b, rfl⟩ : ∃ b' : DisorientedSurface U T, DottedDisorientedCobordism.mk b' = b :=
          Quotient.exists_rep b
        let fa : Free.of R S ⟶ Free.of R (DisorientedSmoothing.disjointUnion U r.1) :=
          Finsupp.single (DottedDisorientedCobordism.mk a) c
        let gb : Free.of R U ⟶ Free.of R T := Finsupp.single (DottedDisorientedCobordism.mk b) e
        let s := {y : DottedDisorientedCobordism S T | deg y = a.degree + (d + b.degree)}
        have hsupp : fa ≫ glueRelation U r ≫ gb ∈ Finsupp.supported R R s := by
          have e' : glueRelation U r = ∑ Q ∈ r.2.support,
              (Finsupp.single (DottedDisorientedCobordism.mk (insertPicture U Q)) (r.2 Q) :
                Free.of R (DisorientedSmoothing.disjointUnion U r.1) ⟶ Free.of R U) := rfl
          rw [e', Preadditive.sum_comp, Preadditive.comp_sum]
          refine Submodule.sum_mem _ fun Q hQ => ?_
          rw [show (Finsupp.single (DottedDisorientedCobordism.mk (insertPicture U Q)) (r.2 Q) :
              Free.of R _ ⟶ Free.of R U) ≫ gb = _ from Free.single_comp_single R
                DisorientedSmoothing _ _ _ _]
          refine (Free.single_comp_single R DisorientedSmoothing (DottedDisorientedCobordism.mk a)
            _ c
            _).symm ▸ Finsupp.single_mem_supported R _ ?_
          show (a.stack ((insertPicture U Q).stack b)).degree = _
          rw [degree_stack, degree_stack, degree_insertPicture, hd Q hQ]
        show keep (fa ≫ glueRelation U r ≫ gb) ∈ _
        by_cases h : a.degree + (d + b.degree) = n
        · rw [show keep (fa ≫ glueRelation U r ≫ gb) = fa ≫ glueRelation U r ≫ gb from
            Finsupp.filter_eq_self_iff _ _ |>.2 fun y hy => (hsupp (Finsupp.mem_support_iff.2 hy)
              ).trans h]
          exact Submodule.subset_span ⟨r, hr, U, fa, gb, rfl⟩
        · rw [show keep (fa ≫ glueRelation U r ≫ gb) = 0 from
            Finsupp.filter_eq_zero_iff _ _ |>.2 fun y hy => by
              by_contra hy'
              exact h ((hsupp (Finsupp.mem_support_iff.2 hy')).symm.trans hy)]
          exact zero_mem _
  refine ⟨(LinearMap.ker mk).liftQ (mk ∘ₗ keep) hker ∘ₗ
    (mk.quotKerEquivOfSurjective hsurj).symm.toLinearMap, fun Y => ?_⟩
  let y : Free.of R S ⟶ Free.of R T := Finsupp.single (DottedDisorientedCobordism.mk Y) 1
  have hy : (mk.quotKerEquivOfSurjective hsurj).symm (DisorientedLocalCob.ofSurface Y) =
      Submodule.Quotient.mk y := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hy, Submodule.liftQ_apply, LinearMap.comp_apply]
  by_cases h : Y.degree = n
  · rw [if_pos h, show keep y = y from Finsupp.filter_single_of_pos _ h]
    rfl
  · rw [if_neg h, show keep y = 0 from Finsupp.filter_single_of_neg _ h, _root_.map_zero]

/-- Every combination modulo the dotted relations has a part of each degree, linearly in it. -/
theorem exists_degreePart (S T : DisorientedSmoothing) (n : ℤ) :
    ∃ P : ((DisorientedLocalCob.of S : DisorientedLocalCob (dottedDisorientedRelations R ω)) ⟶
        DisorientedLocalCob.of T) →ₗ[R]
        ((DisorientedLocalCob.of S : DisorientedLocalCob (dottedDisorientedRelations R ω)) ⟶
          DisorientedLocalCob.of T),
      ∀ Y : DisorientedSurface S T, P (DisorientedLocalCob.ofSurface Y) =
        if Y.degree = n then DisorientedLocalCob.ofSurface Y else 0 :=
  exists_degreePart_of_homogeneous
    (fun _ hr => exists_degree_eq_of_mem_dottedDisorientedRelations hr) S T n

end Canon.ClarkMorrisonWalker
