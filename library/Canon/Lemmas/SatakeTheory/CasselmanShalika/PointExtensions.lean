import Canon.Lemmas.ClassicalLanglands.SixOperations.PointModules

/-!
# Holonomic modules on the point are extensions of the functions

## Main results

* `ClassicalLanglands.Point.prop_of_isHolonomicDModule`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite DerivedGeometry

namespace ClassicalLanglands.Point

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k]

/-- A class of modules on the point closed under extensions that contains the functions contains
every module with finitely many generating global sections. -/
theorem prop_of_generators
    (S : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf (point k))))
    [S.IsClosedUnderIsomorphisms] [S.IsClosedUnderExtensions] [S.ContainsZero]
    (hO : S (structureModule (point k))) (n : ℕ) :
    ∀ M : SheafOfModules.{u} (differentialOperatorSheaf (point k)),
      (∃ f : Fin n → M.val.obj (op ⊤), Submodule.span
        ((differentialOperatorSheaf (point k)).obj.obj (op ⊤)) (Set.range f) = ⊤) → S M := by
  induction n with
  | zero =>
    rintro M ⟨f, hf⟩
    refine S.prop_of_isZero (isZero_of_subsingleton ?_)
    rw [Set.range_eq_empty, Submodule.span_empty] at hf
    exact (Submodule.subsingleton_iff _).1 (subsingleton_of_bot_eq_top hf)
  | succ n ih =>
    rintro M ⟨f, hf⟩
    let φ := homOfSection (f 0)
    let π := cokernel.π φ
    have hf0 : π.val.app (op ⊤) (f 0) = 0 := by
      rw [← sectionOfHom_homOfSection (f 0)]
      exact congrArg sectionOfHom (cokernel.condition φ)
    have hQ : S (cokernel φ) := by
      refine ih _ ⟨fun i => π.val.app (op ⊤) (f i.succ), eq_top_iff.2 ?_⟩
      rintro q -
      obtain ⟨x, rfl⟩ := surjective_app_top π q
      have := Submodule.mem_map_of_mem (f := (π.val.app (op ⊤)).hom) (hf.ge (trivial : x ∈ ⊤))
      rw [Submodule.map_span, ← Set.range_comp] at this
      refine Submodule.span_le.2 ?_ this
      rintro _ ⟨i, rfl⟩
      obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i
      · change π.val.app (op ⊤) (f 0) ∈ _
        rw [hf0]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨j, rfl⟩
    by_cases h0 : f 0 = 0
    · have : IsIso π := cokernel.π_of_zero (hom_ext ((sectionOfHom_homOfSection _).trans h0))
      exact S.prop_of_iso (asIso π).symm hQ
    · have := mono_homOfSection h0
      exact S.prop_X₂_of_shortExact (S := ShortComplex.mk φ π (cokernel.condition φ))
        { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel φ)
          mono_f := ‹_›
          epi_g := coequalizer.π_epi } hO hQ

/-- **Holonomic modules on the point** lie in every class closed under extensions that contains the
functions. -/
theorem prop_of_isHolonomicDModule {X : Over (Spec (CommRingCat.of k))} (hX : X = point k)
    (S : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf X)))
    [S.IsClosedUnderIsomorphisms] [S.IsClosedUnderExtensions] [S.ContainsZero]
    (hO : S (structureModule X)) {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsHolonomicDModule M) : S M := by
  subst hX
  obtain ⟨U, hU, -, hfin⟩ := hM.1.2 (Classical.arbitrary _)
  obtain rfl : U = ⊤ :=
    (eq_bot_or_eq_top U).resolve_left fun h => (h ▸ hU : Classical.arbitrary _ ∈ (⊥ : _))
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin (R := differentialOperatorsOn (point k) ⊤)
    (M := dSections M ⊤)
  exact prop_of_generators S hO n _ ⟨f, hf⟩

end ClassicalLanglands.Point

end
