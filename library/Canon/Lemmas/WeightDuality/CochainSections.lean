import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedHom.HomologyMap
import Mathlib.CategoryTheory.Sites.Abelian

/-!
# Complexes of sheaves whose sections are cochains

Let `I` be a `K`-injective complex, for example a complex of injective objects that is bounded
below, and let the sections of two complexes of sheaves over an object `X` be the cochains from
complexes `P' X` and `P X` to `I`. Then quasi-isomorphisms from `P X` to `P' X` give a
quasi-isomorphism between the complexes of sheaves.

## Main results

* `WeightDuality.quasiIso_of_sections`: quasi-isomorphisms of complexes of presheaves of modules in
  terms of sections.
* `WeightDuality.quasiIso_of_presheaves`: complexes of sheaves.
* `WeightDuality.quasiIso_of_cochains`: complexes whose sections are cochains.
-/

open CategoryTheory Limits Opposite CochainComplex.HomComplex DerivedCategory WebsterWilliamson

noncomputable section

namespace WeightDuality

section Cocycles

variable {A : Type*} [Category* A] [Abelian A] {P P' I : CochainComplex A ℤ} {n : ℤ}

/-- The class of the composition of a cocycle with a map of complexes. -/
theorem toHom_mk_precomp (φ : P ⟶ P') (z : Cocycle P' I n) :
    CohomologyClass.toHom (.mk (z.precomp φ)) =
      (HomotopyCategory.quotient A (.up ℤ)).map φ ≫ CohomologyClass.toHom (.mk z) := by
  rw [CohomologyClass.toHom_mk, CohomologyClass.toHom_mk, Cocycle.equivHomShift_symm_precomp,
    Functor.map_comp]

variable (φ : P ⟶ P') [QuasiIso φ] [I.IsKInjective]

attribute [local instance] HasDerivedCategory.standard in
/-- The maps up to homotopy to a `K`-injective complex do not change under quasi-isomorphisms. -/
theorem bijective_quotient_map_comp : Function.Bijective fun g :
    (HomotopyCategory.quotient A (.up ℤ)).obj P' ⟶ (HomotopyCategory.quotient A (.up ℤ)).obj I ↦
      (HomotopyCategory.quotient A (.up ℤ)).map φ ≫ g := by
  let q := (HomotopyCategory.quotient A (.up ℤ)).map φ
  have : IsIso (Qh.map q) := inferInstanceAs (IsIso (Q.map φ))
  refine ((CochainComplex.IsKInjective.Qh_map_bijective _ I).of_comp_iff' _).1 ?_
  exact (congrArg Function.Bijective (funext fun g ↦ Qh.map_comp q g)).mpr
    ((asIso (Qh.map q)).homFromEquiv.symm.bijective.comp
      (CochainComplex.IsKInjective.Qh_map_bijective _ I))

/-- A cocycle is a coboundary, if its composition with a quasi-isomorphism is. -/
theorem mem_coboundaries_of_precomp {z : Cocycle P' I n}
    (hz : z.precomp φ ∈ coboundaries P I n) : z ∈ coboundaries P' I n := by
  rw [← CohomologyClass.toHom_mk_eq_zero_iff] at hz ⊢
  exact (bijective_quotient_map_comp φ (I := I⟦n⟧)).1
    (((toHom_mk_precomp φ z).symm.trans hz).trans comp_zero.symm)

/-- A cocycle is the composition of one with a quasi-isomorphism, up to a coboundary. -/
theorem exists_precomp_sub_mem_coboundaries (w : Cocycle P I n) :
    ∃ z : Cocycle P' I n, z.precomp φ - w ∈ coboundaries P I n := by
  obtain ⟨g, hg⟩ := (bijective_quotient_map_comp φ (I := I⟦n⟧)).2 (CohomologyClass.toHom (.mk w))
  obtain ⟨z, rfl⟩ := (CohomologyClass.toHom_bijective P' I n).2 g
  obtain ⟨z, rfl⟩ := z.mk_surjective
  refine ⟨z, (CohomologyClass.toHom_mk_eq_zero_iff _).1 ?_⟩
  rw [CohomologyClass.mk_sub, map_sub, toHom_mk_precomp]
  exact sub_eq_zero.2 hg

end Cocycles

section Presheaves

variable {C : Type 1} [Category.{0} C] {R : Type} [CommRing R]
  {H H' : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{0} R) ℤ}

/-- A cycle whose class is zero is a boundary. -/
theorem exists_toCycles_eq {i j : ℤ} (h : i + 1 = j) {X : Cᵒᵖ} {c : (H.cycles j).obj X}
    (hc : (H.homologyπ j).app X c = 0) : ∃ y, (H.toCycles i j).app X y = c :=
  (ShortComplex.moduleCat_exact_iff _).1 ((ShortComplex.exact_of_g_is_cokernel
    (.mk _ _ (H.toCycles_comp_homologyπ i j)) (H.homologyIsCokernel i j (by simp [← h]))).map
      ((evaluation _ _).obj X)) c hc

variable (f : H ⟶ H')

/-- A map of complexes of presheaves is a quasi-isomorphism, if it is one on sections. -/
theorem quasiIso_of_sections
    (h₁ : ∀ i j, i + 1 = j → ∀ X (x : (H.X j).obj X), (H.d j (j + 1)).app X x = 0 →
      (∃ y, (H'.d i j).app X y = (f.f j).app X x) → ∃ y, (H.d i j).app X y = x)
    (h₂ : ∀ i j, i + 1 = j → ∀ X (y : (H'.X j).obj X), (H'.d j (j + 1)).app X y = 0 →
      ∃ x, (H.d j (j + 1)).app X x = 0 ∧ ∃ z, (H'.d i j).app X z = (f.f j).app X x - y) :
    QuasiIso f := by
  refine ⟨fun j ↦ (quasiIsoAt_iff_isIso_homologyMap _ j).2 ?_⟩
  have hπ (H : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{0} R) ℤ) (X : Cᵒᵖ) :
      Function.Surjective ((H.homologyπ j).app X) :=
    (ModuleCat.epi_iff_surjective _).1 ((NatTrans.epi_iff_epi_app _).1 inferInstance X)
  have hf X (c : (H.cycles j).obj X) : (HomologicalComplex.homologyMap f j).app X
      ((H.homologyπ j).app X c) =
        (H'.homologyπ j).app X ((HomologicalComplex.cyclesMap f j).app X c) :=
    congr($(HomologicalComplex.homologyπ_naturality f j).app X c)
  have hi X (c : (H.cycles j).obj X) : (H'.iCycles j).app X
      ((HomologicalComplex.cyclesMap f j).app X c) = (f.f j).app X ((H.iCycles j).app X c) :=
    congr($(HomologicalComplex.cyclesMap_i f j).app X c)
  have hd (H : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{0} R) ℤ) X (y : (H.X (j - 1)).obj X) :
      (H.iCycles j).app X ((H.toCycles (j - 1) j).app X y) = (H.d (j - 1) j).app X y :=
    congr($(H.toCycles_i (j - 1) j).app X y)
  have h₀ (H : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{0} R) ℤ) X (y : (H.X (j - 1)).obj X) :
      (H.homologyπ j).app X ((H.toCycles (j - 1) j).app X y) = 0 :=
    congr($(H.toCycles_comp_homologyπ (j - 1) j).app X y)
  have (X : Cᵒᵖ) : IsIso ((HomologicalComplex.homologyMap f j).app X) := by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, fun p ↦ ?_⟩
    · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
      obtain ⟨c, rfl⟩ := hπ H X x
      obtain ⟨y, hy⟩ := exists_toCycles_eq (i := j - 1) (by lia) ((hf X c).symm.trans hx)
      obtain ⟨z, hz⟩ := h₁ (j - 1) j (by lia) X ((H.iCycles j).app X c)
        congr($(H.iCycles_d j (j + 1)).app X c)
          ⟨y, (hd H' X y).symm.trans ((congrArg _ hy).trans (hi X c))⟩
      have : (H.toCycles (j - 1) j).app X z = c := injective_iCycles H j X ((hd H X z).trans hz)
      exact this ▸ h₀ H X z
    · obtain ⟨c, rfl⟩ := hπ H' X p
      obtain ⟨x, hx, z, hz⟩ := h₂ (j - 1) j (by lia) X ((H'.iCycles j).app X c)
        congr($(H'.iCycles_d j (j + 1)).app X c)
      obtain ⟨b, rfl⟩ := exists_iCycles_eq rfl x hx
      have : (H'.toCycles (j - 1) j).app X z = (HomologicalComplex.cyclesMap f j).app X b - c :=
        injective_iCycles H' j X ((hd H' X z).trans (hz.trans
          ((congrArg (· - _) (hi X b).symm).trans (map_sub _ _ _).symm)))
      refine ⟨(H.homologyπ j).app X b, (hf X b).trans (sub_eq_zero.1 ?_)⟩
      exact (map_sub _ _ _).symm.trans ((congrArg _ this.symm).trans (h₀ H' X z))
  exact NatIso.isIso_of_isIso_app _

variable {A : Type*} [Category* A] [Abelian A] [Linear R A] {P P' : Cᵒᵖ → CochainComplex A ℤ}
  {I : CochainComplex A ℤ} [I.IsKInjective] (φ : ∀ X, P X ⟶ P' X) [∀ X, QuasiIso (φ X)]
  (e : ∀ n X, (H.X n).obj X ≃ₗ[R] Cochain (P' X) I n)
  (e' : ∀ n X, (H'.X n).obj X ≃ₗ[R] Cochain (P X) I n)

include φ e e'

/-- Let the sections of two complexes of presheaves be the cochains from complexes `P' X` and `P X`
to a `K`-injective complex. Then quasi-isomorphisms from `P X` to `P' X` give a quasi-isomorphism
between the complexes of presheaves. -/
theorem quasiIso_of_cochains (he : ∀ n m X x, e m X ((H.d n m).app X x) = δ n m (e n X x))
    (he' : ∀ n m X x, e' m X ((H'.d n m).app X x) = δ n m (e' n X x))
    (h : ∀ n X x, e' n X ((f.f n).app X x) = (Cochain.ofHom (φ X)).comp (e n X x) (zero_add n)) :
    QuasiIso f := by
  refine quasiIso_of_sections f (fun i j hij X x hx ⟨y, hy⟩ ↦ ?_) fun i j hij X y hy ↦ ?_
  · let z : Cocycle (P' X) I j := .mk (e j X x) _ rfl
      ((he j (j + 1) X x).symm.trans ((congrArg _ hx).trans (map_zero _)))
    obtain ⟨b, hb⟩ := (mem_coboundaries_iff z i hij).1 (mem_coboundaries_of_precomp (φ X)
      ((mem_coboundaries_iff _ i hij).2 ⟨e' i X y, (he' i j X y).symm.trans
        ((congrArg _ hy).trans (h j X x))⟩))
    exact ⟨(e i X).symm b, (e j X).injective ((he i j X _).trans
      ((congrArg _ ((e i X).apply_symm_apply b)).trans hb))⟩
  · let w : Cocycle (P X) I j := .mk (e' j X y) _ rfl
      ((he' j (j + 1) X y).symm.trans ((congrArg _ hy).trans (map_zero _)))
    obtain ⟨z, hz⟩ := exists_precomp_sub_mem_coboundaries (φ X) w
    obtain ⟨b, hb⟩ := (mem_coboundaries_iff _ i hij).1 hz
    have h' := (e j X).apply_symm_apply z.1
    refine ⟨(e j X).symm z.1, (e (j + 1) X).injective ?_, (e' i X).symm b, (e' j X).injective ?_⟩
    · exact (he j (j + 1) X _).trans ((congrArg _ h').trans ((z.δ_eq_zero _).trans
        (map_zero _).symm))
    · refine (he' i j X _).trans ((congrArg _ ((e' i X).apply_symm_apply b)).trans (hb.trans ?_))
      exact ((map_sub (e' j X) _ _).trans (congrArg (· - e' j X y) ((h j X _).trans
        (congrArg (fun t ↦ (Cochain.ofHom (φ X)).comp t (zero_add j)) h')))).symm

end Presheaves

/-- A map of complexes of sheaves is a quasi-isomorphism, if it is one of complexes of
presheaves. -/
theorem quasiIso_of_presheaves {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C]
    {J : GrothendieckTopology C} {R : Type} [CommRing R]
    {H H' : CochainComplex (Sheaf J (ModuleCat.{0} R)) ℤ} (f : H ⟶ H')
    [QuasiIso (((sheafToPresheaf J _).mapHomologicalComplex _).map f)] : QuasiIso f :=
  (quasiIso_iff_of_arrow_mk_iso _ _ (((Functor.mapArrowFunctor _ _).mapIso
    (Functor.mapHomologicalComplexCompIso (asIso (sheafificationAdjunction J
      (ModuleCat.{0} R)).counit) (.up ℤ) ≪≫ Functor.mapHomologicalComplexIdIso _ _)).app
        (Arrow.mk f))).1 (inferInstanceAs (QuasiIso
          (((presheafToSheaf J (ModuleCat.{0} R)).mapHomologicalComplex _).map
            (((sheafToPresheaf J _).mapHomologicalComplex _).map f))))

end WeightDuality
