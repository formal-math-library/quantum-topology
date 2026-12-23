import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Algebra.Homology.Refinements

/-!
# Maps from a pro-projective system to a complex

Let `P` be a functor from the integers to an abelian category such that every epimorphism onto one
of its terms splits over a lower term.  A map from a term to a complex then vanishes on a lower term
as soon as the maps from the terms to the cohomology in degree zero do.

## Main results

* `SatakeTheory.CoarseFunctor.exists_map_comp_eq_zero_of_lifts`
-/

universe w v u

open CategoryTheory Limits DerivedCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- A quasi-isomorphism to an object is an epimorphism in its degree. -/
theorem epi_f_of_quasiIso_single {L : CochainComplex A ℤ} {M : A}
    (s : L ⟶ (HomologicalComplex.single A (.up ℤ) 0).obj M) [QuasiIso s] :
    Epi (s.f 0 ≫ (HomologicalComplex.singleObjXSelf _ 0 M).hom) := by
  obtain ⟨_, π, hπ, x, -, y, h⟩ :=
    (HomologicalComplex.epi_homologyMap_iff_up_to_refinements (φ := s) (-1) 0 1 (by simp)
      (by simp)).1 inferInstance (𝟙 _) (by simp)
  rw [HomologicalComplex.single_obj_d, comp_zero, add_zero, Category.comp_id] at h
  have := epi_of_epi_fac h.symm
  exact epi_comp _ _

variable [HasDerivedCategory.{w} A]

/-- **A map from a pro-projective system to a complex dies at a finite stage if the induced maps to
its cohomology do.** -/
theorem exists_map_comp_eq_zero_of_lifts (P : ℤ ⥤ A)
    (hP : ∀ (n : ℤ) {Q : A} (q : Q ⟶ P.obj n), Epi q →
      ∃ (m : ℤ) (h : m ≤ n) (l : P.obj m ⟶ Q), l ≫ q = P.map (homOfLE h))
    {C : DerivedCategory A}
    (hC : ∀ (n : ℤ) (f : P.obj n ⟶ (homologyFunctor A 0).obj C),
      ∃ (m : ℤ) (h : m ≤ n), P.map (homOfLE h) ≫ f = 0)
    {n : ℤ} (g : (singleFunctor A 0).obj (P.obj n) ⟶ C) :
    ∃ (m : ℤ) (h : m ≤ n), (singleFunctor A 0).map (P.map (homOfLE h)) ≫ g = 0 := by
  obtain ⟨K, ⟨i⟩⟩ : ∃ K : CochainComplex A ℤ, Nonempty (Q.obj K ≅ C) :=
    ⟨Q.objPreimage C, ⟨Q.objObjPreimageIso C⟩⟩
  -- the map is one of complexes on a lower term
  obtain ⟨L, hL, s, hs, f, hf⟩ := right_fac_of_isStrictlyLE
    (X := (HomologicalComplex.single A (.up ℤ) 0).obj (P.obj n)) (Y := K) (g ≫ i.inv) 0
  have := (isIso_Q_map_iff_quasiIso A s).1 hs
  obtain ⟨m, h, l, hl⟩ := hP n _ (epi_f_of_quasiIso_single s)
  have hl₁ : l ≫ L.d 0 1 = 0 := (L.isZero_of_isStrictlyLE 0 1 (by simp)).eq_of_tgt _ _
  let c : (HomologicalComplex.single A (.up ℤ) 0).obj (P.obj m) ⟶ L :=
    HomologicalComplex.mkHomFromSingle l (by
      rintro _ rfl
      exact hl₁)
  have hc : c ≫ s = (HomologicalComplex.single A (.up ℤ) 0).map (P.map (homOfLE h)) := by
    refine HomologicalComplex.from_single_hom_ext ?_
    rw [HomologicalComplex.single_map_f_self, ← hl]
    simp [c]
  -- its value is a cocycle, and vanishes in the cohomology on a lower term
  let x := l ≫ f.f 0
  have hx : x ≫ K.d 0 1 = 0 := by rw [Category.assoc, f.comm, reassoc_of% hl₁, zero_comp]
  let j : K.homology 0 ≅ (homologyFunctor A 0).obj C :=
    (homologyFunctorFactors A 0).symm.app K ≪≫ (homologyFunctor A 0).mapIso i
  obtain ⟨m₁, h₁, e₁⟩ := hC m (K.liftCycles x 1 (by simp) hx ≫ K.homologyπ 0 ≫ j.hom)
  have e₂ : K.liftCycles (P.map (homOfLE h₁) ≫ x) 1 (by simp) (by simp [hx]) ≫
      K.homologyπ 0 = 0 := by
    rw [← HomologicalComplex.comp_liftCycles _ _ _ _ hx, ← cancel_mono j.hom]
    simpa using e₁
  obtain ⟨T, π, hπ, y, hy⟩ := (K.liftCycles_comp_homologyπ_eq_zero_iff_up_to_refinements (-1) 0 1
    (by simp) (by simp) _ _).1 e₂
  obtain ⟨m₂, h₂, l₁, hl₂⟩ := hP m₁ π hπ
  refine ⟨m₂, h₂.trans (h₁.trans h), ?_⟩
  -- there it is null-homotopic
  have hz : Q.map ((HomologicalComplex.single A (.up ℤ) 0).map (P.map (homOfLE (h₂.trans h₁))) ≫
      c ≫ f) = 0 := by
    refine (Q_map_eq_of_homotopy A ((CochainComplex.HomComplex.Cochain.equivHomotopy _ 0).symm
      ⟨CochainComplex.HomComplex.Cochain.fromSingleMk (l₁ ≫ y) (zero_add _), ?_⟩)).trans
        (Q.map_zero _ _)
    have hy₁ : (l₁ ≫ y) ≫ K.d (-1) 0 = P.map (homOfLE (h₂.trans h₁)) ≫ x := by
      rw [Category.assoc, ← hy, reassoc_of% hl₂, ← P.map_comp_assoc, homOfLE_comp]
    rw [CochainComplex.HomComplex.Cochain.δ_fromSingleMk _ _ 0 0 (zero_add _), hy₁,
      CochainComplex.HomComplex.Cochain.ofHom_zero, add_zero]
    refine (CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add 0)).injective ?_
    rw [CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk]
    refine (congrArg ((HomologicalComplex.singleObjXSelf _ 0 _).inv ≫ ·)
      (CochainComplex.HomComplex.Cochain.ofHom_v _ 0)).trans ?_
    simp [c, x, HomologicalComplex.single_map_f_self]
  have hg : Q.map ((HomologicalComplex.single A (.up ℤ) 0).map (P.map (homOfLE h))) ≫ g ≫ i.inv =
      Q.map (c ≫ f) := by
    rw [hf, ← hc, Q.map_comp, Category.assoc, IsIso.hom_inv_id_assoc, ← Q.map_comp]
  refine (cancel_mono i.inv).1 (Eq.trans ?_ zero_comp.symm)
  rw [← homOfLE_comp (h₂.trans h₁) h, P.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  exact (congrArg _ hg).trans ((Q.map_comp _ _).symm.trans hz)

end SatakeTheory.CoarseFunctor

end
