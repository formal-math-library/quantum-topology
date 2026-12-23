/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsStatement.Satake.ConvolutionMembers
import Canon.Lemmas.SatakeTheory.Fibre.ConvolutionFamilies
import Canon.Lemmas.SatakeTheory.PinningPart2.CohomologyEquivalence

/-!
# Constituents of convolutions

Convolution makes the Satake category semisimple and rigid, and the dual of `IC_κ` is `IC_ν` for
the orbit `Gr^ν` of `t ^ (-κ)`. So `IC_0` is a summand of `IC_κ ⋆ IC_ν` only for this `ν`, and
every `IC_η` with `0 ≤ η` is a summand of some `IC_κ ⋆ IC_ν` with `t ^ (-κ)` in `Gr^ν`.

## Main results

* `SatakeTheory.part_neg_ne_bot`: the degrees of a dual are the negatives.
* `SatakeTheory.grassmannianPoint_neg_mem_arcOrbit`: the orbit of the dual.
* `SatakeTheory.exists_convolution_constituents`: the constituents.
-/

noncomputable section

universe w v u

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory DerivedGeometry ClassicalLanglands
  HopfAlgebra LanglandsSatake LanglandsStatement LanglandsStatement.MatrixRealisation

namespace SatakeTheory

open CategoryTheory.FibreFunctor in
/-- **The degrees of a dual are the negatives.** -/
theorem part_neg_ne_bot {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {F : C ⥤ ModuleCat.{w} k} [F.Monoidal] {Λ : Type*} [AddCommGroup Λ] {wt : F.Grading Λ}
    (hwt : wt.IsMonoidal) {A B : C} [ExactPairing A B] {a : Λ} (ha : wt.part A a ≠ ⊥) :
    wt.part B (-a) ≠ ⊥ := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha
  refine fun h => hv0 ((Module.forall_dual_apply_eq_zero_iff k v).1 fun ξ => ?_)
  obtain ⟨y, rfl⟩ := dualPairing_surjective F A B ξ
  refine Submodule.iSup_induction (wt.part B) (motive := fun y => dualPairing F A B y v = 0)
    ((wt.iSup_eq_top B).ge Submodule.mem_top) (fun b y hy => ?_) (by simp) fun y z hy hz => ?_
  · by_cases hb : b = -a
    · obtain rfl : y = 0 := by
        rw [← Submodule.mem_bot k, ← h, ← hb]
        exact hy
      simp
    · have h1 := wt.map_mem (ExactPairing.evaluation A B) (hwt.μ_mem hy hv)
      have h0 : (F.map (ExactPairing.evaluation A B)).hom (tensorImage F B A y v) ∈
          wt.part (𝟙_ C) 0 := by
        rw [eq_unitDual_smul F ((F.map (ExactPairing.evaluation A B)).hom (tensorImage F B A y v))]
        exact Submodule.smul_mem _ _ hwt.ε_mem
      have := Submodule.disjoint_def.1 ((wt.independent (𝟙_ C)).pairwiseDisjoint
        fun e : b + a = 0 => hb (eq_neg_of_add_eq_zero_left e)) _ h1 h0
      rw [dualPairing_apply, tensorImage_apply, this, map_zero]
  · rw [map_add, LinearMap.add_apply, hy, hz, add_zero]

attribute [local instance] zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient
  SheafOfModules.hasExt

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (hH : IsReductive k H) (P : BorelTorus k H X)

include hH

/-- A sum of positive coroots is zero when its value at `2ρ` is. -/
theorem eq_zero_of_twoRho {c : X →+ ℤ} (hc : c ∈ AddSubmonoid.closure P.positiveCoroots)
    (h : c P.twoRho = 0) : c = 0 := by
  obtain ⟨I, _, S, -, -, -, -, -, hroot, hcone, -⟩ := exists_weightSystem hH P
  have h' : c = 0 ∨ 0 < c P.twoRho := by
    clear h
    rw [← hcone] at hc
    induction hc using AddSubmonoid.closure_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      exact Or.inr (by rw [hroot]; norm_num)
    | zero => exact Or.inl rfl
    | add x y _ _ hx hy =>
      rcases hx with rfl | hx
      · simpa using hy
      · refine Or.inr (add_pos_of_pos_of_nonneg hx ?_)
        rcases hy with rfl | hy
        · exact le_rfl
        · exact hy.le
  exact h'.resolve_right h.not_gt

/-- Each antidominant translation in the closure of an orbit has at `2ρ` at least the value of the
lowest one, with equality only in the orbit. -/
theorem twoRho_le_and_mem_arcOrbit {κ ν : X →+ ℤ} (hκ : P.IsDominant κ) (hν : P.IsDominant ν)
    (h : P.grassmannianPoint (-κ) ∈ closure (P.arcOrbit ν)) :
    κ P.twoRho ≤ ν P.twoRho ∧
      (κ P.twoRho = ν P.twoRho → P.grassmannianPoint (-κ) ∈ P.arcOrbit ν) := by
  have hclosure := P.closure_arcOrbit_eq hH hν
  rw [hclosure] at h
  obtain ⟨n, ⟨hn, hnν⟩, hκn⟩ : ∃ n, (P.IsDominant n ∧ P.DominanceLE n ν) ∧
      P.grassmannianPoint (-κ) ∈ P.arcOrbit n := by simpa using h
  have h1 := (lowest_translation hH P hn (by rwa [neg_neg]) hκn).1
  have h2 := (P.twoRho_nonneg_and_eq_zero hH hnν).1
  simp only [AddMonoidHom.neg_apply, AddMonoidHom.sub_apply] at h1 h2
  refine ⟨by omega, fun h3 => ?_⟩
  rwa [sub_eq_zero.1 (eq_zero_of_twoRho hH P hnν (by rw [AddMonoidHom.sub_apply]; omega))]

/-- **The orbit of the dual**: two cocharacters whose negatives lie in the closure of the orbit of
the other. -/
theorem grassmannianPoint_neg_mem_arcOrbit {κ ν : X →+ ℤ} (hκ : P.IsDominant κ)
    (hν : P.IsDominant ν) (h : P.grassmannianPoint (-κ) ∈ closure (P.arcOrbit ν))
    (h' : P.grassmannianPoint (-ν) ∈ closure (P.arcOrbit κ)) :
    P.grassmannianPoint (-κ) ∈ P.arcOrbit ν :=
  (twoRho_le_and_mem_arcOrbit hH P hκ hν h).2
    ((twoRho_le_and_mem_arcOrbit hH P hκ hν h).1.antisymm
      (twoRho_le_and_mem_arcOrbit hH P hν hκ h').1)

section Monoidal

variable {P} {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  (hγ : ∀ n, IsFundamentalClass (γ n))
  [MonoidalCategory (ρ.SatakeCategory P)] [(ρ.cohomology P γ).Monoidal]
  (hwt : (weightGrading ρ P γ hH hγ).IsMonoidal)

include hwt in
/-- **The dual of `IC_κ`** is `IC_ν` for the orbit `Gr^ν` of `t ^ (-κ)`. -/
theorem grassmannianPoint_neg_mem_arcOrbit_of_exactPairing [BraidedCategory (ρ.SatakeCategory P)]
    {A B : ρ.SatakeCategory P} [ExactPairing A B] {κ ν : X →+ ℤ} (hκ : P.IsDominant κ)
    (hν : P.IsDominant ν) (hA : ρ.IsIntersectionCohomologySystem P κ A)
    (hB : ρ.IsIntersectionCohomologySystem P ν B) : P.grassmannianPoint (-κ) ∈ P.arcOrbit ν := by
  let _ := BraidedCategory.exactPairing_swap A B
  have h : (weightGrading ρ P γ hH hγ).part B (-κ) ≠ ⊥ := part_neg_ne_bot (A := A) hwt
    (closureWeightPart_self_ne_bot hH P ρ γ hγ hκ hA)
  have h' : (weightGrading ρ P γ hH hγ).part A (-ν) ≠ ⊥ := part_neg_ne_bot (A := B) hwt
    (closureWeightPart_self_ne_bot hH P ρ γ hγ hν hB)
  exact grassmannianPoint_neg_mem_arcOrbit hH P hκ hν
    (mem_closure_of_closureWeightPart_ne_bot hH P ρ γ hγ hν hB h)
    (mem_closure_of_closureWeightPart_ne_bot hH P ρ γ hγ hκ hA h')

end Monoidal

/-- **Constituents of convolutions.** Each `IC_η` with `0 ≤ η` is a summand of some `IC_κ ⋆ IC_ν`
with `t ^ (-κ)` in `Gr^ν`, and `IC_0` is not a summand of the other products. -/
theorem exists_convolution_constituents (ρ : MatrixRealisation k H) :
    ∃ _ : MonoidalCategory (ρ.SatakeCategory P), ρ.HasConvolutionMembers P ∧
      ρ.IsIntersectionCohomologySystem P 0 (𝟙_ (ρ.SatakeCategory P)) ∧
      (∀ η, P.IsDominant η → P.DominanceLE 0 η → ∀ C, ρ.IsIntersectionCohomologySystem P η C →
        ∃ κ ν A B, P.IsDominant κ ∧ P.IsDominant ν ∧ P.grassmannianPoint (-κ) ∈ P.arcOrbit ν ∧
          ρ.IsIntersectionCohomologySystem P κ A ∧ ρ.IsIntersectionCohomologySystem P ν B ∧
            ∃ (i : C ⟶ A ⊗ B) (r : A ⊗ B ⟶ C), i ≫ r = 𝟙 C) ∧
      ∀ κ ν A B, P.IsDominant κ → P.IsDominant ν → P.grassmannianPoint (-κ) ∉ P.arcOrbit ν →
        ρ.IsIntersectionCohomologySystem P κ A → ρ.IsIntersectionCohomologySystem P ν B →
          ∃ (r : ℕ) (η : Fin r → X →+ ℤ) (C : Fin r → ρ.SatakeCategory P),
            (∀ i, P.IsDominant (η i) ∧ η i ≠ 0 ∧ ρ.IsIntersectionCohomologySystem P (η i) (C i)) ∧
              ∃ b : Bicone C, b.pt = A ⊗ B ∧ Nonempty b.IsBilimit := by
  classical
  have := fun n => ρ.preservesFiniteLimits_pushforward_ambientInclusion (k := k) n
  have := fun n => ρ.preservesFiniteColimits_pushforward_ambientInclusion (k := k) n
  choose d γ hγ using fun n => ρ.exists_isFundamentalClass_ambientInclusion (k := k) n
  obtain ⟨M, -, -, hM, -, _, hwt, hder, hswap⟩ :=
    exists_convolution_families_cohomology hH P ρ γ hγ
  replace hwt := hwt (weightGrading ρ P γ hH hγ) fun _ _ => rfl
  have : Algebra.Smooth k H := hH.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have := additive_cohomology ρ P γ
  have := linear_cohomology ρ P γ
  have := faithful_cohomology hH P ρ γ hγ
  have := finite_cohomology hH P ρ γ hγ
  obtain ⟨_, _⟩ := exact_cohomology hH P ρ γ hγ
  obtain ⟨_, _, _, _, _⟩ := abelian_axioms_satakeCategory ρ P
  let _ : Abelian (ρ.SatakeCategory P) := {}
  obtain ⟨I, _, S, D, hcone, hdom, hL, hunit⟩ :=
    exists_gradedFibreData_cohomology hH P ρ γ hγ hwt hder hswap
  have hss := isSemisimpleCategory_of_monoidal_cohomology hH P ρ γ hγ hwt hder hswap
  obtain ⟨⟨hbr, hbrμ, -⟩, hsymm⟩ :=
    FibreFunctor.existsUnique_symmetric_braiding (ρ.cohomology P γ) D.swap
  let : SymmetricCategory (ρ.SatakeCategory P) := { hbr with symmetry := hsymm hbr hbrμ }
  let : (ρ.cohomology P γ).Braided := { braided := hbrμ }
  obtain ⟨hrig⟩ := FibreFunctor.nonempty_rightRigidCategory (ρ.cohomology P γ) D.line
  let := hrig
  let : RigidCategory (ρ.SatakeCategory P) := BraidedCategory.rigidCategoryOfRightRigidCategory
  have := monoidalPreadditive_of_faithful (ρ.cohomology P γ)
  refine ⟨M, hM.hasConvolutionMembers, hunit, fun η hη hη0 C hC => ?_,
    fun κ ν A B hκ hν hκν hA hB => ?_⟩
  · have : Simple C := simple_intersectionCohomologySystem hH P ρ hη hC
    have hη0' : η ∈ S.cone := by
      rw [hcone, ← sub_zero η]
      exact hη0
    obtain ⟨a, ha, q, hq⟩ := D.exists_ne_zero_tensor ((hdom η).2 hη) hη0'
    obtain ⟨e⟩ := (nonempty_iso_intersectionCohomologySystem_iff hH P ρ hη hη hC (hL η hη)).2 rfl
    let W := D.simpleObject a
    have : Simple W := D.simple a ha
    have hq' : W ◁ e.hom ≫ q ≠ 0 := fun h =>
      hq ((cancel_epi (W ◁ e.hom)).1 (h.trans comp_zero.symm))
    have : Simple (ᘁW : ρ.SatakeCategory P) := TensorCat.simple_of_simple_rightDual _ W
      (fun Z => ⟨Zᘁ, ⟨inferInstance⟩⟩) (fun Z => ⟨(ᘁZ : ρ.SatakeCategory P), ⟨inferInstance⟩⟩)
    obtain ⟨κ, hκ, hA⟩ := exists_isIntersectionCohomologySystem_of_simple hH P ρ
      (ᘁW : ρ.SatakeCategory P)
    obtain ⟨i⟩ := SatakeCategory.nonempty_retract_internalEnd (V := C) (W := W)
      (fun g _ => (isSplitMono_of_isSemisimpleCategory g).exists_splitMono.elim
        fun s => ⟨s.retraction, s.id⟩) hq'
    exact ⟨κ, a, ᘁW, W, hκ, (hdom a).1 ha,
      grassmannianPoint_neg_mem_arcOrbit_of_exactPairing hH hγ hwt hκ ((hdom a).1 ha) hA
        (hL a ((hdom a).1 ha)), hA, hL a ((hdom a).1 ha), i.i, i.r, i.retract⟩
  · obtain ⟨r, η, C, hC, b, hb, hb'⟩ :=
      isSumOfIntersectionCohomology_of_isSemisimpleCategory hH (A ⊗ B)
    refine ⟨r, η, C, fun i => ⟨(hC i).1, fun h0 => hκν ?_, (hC i).2⟩, b, hb, hb'⟩
    have := simple_intersectionCohomologySystem hH P ρ hκ hA
    have := simple_intersectionCohomologySystem hH P ρ hν hB
    have := simple_intersectionCohomologySystem hH P ρ (hC i).1 (hC i).2
    obtain ⟨e⟩ := (nonempty_iso_intersectionCohomologySystem_iff hH P ρ (fun _ _ => le_rfl)
      (hC i).1 hunit (hC i).2).2 h0.symm
    let f : 𝟙_ (ρ.SatakeCategory P) ⟶ A ⊗ B := e.hom ≫ b.ι i ≫ eqToHom hb
    have hf : f ≠ 0 := fun h => id_nonzero (C i) <| by
      have h' : f ≫ eqToHom hb.symm ≫ b.π i = e.hom := by simp [f]
      rw [← cancel_epi e.hom, Category.comp_id, ← h', h, zero_comp, zero_comp]
    let g : Aᘁ ⟶ B := (ρ_ _).inv ≫ (tensorLeftHomEquiv (𝟙_ _) A Aᘁ B).symm f
    have hg : g ≠ 0 := fun h => hf <| by
      rw [← (tensorLeftHomEquiv (𝟙_ _) A Aᘁ B).apply_symm_apply f,
        (cancel_epi (ρ_ Aᘁ).inv).1 (h.trans comp_zero.symm)]
      simp [tensorLeftHomEquiv]
    let _ := BraidedCategory.exactPairing_swap A Aᘁ
    have : Simple (Aᘁ) := TensorCat.simple_of_simple_rightDual _ A
      (fun Z => ⟨Zᘁ, ⟨inferInstance⟩⟩) (fun Z => ⟨(ᘁZ : ρ.SatakeCategory P), ⟨inferInstance⟩⟩)
    have := isIso_of_hom_simple hg
    exact grassmannianPoint_neg_mem_arcOrbit_of_exactPairing hH hγ hwt hκ hν hA
      ((ρ.IsIntersectionCohomologySystem P ν).prop_of_iso (asIso g).symm hB)

end SatakeTheory

end
