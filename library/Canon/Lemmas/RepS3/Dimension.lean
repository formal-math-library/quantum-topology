import Canon.Lemmas.RepS3.Classification
import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Dimension

universe w v u

namespace CategoryTheory.RepS3

open MonoidalCategory Module

section Perron

open Finset

/-- The Perron root of a nonnegative matrix with a positive eigenvector `d` is its eigenvalue. -/
theorem perronRoot_eq_of_pos_eigenvector {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j) (d : ι → ℝ) (hd : ∀ i, 0 < d i) (r : ℝ)
    (h : ∀ i, ∑ j, A i j * d j = r * d i) : A.perronRoot = r := by
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨i⟩ := ‹Nonempty ι›
    refine ⟨?_, d, fun hd0 => (hd i).ne' (congrFun hd0 i), fun i => ?_⟩
    · have h0 : 0 ≤ r * d i := h i ▸ sum_nonneg fun j _ => mul_nonneg (hA i j) (hd j).le
      exact nonneg_of_mul_nonneg_left h0 (hd i)
    · rw [finsum_eq_sum_of_fintype]; exact h i
  · rintro s ⟨hs0, v, hv, hs⟩
    obtain ⟨i₀, -, hi₀⟩ := exists_max_image univ (fun i => |v i| / d i) univ_nonempty
    set c := |v i₀| / d i₀
    have hle : ∀ j, |v j| ≤ c * d j := fun j => by
      have := hi₀ j (mem_univ j)
      rwa [div_le_iff₀ (hd j)] at this
    have hc : 0 < |v i₀| := by
      by_contra h0
      apply hv
      funext j
      have : c = 0 := by simp only [c]; rw [le_antisymm (not_lt.1 h0) (abs_nonneg _), zero_div]
      have := hle j
      rw [‹c = 0›, zero_mul] at this
      exact abs_nonpos_iff.1 this
    have key : s * |v i₀| ≤ r * |v i₀| := by
      have hs' := hs i₀
      rw [finsum_eq_sum_of_fintype] at hs'
      have hcd : c * d i₀ = |v i₀| := div_mul_cancel₀ _ (hd i₀).ne'
      calc s * |v i₀| = |∑ j, A i₀ j * v j| := by rw [hs', abs_mul, abs_of_nonneg hs0]
        _ ≤ ∑ j, |A i₀ j * v j| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, A i₀ j * (c * d j) := sum_le_sum fun j _ => by
          rw [abs_mul, abs_of_nonneg (hA i₀ j)]
          exact mul_le_mul_of_nonneg_left (hle j) (hA i₀ j)
        _ = c * (r * d i₀) := by
          rw [← h i₀, mul_sum]; exact sum_congr rfl fun j _ => by ring
        _ = r * |v i₀| := by rw [← hcd]; ring
    exact le_of_mul_le_mul_right key hc

end Perron

/-- `FPdim` only depends on the isomorphism class. -/
theorem frobeniusPerronDim_congr {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] {X X' : C} (e : X ≅ X') :
    frobeniusPerronDim k X = frobeniusPerronDim k X' := by
  unfold frobeniusPerronDim
  congr 1
  funext Z Y
  simp only [Linear.multiplicity]
  rw [(Linear.homCongr k (Iso.refl _) (whiskerRightIso e _)).finrank_eq]

/-- `𝟙, sgn, std` are pairwise non-isomorphic. -/
theorem not_iso_simples {i j : Fin 3} (hij : i ≠ j) : ¬ Nonempty (simples i ≅ simples j) :=
  fun ⟨e⟩ => by
    have h := (Linear.homCongr ℂ (Iso.refl (simples i)) e).finrank_eq
    rw [finrank_hom_simples, finrank_hom_simples, if_pos rfl, if_neg hij] at h
    exact one_ne_zero h

/-- The isomorphism class of `Xᵢ`. -/
noncomputable def toClass (i : Fin 3) : SimpleClass RepS3 :=
  ⟨⟦simples i⟧, by
    have := simple_simples i
    exact Simple.of_iso (Quotient.mk_out (s := isIsomorphicSetoid _) (simples i)).some⟩

/-- The representative of the class of `Xᵢ` is isomorphic to `Xᵢ`. -/
theorem nonempty_out_iso (i : Fin 3) : Nonempty ((toClass i).1.out ≅ simples i) :=
  Quotient.mk_out (s := isIsomorphicSetoid _) (simples i)

/-- Every isomorphism class of simple objects is the class of exactly one `Xᵢ`. -/
theorem toClass_bijective : Function.Bijective toClass :=
  ⟨fun i j h => by
    by_contra hij
    exact not_iso_simples hij ⟨(nonempty_out_iso i).some.symm ≪≫
      eqToIso (by rw [h]) ≪≫ (nonempty_out_iso j).some⟩,
    fun x => by
      obtain ⟨i, ⟨e⟩⟩ := exists_iso_simples x.1.out x.2
      refine ⟨i, Subtype.ext ?_⟩
      change ⟦simples i⟧ = x.1
      rw [← Quotient.out_eq x.1]
      exact _root_.Quotient.sound ⟨e.symm⟩⟩

/-- The classes of simple objects of `Rep(S₃)`, indexed by `Fin 3`: they are `𝟙, sgn, std`. -/
noncomputable def simpleClassEquiv : Fin 3 ≃ SimpleClass RepS3 :=
  Equiv.ofBijective toClass toClass_bijective

/-- `Rep(S₃)` has finitely many classes of simple objects. -/
noncomputable instance fintypeSimpleClass : Fintype (SimpleClass RepS3) :=
  Fintype.ofEquiv _ simpleClassEquiv

/-- `Rep(S₃)` has a simple object. -/
instance nonemptySimpleClass : Nonempty (SimpleClass RepS3) := ⟨toClass 0⟩

/-- The fusion coefficient `[Xᵢ ⊗ Y : Z]` on classes. -/
theorem multiplicity_toClass (i j l : Fin 3) :
    Linear.multiplicity ℂ (toClass l).1.out (simples i ⊗ (toClass j).1.out) = fusion i j l := by
  obtain ⟨el⟩ := nonempty_out_iso l
  obtain ⟨ej⟩ := nonempty_out_iso j
  rw [Linear.multiplicity, (Linear.homCongr ℂ el (whiskerLeftIso (simples i) ej)).finrank_eq,
    (Linear.homCongr ℂ el el).finrank_eq, finrank_hom_tensor, finrank_hom_simples, if_pos rfl,
    Nat.div_one]

/-- `FPdim` of `𝟙, sgn, std` is `1, 1, 2`. -/
theorem frobeniusPerronDim_simples (i : Fin 3) :
    frobeniusPerronDim ℂ (simples i) = fpdims i := by
  unfold frobeniusPerronDim
  refine perronRoot_eq_of_pos_eigenvector _ (fun _ _ => Nat.cast_nonneg _)
    (fun Z => (fpdims (simpleClassEquiv.symm Z) : ℝ)) (fun Z => ?_) _ (fun Z => ?_)
  · generalize simpleClassEquiv.symm Z = l
    fin_cases l <;> simp [fpdims]
  · obtain ⟨l, rfl⟩ := simpleClassEquiv.surjective Z
    rw [← simpleClassEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply]
    change ∑ j, (Linear.multiplicity ℂ (toClass l).1.out (simples i ⊗ (toClass j).1.out) : ℝ) *
      (fpdims j : ℝ) = _
    simp only [multiplicity_toClass]
    exact_mod_cast fusion_fpdims i l

/-- `FPdim` of a simple object isomorphic to `Xᵢ` is `dᵢ`. -/
theorem frobeniusPerronDim_of_iso {X : RepS3} {i : Fin 3} (e : X ≅ simples i) :
    frobeniusPerronDim ℂ X = fpdims i := by
  rw [frobeniusPerronDim_congr e, frobeniusPerronDim_simples]

/-- `FPdim(𝟙) = 1`. -/
theorem frobeniusPerronDim_tensorUnit : frobeniusPerronDim ℂ (𝟙_ RepS3) = 1 := by
  simpa [simples, fpdims] using frobeniusPerronDim_simples 0

/-- `FPdim(sgn) = 1`. -/
theorem frobeniusPerronDim_sgn : frobeniusPerronDim ℂ sgn = 1 := by
  simpa [simples, fpdims] using frobeniusPerronDim_simples 1

/-- `FPdim(std) = 2`. -/
theorem frobeniusPerronDim_std : frobeniusPerronDim ℂ std = 2 := by
  simpa [simples, fpdims] using frobeniusPerronDim_simples 2

/-- The simple objects have `FPdim` `1, 1, 2`: every simple `X` has `FPdim(X) = dᵢ` for some `i`. -/
theorem exists_frobeniusPerronDim_eq (X : RepS3) (hX : Simple X) :
    ∃ i, frobeniusPerronDim ℂ X = fpdims i := by
  obtain ⟨i, ⟨e⟩⟩ := exists_iso_simples X hX
  exact ⟨i, frobeniusPerronDim_of_iso e⟩

/-- `Σ_{Z ∈ O(C)} FPdim(Z)² = 1² + 1² + 2² = 6`, summed over the simple classes. -/
theorem finsum_frobeniusPerronDim_sq :
    ∑ᶠ Z : SimpleClass RepS3, frobeniusPerronDim ℂ Z.1.out ^ 2 = 6 := by
  rw [← finsum_comp_equiv simpleClassEquiv, finsum_eq_sum_of_fintype, Fin.sum_univ_three]
  change frobeniusPerronDim ℂ (toClass 0).1.out ^ 2 + frobeniusPerronDim ℂ (toClass 1).1.out ^ 2
    + frobeniusPerronDim ℂ (toClass 2).1.out ^ 2 = 6
  rw [frobeniusPerronDim_of_iso (nonempty_out_iso 0).some,
    frobeniusPerronDim_of_iso (nonempty_out_iso 1).some,
    frobeniusPerronDim_of_iso (nonempty_out_iso 2).some]
  norm_num [fpdims_zero, fpdims_one, fpdims_two]

/-- `Rep(S₃)` is not pointed: `std` is not invertible, as `dim (std ⊗ Y) = 2 dim Y ≠ 1`. -/
theorem not_isPointed : ¬ IsPointed RepS3 := fun h => by
  obtain ⟨Y, ⟨e⟩, -⟩ := h (simples 2) (simple_simples 2)
  have h := (FDRep.isoToLinearEquiv e).finrank_eq
  have h0 : finrank ℂ (𝟙_ RepS3) = 1 := finrank_simples 0
  rw [finrank_tensor, finrank_simples 2, h0] at h
  rw [fpdims_two] at h
  omega

/-- The fusion coefficients on representatives of classes. -/
theorem multiplicity_toClass_out (i j l : Fin 3) :
    Linear.multiplicity ℂ (toClass l).1.out ((toClass i).1.out ⊗ (toClass j).1.out) =
      fusion i j l := by
  obtain ⟨el⟩ := nonempty_out_iso l
  obtain ⟨ei⟩ := nonempty_out_iso i
  obtain ⟨ej⟩ := nonempty_out_iso j
  rw [Linear.multiplicity, (Linear.homCongr ℂ el (tensorIso ei ej)).finrank_eq,
    (Linear.homCongr ℂ el el).finrank_eq, finrank_hom_tensor, finrank_hom_simples, if_pos rfl,
    Nat.div_one]

/-- A fusion rule `N_{ij}^l ≠ 0` gives `[Xᵢ][Xⱼ] = [X_l]` in the universal grading group. -/
theorem universalGrading_mul_of_fusion (i j l : Fin 3) (h : fusion i j l ≠ 0) :
    (universalGrading ℂ (toClass i) * universalGrading ℂ (toClass j) :
      UniversalGradingGroup ℂ RepS3) = universalGrading ℂ (toClass l) := by
  have h1 := PresentedGroup.one_of_mem (rels := {r | ∃ X Y Z : SimpleClass RepS3,
    Linear.multiplicity ℂ Z.1.out (X.1.out ⊗ Y.1.out) ≠ 0 ∧
      r = (FreeGroup.of Z)⁻¹ * (FreeGroup.of X * FreeGroup.of Y)})
    ⟨toClass i, toClass j, toClass l, by rw [multiplicity_toClass_out]; exact h, rfl⟩
  rw [map_mul, map_inv, map_mul, inv_mul_eq_one] at h1
  exact h1.symm

/-- Every generator of the universal grading group is trivial. -/
theorem universalGrading_eq_one (x : SimpleClass RepS3) : universalGrading ℂ x = 1 := by
  have h2 : universalGrading ℂ (toClass 2) = 1 := by
    have := universalGrading_mul_of_fusion 2 2 2 (by decide)
    exact mul_eq_left.1 this
  obtain ⟨l, rfl⟩ := toClass_bijective.2 x
  rw [← universalGrading_mul_of_fusion 2 2 l (by fin_cases l <;> decide), h2, one_mul]

/-- The universal grading group of `Rep(S₃)` is trivial. -/
theorem subsingleton_universalGradingGroup : Subsingleton (UniversalGradingGroup ℂ RepS3) := by
  have h : (MonoidHom.id (UniversalGradingGroup ℂ RepS3)) = 1 :=
    PresentedGroup.ext fun x => universalGrading_eq_one x
  exact ⟨fun a b => by
    rw [← MonoidHom.id_apply _ a, ← MonoidHom.id_apply _ b, h]; rfl⟩

end CategoryTheory.RepS3
