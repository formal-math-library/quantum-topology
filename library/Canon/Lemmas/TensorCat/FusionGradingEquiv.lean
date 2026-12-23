/-
Gradings of a fusion category by degrees and as decompositions.
-/
import Canon.Lemmas.Links2.GradedFusion
import Canon.Lemmas.TensorCat.GCrossed.GradingFinite
import Canon.Lemmas.TensorCat.GradingSimple

/-!
# The two meanings of a grading of a fusion category

A grading of a fusion category `C` by a group `G` is a function from the classes of simple objects
to `G`, or the corresponding decomposition `C = ⊕ C_g`, where `C_g` consists of the direct sums of
simple objects of degree `g`.

* `TensorCat.FusionGrading.exists_equiv_grading`: every decomposition comes from one function.
-/

universe w w' v u

namespace TensorCat.FusionGrading

open CategoryTheory CategoryTheory.Limits MonoidalCategory Published2.GradedFusion

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- A simple object lies in the component of its degree. -/
theorem component_deg (γ : FusionGrading k G C) (X : C) [hX : Simple X] :
    component γ (γ.deg (SimpleClass.mk X)) X := by
  let b : Bicone fun _ : Fin 1 => X :=
    { pt := X, π := fun _ => 𝟙 X, ι := fun _ => 𝟙 X, ι_π := fun i j => by
        rw [dif_pos (Subsingleton.elim i j)]; simp }
  exact ⟨1, _, b, ⟨isBilimitOfTotal b (by simp [b])⟩, ⟨Iso.refl X⟩, fun _ => ⟨hX, rfl⟩⟩

variable (k G C) in
/-- **Gradings by degrees and decompositions.**  The gradings of a fusion category by a group `G`,
as functions on the classes of simple objects, correspond one to one to its decompositions
`C = ⊕ C_g`: the component `C_g` consists of the direct sums of simple objects of degree `g`. -/
theorem exists_equiv_grading : ∃ e : FusionGrading k G C ≃ Grading G C,
    ∀ γ, (e γ).component = component γ := by
  have := IsLocallyFinite.hasKernels k C
  choose δ hδ using exists_grading (k := k) (G := G) (C := C)
  have hne (X : C) [Simple X] : ¬ IsZero X := Simple.not_isZero X
  refine ⟨.ofBijective δ ⟨fun γ γ' h => ?_, fun ε => ?_⟩, hδ⟩
  · have hd : γ.deg = γ'.deg := funext fun a => by
      have h1 := γ.component_deg a.out
      have h2 := γ'.component_deg a.out
      rw [SimpleClass.mk_out, ← hδ] at h1 h2
      exact (δ γ').eq_of_mem_of_mem (hne _) (h ▸ h1) h2
    cases γ
    cases γ'
    congr
  · choose deg hdeg using fun a : SimpleClass C => ε.exists_component_of_simple a.out
    have hs (X : C) [Simple X] : ε.component (deg (SimpleClass.mk X)) X :=
      let ⟨i⟩ := SimpleClass.nonempty_out_mk_iso X
      ε.of_iso i (hdeg _)
    let γ : FusionGrading k G C := ⟨deg, fun X Y Z _ _ _ ⟨r⟩ => ε.eq_of_mem_of_mem (hne Z) (hs Z)
      (ε.of_retract r.i r.r r.retract (ε.tensor_mem (hs X) (hs Y)))⟩
    refine ⟨γ, Grading.eq_of_component_eq ((hδ γ).trans ?_)⟩
    refine funext fun g => funext fun X => propext ⟨?_, fun h => ?_⟩
    · rintro ⟨n, S, b, ⟨hb⟩, ⟨i⟩, hS⟩
      exact ε.of_iso i.symm (ε.biproduct_mem g b hb fun j => let ⟨_, hj⟩ := hS j; hj ▸ hs (S j))
    · obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨i⟩⟩ := exists_bicone_simple k X
      refine ⟨n, S, b, ⟨hb⟩, ⟨i⟩, fun j => ⟨hS j, ?_⟩⟩
      have := hS j
      exact ε.eq_of_mem_of_mem (hne _) (hs (S j))
        (ε.of_retract (b.ι j ≫ i.inv) (i.hom ≫ b.π j) (by simp) h)

end TensorCat.FusionGrading
