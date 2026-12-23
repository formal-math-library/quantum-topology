import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Lifts through designated vertices

A map lifts along `p` as soon as its vertices lift to designated vertices and every boundary whose
last vertex is designated fills over its image. For designated vertices final over the base this is
the existence of right Kan extensions cell by cell.
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory

universe u

namespace SSet

variable {E S T : SSet.{u}}

/-- The last vertex of the boundary of a positive-dimensional simplex. -/
def boundaryVertexLast (m : ℕ) : (∂Δ[m + 1] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm (Fin.last (m + 1)), by rw [boundary_obj_eq_univ 0 (m + 1)]; trivial⟩

open relativeCellComplexOfMono in
/-- A map lifts when its vertices lift to designated ones and boundaries ending at designated
vertices fill. -/
theorem exists_lift_of_designated (p : E ⟶ S) (τ : T ⟶ S) (D : Set (E _⦋0⦌))
    (z : T _⦋0⦌ → E _⦋0⦌) (hz : ∀ v, z v ∈ D) (hpz : ∀ v, p.app _ (z v) = τ.app _ v)
    (hfill : ∀ (m : ℕ) (a : (∂Δ[m + 1] : SSet.{u}) ⟶ E) (b : Δ[m + 1] ⟶ S),
      a ≫ p = ∂Δ[m + 1].ι ≫ b → a.app _ (boundaryVertexLast m) ∈ D →
        ∃ σ : Δ[m + 1] ⟶ E, ∂Δ[m + 1].ι ≫ σ = a ∧ σ ≫ p = b) :
    ∃ g : T ⟶ E, g ≫ p = τ ∧ ∀ v, g.app _ v = z v := by
  let C : T.Subcomplex := ⊥
  let S' := skeletonOfMono C.ι
  let R := relativeCellComplexOfMono C.ι
  let Φ : ∀ d, ((S' d : SSet.{u}) ⟶ E) → Prop := fun d g ↦
    g ≫ p = (S' d).ι ≫ τ ∧ ∀ v : (S' d : SSet.{u}) _⦋0⦌, g.app _ v = z v.1
  have hstep : ∀ d (g : (S' d : SSet.{u}) ⟶ E), Φ d g →
      ∃ g' : (S' (d + 1) : SSet.{u}) ⟶ E, r C.ι d ≫ g' = g ∧ Φ (d + 1) g' := by
    intro d g hg
    have hcell : ∀ c : Cell C.ι d, ∃ σ : (Δ[d] : SSet.{u}) ⟶ E,
        (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι ≫ σ = c.ιSigmaBoundary ≫ t C.ι d ≫ g ∧
          σ ≫ p = c.map ≫ τ ∧ ∀ v : (Δ[d] : SSet.{u}) _⦋0⦌,
            σ.app _ v = z (c.map.app _ v) := by
      intro c
      match d, c with
      | 0, c =>
        refine ⟨yonedaEquiv.symm (z c.simplex), ?_, ?_, fun v ↦ ?_⟩
        · refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun w ↦ ?_)
          exact (w.2 fun i ↦ ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩).elim
        · rw [yonedaEquiv_symm_comp, hpz]
          exact (yonedaEquiv_symm_comp _ _).symm
        · obtain rfl : v = yonedaEquiv (𝟙 Δ[0]) :=
            stdSimplex.ext _ _ fun i ↦ Subsingleton.elim (α := Fin 1) _ _
          rw [← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply, ← yonedaEquiv_comp,
            Category.id_comp]
          exact congrArg z (Equiv.apply_symm_apply _ _).symm
      | m + 1, c =>
        have hsq : c.ιSigmaBoundary ≫ t C.ι (m + 1) ≫ (S' (m + 1)).ι =
            (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι ≫ c.map := by simp [S']
        obtain ⟨σ, hσ, hσp⟩ := hfill m (c.ιSigmaBoundary ≫ t C.ι (m + 1) ≫ g) (c.map ≫ τ)
          (by rw [Category.assoc, Category.assoc, hg.1]; exact congrArg (· ≫ τ) hsq)
          (by
            show g.app _ _ ∈ D
            rw [hg.2]
            exact hz _)
        refine ⟨σ, hσ, hσp, fun v ↦ ?_⟩
        have hv : v ∈ (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj _ := by
          rw [boundary_obj_eq_univ 0 (m + 1)]; trivial
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app hσ _) ⟨v, hv⟩).trans ?_
        exact (hg.2 _).trans (congrArg z
          ((ConcreteCategory.congr_hom (NatTrans.congr_app hsq (op ⦋0⦌)) ⟨v, hv⟩ :)))
    choose σ hσ hσp hσz using hcell
    let g' := (isPushout C.ι d).desc g (Sigma.desc σ) (Sigma.hom_ext _ _ fun c ↦ by
      rw [Cell.ι_l_assoc, Sigma.ι_desc, hσ])
    have hr : r C.ι d ≫ g' = g := IsPushout.inl_desc _ _ _ _
    have hb : b C.ι d ≫ g' = Sigma.desc σ := IsPushout.inr_desc _ _ _ _
    refine ⟨g', hr, (isPushout C.ι d).hom_ext ?_ ?_, fun v ↦ ?_⟩
    · rw [reassoc_of% hr, hg.1]
      rfl
    · refine Sigma.hom_ext _ _ fun c ↦ ?_
      rw [reassoc_of% hb, Sigma.ι_desc_assoc, hσp]
      simp [S']
    · by_cases hd : 0 < d
      · have hv : v.1 ∈ (S' d).obj (op ⦋0⦌) := by
          rw [skeletonOfMono_obj_eq_top C.ι hd]; trivial
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hr (op ⦋0⦌)) ⟨v.1, hv⟩).trans
          (hg.2 ⟨v.1, hv⟩)
      · obtain rfl : d = 0 := by omega
        let c : Cell C.ι 0 :=
          { simplex := v.1
            nonDegenerate := by simp
            notMem := by rintro ⟨w, -⟩; exact w.2 }
        let o : (Δ[0] : SSet.{u}) _⦋0⦌ := yonedaEquiv (𝟙 Δ[0])
        have e : (b C.ι 0).app _ (c.ιSigmaStdSimplex.app _ o) = v :=
          Subtype.ext (((ConcreteCategory.congr_hom (NatTrans.congr_app (Cell.ι_b_ι c)
              (op ⦋0⦌)) o :)).trans
            (by simp [o, c]))
        rw [← e]
        refine Eq.trans ?_ ((hσz c o).trans (congrArg z ?_))
        · have h : c.ιSigmaStdSimplex ≫ b C.ι 0 ≫ g' = σ c := by rw [hb, Sigma.ι_desc]
          exact (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) o :)
        · exact ((ConcreteCategory.congr_hom (NatTrans.congr_app (Cell.ι_b_ι c) (op ⦋0⦌)) o :)).symm
  choose next hr hnext using hstep
  have h₀ : ∀ (k : SimplexCategoryᵒᵖ), ((S' 0).obj k) → False := fun k w ↦ by
    obtain ⟨w, hw⟩ := w
    rw [show S' 0 = ⊥ by simp [S', C]] at hw
    exact hw
  let g₀ : (S' 0 : SSet.{u}) ⟶ E :=
    { app := fun k ↦ ↾fun w ↦ (h₀ k w).elim
      naturality := fun k _ _ ↦ ConcreteCategory.hom_ext _ _ fun w ↦ (h₀ k w).elim }
  let seq : ∀ d, {g : (S' d : SSet.{u}) ⟶ E // Φ d g} := fun d ↦
    Nat.rec ⟨g₀, NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun w ↦ (h₀ k w).elim),
      fun w ↦ (h₀ _ w).elim⟩ (fun d g ↦ ⟨next d g.1 g.2, hnext d g.1 g.2⟩) d
  let c : Cocone R.F := Cocone.mk E (NatTrans.ofSequence (fun d ↦ (seq d).1) fun d ↦
    (hr d (seq d).1 (seq d).2).trans (Category.comp_id _).symm)
  have hfac : ∀ d, (S' d).ι ≫ R.isColimit.desc c = (seq d).1 := R.isColimit.fac c
  refine ⟨R.isColimit.desc c, R.isColimit.hom_ext fun d ↦ ?_, fun v ↦ ?_⟩
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) (R.isColimit.fac c d))).trans
      (seq d).2.1
  · have hv : v ∈ (S' 1).obj (op ⦋0⦌) := by
      rw [skeletonOfMono_obj_eq_top C.ι zero_lt_one]; trivial
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hfac 1) (op ⦋0⦌)) ⟨v, hv⟩).trans
      ((seq 1).2.2 ⟨v, hv⟩)

end SSet
