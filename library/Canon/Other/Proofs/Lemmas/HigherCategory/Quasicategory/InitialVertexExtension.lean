import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoconeExtension
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Extending maps towards an initial vertex

A map on a subcomplex which contains all vertices extends to the whole as soon as every
non-degenerate simplex outside of it starts at a vertex that is sent to an initial one.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {T E : SSet.{u}}

open relativeCellComplexOfMono in
/-- A map extends over the cells which start at an initial vertex. -/
theorem exists_extension_of_isInitialVertex {a : E _⦋0⦌} (ha : IsInitialVertex_o a)
    (C : T.Subcomplex) (f : (C : SSet.{u}) ⟶ E) (hv : ∀ v : T _⦋0⦌, v ∈ C.obj _)
    (hf : ∀ (n : ℕ) (x : T _⦋n + 1⦌), x ∈ T.nonDegenerate _ → x ∉ C.obj _ →
      f.app _ ⟨T.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op x, hv _⟩ = a) :
    ∃ g : T ⟶ E, C.ι ≫ g = f := by
  let S := skeletonOfMono C.ι
  have hC : ∀ d, C ≤ S d := fun d ↦ le_trans (by simp) (le_sup_left : Subcomplex.range C.ι ≤ _)
  have hstep : ∀ d (g : (S d : SSet.{u}) ⟶ E), Subcomplex.homOfLE (hC d) ≫ g = f →
      ∃ g' : (S (d + 1) : SSet.{u}) ⟶ E, r C.ι d ≫ g' = g ∧
        Subcomplex.homOfLE (hC (d + 1)) ≫ g' = f := by
    intro d g hg
    have hcell : ∀ c : Cell C.ι d, ∃ τ : (Δ[d] : SSet.{u}) ⟶ E,
        (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι ≫ τ = c.ιSigmaBoundary ≫ t C.ι d ≫ g := by
      intro c
      match d, c with
      | 0, c => exact (c.notMem ⟨⟨_, hv c.simplex⟩, rfl⟩).elim
      | m + 1, c =>
        refine ha m _ ?_
        rw [← hf m c.simplex c.nonDegenerate fun h ↦ c.notMem ⟨⟨_, h⟩, rfl⟩, ← hg]
        refine congrArg (g.app _) (Subtype.ext ?_)
        exact (congrArg (fun z : (∂Δ[m + 1] : SSet.{u}) ⟶ T ↦ z.app _ (boundaryVertexZero m))
          (by simp [S] : c.ιSigmaBoundary ≫ t C.ι (m + 1) ≫ (S (m + 1)).ι =
            (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι ≫ c.map)).trans rfl
    choose τ hτ using hcell
    let g' := (isPushout C.ι d).desc g (Sigma.desc τ) (Sigma.hom_ext _ _ fun c ↦ by
      rw [Cell.ι_l_assoc, Sigma.ι_desc, hτ])
    have hr : r C.ι d ≫ g' = g := IsPushout.inl_desc _ _ _ _
    exact ⟨g', hr, by rw [← hg, ← hr]; rfl⟩
  choose next hr hnext using hstep
  let f₀ : (S 0 : SSet.{u}) ⟶ E := Subcomplex.homOfLE (by simp [S]) ≫ f
  let seq : ∀ d, {g : (S d : SSet.{u}) ⟶ E // Subcomplex.homOfLE (hC d) ≫ g = f} := fun d ↦
    Nat.rec ⟨f₀, rfl⟩ (fun d g ↦ ⟨next d g.1 g.2, hnext d g.1 g.2⟩) d
  let R := relativeCellComplexOfMono C.ι
  let c : Cocone R.F := Cocone.mk E (NatTrans.ofSequence (fun d ↦ (seq d).1) fun d ↦
    (hr d (seq d).1 (seq d).2).trans (Category.comp_id _).symm)
  refine ⟨R.isColimit.desc c, ?_⟩
  have h₀ : (S 0).ι ≫ R.isColimit.desc c = (seq 0).1 := R.isColimit.fac c 0
  rw [← (seq 0).2, ← h₀]
  rfl

/-- An initial vertex maps to any family of simplices, relative to a subcomplex. -/
theorem exists_homotopy_of_isInitialVertex {W : SSet.{u}} {a : E _⦋0⦌} (ha : IsInitialVertex_o a)
    (W' : W.Subcomplex) (Φ' : (W' : SSet.{u}) ⊗ Δ[1] ⟶ E) (ψ : W ⟶ E)
    (h₀ : ι₀ ≫ Φ' = const a) (h₁ : ι₁ ≫ Φ' = W'.ι ≫ ψ) :
    ∃ Φ : W ⊗ Δ[1] ⟶ E, ι₀ ≫ Φ = const a ∧ ι₁ ≫ Φ = ψ ∧ W'.ι ▷ Δ[1] ≫ Φ = Φ' := by
  let C : (W ⊗ Δ[1]).Subcomplex := W'.unionProd ∂Δ[1]
  have hC := Subcomplex.unionProd.isPushout W' (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let ends : W ⊗ (∂Δ[1] : SSet.{u}) ⟶ E :=
    lift (lift (fst _ _) (fst _ _)) (snd _ _) ≫ coconeEnds (const a) ψ
  have w : W'.ι ▷ (∂Δ[1] : SSet.{u}) ≫ ends =
      (W' : SSet.{u}) ◁ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ Φ' := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨z, e, he⟩ ↦ ?_
    change (if stdSimplex.asOrderHom e 0 = 0 then (const a : W ⟶ E).app m z.1
      else ψ.app m z.1) = Φ'.app m (z, e)
    rcases eq_or_eq_of_mem_boundary_one he with h | h
    · rw [if_pos (h 0), app_end_zero Φ' z h, h₀]; rfl
    · rw [if_neg (by rw [h 0]; exact one_ne_zero), app_end_one Φ' z h, h₁]; rfl
  let f : (C : SSet.{u}) ⟶ E := hC.desc ends Φ' w
  have fe : ∀ {m} (p : (W ⊗ Δ[1]).obj m) (hp : p ∈ C.obj m)
      (he : p.2 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m), f.app m ⟨p, hp⟩ =
        if stdSimplex.asOrderHom p.2 0 = 0 then (const a : W ⟶ E).app m p.1 else ψ.app m p.1 :=
    fun {m} p hp he ↦ ConcreteCategory.congr_hom (NatTrans.congr_app (hC.inl_desc ends Φ' w) m)
      ((p.1, ⟨p.2, he⟩) : (W ⊗ (∂Δ[1] : SSet.{u})).obj m)
  have hb : ∀ t : (Δ[1] : SSet.{u}) _⦋0⦌,
      t ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj _ := fun t ↦ by
    rw [boundary_obj_eq_univ 0 1]; trivial
  obtain ⟨Φ, hΦ⟩ := exists_extension_of_isInitialVertex ha C f
    (fun v ↦ Or.inl ⟨trivial, hb v.2⟩) fun n x _ hx ↦ by
      refine (fe _ _ (hb _)).trans ((if_pos ?_).trans (by simp [SSet.const]))
      by_contra h
      refine hx (Or.inl ⟨trivial, fun hs ↦ ?_⟩)
      obtain ⟨i, hi⟩ := hs 0
      exact h (Fin.le_zero_iff.1
        (((stdSimplex.asOrderHom x.2).monotone (Fin.zero_le i)).trans_eq hi))
  refine ⟨Φ, ?_, ?_, ?_⟩
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun d ↦ ?_
    have he : (ι₀.app m d).2 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m := fun hs ↦ by
      obtain ⟨i, hi⟩ := hs 1
      exact (by decide : (0 : Fin 2) ≠ 1) hi
    have := ConcreteCategory.congr_hom (NatTrans.congr_app hΦ m)
      ⟨ι₀.app m d, Or.inl ⟨trivial, he⟩⟩
    exact this.trans ((fe _ _ he).trans (if_pos rfl))
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun d ↦ ?_
    have he : (ι₁.app m d).2 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m := fun hs ↦ by
      obtain ⟨i, hi⟩ := hs 0
      exact (by decide : (1 : Fin 2) ≠ 0) hi
    have := ConcreteCategory.congr_hom (NatTrans.congr_app hΦ m)
      ⟨ι₁.app m d, Or.inl ⟨trivial, he⟩⟩
    exact this.trans ((fe _ _ he).trans (if_neg (by decide : (1 : Fin 2) ≠ 0)))
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨z, e⟩ ↦ ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ m)
      ⟨(z.1, e), Or.inr ⟨z.2, trivial⟩⟩).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (hC.inr_desc ends Φ' w) m)
        ((z, e) : ((W' : SSet.{u}) ⊗ Δ[1]).obj m))

end SSet
