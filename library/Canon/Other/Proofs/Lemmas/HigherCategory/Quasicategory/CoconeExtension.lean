import Canon.Other.Proofs.HigherCategory.Quasicategory.Basic
import Canon.Other.Proofs.Lemmas.HigherCategory.EquivalenceEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.PathSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.InvertibleExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.RightFibration
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Extending cocones along deformations

Let `B` deform into `A`, moving towards it and keeping it, and let `X` be a quasicategory. A map
on `(A × W ∪ B × W') × Δ¹` which is a cocone under `F : B ⟶ X` with cone point `a : W ⟶ X` extends
to such a cocone on `B × W × Δ¹`: composing with the deformation gives a cocone which agrees with
the given one up to an invertible homotopy relative to the ends, and invertible homotopies extend.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {B W D X : SSet.{u}} {m : SimplexCategoryᵒᵖ}

/-- A simplex of the boundary of the interval is constant at one of its ends. -/
theorem eq_or_eq_of_mem_boundary_one {e : (Δ[1] : SSet.{u}).obj m}
    (he : e ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m) :
    (∀ i, stdSimplex.asOrderHom e i = 0) ∨ ∀ i, stdSimplex.asOrderHom e i = 1 := by
  by_contra h
  simp only [not_or, not_forall] at h
  obtain ⟨⟨i, hi⟩, j, hj⟩ := h
  exact he fun c ↦ by
    fin_cases c
    · exact ⟨j, by
        revert hj
        generalize stdSimplex.asOrderHom e j = x
        fin_cases x <;> simp⟩
    · exact ⟨i, by
        revert hi
        generalize stdSimplex.asOrderHom e i = x
        fin_cases x <;> simp⟩

/-- A map out of a cylinder at the end `0`. -/
theorem app_end_zero (k : D ⊗ Δ[1] ⟶ X) (z : D.obj m) {e : (Δ[1] : SSet.{u}).obj m}
    (he : ∀ i, stdSimplex.asOrderHom e i = 0) : k.app m (z, e) = (ι₀ ≫ k).app m z := by
  refine congrArg (k.app m) (Prod.ext rfl (stdSimplex.objEquiv.injective ?_))
  ext i
  exact congrArg Fin.val (he i)

/-- A map out of a cylinder at the end `1`. -/
theorem app_end_one (k : D ⊗ Δ[1] ⟶ X) (z : D.obj m) {e : (Δ[1] : SSet.{u}).obj m}
    (he : ∀ i, stdSimplex.asOrderHom e i = 1) : k.app m (z, e) = (ι₁ ≫ k).app m z := by
  refine congrArg (k.app m) (Prod.ext rfl (stdSimplex.objEquiv.injective ?_))
  ext i
  exact congrArg Fin.val (he i)

/-- The two ends of a cocone. -/
noncomputable def coconeEnds (F : B ⟶ X) (a : W ⟶ X) : (B ⊗ W) ⊗ (∂Δ[1] : SSet.{u}) ⟶ X where
  app m := ↾fun p ↦
    if stdSimplex.asOrderHom p.2.1 0 = 0 then F.app m p.1.1 else a.app m p.1.2
  naturality m m' f := ConcreteCategory.hom_ext _ _ fun ⟨⟨b, w⟩, e, he⟩ ↦ by
    have hs : stdSimplex.asOrderHom e (f.unop.toOrderHom 0) = stdSimplex.asOrderHom e 0 := by
      rcases eq_or_eq_of_mem_boundary_one he with h | h <;> rw [h, h]
    change (if stdSimplex.asOrderHom e (f.unop.toOrderHom 0) = 0 then F.app m' (B.map f b)
        else a.app m' (W.map f w)) =
      X.map f (if stdSimplex.asOrderHom e 0 = 0 then F.app m b else a.app m w)
    rw [hs]
    split_ifs <;> exact NatTrans.naturality_apply _ f _

/-- A cylinder on a part with the right ends agrees with the two ends. -/
theorem coconeEnds_compat (D₀ : (B ⊗ W).Subcomplex) (F : B ⟶ X) (a : W ⟶ X)
    (k : (D₀ : SSet.{u}) ⊗ Δ[1] ⟶ X) (k₀ : ι₀ ≫ k = D₀.ι ≫ fst _ _ ≫ F)
    (k₁ : ι₁ ≫ k = D₀.ι ≫ snd _ _ ≫ a) :
    D₀.ι ▷ (∂Δ[1] : SSet.{u}) ≫ coconeEnds F a =
      (D₀ : SSet.{u}) ◁ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ k := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨z, e, he⟩ ↦ ?_
  change (if stdSimplex.asOrderHom e 0 = 0 then F.app m z.1.1 else a.app m z.1.2) =
    k.app m (z, e)
  rcases eq_or_eq_of_mem_boundary_one he with h | h
  · rw [if_pos (h 0), app_end_zero k z h, k₀]; rfl
  · rw [if_neg (by rw [h 0]; exact one_ne_zero), app_end_one k z h, k₁]; rfl

variable (h : B ⊗ Δ[1] ⟶ B)

/-- A triangle swept out by a deformation: along the first edge the deformation runs, along the
second the interval. -/
noncomputable def sweep : (B ⊗ W) ⊗ Δ[2] ⟶ (B ⊗ W) ⊗ Δ[1] :=
  lift (lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ stdSimplex.σ 1) ≫ h) (fst _ _ ≫ snd _ _))
    (snd _ _ ≫ stdSimplex.σ 0)

/-- The homotopy from the identity of a cylinder to the diagonal of a deformation. -/
noncomputable def bend : ((B ⊗ W) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (B ⊗ W) ⊗ Δ[1] :=
  lift (lift (lift (fst _ _ ≫ fst _ _ ≫ fst _ _)
      (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ Canon.intervalMin) ≫ h)
    (fst _ _ ≫ fst _ _ ≫ snd _ _)) (fst _ _ ≫ snd _ _)

variable [Quasicategory X]

/-- Cocones extend relative to a part along a deformation into it. -/
theorem exists_coconeExtension_of_deformation
    (A : B.Subcomplex) (W' : W.Subcomplex) (h₀ : ι₀ ≫ h = 𝟙 B)
    (hA : A.unionProd Λ[1, Fin.last 1] ≤ A.preimage h) (F : B ⟶ X) (a : W ⟶ X)
    (k : (A.unionProd W' : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (k₀ : ι₀ ≫ k = (A.unionProd W').ι ≫ fst _ _ ≫ F)
    (k₁ : ι₁ ≫ k = (A.unionProd W').ι ≫ snd _ _ ≫ a) :
    ∃ G : (B ⊗ W) ⊗ Δ[1] ⟶ X, ι₀ ≫ G = fst _ _ ≫ F ∧ ι₁ ≫ G = snd _ _ ≫ a ∧
      (A.unionProd W').ι ▷ Δ[1] ≫ G = k := by
  let D₀ := A.unionProd W'
  let C : ((B ⊗ W) ⊗ Δ[1]).Subcomplex := D₀.unionProd ∂Δ[1]
  have hC := Subcomplex.unionProd.isPushout D₀ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have w := coconeEnds_compat D₀ F a k k₀ k₁
  let f : (C : SSet.{u}) ⟶ X := hC.desc (coconeEnds F a) k w
  have fk : ∀ {m} (z : (D₀ : SSet.{u}).obj m) (e : (Δ[1] : SSet.{u}).obj m)
      (hz : ((z.1, e) : ((B ⊗ W) ⊗ Δ[1]).obj m) ∈ C.obj m),
      f.app m ⟨(z.1, e), hz⟩ = k.app m (z, e) := fun {m} z e hz ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (hC.inr_desc (coconeEnds F a) k w) m)
      ((z, e) : ((D₀ : SSet.{u}) ⊗ Δ[1]).obj m)
  have fe : ∀ {m} (p : ((B ⊗ W) ⊗ Δ[1]).obj m) (hp : p ∈ C.obj m)
      (he : p.2 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m),
      f.app m ⟨p, hp⟩ = if stdSimplex.asOrderHom p.2 0 = 0 then F.app m p.1.1
        else a.app m p.1.2 := fun {m} p hp he ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (hC.inl_desc (coconeEnds F a) k w) m)
      ((p.1, ⟨p.2, he⟩) : ((B ⊗ W) ⊗ (∂Δ[1] : SSet.{u})).obj m)
  have hA₁ : ∀ {m} (b : B.obj m) {e : (Δ[1] : SSet.{u}).obj m},
      (∀ i, stdSimplex.asOrderHom e i = 1) → h.app m (b, e) ∈ A.obj m := fun {m} b e he ↦
    hA m (Or.inl ⟨trivial, mem_horn_of_missing e 0 (by decide) fun i ↦ by
      rw [he]; exact one_ne_zero⟩)
  have hA₂ : ∀ {m} (b : B.obj m) (e : (Δ[1] : SSet.{u}).obj m), b ∈ A.obj m →
      h.app m (b, e) ∈ A.obj m := fun {m} b e hb ↦ hA m (Or.inr ⟨hb, trivial⟩)
  have hD : ∀ {m} (d : (B ⊗ W).obj m) (e : (Δ[1] : SSet.{u}).obj m), d ∈ D₀.obj m →
      (h.app m (d.1, e), d.2) ∈ D₀.obj m := fun {m} d e hd ↦ by
    rcases hd with ⟨-, h⟩ | ⟨h, -⟩
    exacts [Or.inl ⟨trivial, h⟩, Or.inr ⟨hA₂ _ _ h, trivial⟩]
  -- the composite
  let C₂ : ((B ⊗ W) ⊗ Δ[2]).Subcomplex := D₀.unionProd Λ[2, 1]
  let g₂ : (C₂ : SSet.{u}) ⟶ C := Subcomplex.lift (C₂.ι ≫ sweep h) (by
    rintro m - ⟨⟨⟨⟨b, w⟩, p⟩, hp⟩, rfl⟩
    rcases hp with ⟨-, hp⟩ | ⟨hd, -⟩
    swap
    · exact Or.inr ⟨hD _ _ hd, trivial⟩
    obtain ⟨c, hc, hmiss⟩ := exists_missing_of_mem_horn hp
    fin_cases c
    · exact Or.inr ⟨Or.inr ⟨hA₁ b fun i ↦ by
        change Fin.predAbove 1 (stdSimplex.asOrderHom p i) = 1
        have := hmiss i
        revert this
        generalize stdSimplex.asOrderHom p i = x
        fin_cases x <;> intro hx <;> first | exact absurd rfl hx | decide, trivial⟩, trivial⟩
    · exact absurd rfl hc
    · refine Or.inl ⟨trivial, fun hs ↦ ?_⟩
      obtain ⟨i, hi⟩ := hs 1
      have hi' : Fin.predAbove 0 (stdSimplex.asOrderHom p i) = (1 : Fin 2) := hi
      have := hmiss i
      revert this hi'
      generalize stdSimplex.asOrderHom p i = x
      fin_cases x <;> simp)
  have : innerAnodyneExtensions.{u} C₂.ι := innerAnodyneExtensions_unionProd_ι _ _
    (innerAnodyneExtensions.horn_ι (i := (1 : Fin 3)) (by decide) (by decide))
  obtain ⟨G₂, hG₂⟩ : ∃ G₂ : (B ⊗ W) ⊗ Δ[2] ⟶ X, C₂.ι ≫ G₂ = g₂ ≫ f := by
    have sq : CommSq (g₂ ≫ f) C₂.ι (Limits.terminal.from X) (Limits.terminal.from _) :=
      ⟨Limits.terminal.hom_ext _ _⟩
    have := this (Limits.terminal.from X) (by
      rw [← innerFibration_iff]; infer_instance)
    exact ⟨sq.lift, sq.fac_left⟩
  let G₁ : (B ⊗ W) ⊗ Δ[1] ⟶ X := (B ⊗ W) ◁ stdSimplex.δ 1 ≫ G₂
  -- the homotopy
  let Ψ : (C : SSet.{u}) ⊗ Δ[1] ⟶ C := Subcomplex.lift (C.ι ▷ Δ[1] ≫ bend h) (by
    rintro m - ⟨⟨⟨⟨⟨b, w⟩, t⟩, hp⟩, s⟩, rfl⟩
    rcases hp with ⟨-, ht⟩ | ⟨hd, -⟩
    exacts [Or.inl ⟨trivial, ht⟩, Or.inr ⟨hD _ _ hd, trivial⟩])
  have hb : ∀ {m} (b : B.obj m) {e : (Δ[1] : SSet.{u}).obj m},
      (∀ i, stdSimplex.asOrderHom e i = 0) → h.app m (b, e) = b := fun {m} b e he ↦ by
    rw [app_end_zero h b he, h₀]; rfl
  let H : Homotopy f (C.ι ≫ G₁) :=
    { h := Ψ ≫ f
      rel := by ext _ ⟨⟨_, hz⟩, _⟩; exact hz.elim
      h₀ := by
        refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨b, w⟩, t⟩, hp⟩ ↦ ?_
        refine congrArg (f.app m) (Subtype.ext (Prod.ext (Prod.ext ?_ rfl) rfl))
        refine hb b fun i ↦ ?_
        exact inf_bot_eq _
      h₁ := by
        refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨b, w⟩, t⟩, hp⟩ ↦ ?_
        have hq : (((b, w), (stdSimplex.δ 1).app m t) : ((B ⊗ W) ⊗ Δ[2]).obj m) ∈ C₂.obj m := by
          rcases hp with ⟨-, ht⟩ | ⟨hd, -⟩
          swap
          · exact Or.inr ⟨hd, trivial⟩
          rcases eq_or_eq_of_mem_boundary_one ht with ht | ht
          · refine Or.inl ⟨trivial, mem_horn_of_missing _ 2 (by decide) fun i ↦ ?_⟩
            change Fin.succAbove 1 (stdSimplex.asOrderHom t i) ≠ 2
            rw [ht]; decide
          · refine Or.inl ⟨trivial, mem_horn_of_missing _ 0 (by decide) fun i ↦ ?_⟩
            change Fin.succAbove 1 (stdSimplex.asOrderHom t i) ≠ 0
            rw [ht]; decide
        refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hG₂ m) ⟨_, hq⟩).symm
        refine congrArg (f.app m) (Subtype.ext (Prod.ext (Prod.ext ?_ rfl) ?_))
        · refine congrArg (fun e ↦ h.app m (b, e)) (stdSimplex.objEquiv.injective ?_)
          ext i
          change ((stdSimplex.asOrderHom t i ⊓ 1 : Fin 2) : ℕ) =
            Fin.predAbove 1 (Fin.succAbove 1 (stdSimplex.asOrderHom t i))
          generalize stdSimplex.asOrderHom t i = x
          fin_cases x <;> rfl
        · refine stdSimplex.objEquiv.injective ?_
          ext i
          change ((stdSimplex.asOrderHom t i : Fin 2) : ℕ) =
            Fin.predAbove 0 (Fin.succAbove 1 (stdSimplex.asOrderHom t i))
          generalize stdSimplex.asOrderHom t i = x
          fin_cases x <;> rfl }
  have hH : H.IsInvertible := by
    rintro ⟨⟨⟨b, w⟩, t⟩, hp⟩
    have ht : t ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      rw [boundary_obj_eq_univ 0 1]; trivial
    let t' : (Δ[1] : SSet.{u}) _⦋1⦌ := (Δ[1] : SSet.{u}).σ 0 t
    have ht' : t' ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj _ :=
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ ht
    suffices ∀ e : (Δ[1] : SSet.{u}) _⦋1⦌,
        f.app _ (Ψ.app _ ((C : SSet.{u}).σ 0 ⟨((b, w), t), hp⟩, e)) =
          X.σ 0 (f.app _ ⟨((b, w), t), hp⟩) by
      exact isEquivalenceEdge_of_edge_eq (e := Edge.id _)
        ((Edge.id_edge _).trans (this _).symm) ⟨Edge.InvStruct.invStructId _⟩
    intro e
    refine Eq.trans ?_ (NatTrans.naturality_apply f _ _)
    refine (fe _ _ ht').trans (Eq.trans ?_ (fe _ _ ht').symm)
    rcases eq_or_eq_of_mem_boundary_one ht with h' | h'
    · have h'' : stdSimplex.asOrderHom t' 0 = 0 := h' _
      refine (if_pos h'').trans (Eq.trans ?_ (if_pos h'').symm)
      refine congrArg (F.app _) (hb _ fun i ↦ ?_)
      change stdSimplex.asOrderHom t _ ⊓ _ = 0
      rw [h']
      exact bot_inf_eq _
    · have h'' : stdSimplex.asOrderHom t' 0 ≠ 0 := by
        change stdSimplex.asOrderHom t _ ≠ 0
        rw [h']; exact one_ne_zero
      exact (if_neg h'').trans (if_neg h'').symm
  obtain ⟨G, hG⟩ := exists_extension_of_homotopy_to H hH
  refine ⟨G, ?_, ?_, ?_⟩
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun d ↦ ?_
    have he : (ι₀.app m d).2 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m := fun hs ↦ by
      obtain ⟨i, hi⟩ := hs 1
      exact (by decide : (0 : Fin 2) ≠ 1) hi
    have := ConcreteCategory.congr_hom (NatTrans.congr_app hG m)
      ⟨ι₀.app m d, Or.inl ⟨trivial, he⟩⟩
    exact this.trans ((fe _ _ he).trans (if_pos rfl))
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun d ↦ ?_
    have he : (ι₁.app m d).2 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m := fun hs ↦ by
      obtain ⟨i, hi⟩ := hs 0
      exact (by decide : (1 : Fin 2) ≠ 0) hi
    have := ConcreteCategory.congr_hom (NatTrans.congr_app hG m)
      ⟨ι₁.app m d, Or.inl ⟨trivial, he⟩⟩
    exact this.trans ((fe _ _ he).trans (if_neg (by decide : (1 : Fin 2) ≠ 0)))
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨z, e⟩ ↦ ?_
    have := ConcreteCategory.congr_hom (NatTrans.congr_app hG m)
      ⟨(z.1, e), Or.inr ⟨z.2, trivial⟩⟩
    exact this.trans (fk z e _)

end SSet
