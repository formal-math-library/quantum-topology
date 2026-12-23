import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.FamilySpace
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceTriangle
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.InvertibleHomotopy

/-!
# Edges of families of sections

A family of sections takes an edge of the base and an edge of the parameters to the diagonal of a
square; when two sides of one of its triangles are equivalences so is the third.

## Main results

* `Canon.NerveSection.isEquivalenceEdge_app_degenerate`
* `Canon.NerveSection.isEquivalenceEdge_diagonal_iff`
* `Canon.NerveSection.isEquivalenceEdge_atParam_iff`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.NerveSection

variable {I : Type} [SmallCategory I] {X B : SSet.{0}} {p : X ⟶ nerve I} {F : I ⥤ SSet.{u}}

/-- The value of a section at a face is an equivalence exactly when the face of its value is, if
the arrow of the base between their last vertices is an identity. -/
theorem isEquivalenceEdge_face_iff_of_eqToHom (s : NerveSection p F) (z : X _⦋2⦌) (i : Fin 3)
    (he : (chain p z).obj ((SimplexCategory.δ i).toOrderHom (Fin.last 1)) =
      (chain p z).obj (Fin.last 2))
    (hf : ∀ g, (chain p z).map g = eqToHom he) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (SimplicialObject.δ (F.obj _) i (s.app z))) ↔
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (X.δ i z))) := by
  have key : ∀ {c c' : I} (e : c = c') (φ : c ⟶ c'), φ = eqToHom e → ∀ a : (F.obj c) _⦋1⦌,
      (SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((F.map φ).app (op ⦋1⦌) a)) ↔
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' a)) := by
    rintro c _ rfl φ rfl a
    rw [eqToHom_refl, F.map_id]
    rfl
  have h := s.compat (SimplexCategory.δ i).op z
  refine Iff.trans (iff_of_eq
    (congrArg (fun a ↦ SSet.IsEquivalenceEdge_o (SSet.Edge.mk' a)) h.symm)) ?_
  refine key ((right_chain_map p (SimplexCategory.δ i).op z).trans he) _ ?_ _
  exact (congrArg (eqToHom _ ≫ ·) (hf _)).trans (eqToHom_trans _ _)

/-- The value of a section at a face is an equivalence exactly when the face of its value is, if
the face keeps the last vertex. -/
theorem isEquivalenceEdge_face_iff (s : NerveSection p F) (z : X _⦋2⦌) (i : Fin 2) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (SimplicialObject.δ (F.obj _) i.castSucc (s.app z))) ↔
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (X.δ i.castSucc z))) := by
  have hz : ∀ {a b : Fin 3} (g : a ⟶ b) (e : a = b),
      (chain p z).map g = eqToHom (congrArg (chain p z).obj e) := by
    rintro a _ g rfl
    exact (congrArg (chain p z).map (Subsingleton.elim g (𝟙 a))).trans ((chain p z).map_id a)
  have hlast : (SimplexCategory.δ i.castSucc).toOrderHom (Fin.last 1) = Fin.last 2 := by
    fin_cases i <;> rfl
  exact isEquivalenceEdge_face_iff_of_eqToHom s z _ _ fun g ↦ hz g hlast

/-- The last face of the value of a section is an equivalence if the value at it is. -/
theorem isEquivalenceEdge_face_two (s : NerveSection p F) (z : X _⦋2⦌)
    (h : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (X.δ 2 z)))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (SimplicialObject.δ (F.obj _) 2 (s.app z))) :=
  SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
    (s.compat (SimplexCategory.δ 2).op z) (SSet.isEquivalenceEdge_mk'_app h _)

/-- An edge of the interval is degenerate or the interval itself. -/
theorem interval_edge_cases (b : (Δ[1] : SSet.{0}) _⦋1⦌) :
    b = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) ∨ ∃ i : Fin 2,
      b = (Δ[1] : SSet.{0}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        (SSet.stdSimplex.const 1 i _) := by
  have hm := (SSet.stdSimplex.objEquiv b).toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  obtain ⟨f, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective b
  rw [Equiv.apply_symm_apply] at hm
  rcases Fin.exists_fin_two.1 ⟨f.toOrderHom 0, rfl⟩ with h₀ | h₀ <;>
    rcases Fin.exists_fin_two.1 ⟨f.toOrderHom 1, rfl⟩ with h₁ | h₁
  · exact Or.inr ⟨0, congrArg SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i <;> assumption)))⟩
  · exact Or.inl (congrArg SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i <;> assumption))))
  · exact absurd hm (by rw [h₀, h₁]; decide)
  · exact Or.inr ⟨1, congrArg SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i <;> assumption)))⟩

/-- A section sends a degenerate edge to an equivalence. -/
theorem isEquivalenceEdge_app_degenerate (s : NerveSection p F)
    (a : X _⦋0⦌) : SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' (s.app (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a))) := by
  have key : ∀ {c c' : I} (e : c = c') (φ : c ⟶ c'), φ = eqToHom e → ∀ v : (F.obj c) _⦋1⦌,
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((F.map φ).app (op ⦋1⦌) v)) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' v) := by
    rintro c _ rfl φ rfl v h
    rwa [eqToHom_refl, F.map_id] at h
  have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 := Subsingleton.elim _ _
  rw [hσ]
  refine key ((right_chain_map p (SimplexCategory.σ 0).op a).trans
    (congrArg (chain p a).obj (Subsingleton.elim (α := Fin 1) _ (Fin.last 0))))
      (lastHom p (SimplexCategory.σ 0).op a) ?_ _ ?_
  · have hz : ∀ {i i' : Fin 1} (g : i ⟶ i') (e : i = i'),
        (chain p a).map g = eqToHom (congrArg (chain p a).obj e) := by
      rintro i _ g rfl
      exact (congrArg (chain p a).map (Subsingleton.elim g (𝟙 i))).trans ((chain p a).map_id i)
    exact (congrArg (eqToHom _ ≫ ·) (hz _ (Subsingleton.elim _ _))).trans (eqToHom_trans _ _)
  · exact SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
      (s.compat (SimplexCategory.σ 0).op a).symm (SSet.isEquivalenceEdge_σ _)

variable (t : NerveSection (fst X B ≫ p) F) (e : X _⦋1⦌) (b : B _⦋1⦌)

/-- A family at an edge of the base and one of the parameters, as a proposition. -/
abbrev InvertsPair : Prop :=
  SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app (m := op ⦋1⦌) ((e, b) : (X ⊗ B) _⦋1⦌)))

theorem InvertsPair.congr {t : NerveSection (fst X B ≫ p) F} {e e' : X _⦋1⦌} {b b' : B _⦋1⦌}
    (he : e = e') (hb : b = b') (h : InvertsPair t e b) : InvertsPair t e' b' := by
  subst he hb
  exact h

variable {t e b}

/-- If a family sends an edge at the first parameter to an equivalence, it does so at an edge of
parameters exactly when it sends the edge of parameters at the last vertex to one. -/
theorem isEquivalenceEdge_diagonal_iff (hF : ∀ i, SSet.Quasicategory (F.obj i))
    (h : InvertsPair t e (B.σ 0 (B.δ 1 b))) :
    InvertsPair t e b ↔ InvertsPair t (X.σ 0 (X.δ 0 e)) b := by
  let z : (X ⊗ B) _⦋2⦌ := (X.σ 1 e, B.σ 0 b)
  have := hF (chain (fst X B ≫ p) z).right
  have h₂ := isEquivalenceEdge_face_two t z (InvertsPair.congr
    (X.δ_comp_σ_succ_apply (i := 1) e).symm
    (B.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) b).symm h)
  refine Iff.trans ?_ ((Canon.isEquivalenceEdge_triangle_left _ h₂).symm.trans
    ((isEquivalenceEdge_face_iff t z 0).trans ?_))
  · refine Iff.trans ?_ (isEquivalenceEdge_face_iff t z 1).symm
    exact ⟨InvertsPair.congr (X.δ_comp_σ_self_apply (i := 1) e).symm
      (B.δ_comp_σ_succ_apply (i := 0) b).symm, InvertsPair.congr
      (X.δ_comp_σ_self_apply (i := 1) e) (B.δ_comp_σ_succ_apply (i := 0) b)⟩
  · exact ⟨InvertsPair.congr (X.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl e)
      (B.δ_comp_σ_self_apply (i := 0) b), InvertsPair.congr
      (X.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl e).symm
      (B.δ_comp_σ_self_apply (i := 0) b).symm⟩

/-- If a family sends the edge of parameters at the first vertex and the edge at the last parameter
to equivalences, it does so at the diagonal. -/
theorem isEquivalenceEdge_diagonal_of_last (hF : ∀ i, SSet.Quasicategory (F.obj i))
    (h : InvertsPair t (X.σ 0 (X.δ 1 e)) b) (h' : InvertsPair t e (B.σ 0 (B.δ 0 b))) :
    InvertsPair t e b := by
  let z : (X ⊗ B) _⦋2⦌ := (X.σ 0 e, B.σ 1 b)
  have := hF (chain (fst X B ≫ p) z).right
  have h₀ := (isEquivalenceEdge_face_iff t z 0).2 (InvertsPair.congr
    (X.δ_comp_σ_self_apply (i := 0) e).symm
    (B.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl b).symm h')
  exact InvertsPair.congr (X.δ_comp_σ_succ_apply (i := 0) e) (B.δ_comp_σ_self_apply (i := 1) b)
    ((isEquivalenceEdge_face_iff t z 1).1 ((Canon.isEquivalenceEdge_triangle _ h₀).1
      (isEquivalenceEdge_face_two t z (InvertsPair.congr
        (X.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) e).symm
        (B.δ_comp_σ_succ_apply (i := 1) b).symm h))))

/-- Along an edge of parameters at which all vertices go to equivalences, a family sends an edge
to an equivalence at one end if and only if it does at the other. -/
theorem isEquivalenceEdge_atParam_iff (hF : ∀ i, SSet.Quasicategory (F.obj i))
    (h : ∀ x : X _⦋0⦌, InvertsPair t (X.σ 0 x) b) :
    InvertsPair t e (B.σ 0 (B.δ 1 b)) ↔ InvertsPair t e (B.σ 0 (B.δ 0 b)) := by
  refine ⟨fun h₁ ↦ ?_, fun h₀ ↦ ?_⟩
  · have h₂ := (isEquivalenceEdge_diagonal_iff hF h₁).2 (h _)
    let z : (X ⊗ B) _⦋2⦌ := (X.σ 0 e, B.σ 1 b)
    have := hF (chain (fst X B ≫ p) z).right
    have hd := isEquivalenceEdge_face_two t z (InvertsPair.congr
      (X.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) e).symm
      (B.δ_comp_σ_succ_apply (i := 1) b).symm (h _))
    exact InvertsPair.congr (X.δ_comp_σ_self_apply (i := 0) e)
      (B.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl b)
      ((isEquivalenceEdge_face_iff t z 0).1 ((Canon.isEquivalenceEdge_triangle_left _ hd).2
        ((isEquivalenceEdge_face_iff t z 1).2 (InvertsPair.congr
          (X.δ_comp_σ_succ_apply (i := 0) e).symm (B.δ_comp_σ_self_apply (i := 1) b).symm h₂))))
  · have h₂ := isEquivalenceEdge_diagonal_of_last hF (h _) h₀
    let z : (X ⊗ B) _⦋2⦌ := (X.σ 1 e, B.σ 0 b)
    have := hF (chain (fst X B ≫ p) z).right
    have hd := (isEquivalenceEdge_face_iff t z 0).2 (InvertsPair.congr
      (X.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl e).symm
      (B.δ_comp_σ_self_apply (i := 0) b).symm (h _))
    let q : ComposableArrows I 1 := p.app _ e
    have hchain : (chain (fst X B ≫ p) z : ComposableArrows I 2) =
        (nerve I).map (SimplexCategory.σ 1).op q := NatTrans.naturality_apply p _ _
    have hmap : ∀ (w : ComposableArrows I 2) (h : w = (nerve I).map (SimplexCategory.σ 1).op q),
        ∀ g : (1 : Fin 3) ⟶ 2, w.map g = eqToHom (by subst h; rfl) := by
      rintro w rfl g
      exact (congrArg q.map (Subsingleton.elim _ (𝟙 _))).trans (q.map_id _)
    have h₃ := (Canon.isEquivalenceEdge_triangle _ hd).2 ((isEquivalenceEdge_face_iff t z 1).2
      (InvertsPair.congr (X.δ_comp_σ_self_apply (i := 1) e).symm
        (B.δ_comp_σ_succ_apply (i := 0) b).symm h₂))
    exact InvertsPair.congr (X.δ_comp_σ_succ_apply (i := 1) e)
      (B.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) b)
      ((isEquivalenceEdge_face_iff_of_eqToHom t z 2 _ (hmap _ hchain)).1 h₃)

end Canon.NerveSection
