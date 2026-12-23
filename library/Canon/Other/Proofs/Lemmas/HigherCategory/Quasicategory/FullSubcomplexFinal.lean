import Canon.Other.Proofs.HigherCategory.Quasicategory.OverVertex
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoconeSpaceRestriction
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.InvertibleExtension

/-!
# Full subcomplexes meeting every equivalence class

A full subcomplex of a quasicategory with a vertex equivalent to every vertex is a deformation
retract: the equivalences form an invertible homotopy on vertices, which extends from the identity.
So restriction of cocones to it preserves and reflects colimit cocones.

See more: Lurie, *Higher topos theory*, Proposition 4.1.1.8 and Theorem 4.1.3.1.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {K : SSet.{u}} {P : K _⦋0⦌ → Prop}

/-- The vertices of a simplex of a full subcomplex have the property. -/
theorem prop_of_mem_fullSubcomplex {v : K _⦋0⦌} (h : v ∈ (K.fullSubcomplex_o P).obj (op ⦋0⦌)) :
    P v := by
  have h' : P (K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v) := h 0
  rwa [show SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 _ from Subsingleton.elim _ _, op_id,
    Functor.map_id_apply] at h'

/-- Each vertex with the property is in the full subcomplex. -/
theorem mem_fullSubcomplex_of_prop {v : K _⦋0⦌} (h : P v) :
    v ∈ (K.fullSubcomplex_o P).obj (op ⦋0⦌) := fun i ↦ by
  rwa [show SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 _ from Subsingleton.elim _ _, op_id,
    Functor.map_id_apply]

/-- A degenerate simplex at a vertex stays one under the structure maps. -/
theorem map_degenerate_vertex {a b : SimplexCategoryᵒᵖ} (g : a ⟶ b) (v : K _⦋0⦌) :
    K.map g (K.map (SimplexCategory.const a.unop ⦋0⦌ 0).op v) =
      K.map (SimplexCategory.const b.unop ⦋0⦌ 0).op v := by
  rw [← Functor.map_comp_apply]
  exact congrArg (fun φ ↦ K.map (Quiver.Hom.op φ) v) (Subsingleton.elim _ _)

/-- A full subcomplex with a vertex equivalent to every vertex is a deformation retract. -/
theorem exists_deformation_fullSubcomplex [Quasicategory K]
    (hP : ∀ v, ∃ (w : K _⦋0⦌) (e : Edge v w), P w ∧ IsEquivalenceEdge_o e) :
    ∃ r : K ⊗ Δ[1] ⟶ K, ι₀ ≫ r = 𝟙 K ∧
      (K.fullSubcomplex_o P).unionProd Λ[1, Fin.last 1] ≤ (K.fullSubcomplex_o P).preimage r := by
  classical
  let S := K.fullSubcomplex_o P
  choose w e hw he using hP
  -- the subcomplex together with all vertices
  let C : K.Subcomplex :=
    { obj := fun m ↦ {σ | σ ∈ S.obj m ∨
        ∃ v, σ = K.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v}
      map := fun {m m'} g σ hσ ↦
        hσ.imp (fun h ↦ S.map g h) fun ⟨v, hv⟩ ↦ ⟨v, hv ▸ map_degenerate_vertex g v⟩ }
  have hvert : ∀ (m : SimplexCategoryᵒᵖ) (v : K _⦋0⦌),
      K.map (SimplexCategory.const ⦋0⦌ m.unop 0).op
        (K.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v) = v := fun m v ↦
    (map_degenerate_vertex (a := m) (b := op ⦋0⦌) _ v).trans
      ((congrArg (fun φ ↦ K.map (Quiver.Hom.op φ) v) (Subsingleton.elim _ (𝟙 _))).trans
        (K.map_id_apply _ _))
  have hmem : ∀ (m : SimplexCategoryᵒᵖ) (v : K _⦋0⦌),
      K.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v ∈ S.obj m → P v := fun m v h ↦
    prop_of_mem_fullSubcomplex (hvert m v ▸ S.map (SimplexCategory.const ⦋0⦌ m.unop 0).op h)
  let f : ∀ v, (Δ[1] : SSet.{u}) ⟶ K := fun v ↦ yonedaEquiv.symm (e v).edge
  have hf : ∀ v (i : Fin 2), (f v).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
      K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op (e v).edge := fun v i ↦
    (congrArg ((f v).app _) (show stdSimplex.obj₀Equiv.symm i =
      stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) from rfl)).trans
      (yonedaEquiv_symm_app_objEquiv_symm _ _)
  have hsrc : ∀ v, (f v).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v := fun v ↦
    (hf v 0).trans ((congrArg (fun φ ↦ K.map (Quiver.Hom.op φ) (e v).edge)
      (show _ = SimplexCategory.δ (1 : Fin 2) by ext i; fin_cases i; rfl)).trans (e v).src_eq)
  have htgt : ∀ v, (f v).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = w v := fun v ↦
    (hf v 1).trans ((congrArg (fun φ ↦ K.map (Quiver.Hom.op φ) (e v).edge)
      (show _ = SimplexCategory.δ (0 : Fin 2) by ext i; fin_cases i; rfl)).trans (e v).tgt_eq)
  let val : ∀ (m : SimplexCategoryᵒᵖ), (Δ[1] : SSet.{u}).obj m → K.obj m → K.obj m :=
    fun m t σ ↦ if σ ∈ S.obj m then σ
      else (f (K.map (SimplexCategory.const ⦋0⦌ m.unop 0).op σ)).app m t
  have hin : ∀ {m t σ}, σ ∈ S.obj m → val m t σ = σ := fun h ↦ if_pos h
  have hout : ∀ {m t v}, ¬ P v →
      val m t (K.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v) = (f v).app m t := fun {m t v} h ↦
    (if_neg fun h' ↦ h (hmem m v h')).trans (congrArg (fun x ↦ (f x).app m t) (hvert m v))
  have hdeg : ∀ {m v}, P v → K.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v ∈ S.obj m :=
    fun h ↦ S.map _ (mem_fullSubcomplex_of_prop h)
  let h : (Δ[1] : SSet.{u}) ⊗ (C : SSet.{u}) ⟶ K :=
    { app := fun m ↦ ↾fun p ↦ val m p.1 p.2.1
      naturality := fun m m' g ↦ ConcreteCategory.hom_ext _ _ fun ⟨t, σ, hσ⟩ ↦ by
        change val m' ((Δ[1] : SSet.{u}).map g t) (K.map g σ) = K.map g (val m t σ)
        by_cases hS : σ ∈ S.obj m
        · rw [hin hS, hin (show K.map g σ ∈ S.obj m' from S.map g hS)]
        · obtain ⟨v, rfl⟩ := hσ.resolve_left hS
          rw [map_degenerate_vertex, hout fun h ↦ hS (hdeg h), hout fun h ↦ hS (hdeg h)]
          exact NatTrans.naturality_apply (f v) g t }
  have h₀ : atTime 0 (C : SSet.{u}) ≫ h = C.ι ≫ 𝟙 K := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨σ, hσ⟩ ↦ ?_
    change val m ((Δ[1] : SSet.{u}).map (SimplexCategory.const m.unop ⦋0⦌ 0).op
      (stdSimplex.obj₀Equiv.symm 0)) σ = σ
    by_cases hS : σ ∈ S.obj m
    · exact hin hS
    · obtain ⟨v, rfl⟩ := hσ.resolve_left hS
      rw [hout fun h ↦ hS (hdeg h), NatTrans.naturality_apply (f v), hsrc]
  have hh : IsPointwiseInvertible h := fun c ↦ by
    have hσ₀ : K.σ 0 c.1 = K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c.1 :=
      congrArg (fun φ ↦ K.map (Quiver.Hom.op φ) c.1) (Subsingleton.elim _ _)
    have hedge : cylinderEdge h c = val (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 _))
        (K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c.1) :=
      congrArg (val _ _) hσ₀
    by_cases hS : P c.1
    · exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' (K.σ 0 c.1))
        (hσ₀.trans ((hin (hdeg hS)).symm.trans hedge.symm)) (isEquivalenceEdge_σ _)
    · refine isEquivalenceEdge_of_edge_eq (e := e c.1) (Eq.trans ?_ hedge.symm) (he c.1)
      exact ((hout hS).trans
        ((yonedaEquiv_symm_app_objEquiv_symm _ _).trans (K.map_id_apply _ _))).symm
  obtain ⟨H, H₀, HC, -⟩ := exists_cylinder_extension hasEquivalenceHornFillers C (𝟙 K) h hh h₀
  have hHC : ∀ m t σ (hσ : σ ∈ C.obj m),
      H.app m ((t, σ) : ((Δ[1] : SSet.{u}) ⊗ K).obj m) = val m t σ := fun m t σ hσ ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app HC m)
      ((t, ⟨σ, hσ⟩) : ((Δ[1] : SSet.{u}) ⊗ (C : SSet.{u})).obj m)
  refine ⟨(β_ _ _).hom ≫ H, (SSet.hom_ext fun _ ↦ rfl).trans H₀, ?_⟩
  rintro m ⟨σ, t⟩ (⟨-, ht⟩ | ⟨hσ, -⟩)
  · intro i
    refine (congrArg P (NatTrans.naturality_apply H _
      ((t, σ) : ((Δ[1] : SSet.{u}) ⊗ K).obj m))).mp ?_
    show P (H.app (op ⦋0⦌) ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ m.unop i).op t,
      K.map (SimplexCategory.const ⦋0⦌ m.unop i).op σ))
    rw [show (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ m.unop i).op t =
        stdSimplex.obj₀Equiv.symm 1 from stdSimplex.ext _ _ fun j ↦ by
      show stdSimplex.asOrderHom t i = (1 : Fin 2)
      by_contra hj
      refine ((mem_horn_iff _ _).1 ht) (Set.eq_univ_of_forall fun k ↦ ?_)
      fin_cases k
      · exact Or.inl ⟨i, show stdSimplex.asOrderHom t i = (0 : Fin 2) by
          revert hj; generalize stdSimplex.asOrderHom t i = x; revert x; decide⟩
      · exact Or.inr rfl]
    generalize K.map (SimplexCategory.const ⦋0⦌ m.unop i).op σ = v
    have hv : K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v = v :=
      (congrArg (fun φ ↦ K.map (Quiver.Hom.op φ) v) (Subsingleton.elim _ (𝟙 _))).trans
        (K.map_id_apply _ _)
    rw [hHC _ _ _ (Or.inr ⟨v, hv.symm⟩)]
    by_cases hS : P v
    · exact (hin (mem_fullSubcomplex_of_prop hS)).symm ▸ hS
    · rw [← hv, hout hS, htgt]
      exact hw v
  · show H.app m ((t, σ) : ((Δ[1] : SSet.{u}) ⊗ K).obj m) ∈ S.obj m
    rw [hHC _ _ _ (Or.inl hσ), hin hσ]
    exact hσ

namespace coconeSpace_o

/-- Restriction of cocones to a full subcomplex with a vertex equivalent to every vertex is a
trivial fibration, so a cocone is a colimit cocone exactly when its restriction is. -/
theorem isColimitCocone_reindex_fullSubcomplex [Quasicategory K] {Y : SSet.{u}} [Quasicategory Y]
    (hP : ∀ v, ∃ (w : K _⦋0⦌) (e : Edge v w), P w ∧ IsEquivalenceEdge_o e) (F : K ⟶ Y)
    (η : (coconeSpace_o F) _⦋0⦌) :
    IsColimitCocone_o ((reindex (K.fullSubcomplex_o P).ι F).app _ η) ↔ IsColimitCocone_o η := by
  obtain ⟨r, r₀, hr⟩ := exists_deformation_fullSubcomplex hP
  exact isInitialVertex_map_iff_of_rlp (rlp_reindex_of_deformation _ r r₀ hr F) η

end coconeSpace_o

end SSet
