import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.RelativeNerveLifting
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.DesignatedLift

/-!
# Lifting sections through designated vertices

A section lifts along a map of diagrams as soon as its vertices lift to designated ones and in
each value every boundary whose last vertex is designated fills over its image.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon.NerveSection

variable {I : Type} [SmallCategory I] {X : SSet.{0}} {p : X ⟶ nerve I} {F G : I ⥤ SSet.{u}}

/-- A section lifts through designated vertices. -/
theorem exists_lift_of_designated (α : F ⟶ G) (t : NerveSection p G)
    (D : ∀ c, Set ((F.obj c) _⦋0⦌)) (z : ∀ x : X _⦋0⦌, (F.obj (chain p x).right) _⦋0⦌)
    (hz : ∀ x, z x ∈ D _) (hzt : ∀ x, (α.app _).app _ (z x) = t.app x)
    (hfill : ∀ (c : I) (m : ℕ) (a : (∂Δ[m + 1] : SSet.{u}) ⟶ F.obj c) (b : Δ[m + 1] ⟶ G.obj c),
      a ≫ α.app c = ∂Δ[m + 1].ι ≫ b → a.app _ (SSet.boundaryVertexLast m) ∈ D c →
        ∃ σ : Δ[m + 1] ⟶ F.obj c, ∂Δ[m + 1].ι ≫ σ = a ∧ σ ≫ α.app c = b) :
    ∃ u : NerveSection p F, (∀ x, u.app x = z x) ∧
      ∀ {m : SimplexCategoryᵒᵖ} (x : X.obj m), (α.app _).app m (u.app x) = t.app x := by
  let τ := RelativeNerve.sectionEquiv t
  let D' : Set ((relativeNerve F) _⦋0⦌) := {s | s.fibre 0 ∈ D (s.base.obj 0)}
  let z' : (SSet.uliftFunctor.{u, 0}.obj X) _⦋0⦌ → (relativeNerve F) _⦋0⦌ := fun x ↦
    { base := chain p x.down
      fibre := Fin.cases (z x.down) fun i ↦ i.elim0
      compat := fun i j h ↦ by
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
        have h₁ : (chain p x.down).map (homOfLE h) = 𝟙 _ := (chain p x.down).map_id _
        rw [h₁, CategoryTheory.Functor.map_id]
        exact ((F.obj _).map_id_apply _ _).symm.trans (congrArg (fun k ↦ (F.obj _).map k (z x.down))
          (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
            (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))))) }
  have hz0 : ∀ x, (z' x).fibre 0 = z x.down := fun _ ↦ rfl
  obtain ⟨g, hg, hgz⟩ := SSet.exists_lift_of_designated (RelativeNerve.mapNat α) τ.1 D' z'
    (fun x ↦ by
      show (z' x).fibre 0 ∈ D (chain p x.down).right
      rw [hz0]
      exact hz _)
    (fun ⟨x⟩ ↦ by
      refine RelativeNerve.Simplex.ext (C := I) rfl (heq_of_eq (funext fun j ↦ ?_))
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      refine (hzt x).trans (Eq.symm ?_)
      refine (RelativeNerve.transport_app t (X.map_id_apply _ x) _ rfl).trans ?_
      rw [eqToHom_refl, CategoryTheory.Functor.map_id]
      rfl)
    (fun m a b hab ha ↦ by
      let v : RelativeNerve.Simplex G (m + 1) := SSet.yonedaEquiv b
      have hf : ∀ {k} (w : (∂Δ[m + 1] : SSet.{u}).obj k),
          (RelativeNerve.mapNat α).app k (a.app k w) = v.pull (RelativeNerve.vertexMap w) := by
        intro k w
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app hab k) w).trans ?_
        change b.app k w.1 = (relativeNerve G).map (RelativeNerve.vertexMap w).op
            (SSet.yonedaEquiv b)
        rw [← SSet.yonedaEquiv_symm_app_objEquiv_symm]
        simp
      obtain ⟨l, hl₀, hl₁⟩ := hfill _ m (RelativeNerve.partialMap α v a hf) _
        (RelativeNerve.partialMap_comp_app α v a hf) (by
          let w := SSet.boundaryVertexLast.{u} m
          have key : ∀ {c c' : I} (f : c ⟶ c') (h : c = c'), f = eqToHom h →
              ∀ y ∈ D c, (F.map f).app _ y ∈ D c' := by
            rintro c _ _ rfl rfl y hy
            rwa [eqToHom_refl, CategoryTheory.Functor.map_id]
          have hlast : (RelativeNerve.vertexMap w).toOrderHom (Fin.last 0) = Fin.last (m + 1) := rfl
          refine key _ (congrArg v.base.obj hlast)
            ((congrArg v.base.map (Subsingleton.elim _ (eqToHom hlast))).trans
              (eqToHom_map _ _)) _ ?_
          exact key _ _ rfl _ ha)
      obtain ⟨σ, hσ, hσ'⟩ := RelativeNerve.exists_lift_mapNat α v a
        RelativeNerve.initialSegment_mem_boundary hf hl₀ hl₁
      exact ⟨σ, hσ, hσ'.trans (SSet.yonedaEquiv.symm_apply_apply b)⟩)
  have hb : ∀ m x, (g.app m x).base = chain p x.down := fun m x ↦
    (congrArg RelativeNerve.Simplex.base
      (ConcreteCategory.congr_hom (NatTrans.congr_app hg m) x)).trans (τ.2 m x)
  refine ⟨RelativeNerve.sectionEquiv.symm ⟨g, hb⟩, fun x ↦ ?_, fun {m} x ↦ ?_⟩
  · refine (RelativeNerve.lastValue_congr (hgz ⟨x⟩) _ rfl).trans ?_
    simp only [RelativeNerve.lastValue, eqToHom_refl, CategoryTheory.Functor.map_id]
    exact hz0 ⟨x⟩
  · have e : (RelativeNerve.mapNat α).app m (g.app m ⟨x⟩) = τ.1.app m ⟨x⟩ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hg m) ⟨x⟩
    refine Eq.trans ?_ (congrArg (fun w : NerveSection p G ↦ w.app x)
      (RelativeNerve.sectionEquiv.symm_apply_apply t))
    refine Eq.trans ?_ (RelativeNerve.lastValue_congr e
      (Functor.congr_obj (hb m ⟨x⟩) _) (Functor.congr_obj (τ.2 m ⟨x⟩) _))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality _) m) _

end Canon.NerveSection
