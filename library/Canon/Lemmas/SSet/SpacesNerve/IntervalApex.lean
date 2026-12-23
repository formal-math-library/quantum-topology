import Canon.Lemmas.SSet.SpacesNerve.ColimitApexComponents

/-!
# A colimit of points over an edge is connected

In the Kan part of the coherent nerve of simplicial sets, the legs of a cocone under the constant
diagram on an edge at a space with one vertex all meet the same component of the apex, since the
leg over the edge is a homotopy between the legs over its ends.  A colimit cocone meets every
component, so its apex is connected.

## Main results

* `NerveComponents.subsingleton_π₀_coconeApex_interval`.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Limits Opposite SSet CoherentNerve

noncomputable section

namespace NerveComponents

variable {K : SSet.{u + 1}} {v : (SpacesNerve.KanPart.{u} : SSet.{u + 1}) _⦋0⦌}
  (c : (coconeSpace (SSet.const v : K ⟶ (SpacesNerve.KanPart.{u} : SSet.{u + 1}))) _⦋0⦌)

/-- The edge of the cylinder over an edge `a` that runs from the diagram to the apex. -/
def legEdge (a : K _⦋1⦌) : ((K ⊗ Δ[0]) ⊗ Δ[1] : SSet.{u + 1}) _⦋1⦌ :=
  ((a, (stdSimplex.isTerminalObj₀.from K).app _ a), SSet.yonedaEquiv (𝟙 Δ[1]))

/-- An edge of the legs that stays over `0` is degenerate at the value of the diagram. -/
theorem edgeValue_legs_bottom (b : (K ⊗ Δ[0] : SSet.{u + 1}) _⦋1⦌) :
    edgeValue ((legs c).app _ (ι₀.app _ b)) = ⟨value v, value v, sId _ _⟩ := by
  have h : ι₀ ≫ legs c = fst K Δ[0] ≫ SSet.const v ≫ (SpacesNerve.KanPart.{u}).ι := by
    rw [legs, ← Category.assoc, ι₀_coconeSpaceCylinder, Category.assoc]
  refine (congrArg (fun φ => edgeValue (φ.app _ b)) h).trans ?_
  change edgeValue ((SimplicialNerve SSet.{u}).map _ v.1) = _
  conv_lhs => rw [eq_vertexOf v.1]
  exact edgeValue_degenerate _ _

/-- An edge of the legs that stays over `1` is degenerate at the apex. -/
theorem edgeValue_legs_top (b : (K ⊗ Δ[0] : SSet.{u + 1}) _⦋1⦌) :
    edgeValue ((legs c).app _ (ι₁.app _ b)) =
      ⟨value (coconeApex c), value (coconeApex c), sId _ _⟩ := by
  refine (congrArg (fun φ => edgeValue (φ.app _ b)) (ι₁_legs c)).trans ?_
  refine (congrArg edgeValue (vertexMap_app (coconeApex c) b.2)).trans ?_
  exact edgeValue_degenerate _ _

/-- The value of a leg is a map from the value of the diagram to the apex. -/
theorem exists_edgeValue_legEdge (a : K _⦋1⦌) :
    ∃ w : (sHom (value v) (value (coconeApex c))).obj (op ⦋0⦌),
      edgeValue ((legs c).app _ (legEdge a)) = ⟨_, _, w⟩ := by
  have key : ∀ s : (Σ A B : SSet.{u}, (sHom A B).obj (op ⦋0⦌)), s.1 = value v →
      s.2.1 = value (coconeApex c) →
        ∃ w : (sHom (value v) (value (coconeApex c))).obj (op ⦋0⦌), s = ⟨_, _, w⟩ := by
    rintro ⟨A, B, w⟩ h h'
    obtain rfl : A = value v := h
    obtain rfl : B = value (coconeApex c) := h'
    exact ⟨w, rfl⟩
  have hend : ∀ i : Fin 2, ((SimplicialNerve SSet.{u}).map (SimplexCategory.δ i).op
      ((legs c).app _ (legEdge a))).obj ⟨⟨0⟩⟩ = ((legs c).app _
        (((K ⊗ Δ[0]) ⊗ Δ[1] : SSet.{u + 1}).map (SimplexCategory.δ i).op (legEdge a))).obj
          ⟨⟨0⟩⟩ :=
    fun i => by rw [NatTrans.naturality_apply]
  have h0 : ι₀ ≫ legs c = fst K Δ[0] ≫ SSet.const v ≫ (SpacesNerve.KanPart.{u}).ι := by
    rw [legs, ← Category.assoc, ι₀_coconeSpaceCylinder, Category.assoc]
  let b : Fin 2 → (K ⊗ Δ[0] : SSet.{u + 1}) _⦋0⦌ := fun i =>
    (K ⊗ Δ[0] : SSet.{u + 1}).map (SimplexCategory.δ i).op (legEdge a).1
  have e0 : ((K ⊗ Δ[0]) ⊗ Δ[1] : SSet.{u + 1}).map (SimplexCategory.δ 1).op (legEdge a) =
      ι₀.app _ (b 1) := Prod.ext rfl (stdSimplex.obj₀Equiv.injective rfl)
  have e1 : ((K ⊗ Δ[0]) ⊗ Δ[1] : SSet.{u + 1}).map (SimplexCategory.δ 0).op (legEdge a) =
      ι₁.app _ (b 0) := Prod.ext rfl (stdSimplex.obj₀Equiv.injective rfl)
  refine key _ ?_ ?_
  · refine Eq.trans (b := _) (hend 1) ?_
    rw [e0]
    refine (congrArg (fun φ => (φ.app (op ⦋0⦌) (b 1)).obj ⟨⟨0⟩⟩) h0).trans ?_
    rfl
  · refine Eq.trans (b := _) (hend 0) ?_
    rw [e1]
    refine (congrArg (fun φ => (φ.app (op ⦋0⦌) (b 0)).obj ⟨⟨0⟩⟩) (ι₁_legs c)).trans ?_
    exact (congrArg (fun σ : (SimplicialNerve SSet.{u}) _⦋0⦌ => σ.obj ⟨⟨0⟩⟩)
      (vertexMap_app (coconeApex c) (b 0).2)).trans rfl

/-- The faces of a 2-simplex of the legs. -/
theorem edgeValue_legs_δ (x : ((K ⊗ Δ[0]) ⊗ Δ[1] : SSet.{u + 1}) _⦋2⦌) (i : Fin 3) :
    edgeValue ((SimplicialNerve SSet.{u}).δ i ((legs c).app _ x)) =
      edgeValue ((legs c).app _
        (((K ⊗ Δ[0]) ⊗ Δ[1] : SSet.{u + 1}).map (SimplexCategory.δ i).op x)) :=
  by
  rw [SimplicialObject.δ_def, ← NatTrans.naturality_apply]

/-- The leg over an edge meets the components met by the legs over its two ends. -/
theorem image_legEdge (a : K _⦋1⦌) (i : Fin 2)
    {w w' : (sHom (value v) (value (coconeApex c))).obj (op ⦋0⦌)}
    (hw : edgeValue ((legs c).app _ (legEdge a)) = ⟨_, _, w⟩)
    (hw' : edgeValue ((legs c).app _ (legEdge (K.σ 0 (K.δ i a)))) = ⟨_, _, w'⟩)
    (z : (value v) _⦋0⦌) : image w z = image w' z := by
  let t : (Δ[1] : SSet.{u + 1}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 Δ[1])
  let x : Fin 2 → ((K ⊗ Δ[0]) ⊗ Δ[1] : SSet.{u + 1}) _⦋2⦌ := fun j =>
    ((K.σ j a, (stdSimplex.isTerminalObj₀.from K).app _ (K.σ j a)),
      (Δ[1] : SSet.{u + 1}).σ j.rev t)
  have hleg : ∀ (j : Fin 2) (k : Fin 3) (a' : K _⦋1⦌), K.δ k (K.σ j a) = a' →
      (Δ[1] : SSet.{u + 1}).δ k ((Δ[1] : SSet.{u + 1}).σ j.rev t) = t →
        ((K ⊗ Δ[0]) ⊗ Δ[1] : SSet.{u + 1}).map (SimplexCategory.δ k).op (x j) = legEdge a' :=
    fun j k a' h h' => Prod.ext (Prod.ext h
      (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))) h'
  fin_cases i
  · -- the end: the simplex over `σ 1 a`
    have d2 : ((K ⊗ Δ[0]) ⊗ Δ[1] : SSet.{u + 1}).map (SimplexCategory.δ 2).op (x 1) =
        ι₀.app _ (((K ⊗ Δ[0]) ⊗ Δ[1] : SSet.{u + 1}).map (SimplexCategory.δ 2).op (x 1)).1 :=
      Prod.ext rfl (SSet.stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl)
    have d0 := hleg 1 0 (K.σ 0 (K.δ 0 a)) (δ_comp_σ_of_le_apply (i := 0) (j := 0) (by simp) a)
      (SSet.stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl)
    have d1 := hleg 1 1 a (δ_comp_σ_self_apply (i := 1) a)
      (SSet.stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl)
    refine (image_eq_of_triangle ((legs c).app _ (x 1))
      ((edgeValue_legs_δ c _ 2).trans ((congrArg (fun y => edgeValue ((legs c).app _ y)) d2).trans
        (edgeValue_legs_bottom c _)))
      ((edgeValue_legs_δ c _ 0).trans ((congrArg (fun y => edgeValue ((legs c).app _ y)) d0).trans
        hw'))
      ((edgeValue_legs_δ c _ 1).trans ((congrArg (fun y => edgeValue ((legs c).app _ y)) d1).trans
        hw)) z).trans ?_
    rw [sId_comp]
  · -- the start: the simplex over `σ 0 a`
    have d2 := hleg 0 2 (K.σ 0 (K.δ 1 a)) (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by simp) a)
      (SSet.stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl)
    have d0 : ((K ⊗ Δ[0]) ⊗ Δ[1] : SSet.{u + 1}).map (SimplexCategory.δ 0).op (x 0) =
        ι₁.app _ (((K ⊗ Δ[0]) ⊗ Δ[1] : SSet.{u + 1}).map (SimplexCategory.δ 0).op (x 0)).1 :=
      Prod.ext rfl (SSet.stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl)
    have d1 := hleg 0 1 a (δ_comp_σ_succ_apply (i := 0) a)
      (SSet.stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl)
    refine (image_eq_of_triangle ((legs c).app _ (x 0))
      ((edgeValue_legs_δ c _ 2).trans ((congrArg (fun y => edgeValue ((legs c).app _ y)) d2).trans
        hw'))
      ((edgeValue_legs_δ c _ 0).trans ((congrArg (fun y => edgeValue ((legs c).app _ y)) d0).trans
        (edgeValue_legs_top c _)))
      ((edgeValue_legs_δ c _ 1).trans ((congrArg (fun y => edgeValue ((legs c).app _ y)) d1).trans
        hw)) z).trans ?_
    rw [sComp_id]

/-- A colimit cocone under the constant diagram on an edge at a space with one vertex has a
connected apex. -/
theorem subsingleton_π₀_coconeApex_interval [Subsingleton ((value v) _⦋0⦌)]
    [Subsingleton (π₀ (value v))]
    (c : (coconeSpace (SSet.const v : (Δ[1] : SSet.{u + 1}) ⟶
      (SpacesNerve.KanPart.{u} : SSet.{u + 1}))) _⦋0⦌) (hc : IsColimitCocone c) :
    Subsingleton (π₀ (value (coconeApex c))) := by
  by_contra hns
  have : Nontrivial (π₀ (value (coconeApex c))) := not_subsingleton_iff_nontrivial.1 hns
  let t : (Δ[1] : SSet.{u + 1}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 Δ[1])
  obtain ⟨w₀, hw₀⟩ := exists_edgeValue_legEdge c t
  have key : ∀ q : π₀ (value (coconeApex c)), ∃ z, image w₀ z = q := by
    intro q
    obtain ⟨ε, ht, A, w, hw, z, rfl⟩ := exists_mem_hit hc q
    rcases Fin.exists_fin_two.1 ⟨thr.{u} (snd _ _) ε ⟨1⟩, rfl⟩ with h | h
    · have hε : ε = ι₀.app _ ε.1 :=
        Prod.ext rfl (SSet.stdSimplex.ext _ _ fun k => by fin_cases k; exacts [ht, h])
      rw [hε, edgeValue_legs_bottom] at hw
      have hY : value v = value (coconeApex c) := congrArg (fun s => s.2.1) hw
      exact (hns (hY ▸ inferInstance)).elim
    · obtain ⟨a, rfl⟩ : ∃ a, ε = legEdge a := ⟨ε.1.1, Prod.ext (Prod.ext rfl
        (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)))
          (SSet.stdSimplex.ext _ _ fun k => by fin_cases k; exacts [ht, h])⟩
      obtain ⟨w₁, hw₁⟩ := exists_edgeValue_legEdge c a
      obtain ⟨rfl, hw⟩ := Sigma.mk.inj (hw.symm.trans hw₁)
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at hw
      subst hw
      -- the start of every edge is the start or the end of the edge `t`
      obtain ⟨j, hj⟩ : ∃ j, (Δ[1] : SSet.{u + 1}).δ j t = (Δ[1] : SSet.{u + 1}).δ 1 a := by
        obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective ((Δ[1] : SSet.{u + 1}).δ 1 a)
        refine ⟨i.rev, ?_⟩
        rw [← hi]
        refine stdSimplex.obj₀Equiv.injective ?_
        fin_cases i <;> rfl
      obtain ⟨w', hw'⟩ := exists_edgeValue_legEdge c
        ((Δ[1] : SSet.{u + 1}).σ 0 ((Δ[1] : SSet.{u + 1}).δ 1 a))
      refine ⟨z, (image_legEdge c t j hw₀ (w' := w') ?_ z).trans
        (image_legEdge c a 1 hw₁ hw' z).symm⟩
      rwa [hj]
  refine hns ⟨fun q q' => ?_⟩
  obtain ⟨z, rfl⟩ := key q
  obtain ⟨z', rfl⟩ := key q'
  rw [Subsingleton.elim z z']

end NerveComponents

end
