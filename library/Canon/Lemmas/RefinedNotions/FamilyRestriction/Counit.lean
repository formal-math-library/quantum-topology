import Canon.Lemmas.InfinityCat.FamilyColimitExistence.CartesianLifts
import Canon.Lemmas.InfinityCat.FamilyTransport
import Canon.Lemmas.InfinityCat.NerveLastHorn
import Canon.Lemmas.InfinityCat.SectionPrecomposition
import Canon.Lemmas.InfinityCat.SpanDiagram.Values

/-!
# Cartesian edges from a right adjoint of transport

Let `X` map to `S × N(Fin_*)` by a coCartesian fibration, and let transport `F` along an edge of
`S` have a right adjoint `G` over `N(Fin_*)`.  Then the coCartesian edge `G y ⟶ F (G y)` followed
by the counit is a Cartesian edge to `y` (compare Lurie, *Higher topos theory*, Corollary 5.2.2.5).

## Main results

* `RefinedNotions.exists_isCartesianEdge_counit`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace RefinedNotions

variable {X S : SSet.{u}} [Quasicategory S] {q₁ : X ⟶ S} {q₂ : X ⟶ NFin.{u}} {s t : S _⦋0⦌}

/-- **The counit gives Cartesian edges.**  A triangle whose long side is Cartesian, made of a
transformation `Γ` along the edge and of the counit. -/
theorem exists_isCartesianEdge_counit (hq : IsCoCartesianFibration (lift q₁ q₂)) {f : Edge s t}
    {hs : Quasicategory (fibre q₁ s : SSet.{u})} {ht : Quasicategory (fibre q₁ t : SSet.{u})}
    {F : (⟨_, hs⟩ : SSet.QCat.{u}) ⟶ ⟨_, ht⟩} {G : (⟨_, ht⟩ : SSet.QCat.{u}) ⟶ ⟨_, hs⟩}
    {Γ : (fibre q₁ s : SSet.{u}) ⊗ Δ[1] ⟶ X}
    (hΓ₁ : Γ ≫ q₁ = snd _ _ ≫ yonedaEquiv.symm f.edge)
    (hΓ₂ : Γ ≫ q₂ = fst _ _ ≫ (fibre q₁ s).ι ≫ q₂) (hΓ₀ : ι₀ ≫ Γ = (fibre q₁ s).ι)
    (hF : ι₁ ≫ Γ = F.hom ≫ (fibre q₁ t).ι)
    (hΓ : ∀ x, IsCoCartesianEdge (lift q₁ q₂) (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ Γ)))
    {adj : InfinityCat.Adjunction F G}
    (hadj : adj.IsOver ((fibre q₁ s).ι ≫ q₂) ((fibre q₁ t).ι ≫ q₂))
    (y : (fibre q₁ t : SSet.{u}) _⦋0⦌) :
    ∃ σ : X _⦋2⦌, X.δ 2 σ = yonedaEquiv (lift (SSet.const (G.hom.app _ y)) (𝟙 Δ[1]) ≫ Γ) ∧
      X.δ 0 σ = (yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ adj.counit)).1 ∧
      q₁.app _ (X.δ 1 σ) = f.edge ∧ q₂.app _ (X.δ 1 σ) = NFin.{u}.σ 0 (q₂.app _ y.1) ∧
      SSet.IsCartesianEdge (lift q₁ q₂) (X.δ 1 σ) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := hq.1
  have hc : ∀ {e : X _⦋1⦌} {n : NFin.{u} _⦋0⦌}, IsCoCartesianEdge (lift q₁ q₂) e →
      q₂.app _ e = NFin.{u}.σ 0 n → IsCoCartesianEdge q₁ e := fun {e n} he hn =>
    (congrArg (IsCoCartesianEdge · e) (lift_fst q₁ q₂)).mp (he.comp_of_app
      (isCoCartesianEdge_fst_of_invertible ⟨(Edge.InvStruct.invStructId n).ofEq hn.symm⟩))
  have hq₁ : IsCoCartesianFibration q₁ := by
    refine ⟨(congrArg InnerFibration (lift_fst q₁ q₂)).mp ⟨innerFibrations.comp_mem _ _ hq.1.mem
      (innerFibration_fst S NFin.{u}).mem⟩, fun x g hg => ?_⟩
    obtain ⟨e, he, hqe, h⟩ := hq.2 x (g, NFin.{u}.σ 0 (q₂.app _ x))
      (Prod.ext hg (δ_comp_σ_succ_apply (S := NFin.{u}) 0 (q₂.app _ x)))
    exact ⟨e, he, congrArg Prod.fst hqe, hc h (congrArg Prod.snd hqe)⟩
  let m : NFin.{u} _⦋0⦌ := q₂.app _ y.1
  let P : (Δ[2] : SSet.{u}) ⟶ S ⊗ NFin.{u} :=
    lift (stdSimplex.σ 1 ≫ yonedaEquiv.symm f.edge) (SSet.const m)
  have hG : q₂.app _ (G.hom.app _ y).1 = m :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hadj.2.1 (op ⦋0⦌)) y
  let a := MapEdge.component Γ hΓ₀ hF (G.hom.app _ y)
  let b := (MapEdge.component adj.counit adj.ι₀_counit adj.ι₁_counit y).map (fibre q₁ t).ι
  have ha : (lift (SSet.const (G.hom.app _ y)) (𝟙 Δ[1]) ≫ Γ) ≫ lift q₁ q₂ =
      stdSimplex.δ 2 ≫ P := by
    rw [Category.assoc, comp_lift, comp_lift, comp_lift, hΓ₁, hΓ₂, lift_snd_assoc,
      Category.id_comp, ← Category.assoc (stdSimplex.δ 2), edge_δ_two_σ_one, Category.id_comp,
      lift_fst_assoc, comp_const, const_comp, ← hG]
    rfl
  have hb : (lift (SSet.const y) (𝟙 Δ[1]) ≫ adj.counit) ≫ (fibre q₁ t).ι ≫ lift q₁ q₂ =
      stdSimplex.δ 0 ≫ P := by
    rw [comp_lift, comp_lift, comp_lift, fibre_ι_comp, comp_const, Category.assoc, hadj.2.2.2.1,
      lift_fst_assoc, const_comp, comp_const, ← Category.assoc (stdSimplex.δ 0),
      edge_δ_zero_σ_one, const_comp, yonedaEquiv_symm_app_one, f.tgt_eq]
    rfl
  obtain ⟨σ, hσ₂, hσ₀, hσ⟩ := exists_triangle_over (lift q₁ q₂) a.edge b.edge
    (a.tgt_eq.trans b.src_eq.symm) (yonedaEquiv P)
    (by
      rw [← yonedaEquiv_δ_comp, ← ha]
      exact SSet.yonedaEquiv_comp _ _)
    (by
      rw [← yonedaEquiv_δ_comp, ← hb]
      exact SSet.yonedaEquiv_comp _ _)
  have hσ₁ : yonedaEquiv (stdSimplex.δ 1 ≫ yonedaEquiv.symm σ) = X.δ 1 σ := by
    rw [yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  have hσP : yonedaEquiv.symm σ ≫ lift q₁ q₂ = P := by
    rw [InfinityCat.yonedaEquiv_symm_app, hσ, Equiv.symm_apply_apply]
  have hσP₁ : yonedaEquiv.symm σ ≫ q₁ = stdSimplex.σ 1 ≫ yonedaEquiv.symm f.edge := by
    simpa [P] using congrArg (· ≫ fst S NFin.{u}) hσP
  have hσP₂ : yonedaEquiv.symm σ ≫ q₂ = SSet.const m := by
    simpa [P] using congrArg (· ≫ snd S NFin.{u}) hσP
  have h₂ : q₂.app _ (X.δ 1 σ) = NFin.{u}.σ 0 m := by
    rw [← hσ₁, ← SSet.yonedaEquiv_comp, Category.assoc, hσP₂, comp_const, yonedaEquiv_const_one]
  refine ⟨σ, hσ₂, hσ₀, ?_, h₂, isCartesianEdge_lift_nerve ?_ ?_⟩
  · rw [← hσ₁, ← SSet.yonedaEquiv_comp, Category.assoc, hσP₁, ← Category.assoc,
      edge_δ_one_σ_one, Category.id_comp, Equiv.apply_symm_apply]
  · rw [← hσ₁]
    refine CartesianLifts.isCartesianEdge_of_isTerminalArrow hq₁ f Γ ?_ hΓ₀ hF (G.hom.app _ y)
      (homotopyTrace adj.counit y) (adj.isTerminalArrow_counit
        (hasTerminalArrows_of_isStronglyFinal adj.exists_isStronglyFinal_overObjects) y)
      _ ?_ ?_ hσP₁
    · refine ⟨hΓ₁, fun x => hc (n := q₂.app _ x.1) (hΓ x) ?_⟩
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hΓ₂, lift_fst_assoc, const_comp]
      exact yonedaEquiv_const_one _
    · exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
        ((congrArg _ hσ₂).trans (Equiv.symm_apply_apply _ _))
    · exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans ((congrArg _ hσ₀).trans
        (InfinityCat.yonedaEquiv_symm_app (fibre q₁ t).ι (homotopyTrace adj.counit y)).symm)
  · refine (congrArg (fun z : NFin.{u} _⦋1⦌ => IsIso (z.map (homOfLE (Fin.zero_le (1 : Fin 2)))))
      h₂).mpr ?_
    have hm : ∀ (i j : Fin 1) (φ : i ⟶ j), IsIso (m.map φ) := fun i j φ => by
      obtain rfl := Subsingleton.elim i j
      rw [Subsingleton.elim φ (𝟙 i), m.map_id]
      infer_instance
    exact hm _ _ _

end RefinedNotions
