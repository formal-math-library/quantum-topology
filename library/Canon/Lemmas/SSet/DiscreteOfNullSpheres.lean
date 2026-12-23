import Canon.Lemmas.InfinityCat.Filtered.Eventual
import Canon.Lemmas.InfinityCat.RightAnodyne
import Canon.Lemmas.InfinityCat.SpacesComponents
import Canon.Lemmas.Quasicategory.InitialVertex
import Canon.Lemmas.SSet.KanHomotopy

/-!
# Kan complexes whose higher spheres bound are homotopy discrete

If every sphere of dimension at least one in a Kan complex extends over the simplex, the map to
the constant simplicial set of components lifts against all boundary inclusions, so it is a
homotopy equivalence.

## Main results

* `SSet.isHomotopyEquivalence_componentsUnit`: the statement.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite InfinityCat

namespace SSet

/-- Two vertices in one component of a Kan complex are joined by an edge. -/
theorem exists_edge_of_π₀_eq {X : SSet.{u}} [KanComplex X] {a b : X _⦋0⦌}
    (h : π₀.mk a = π₀.mk b) : Nonempty (Edge a b) := by
  induction (π₀.mk_eq_mk_iff a b).1 h with
  | rel _ _ e => exact e
  | refl a => exact ⟨Edge.id a⟩
  | symm _ _ _ ih => exact KanHomotopy.exists_edge_symm (ih (π₀.mk_eq_mk_iff _ _ |>.2 ‹_›)).some
  | trans _ _ _ h₁ h₂ ih₁ ih₂ =>
    exact KanHomotopy.exists_edge_trans (ih₁ (π₀.mk_eq_mk_iff _ _ |>.2 h₁)).some
      (ih₂ (π₀.mk_eq_mk_iff _ _ |>.2 h₂)).some

/-- A map out of the boundary of the interval extends along an edge between its values. -/
theorem exists_extension_boundary_one {X : SSet.{u}} (s : (∂Δ[1] : SSet.{u}) ⟶ X)
    (e : Edge (s.app _ (Eventual.endVertex 0)) (s.app _ (Eventual.endVertex 1))) :
    ∂Δ[1].ι ≫ e.toMap = s := by
  have h0 : ∀ ε : Fin 2, e.toMap.app _ (stdSimplex.obj₀Equiv.symm ε) =
      s.app _ (Eventual.endVertex ε) := by
    intro ε
    have hp : ∀ ε : Fin 2, (ι₀ : (Δ[0] : SSet.{u}) ⟶ _) ≫ snd _ _ ≫ e.toMap =
        const (s.app _ (Eventual.endVertex 0)) ∧
        (ι₁ : (Δ[0] : SSet.{u}) ⟶ _) ≫ snd _ _ ≫ e.toMap =
        const (s.app _ (Eventual.endVertex 1)) :=
      fun _ => ⟨e.ι₀_snd_toMap _, e.ι₁_snd_toMap _⟩
    fin_cases ε
    · exact congrArg yonedaEquiv (hp 0).1 |>.trans (yonedaEquiv_const _)
    · exact congrArg yonedaEquiv (hp 0).2 |>.trans (yonedaEquiv_const _)
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_
  obtain ⟨n⟩ := n
  let ε := stdSimplex.asOrderHom z.1 0
  let θ : op ⦋0⦌ ⟶ op n := (SimplexCategory.const n ⦋0⦌ 0).op
  have hz : z = (∂Δ[1] : SSet.{u}).map θ (Eventual.endVertex ε) := by
    apply Subtype.ext
    refine stdSimplex.objEquiv.injective ?_
    ext i
    exact congrArg Fin.val (Eventual.boundary_one_const z i)
  rw [hz, NatTrans.naturality_apply, NatTrans.naturality_apply]
  exact congrArg (X.map θ) (h0 ε)

/-- **A Kan complex whose spheres of positive dimension bound is homotopy discrete.** -/
theorem isHomotopyEquivalence_componentsUnit (X : InfinityCat.Kan.{u})
    (hX : ∀ (n : ℕ) (s : (∂Δ[n + 2] : SSet.{u}) ⟶ X.obj),
      ∃ τ : Δ[n + 2] ⟶ X.obj, ∂Δ[n + 2].ι ≫ τ = s) :
    IsHomotopyEquivalence (componentsUnit X).hom := by
  have : KanComplex X.obj := X.property
  refine isHomotopyEquivalence_of_hasLiftingProperty_boundary _ fun n => ⟨fun {s c} sq => ?_⟩
  -- the component of a simplex is that of any of its vertices
  have comp_eq : ∀ {m : ℕ} (σ : X.obj _⦋m⦌) (i : Fin (m + 1)),
      NerveComponents.comp X.obj σ =
        π₀.mk (X.obj.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op σ) := fun σ i => by
    rw [← NerveComponents.comp_vertex, NerveComponents.comp_map]
  suffices h : ∃ τ : Δ[n] ⟶ X.obj, ∂Δ[n].ι ≫ τ = s ∧
      ∀ i, π₀.mk (τ.app _ (stdSimplex.obj₀Equiv.symm i)) = c.app _ (stdSimplex.obj₀Equiv.symm i) by
    obtain ⟨τ, hτ, hτc⟩ := h
    refine ⟨⟨⟨τ, hτ, SSet.yonedaEquiv.injective ?_⟩⟩⟩
    rw [SSet.yonedaEquiv_comp]
    refine (comp_eq (yonedaEquiv τ) 0).trans ?_
    have e₁ : X.obj.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op (yonedaEquiv τ) =
        τ.app _ (stdSimplex.obj₀Equiv.symm 0) := by
      exact (NatTrans.naturality_apply τ (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op
        (stdSimplex.objEquiv.symm (𝟙 _))).symm
    rw [e₁, hτc]
    exact NatTrans.naturality_apply c (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op
      (stdSimplex.objEquiv.symm (𝟙 _))
  have hvert : ∀ v : (∂Δ[n] : SSet.{u}) _⦋0⦌, π₀.mk (s.app _ v) = c.app _ v.1 := fun v => by
    rw [← NerveComponents.comp_vertex]
    exact congrArg (fun φ : (∂Δ[n] : SSet.{u}) ⟶ _ => φ.app _ v) sq.w
  match n, s, c, hvert with
  | 0, s, c, _ =>
    obtain ⟨a, ha⟩ := π₀.mk_surjective (c.app _ (stdSimplex.obj₀Equiv.symm 0))
    refine ⟨const a, SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_, fun i => ?_⟩
    · refine absurd z.2 ?_
      intro hz
      apply hz
      intro i
      exact ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩
    · obtain rfl := Subsingleton.elim (α := Fin 1) i 0
      rw [InfinityCat.const_app_vertex, ha]
  | 1, s, c, hvert =>
    have hab : π₀.mk (s.app _ (Eventual.endVertex 0)) = π₀.mk (s.app _ (Eventual.endVertex 1)) := by
      rw [hvert, hvert]
      exact (NatTrans.naturality_apply c (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
          (stdSimplex.objEquiv.symm (𝟙 _))).trans
        (NatTrans.naturality_apply c (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
          (stdSimplex.objEquiv.symm (𝟙 _))).symm
    obtain ⟨e⟩ := exists_edge_of_π₀_eq hab
    refine ⟨e.toMap, exists_extension_boundary_one s e, fun i => ?_⟩
    exact (congrArg π₀.mk (congrArg (fun φ : (∂Δ[1] : SSet.{u}) ⟶ X.obj =>
      φ.app _ (Eventual.endVertex i)) (exists_extension_boundary_one s e))).trans
        (hvert (Eventual.endVertex i))
  | m + 2, s, c, hvert =>
    obtain ⟨τ, hτ⟩ := hX m s
    refine ⟨τ, hτ, fun i => ?_⟩
    let v : (∂Δ[m + 2] : SSet.{u}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm i, by
      rw [boundary_obj_eq_univ 0 (m + 2) (by omega)]
      exact Set.mem_univ _⟩
    rw [← hvert v, ← hτ]
    rfl

end SSet
