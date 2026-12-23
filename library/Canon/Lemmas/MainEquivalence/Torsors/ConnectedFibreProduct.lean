import Canon.Lemmas.MainEquivalence.Isogeny.LiftedConnections

/-!
# Fibre products of torsors with connection

Let two torsors with connection map to a third one, along homomorphisms of their groups and
compatibly with the connections.  Their fibre product has a connection that its projections respect:
a map to the fibre product is a pair of maps that agree on the third torsor.

Original citation: Giraud, Cohomologie non abélienne.
See more: Stacks Project, Tag 036Z.

## Main results

* `SatakeTheory.MainEquivalence.exists_mapOver_of_isPullback`: maps to a fibre product of torsors.
* `SatakeTheory.MainEquivalence.exists_isCompatible_of_isPullback`: its connection.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsSpectral
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstFst)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {H H₁ H₂ H₀ : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] [CommRing H₀] [HopfAlgebra k H₀]
  {φ₁ : H →ₐc[k] H₁} {φ₂ : H →ₐc[k] H₂} {p₁ : H₁ →ₐc[k] H₀} {p₂ : H₂ →ₐc[k] H₀}

/-- **Maps to a fibre product of torsors** are pairs of maps that agree. -/
theorem exists_mapOver_of_isPullback {Y Y' : Over (Spec (CommRingCat.of k))} {f : Y' ⟶ Y}
    {T : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
    {T₁ : SchemeTorsor ((Spec (.of H₁)).asOver (Spec (.of k))) Y}
    {T₂ : SchemeTorsor ((Spec (.of H₂)).asOver (Spec (.of k))) Y}
    {T₀ : SchemeTorsor ((Spec (.of H₀)).asOver (Spec (.of k))) Y}
    {Q₁ : SchemeTorsor ((Spec (.of H₁)).asOver (Spec (.of k))) Y'}
    {Q₂ : SchemeTorsor ((Spec (.of H₂)).asOver (Spec (.of k))) Y'}
    {Q₀ : SchemeTorsor ((Spec (.of H₀)).asOver (Spec (.of k))) Y'}
    {w₁ : TorsorMapAlong φ₁ T₁ T} {w₂ : TorsorMapAlong φ₂ T₂ T} {v₁ : TorsorMapAlong p₁ T₀ T₁}
    {v₂ : TorsorMapAlong p₂ T₀ T₂} (h : IsPullback v₁.hom v₂.hom w₁.hom w₂.hom)
    (u₁ : TorsorMapAlong p₁ Q₀ Q₁) (u₂ : TorsorMapAlong p₂ Q₀ Q₂) (n₁ : MapOver f Q₁ T₁)
    (n₂ : MapOver f Q₂ T₂) (e : u₁.hom ≫ n₁.hom ≫ w₁.hom = u₂.hom ≫ n₂.hom ≫ w₂.hom) :
    ∃ m : MapOver f Q₀ T₀, m.hom ≫ v₁.hom = u₁.hom ≫ n₁.hom ∧
      m.hom ≫ v₂.hom = u₂.hom ≫ n₂.hom := by
  let m := h.lift (u₁.hom ≫ n₁.hom) (u₂.hom ≫ n₂.hom) (by simpa using e)
  have hm₁ : m ≫ v₁.hom = u₁.hom ≫ n₁.hom := h.lift_fst _ _ _
  have hm₂ : m ≫ v₂.hom = u₂.hom ≫ n₂.hom := h.lift_snd _ _ _
  have hm : m ≫ T₀.proj = Q₀.proj ≫ f := by
    rw [← v₁.hom_proj, reassoc_of% hm₁, n₁.isPullback.w, reassoc_of% u₁.hom_proj]
  have ha : Q₀.act ≫ m = lift (fst _ _ ≫ m) (snd _ _) ≫ T₀.act := by
    refine h.hom_ext ?_ ?_
    · rw [Category.assoc, hm₁, reassoc_of% u₁.act_hom, n₁.act_hom, Category.assoc, v₁.act_hom,
        comp_lift_assoc, comp_lift_assoc]
      simp [hm₁]
    · rw [Category.assoc, hm₂, reassoc_of% u₂.act_hom, n₂.act_hom, Category.assoc, v₂.act_hom,
        comp_lift_assoc, comp_lift_assoc]
      simp [hm₂]
  exact ⟨⟨m, isPullback_of_equivariant m hm ha, ha⟩, hm₁, hm₂⟩

variable {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {T : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ S)}
  {T₁ : SchemeTorsor ((Spec (.of H₁)).asOver (Spec (.of k))) (X ⊗ S)}
  {T₂ : SchemeTorsor ((Spec (.of H₂)).asOver (Spec (.of k))) (X ⊗ S)}
  {T₀ : SchemeTorsor ((Spec (.of H₀)).asOver (Spec (.of k))) (X ⊗ S)}
  {c : T.ConnectionAlongFst} {c₁ : T₁.ConnectionAlongFst} {c₂ : T₂.ConnectionAlongFst}
  {w₁ : TorsorMapAlong φ₁ T₁ T} {w₂ : TorsorMapAlong φ₂ T₂ T}

/-- **Fibre products of torsors with connection** have a connection. -/
theorem exists_isCompatible_of_isPullback (h₁ : w₁.IsCompatible c₁ c) (h₂ : w₂.IsCompatible c₂ c)
    (v₁ : TorsorMapAlong p₁ T₀ T₁) (v₂ : TorsorMapAlong p₂ T₀ T₂)
    (h : IsPullback v₁.hom v₂.hom w₁.hom w₂.hom) :
    ∃ c₀ : T₀.ConnectionAlongFst, v₁.IsCompatible c₀ c₁ ∧ v₂.IsCompatible c₀ c₂ := by
  have e {Z} (q : Z ⟶ X ⊗ S) : (v₁.pullback q).hom ≫ (w₁.pullback q).hom =
      (v₂.pullback q).hom ≫ (w₂.pullback q).hom := by
    refine (T.isPullback_pullbackFst _).hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine (congrArg ((v₁.pullback q).hom ≫ ·) (w₁.pullback_hom_pullbackFst q).symm).trans
        (Eq.trans ?_ (congrArg ((v₂.pullback q).hom ≫ ·) (w₂.pullback_hom_pullbackFst q)))
      rw [← Category.assoc, ← v₁.pullback_hom_pullbackFst, ← Category.assoc (v₂.pullback _).hom,
        ← v₂.pullback_hom_pullbackFst, Category.assoc, h.w, Category.assoc]
    · simp only [Category.assoc, TorsorMapAlong.hom_proj]
  obtain ⟨m, hm₁, hm₂⟩ := exists_mapOver_of_isPullback h (v₁.pullback (firstFst X ▷ S))
    (v₂.pullback (firstFst X ▷ S)) c₁.transport c₂.transport (by rw [h₁, h₂, reassoc_of% e])
  obtain ⟨c₀, hc₀⟩ := exists_transport_hom_eq m (h.hom_ext
    (by rw [Category.assoc, hm₁, reassoc_of% v₁.onDiagonal_comp, c₁.onDiagonal_transport,
      Category.comp_id, Category.id_comp])
    (by rw [Category.assoc, hm₂, reassoc_of% v₂.onDiagonal_comp, c₂.onDiagonal_transport,
      Category.comp_id, Category.id_comp]))
  exact ⟨c₀, (congrArg (· ≫ v₁.hom) hc₀).trans hm₁, (congrArg (· ≫ v₂.hom) hc₀).trans hm₂⟩

end SatakeTheory.MainEquivalence

end
