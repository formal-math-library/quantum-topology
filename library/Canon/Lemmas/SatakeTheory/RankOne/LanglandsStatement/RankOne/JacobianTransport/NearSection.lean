import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.JacobianTransport.CloseUnits

/-!
# Local lifts of the points close to the zero section

Let `E` be a torsor of the multiplicative group on `A × V` with a section `σ` over an open `W` and
`e₀` a section over `0 × V`.  For parameters in an open `O` with `0 × O ⊆ W` every pair of a point
close to `1` and a parameter has a natural point of `E` over it, `e₀` at `1`.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.NearSection`: such lifts.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_nearSection`: they exist.
* `AlgebraicGeometry.SchemeTorsor.exists_nearSectionCover`: on a cover by affine opens.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace DeRhamCrystal
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj

namespace SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor

open SatakeTheory.RankOne _root_.AlgebraicGeometry

variable {k : Type u} [Field k] {A V : Over (Spec (CommRingCat.of k))} [GrpObj A]

variable (E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V))

/-- Natural points of `E` over the pairs of a point close to `1` and a parameter in `O`. -/
structure NearSection (e₀ : V ⟶ E.tot) (O : V.left.Opens) where
  /-- The point over a pair. -/
  map : ∀ {T : Type u} [CommRing T] [Algebra k T] (_ : closeUnit A T)
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V), (∀ z, v.left z ∈ O) →
      ((Spec (.of T)).asOver (Spec (.of k)) ⟶ E.tot)
  /-- It lies over the pair. -/
  map_proj : ∀ {T : Type u} [CommRing T] [Algebra k T] (t : closeUnit A T) (v) (hv),
    map t v hv ≫ E.proj = lift t.1 v
  /-- It is natural. -/
  comp_map : ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
    (φ : T →ₐ[k] T') (t : closeUnit A T) (v) (hv) (hv'),
    algHomEquivSpec φ ≫ map t v hv = map (pullClose φ t) (algHomEquivSpec φ ≫ v) hv'
  /-- Over `1` it is zero. -/
  map_one : ∀ {T : Type u} [CommRing T] [Algebra k T] (v) (hv),
    map (1 : closeUnit A T) v hv = v ≫ e₀

variable {E} {e₀ : V ⟶ E.tot}

/-- **A local section gives lifts.** -/
theorem exists_nearSection (he₀ : e₀ ≫ E.proj = lift 1 (𝟙 V)) {W : (A ⊗ V).left.Opens}
    (σ : openOver W ⟶ E.tot) (hσ : σ ≫ E.proj = openι W) {O : V.left.Opens}
    (hO : O ≤ (lift (1 : V ⟶ A) (𝟙 V)).left ⁻¹ᵁ W) : Nonempty (E.NearSection e₀ O) := by
  have hmem : ∀ {T : Type u} [CommRing T] [Algebra k T] (t : closeUnit A T)
      (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V), (∀ z, v.left z ∈ O) →
      Set.range (lift t.1 v).left ⊆ W := by
    intro T _ _ t v hv
    have hc : IsClose (lift t.1 v) (lift 1 v) := by
      change _ ≫ lift t.1 v = _ ≫ lift 1 v
      rw [comp_lift, comp_lift, show _ ≫ t.1 = _ ≫ 1 from isClose_closeUnit t]
    rw [hc.range_eq]
    rintro _ ⟨z, rfl⟩
    have e : lift (1 : _ ⟶ A) v = v ≫ lift 1 (𝟙 V) := by
      rw [comp_lift, MonObj.comp_one, Category.comp_id]
    rw [e]
    exact hO (hv z)
  choose q hq hqu using fun (T : Type u) (_ : CommRing T) (_ : Algebra k T) (t : closeUnit A T)
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (hv : ∀ z, v.left z ∈ O) =>
      openOver_lift W (lift t.1 v) (hmem t v hv)
  have hproj : ∀ {T : Type u} [CommRing T] [Algebra k T] (t : closeUnit A T) (v) (hv),
      (q T _ _ t v hv ≫ σ) ≫ E.proj = lift t.1 v := fun t v hv => by
    rw [Category.assoc, hσ, hq]
  have hnat : ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
      (φ : T →ₐ[k] T') (t : closeUnit A T) (v) (hv) (hv'),
      algHomEquivSpec φ ≫ q T _ _ t v hv =
        q T' _ _ (pullClose φ t) (algHomEquivSpec φ ≫ v) hv' := fun φ t v hv hv' =>
    hqu _ _ _ _ _ _ _ (by
      change (_ ≫ _) ≫ openι W = _
      rw [Category.assoc, hq, comp_lift]
      rfl)
  have hzero : ∀ {T : Type u} [CommRing T] [Algebra k T] (v) (hv),
      (q T _ _ 1 v hv ≫ σ) ≫ E.proj = (v ≫ e₀) ≫ E.proj := fun v hv => by
    rw [hproj, Category.assoc, he₀, comp_lift, MonObj.comp_one, Category.comp_id]
    rfl
  refine ⟨{
    map := fun t v hv => lift (q _ _ _ t v hv ≫ σ)
      (E.fibreQuotient (q _ _ _ 1 v hv ≫ σ) (v ≫ e₀) (hzero v hv)) ≫ E.act
    map_proj := fun t v hv => ?_
    comp_map := fun φ t v hv hv' => ?_
    map_one := fun v hv => E.act_fibreQuotient _ _ _ }⟩
  · rw [Category.assoc, E.act_proj, lift_fst_assoc, hproj]
  · rw [comp_lift_assoc, ← Category.assoc, hnat φ t v hv hv', E.comp_fibreQuotient]
    simp only [Category.assoc]
    congr 3
    · rw [← Category.assoc, hnat φ 1 v hv hv', map_one]

/-- **Lifts exist on the members of a cover of the parameters by affine opens.** -/
theorem exists_nearSectionCover (he₀ : e₀ ≫ E.proj = lift 1 (𝟙 V)) :
    ∃ O : V.left → V.left.Opens, ∀ v, v ∈ O v ∧ IsAffineOpen (O v) ∧
      Nonempty (E.NearSection e₀ (O v)) := by
  obtain ⟨U, hU, hσ⟩ := E.exists_sectionCover
  have h : ∀ v : V.left, ∃ O : V.left.Opens, v ∈ O ∧ IsAffineOpen O ∧
      Nonempty (E.NearSection e₀ O) := fun v => by
    obtain ⟨i, hi⟩ := hU.exists_mem ((lift (1 : V ⟶ A) (𝟙 V)).left v)
    obtain ⟨O, hO, hv, hle⟩ := exists_isAffineOpen_mem_and_subset
      (show v ∈ (lift (1 : V ⟶ A) (𝟙 V)).left ⁻¹ᵁ U i from hi)
    obtain ⟨σ, hσ⟩ := hσ i
    exact ⟨O, hv, hO, exists_nearSection he₀ σ hσ hle⟩
  choose O hO using h
  exact ⟨O, hO⟩

end SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor

end
