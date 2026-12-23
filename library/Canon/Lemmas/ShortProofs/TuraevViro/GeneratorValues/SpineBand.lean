/-
The band along a spine of a triangulated sphere with discs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandFunctional
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutSphere
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SphereJoined
import Canon.Lemmas.StringNet.GraphBimodule
import Canon.TuraevViro.Extended.Projector

/-!
# The band along a spine

A spine of a sphere in the closure by discs of a triangulated surface has a band: the rim, the
signs of its sides and, at each disc, the sides opposite to those of its walk.  The decomposition
cut along it is a sphere.

## Main results

* `setOf_colours_eq_none`: the ordinary cells are the triangles.
* `exists_isBandIn_of_spine`: the band.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory
open MonoidalCategory TensorCat StringNet Set
open TuraevViro (DiscClosure)

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} (S : DiscClosure K P v) {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The ordinary 2-cells of a closure by discs are its triangles. -/
theorem setOf_colours_eq_none (Y : ι → Center C) :
    {f | S.colours Y f = none} = range (Sum.inl (β := ι)) := by
  ext (t | i) <;> simp [DiscClosure.colours]

variable (k : Type w) [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion k C]

open Classical in
/-- **The band along a spine of a sphere.** -/
theorem exists_isBandIn_of_spine [Finite ι]
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    {Γ : Set K.OrdEdge} (hs : IsSphereSpine S.toMap (range Sum.inl) Γ) (Y : ι → Center C) :
    ∃ (Rm : Type) (_ : Finite Rm) (Sh : BandShape C Rm ι) (j : Rm → K.Dart)
      (h : IsBandIn Sh S.toMap S.orientation S.base (S.colours Y) Γ j fun i => Sum.inr i),
      h.cutRim.IsCutSphere k C S.orientation S.base := by
  rw [← setOf_colours_eq_none S Y] at hs
  obtain ⟨ν, hcut⟩ := hs.exists_isCutRim
  let back : K.Dart → Option {d // S.toMap.face d ∈ {f | S.colours Y f = none} ∧
      S.toMap.edge d ∈ Γ} := fun x =>
    if hx : S.toMap.face (S.toMap.flip x) ∈ {f | S.colours Y f = none} ∧
        S.toMap.edge (S.toMap.flip x) ∈ Γ then some ⟨_, hx⟩ else none
  let Sh : BandShape C {d // S.toMap.face d ∈ {f | S.colours Y f = none} ∧ S.toMap.edge d ∈ Γ} ι :=
    { next := ν
      sign := fun b => S.orientation.1 (S.toMap.flip b.1)
      colour := Y
      side := fun i => (walk S.toMap (S.base.1 (Sum.inr i))).filterMap back }
  have hrim : IsCutRim S.toMap {f | S.colours Y f = none} Γ Subtype.val Sh.next := hcut
  have hband : IsBandIn Sh S.toMap S.orientation S.base (S.colours Y) Γ Subtype.val
      (fun i => Sum.inr i) := by
    refine ⟨hrim, fun b => rfl, fun i i' e => Sum.inr_injective e, fun i => rfl, ?_, fun i => ?_⟩
    · rintro (t | i) hf
      exacts [absurd rfl hf, ⟨i, rfl⟩]
    · show ((walk S.toMap (S.base.1 (Sum.inr i))).filterMap back).map _ = _
      rw [List.map_filterMap]
      conv_rhs => rw [← List.filterMap_some (l := walk S.toMap (S.base.1 (Sum.inr i)))]
      refine List.filterMap_congr fun x hx => ?_
      have hface : S.toMap.face x = Sum.inr i :=
        ((mem_walk_iff S.toMap _ _).1 hx).trans (S.base.2 _)
      have hx' : S.toMap.face (S.toMap.flip x) ∈ {f | S.colours Y f = none} ∧
          S.toMap.edge (S.toMap.flip x) ∈ Γ := by
        refine ⟨?_, ?_⟩
        · obtain ⟨t, ht⟩ := S.disc_opposite x i hface
          show S.colours Y (S.toMap.face (S.toMap.flip x)) = none
          rw [show S.toMap.face (S.toMap.flip x) = Sum.inl t from ht]
          rfl
        · rw [S.toMap.edge_flip_eq]
          by_contra he
          have := hs.face_mem x he
          rw [Set.mem_ofPred_eq, hface] at this
          exact Option.some_ne_none _ this
      simp only [back, dif_pos hx', Option.map_some, S.toMap.flip_flip]
  refine ⟨_, inferInstance, Sh, Subtype.val, hband, ?_⟩
  obtain ⟨b⟩ := hrim.nonempty_of_spine hs
  exact hasSphereValue_of_componentEulerChar hdim (.inr b)
    (fun d => hrim.component_cutMap_eq hs d _) (hrim.componentEulerChar_cutMap hs _) _
    (hrim.cutBase S.base).2

end ShortProofs.TuraevViroExtended

end
