import Canon.Lemmas.MilnorJoin.Principal
import Canon.Lemmas.Topology.CountablePartition
import Canon.Lemmas.Topology.PrincipalBundle

/-!
# Numerable trivialising covers of principal bundles

A principal bundle is numerable when its base has a partition of unity subordinate to a cover
by base sets of equivariant local trivialisations. Every principal bundle over a paracompact
normal base is numerable, and so is Milnor's bundle of any topological group.

## Main statements

* `IsPrincipalBundle.exists_partitionOfUnity_trivialization`: a principal bundle over a
  paracompact normal base has a numerable trivialising cover, indexed by the points of the base.
* `MilnorJoin.exists_partitionOfUnity_trivialization`: Milnor's bundle has a numerable
  trivialising cover, indexed by the natural numbers.
-/

universe u v

open Set Function Topology

/-- A partition of unity reindexed along an equivalence of the index types. -/
def PartitionOfUnity.compEquiv {ι κ X : Type*} [TopologicalSpace X] {s : Set X}
    (ρ : PartitionOfUnity ι X s) (f : κ ≃ ι) : PartitionOfUnity κ X s where
  toFun k := ρ (f k)
  locallyFinite' := ρ.locallyFinite.comp_injective f.injective
  nonneg' k x := ρ.nonneg (f k) x
  sum_eq_one' _ hx := (finsum_comp_equiv f).trans (ρ.sum_eq_one hx)
  sum_le_one' x := (finsum_comp_equiv f).trans_le (ρ.sum_le_one x)

theorem PartitionOfUnity.compEquiv_apply {ι κ X : Type*} [TopologicalSpace X] {s : Set X}
    (ρ : PartitionOfUnity ι X s) (f : κ ≃ ι) (k : κ) : ρ.compEquiv f k = ρ (f k) :=
  rfl

/-- Over a paracompact normal base every principal bundle is numerable: there are local
trivialisations `e x`, one around each point `x` of the base, that carry the action of `g` to
right multiplication by `g⁻¹`, and a partition of unity subordinate to their base sets. -/
theorem IsPrincipalBundle.exists_partitionOfUnity_trivialization {G : Type*} [Group G]
    [TopologicalSpace G] {P : Type*} {X : Type v} [TopologicalSpace P] [TopologicalSpace X]
    [MulAction G P] {π : P → X} [NormalSpace X] [ParacompactSpace X]
    (h : IsPrincipalBundle G π) :
    ∃ (ρ : PartitionOfUnity X X) (e : X → Bundle.Trivialization G π),
      ∀ x, tsupport (ρ x) ⊆ (e x).baseSet ∧ ∀ p ∈ (e x).source, ∀ g : G,
        g • p ∈ (e x).source ∧ e x (g • p) = ((e x p).1, (e x p).2 * g⁻¹) := by
  choose e hx he using h
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun x => (e x).baseSet) (fun x => (e x).open_baseSet) fun x _ => mem_iUnion.2 ⟨x, hx x⟩
  exact ⟨ρ, e, fun x => ⟨hρ x, he x⟩⟩

namespace MilnorJoin

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Milnor's bundle `E G → B G` is numerable: over the image of the open set `tᵢ ≠ 0` there is
a local trivialisation that carries the action of `g` to right multiplication by `g⁻¹`, given
by the inverse of the coordinate `gᵢ`, and the base has a locally finite partition of unity
subordinate to these images. -/
theorem exists_partitionOfUnity_trivialization :
    ∃ (ρ : PartitionOfUnity (ULift.{u} ℕ) (Base G))
      (e : ULift.{u} ℕ → Bundle.Trivialization G (proj G)),
      ∀ i, tsupport (ρ i) ⊆ (e i).baseSet ∧ ∀ x ∈ (e i).source, ∀ g : G,
        g • x ∈ (e i).source ∧ e i (g • x) = ((e i x).1, (e i x).2 * g⁻¹) := by
  let t : ℕ → Base G → ℝ := fun i =>
    Quotient.lift (fun x : Point G => x.weight i) (by rintro x y ⟨g, rfl⟩; rfl)
  have ht : ∀ i, Continuous (t i) := fun i => (continuous_weight i).quotient_lift _
  obtain ⟨ρ, hρ⟩ := CountablePartition.exists_partitionOfUnity_isSubordinate (t := t) ht
    (fun i b => Quotient.inductionOn b fun x => x.weight_nonneg i)
    (fun b => Quotient.inductionOn b fun x => x.finite_support)
    (fun b => Quotient.inductionOn b fun x => x.sum_weight)
  let e : ULift.{u} ℕ → Bundle.Trivialization G (proj G) := fun i =>
    (IsPrincipalBundle.trivializationOfEquivariant (isOpen_weight_ne_zero i.down)
      (fun _ _ hy => hy) (continuousOn_coord i.down)
      (fun g y hy => smul_coord_of_ne hy g)).transFiberHomeomorph (Homeomorph.inv G)
  refine ⟨ρ.compEquiv Equiv.ulift, e, fun i => ⟨(hρ i.down).trans ?_, fun x hx g => ?_⟩⟩
  · intro b
    induction b using Quotient.inductionOn with
    | _ x => exact fun hb => ⟨x, hb, rfl⟩
  · have hx' : x.weight i.down ≠ 0 := hx
    refine ⟨hx', ?_⟩
    change (proj G (g • x), ((g • x).coord i.down)⁻¹) = (proj G x, (x.coord i.down)⁻¹ * g⁻¹)
    rw [smul_coord_of_ne hx' g, mul_inv_rev]
    exact Prod.ext (Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)) rfl

end MilnorJoin
