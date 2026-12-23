/-
Principal bundles glued from functions into the group on an open cover.
-/
import Canon.Topology.FiberBundle.Principal

/-!
# Principal bundles glued from potentials

Functions `pot i` into a topological group `G` on the members of an open cover of a space `B`,
which need not be continuous but have continuous quotients `(pot i)⁻¹ * pot j` on the overlaps,
glue the products of the members with `G` to a principal bundle over `B`.  Its points are the
pairs `(b, g)`, and over the member `i` of the cover the product of the member with `G` is
embedded by `(b, g) ↦ (b, pot i b * g)`.

## Main definitions and results

* `PrincipalBundle.Potentials`: the functions on the open cover.
* `PrincipalBundle.Potentials.bundle`: the principal bundle.
* `PrincipalBundle.Potentials.isOpenEmbedding_chart`: an open embedding into a member of the
  cover gives an open embedding of the product with `G` into the bundle.
* `PrincipalBundle.Potentials.continuousAt_coordinate`: over a member of the cover the coordinate
  in the group is continuous.
-/

open MulOpposite Set Topology

universe u v w

noncomputable section

namespace PrincipalBundle

/-- An open cover of a space with a function into a group on each member, such that the quotients
of the functions of two members are continuous on their intersection. -/
structure Potentials (ι : Type w) (B : Type u) (G : Type v) [TopologicalSpace B]
    [TopologicalSpace G] [Group G] where
  /-- The members of the cover. -/
  baseSet : ι → Set B
  /-- The members are open. -/
  isOpen_baseSet : ∀ i, IsOpen (baseSet i)
  /-- The members cover the space. -/
  exists_mem : ∀ b, ∃ i, b ∈ baseSet i
  /-- The functions into the group. -/
  pot : ι → B → G
  /-- The quotients of the functions are continuous. -/
  continuousOn_quotient : ∀ i j,
    ContinuousOn (fun b => (pot i b)⁻¹ * pot j b) (baseSet i ∩ baseSet j)

namespace Potentials

variable {ι : Type w} {B : Type u} {G : Type v} [TopologicalSpace B] [TopologicalSpace G]
  [Group G] (A : Potentials ι B G)

/-- A point of the bundle: a point of the base and an element of the group. -/
@[ext] structure Total (A : Potentials ι B G) where
  /-- The point of the base. -/
  pt : B
  /-- The element of the group. -/
  fr : G

/-- The product of a member of the cover with the group as a part of the bundle. -/
def frame (i : ι) (x : A.baseSet i × G) : A.Total :=
  ⟨x.1, A.pot i x.1 * x.2⟩

/-- The finest topology for which the products of the members with the group are embedded
continuously. -/
instance : TopologicalSpace A.Total :=
  ⨆ i, .coinduced (A.frame i) inferInstance

/-- The group acts by multiplication on the right. -/
instance : MulAction Gᵐᵒᵖ A.Total where
  smul k x := ⟨x.pt, x.fr * k.unop⟩
  one_smul _ := Total.ext rfl (mul_one _)
  mul_smul _ _ _ := Total.ext rfl (mul_assoc _ _ _).symm

/-- A set is open when its parts over the members of the cover are open. -/
theorem isOpen_total_iff {s : Set A.Total} : IsOpen s ↔ ∀ i, IsOpen (A.frame i ⁻¹' s) := by
  rw [isOpen_iSup_iff]
  rfl

/-- The embedding of a product with the group is equivariant. -/
theorem smul_frame (i : ι) (k : G) (x : A.baseSet i × G) :
    op k • A.frame i x = A.frame i (x.1, x.2 * k) :=
  Total.ext rfl (mul_assoc _ _ _)

/-- The embedding of a product with the group is injective. -/
theorem injective_frame (i : ι) : Function.Injective (A.frame i) := by
  rintro ⟨b, g⟩ ⟨b', g'⟩ h
  obtain rfl : b = b' := Subtype.ext (congrArg Total.pt h)
  exact Prod.ext rfl (mul_left_cancel (congrArg Total.fr h))

/-- A point of the bundle over a member of the cover lies in the product of the member with the
group. -/
theorem mem_range_frame_iff {i : ι} {x : A.Total} : x ∈ range (A.frame i) ↔ x.pt ∈ A.baseSet i :=
  ⟨fun ⟨y, hy⟩ => hy ▸ y.1.2, fun h => ⟨(⟨x.pt, h⟩, (A.pot i x.pt)⁻¹ * x.fr),
    Total.ext rfl (mul_inv_cancel_left _ _)⟩⟩

/-- **The members of the cover trivialise the bundle.**  The product of a member with the group is
an open part of the bundle. -/
theorem isOpenEmbedding_frame [ContinuousMul G] (i : ι) : IsOpenEmbedding (A.frame i) := by
  refine .of_continuous_injective_isOpenMap
    (continuous_iff_coinduced_le.2 (le_iSup (fun i => TopologicalSpace.coinduced (A.frame i)
      inferInstance) i)) (A.injective_frame i) fun O hO => ?_
  refine A.isOpen_total_iff.2 fun j => ?_
  have hs : IsOpen {x : A.baseSet j × G | (x.1 : B) ∈ A.baseSet i} :=
    (A.isOpen_baseSet i).preimage (continuous_subtype_val.comp continuous_fst)
  have hc : ContinuousOn (fun x : A.baseSet j × G =>
      ((x.1 : B), (A.pot i x.1)⁻¹ * A.pot j x.1 * x.2))
      {x : A.baseSet j × G | (x.1 : B) ∈ A.baseSet i} :=
    (continuous_subtype_val.comp continuous_fst).continuousOn.prodMk
      (((A.continuousOn_quotient i j).comp (continuous_subtype_val.comp continuous_fst).continuousOn
        fun x hx => ⟨hx, x.1.2⟩).mul continuous_snd.continuousOn)
  have hO' : IsOpen ((Prod.map Subtype.val id : A.baseSet i × G → B × G) '' O) :=
    ((A.isOpen_baseSet i).isOpenMap_subtype_val.prodMap IsOpenMap.id) O hO
  convert hc.isOpen_inter_preimage hs hO' using 1
  ext ⟨b, g⟩
  constructor
  · rintro ⟨⟨b', g'⟩, hO, h⟩
    obtain hb : (b' : B) = b := congrArg Total.pt h
    have hf : A.pot i b' * g' = A.pot j b * g := congrArg Total.fr h
    refine ⟨(congrArg (· ∈ A.baseSet i) hb).mp b'.2, (b', g'), hO, Prod.ext hb ?_⟩
    change g' = (A.pot i b)⁻¹ * A.pot j b * g
    rw [mul_assoc, ← hf, hb, inv_mul_cancel_left]
  · rintro ⟨-, ⟨b', g'⟩, hO, h⟩
    obtain hb : (b' : B) = b := congrArg Prod.fst h
    have hg : g' = (A.pot i b)⁻¹ * A.pot j b * g := congrArg Prod.snd h
    refine ⟨(b', g'), hO, Total.ext hb ?_⟩
    change A.pot i b' * g' = A.pot j b * g
    rw [hg, hb, mul_assoc, mul_inv_cancel_left]

/-- **Charts of the bundle.**  An open embedding of a space `X` into a member of the cover gives an
open embedding of `X × G` into the bundle. -/
theorem isOpenEmbedding_chart [ContinuousMul G] {X : Type*} [TopologicalSpace X] {ψ : X → B}
    (hψ : IsOpenEmbedding ψ) {i : ι} (hi : ∀ x, ψ x ∈ A.baseSet i) :
    IsOpenEmbedding fun x : X × G => (⟨ψ x.1, A.pot i (ψ x.1) * x.2⟩ : A.Total) := by
  have h : IsOpenEmbedding fun x => (⟨ψ x, hi x⟩ : A.baseSet i) :=
    IsOpenEmbedding.of_comp (g := Subtype.val) _ (A.isOpen_baseSet i).isOpenEmbedding_subtypeVal hψ
  exact (A.isOpenEmbedding_frame i).comp (h.prodMap IsOpenEmbedding.id)

/-- The coordinate in the group is continuous over a member of the cover. -/
theorem continuousAt_coordinate [ContinuousMul G] {i : ι} {x : A.Total}
    (hx : x.pt ∈ A.baseSet i) :
    ContinuousAt (fun x : A.Total => (A.pot i x.pt)⁻¹ * x.fr) x := by
  obtain ⟨y, rfl⟩ := A.mem_range_frame_iff.2 hx
  exact (A.isOpenEmbedding_frame i).continuousAt_iff.1
    (continuous_snd.congr fun y => (inv_mul_cancel_left _ _).symm).continuousAt

/-- The trivialisation of the bundle over a member of the cover. -/
def trivialization [ContinuousMul G] (i : ι) [Nonempty (A.baseSet i)] :
    Bundle.Trivialization G (Total.pt (A := A)) where
  toOpenPartialHomeomorph :=
    ((A.isOpenEmbedding_frame i).toOpenPartialHomeomorph _).symm.trans
      (((A.isOpen_baseSet i).isOpenEmbedding_subtypeVal.prodMap
        IsOpenEmbedding.id).toOpenPartialHomeomorph _)
  baseSet := A.baseSet i
  open_baseSet := A.isOpen_baseSet i
  source_eq := by
    ext x
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target,
      IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ, mem_preimage]
    exact A.mem_range_frame_iff
  target_eq := by
    ext x
    simp [range_prodMap]
  proj_toFun x hx := by
    obtain ⟨y, rfl⟩ : x ∈ range (A.frame i) := by simpa using hx.1
    change (((IsOpenEmbedding.toOpenPartialHomeomorph (A.frame i)
      (A.isOpenEmbedding_frame i)).symm (A.frame i y)).1 : B) = _
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    rfl

/-- The trivialisation inverts the embedding of the product with the group. -/
theorem trivialization_frame [ContinuousMul G] (i : ι) [Nonempty (A.baseSet i)]
    (x : A.baseSet i × G) : A.trivialization i (A.frame i x) = ((x.1 : B), x.2) := by
  change Prod.map Subtype.val id ((IsOpenEmbedding.toOpenPartialHomeomorph (A.frame i)
    (A.isOpenEmbedding_frame i)).symm (A.frame i x)) = _
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  rfl

/-- **The bundle of the potentials.** -/
def bundle [ContinuousMul G] : PrincipalBundle.{max u v} G B where
  E := A.Total
  continuousSMul := by
    refine ⟨continuous_iff_continuousAt.2 fun ⟨k, x⟩ => ?_⟩
    obtain ⟨i, hi⟩ := A.exists_mem x.pt
    obtain ⟨y, rfl⟩ := A.mem_range_frame_iff.2 hi
    have hΦ : IsOpenEmbedding (Prod.map id (A.frame i) : Gᵐᵒᵖ × _ → Gᵐᵒᵖ × A.Total) :=
      IsOpenEmbedding.id.prodMap (A.isOpenEmbedding_frame i)
    refine (hΦ.continuousAt_iff (x := (k, y))).1 ?_
    have h : ((fun x : Gᵐᵒᵖ × A.Total => x.1 • x.2) ∘ Prod.map id (A.frame i)) =
        fun z : Gᵐᵒᵖ × (A.baseSet i × G) => A.frame i (z.2.1, z.2.2 * z.1.unop) := by
      funext z
      exact A.smul_frame i z.1.unop z.2
    rw [h]
    exact ((A.isOpenEmbedding_frame i).continuous.comp (continuous_snd.fst.prodMk
      (continuous_snd.snd.mul (continuous_unop.comp continuous_fst)))).continuousAt
  proj := Total.pt
  proj_smul _ _ := rfl
  exists_trivialization b := by
    obtain ⟨i, hi⟩ := A.exists_mem b
    have : Nonempty (A.baseSet i) := ⟨⟨b, hi⟩⟩
    refine ⟨A.trivialization i, hi, fun x hx g => ?_⟩
    rw [(A.trivialization i).source_eq] at hx
    obtain ⟨y, rfl⟩ := A.mem_range_frame_iff.2 hx
    rw [smul_frame, trivialization_frame, trivialization_frame]

end Potentials

end PrincipalBundle
