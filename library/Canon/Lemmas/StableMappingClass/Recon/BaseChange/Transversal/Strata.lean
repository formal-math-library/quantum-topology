/-
The fibre products of two gluings over curves with three or more nodes are small.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.BaseChange
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.NodeStrata

/-!
# The small set of a fibre product of two gluings

Two gluings of one node meet in codimension two, over the curves with two nodes.  Over those with
three or more nodes their fibre product and its pieces, mapped with finite fibres, have dimension
at most `2 m - 2`, `m` being the dimension of the pieces.  This is the small set of the base
change from test germs.

## Main definitions

* `StableMappingClass.Recon.threeNodeSet`: the pairs over curves with three or more nodes.

## Main results

* `isClosed_threeNodeSet`.
* `exists_cover_fibreSet_threeNodeSet`, `exists_cover_preimage_threeNodeSet`: the smallness.
* `finite_fibre_prodMap_id`, `finite_fibre_id_prodMap`: finite fibres beside a factor.
-/

open Set Topology Function
open StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

variable {g n m : ℕ} {X Y P Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace P] [TopologicalSpace Z] (e : Y ≃ₜ StableNodalCurve.Moduli g n) (ξ : C(X, Y))

/-- The pairs whose value is a curve with three or more nodes. -/
def threeNodeSet : Set (P × X) :=
  {z | 3 ≤ moduliNodes (e (ξ z.2))}

/-- It is closed. -/
theorem isClosed_threeNodeSet (hg : 2 < 2 * g + n) : IsClosed (threeNodeSet (P := P) e ξ) :=
  (isClosed_le_moduliNodes hg 3).preimage
    (e.continuous.comp (ξ.continuous.comp continuous_snd))

variable {e ξ}

/-- **The fibre product over curves with three or more nodes is small.** -/
theorem exists_cover_fibreSet_threeNodeSet [T2Space X] [CompactSpace X] [T2Space P]
    [CompactSpace P] [T2Space Y] (hg : 2 < 2 * g + n) (hm : 3 * g + n - 3 = m + 2) (hm0 : m ≠ 0)
    {p : C(P, Y)} (hξ : ∀ y, {x | ξ x = y}.Finite) (hp : ∀ y, {w | p w = y}.Finite) :
    ∃ t : Finset (Set (P × X)), (∀ F ∈ t, IsCompact F ∧ HasDimLT F (2 * m - 1)) ∧
      fibreSet ξ p ∩ threeNodeSet e ξ ⊆ ⋃ F ∈ t, F := by
  have hK : IsCompact (fibreSet ξ p ∩ threeNodeSet e ξ) :=
    ((isClosed_eq (p.continuous.comp continuous_fst) (ξ.continuous.comp continuous_snd)).inter
      (isClosed_threeNodeSet e ξ hg)).isCompact
  obtain ⟨t, ht, hsub⟩ := exists_hasDimLT_cover_of_le_moduliNodes hg 3 hK
    ⟨fun z => e (ξ z.2), e.continuous.comp (ξ.continuous.comp continuous_snd)⟩
    (fun _ hz => hz.2) fun y => ((hp (e.symm y)).prod (hξ (e.symm y))).subset fun z hz => by
      have h : ξ z.2 = e.symm y := e.injective (hz.2.trans (e.apply_symm_apply y).symm)
      exact ⟨hz.1.1.trans h, h⟩
  refine ⟨t, fun F hF => ?_, hsub⟩
  rw [show 2 * m - 1 = 2 * (3 * g + n - 3 - 3) + 1 by omega]
  exact ht F hF

/-- **Its preimage in a piece is small.** -/
theorem exists_cover_preimage_threeNodeSet [T2Space Z] [CompactSpace Z]
    (hg : 2 < 2 * g + n) (hm : 3 * g + n - 3 = m + 2) (hm0 : m ≠ 0) {η : C(Z, P)} {q : C(Z, X)}
    (hξ : ∀ y, {x | ξ x = y}.Finite) (hq : ∀ x, {z | q z = x}.Finite) :
    ∃ t : Finset (Set Z), (∀ F ∈ t, IsCompact F ∧ HasDimLT F (2 * m - 1)) ∧
      (fun z => (η z, q z)) ⁻¹' threeNodeSet e ξ ⊆ ⋃ F ∈ t, F := by
  have hK : IsCompact ((fun z => (η z, q z)) ⁻¹' threeNodeSet e ξ) :=
    ((isClosed_threeNodeSet e ξ hg).preimage (η.continuous.prodMk q.continuous)).isCompact
  obtain ⟨t, ht, hsub⟩ := exists_hasDimLT_cover_of_le_moduliNodes hg 3 hK
    ⟨fun z => e (ξ (q z)), e.continuous.comp (ξ.continuous.comp q.continuous)⟩
    (fun _ hz => hz) fun y =>
      ((hξ (e.symm y)).biUnion fun x _ => hq x).subset fun z hz => mem_iUnion₂.2
        ⟨q z, e.injective (hz.2.trans (e.apply_symm_apply y).symm), rfl⟩
  refine ⟨t, fun F hF => ?_, hsub⟩
  rw [show 2 * m - 1 = 2 * (3 * g + n - 3 - 3) + 1 by omega]
  exact ht F hF

/-- A map with finite fibres keeps them beside a second factor. -/
theorem finite_fibre_prodMap_id {f : C(X, Y)} (hf : ∀ y, {x | f x = y}.Finite) (w : Y × P) :
    {z : X × P | f.prodMap (ContinuousMap.id P) z = w}.Finite :=
  ((hf w.1).prod (finite_singleton w.2)).subset fun _ hz =>
    ⟨congrArg Prod.fst hz, congrArg Prod.snd hz⟩

/-- A map with finite fibres keeps them beside a first factor. -/
theorem finite_fibre_id_prodMap {f : C(X, Y)} (hf : ∀ y, {x | f x = y}.Finite) (w : P × Y) :
    {z : P × X | (ContinuousMap.id P).prodMap f z = w}.Finite :=
  ((finite_singleton w.1).prod (hf w.2)).subset fun _ hz =>
    ⟨congrArg Prod.fst hz, congrArg Prod.snd hz⟩

end StableMappingClass.Recon
