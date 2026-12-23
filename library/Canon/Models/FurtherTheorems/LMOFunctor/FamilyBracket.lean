/-
The bracket of a clasper whose components are Y-graphs.
-/
import Canon.FurtherTheorems.LMOFunctor.ClasperBracket
import Canon.Models.FurtherTheorems.LMOFunctor.PartSurgery

/-!
# The bracket of a clasper and the bracket of its components

The bracket of an allowable graph clasper does not depend on the solid tori and on the results of
surgeries.  If its components are Y-graphs, it is the surgery bracket of the family of these.

## Main results

* `FurtherTheorems.ClasperComponents.eq_of_isClasperBracket`: uniqueness.
* `FurtherTheorems.ClasperComponents.isClasperBracket_iff_isSurgeryBracket`: the two brackets.
-/

open Set Clasper FiniteTypeFoundations FurtherTheory.SurgeryBracket FurtherTheorems.LMOFunctor
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.ClasperComponents

variable {g f : ℕ} {M₀ : LagrangianClass g f} {M : Cobordism g f} {P : M.InteriorPiece}
  {G : GraphClasper P.space.orientation (∅ : Set P.space.carrier)} {x y : yGraphClass M₀ →₀ ℚ}

/-- The bracket is determined by the clasper, whatever solid tori and results of surgeries are used. -/
theorem eq_of_isClasperBracket (hx : IsClasperBracket M₀ P G x) (hy : IsClasperBracket M₀ P G y) :
    x = y := by
  obtain ⟨-, C, U, κ, W, hC, hκ, hW, rfl⟩ := hx
  obtain ⟨-, C', U', κ', W', hC', hκ', hW', rfl⟩ := hy
  obtain rfl : C = C' := Finset.ext fun K => (hC K).trans (hC' K).symm
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp := Finset.mem_powerset.1 hp
  have hp' : ∀ K ∈ p, ∃ y ∈ G.carrier, K = connectedComponentIn G.carrier y := fun K hK =>
    (hC K).1 (hp hK)
  obtain ⟨R, hR, h⟩ := hW p hp
  obtain ⟨R', hR', h'⟩ := hW' p hp
  obtain ⟨V, hV, -⟩ := exists_isSurgeryTube_part hκ
  obtain ⟨V', hV', -⟩ := exists_isSurgeryTube_part hκ'
  have e : (Quot.mk _ R : CobordismClass g f) = Quot.mk _ R' :=
    mk_eq_of_isSurgeryTube_one (hV _ (isComponentUnion_sUnion hp')).2
      (hV' _ (isComponentUnion_sUnion hp')).2 ((isSurgeryAlong_part_iff hp').1 h)
        ((isSurgeryAlong_part_iff hp').1 h')
  rw [show W p = W' p from Subtype.ext (Subtype.ext (hR.symm.trans (e.trans hR')))]

/-- The bracket of a clasper whose components are Y-graphs is one of the family of these. -/
theorem isSurgeryBracket_of_isClasperBracket {k : ℕ} {K : Fin k → Set P.space.carrier}
    (hK : AreComponents G.carrier K) (hY : ∀ i, (part G (K i) (hK.isComponentUnion i)).IsYGraph)
    (h : IsClasperBracket M₀ P G x) :
    IsSurgeryBracket M₀ P (fun i => part G (K i) (hK.isComponentUnion i)) x := by
  obtain ⟨-, C, U, κ, W, hC, hκ, hW, rfl⟩ := h
  obtain ⟨V, hV, hVd⟩ := exists_isSurgeryTube_part hκ
  let j : Fin k ↪ Set P.space.carrier := ⟨K, hK.1⟩
  obtain rfl : C = Finset.univ.map j := by
    ext T
    rw [hC, ← hK.2]
    simp [j]
  choose R hR using fun q : Finset (Fin k) =>
    hW (q.map j) (Finset.map_subset_map.2 (Finset.subset_univ q))
  refine ⟨fun i => V (K i), fun i x => κ (inside G.edge (K i) x.1, x.2), R, fun q => W (q.map j),
    fun i => ⟨hY i, (hV _ (hK.isComponentUnion i)).2⟩, fun i i' hii => hVd _ _
      (hK.isComponentUnion i) (hK.isComponentUnion i')
      (disjoint_left.2 fun z hz hz' => hii (hK.eq_of_mem hz hz')),
    fun q => ⟨(hR q).1, (isSurgeryAlong_components_iff hK q).2 (hR q).2⟩, ?_⟩
  rw [sum_components]
  simp only [Finset.card_map]

/-- A clasper whose components are Y-graphs has the surgery bracket of the family of its
components. -/
theorem isClasperBracket_iff_isSurgeryBracket (c : yGraphClass M₀) (hM : Quot.mk _ M = c.1.1)
    {k : ℕ} {K : Fin k → Set P.space.carrier} (hK : AreComponents G.carrier K)
    (hY : ∀ i, (part G (K i) (hK.isComponentUnion i)).IsYGraph) :
    IsClasperBracket M₀ P G x ↔
      IsSurgeryBracket M₀ P (fun i => part G (K i) (hK.isComponentUnion i)) x := by
  classical
  refine ⟨isSurgeryBracket_of_isClasperBracket hK hY, fun hx => ?_⟩
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have hd : Pairwise fun i j => Disjoint (part G (K i) (hK.isComponentUnion i)).carrier
      (part G (K j) (hK.isComponentUnion j)).carrier := fun i j hij => by
    show Disjoint _ _
    rw [carrier_part, carrier_part]
    exact disjoint_left.2 fun z hz hz' => hij (hK.eq_of_mem hz hz')
  suffices h : ∃ y, IsClasperBracket M₀ P G y by
    obtain ⟨y, hy⟩ := h
    rwa [(existsUnique_isSurgeryBracket c hM hY hd).unique hx
      (isSurgeryBracket_of_isClasperBracket hK hY hy)]
  have hA : G.IsAllowable := by
    refine ⟨?_, fun z hz => ?_⟩
    · by_contra h0
      let d : Fin G.numDiskLeaves := ⟨0, Nat.pos_of_ne_zero h0⟩
      obtain ⟨z, hz⟩ := G.diskLeaf_nonempty d
      obtain ⟨i, hi⟩ := (hK.2 _).2 ⟨z, G.diskLeaf_subset_carrier d hz, rfl⟩
      obtain ⟨a, -⟩ := exists_inside (hi ▸ G.diskLeaf_subset_connectedComponentIn d hz)
      have h1 := (hY i).2.2.1
      exact (Fin.cast h1 a).elim0
    · obtain ⟨i, hi⟩ := (hK.2 _).2 ⟨z, hz, rfl⟩
      have h1 := (hY i).1
      refine ⟨inside G.node (K i) (Fin.cast h1.symm 0), ?_⟩
      rw [← hi]
      exact inside_subset _ _ _
  obtain ⟨ends, twist, χ, hχ⟩ := G.exists_atlas'
  let κ : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier := fun z p =>
    χ (endConstituent (ends.symm z)) (slotRot (endSlot (ends.symm z)) (stdTube p))
  have hκ : G.IsSurgeryTube (⋃ c, χ c '' chartDomain c) κ :=
    ⟨ends, twist, χ, hχ, rfl, fun x t w _ => by simp only [κ, Equiv.symm_apply_apply]⟩
  obtain ⟨V, hV, hVd⟩ := exists_isSurgeryTube_part hκ
  have h : ∀ q : Finset (Fin k), ∃ (R : Cobordism g f) (d : yGraphClass M₀),
      Quot.mk _ R = d.1.1 ∧ M.IsSurgeryAlong P (fun x : (Σ i : q,
        Fin (part G (K i) (hK.isComponentUnion i)).numEdges × Bool) =>
          κ (inside G.edge (K x.1) x.2.1, x.2.2)) R := fun q => by
    have hq : Pairwise fun i i' : q => Disjoint (V (K i)) (V (K i')) := fun i i' hii =>
      hVd _ _ (hK.isComponentUnion i) (hK.isComponentUnion i')
        (disjoint_left.2 fun z hz hz' => hii (Subtype.ext (hK.eq_of_mem hz hz')))
    obtain ⟨R, hR⟩ := M.exists_isSurgeryAlong P
      (isFramedTubes_sigma (G := fun i : q => part G (K i) (hK.isComponentUnion i))
        (fun i => (hV _ (hK.isComponentUnion i)).2) hq)
    obtain ⟨d, hd⟩ := exists_yGraphClass c hM
      (G := fun i : q => part G (K i) (hK.isComponentUnion i))
      (fun i => ⟨hY i, (hV _ (hK.isComponentUnion i)).2⟩) hq hR
    exact ⟨R, d, hd, hR⟩
  choose R W hR using h
  refine ⟨_, hA, Finset.univ.map ⟨K, hK.1⟩, _, κ, fun p => W (Finset.univ.filter fun i => K i ∈ p),
    fun T => ?_, hκ, fun p hp => ?_, rfl⟩
  · rw [← hK.2]
    simp
  · obtain ⟨q, -, rfl⟩ := Finset.subset_map_iff.1 hp
    have hq : (Finset.univ.filter fun i => K i ∈ q.map ⟨K, hK.1⟩) = q := by
      ext i
      simp
    exact ⟨R q, (hR q).1.trans (congrArg (fun r => (W r).1.1) hq).symm,
      (isSurgeryAlong_components_iff hK q).1 (hR q).2⟩

end FurtherTheorems.ClasperComponents

end
