import Canon.Other.Proofs.FiniteType.Clasper.AkEquivalence
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Charts
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.CompactRegion
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Union
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Squeeze
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SurgeredKnot
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DisjointSupport

/-!
# Inert components of a clasper

Two tame claspers with disjoint regular neighbourhoods form a tame clasper. If the second misses
the link, surgery on both gives what surgery on the first gives, while the A-degree drops to that
of the second when this is the smaller one. So a move of higher A-degree is one of lower A-degree
as soon as an inert clasper of that degree fits in.

## Main results

* `Canon.GraphClasper.IsTamingMap.union`
* `Canon.GraphClasper.aDegree_union`
* `Canon.GraphClasper.IsSurgeryResult.isAkMove_of_inert`
-/

noncomputable section

open Set Topology Filter Module
open scoped Manifold ContDiff

namespace Canon

namespace GraphClasper

open Clasper

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold J ∞ M] {o : ManifoldOrientation J M}

variable {G G' : GraphClasper o}

/-- The halves of edges of the first clasper are the same in a union. -/
theorem halfEdgeImage_union_left (h : Disjoint G.region G'.region) (i : Fin G.numEdges × Bool)
    (S : Set (EuclideanSpace ℝ (Fin 3))) :
    (G.union G' h).halfEdgeImage (finSumFinEquiv (.inl i.1), i.2) S = G.halfEdgeImage i S := by
  obtain ⟨⟨v, x⟩, rfl⟩ := G.endEquiv.surjective i
  have e : (G.union G' h).endEquiv.symm
      (finSumFinEquiv (.inl (G.endEquiv ⟨v, x⟩).1), (G.endEquiv ⟨v, x⟩).2) =
        ⟨finSumFinEquiv (.inl v), Fin.cast (by rw [← unionKind_left (G' := G') v]; rfl) x⟩ := by
    rw [Equiv.symm_apply_eq]
    exact (unionEnds_left (G' := G') v (Fin.cast (by rw [← unionKind_left (G' := G') v]) x)).symm
  unfold halfEdgeImage
  rw [e, Equiv.symm_apply_apply]
  simp only [union, Equiv.symm_apply_apply, Sum.elim_inl, turn_cast (unionKind_left (G' := G') v)]
  rfl

/-- The halves of edges of the second clasper are the same in a union. -/
theorem halfEdgeImage_union_right (h : Disjoint G.region G'.region) (i : Fin G'.numEdges × Bool)
    (S : Set (EuclideanSpace ℝ (Fin 3))) :
    (G.union G' h).halfEdgeImage (finSumFinEquiv (.inr i.1), i.2) S = G'.halfEdgeImage i S := by
  obtain ⟨⟨v, x⟩, rfl⟩ := G'.endEquiv.surjective i
  have e : (G.union G' h).endEquiv.symm
      (finSumFinEquiv (.inr (G'.endEquiv ⟨v, x⟩).1), (G'.endEquiv ⟨v, x⟩).2) =
        ⟨finSumFinEquiv (.inr v), Fin.cast (by rw [← unionKind_right (G := G) v]; rfl) x⟩ := by
    rw [Equiv.symm_apply_eq]
    exact (unionEnds_right (G := G) v (Fin.cast (by rw [← unionKind_right (G := G) v]) x)).symm
  unfold halfEdgeImage
  rw [e, Equiv.symm_apply_apply]
  simp only [union, Equiv.symm_apply_apply, Sum.elim_inr, turn_cast (unionKind_right (G := G) v)]
  rfl

/-- The neighbourhood of a union is the union of the neighbourhoods. -/
theorem region_union (h : Disjoint G.region G'.region) :
    (G.union G' h).region = G.region ∪ G'.region := by
  refine Subset.antisymm ?_ ?_
  · rintro x (hx | hx) <;> obtain ⟨v, hv⟩ := mem_iUnion.1 hx <;>
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective v
    · rcases s with w | w <;>
        simp only [union, unionKind_left, unionKind_right, Equiv.symm_apply_apply, Sum.elim_inl,
          Sum.elim_inr] at hv
      · exact .inl (.inl (mem_iUnion.2 ⟨w, hv⟩))
      · exact .inr (.inl (mem_iUnion.2 ⟨w, hv⟩))
    · rcases s with e | e <;>
        simp only [union, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] at hv
      · exact .inl (.inr (mem_iUnion.2 ⟨e, hv⟩))
      · exact .inr (.inr (mem_iUnion.2 ⟨e, hv⟩))
  · rintro x ((hx | hx) | (hx | hx)) <;> obtain ⟨v, hv⟩ := mem_iUnion.1 hx
    · refine .inl (mem_iUnion.2 ⟨finSumFinEquiv (.inl v), ?_⟩)
      simpa only [union, unionKind_left, Equiv.symm_apply_apply, Sum.elim_inl] using hv
    · refine .inr (mem_iUnion.2 ⟨finSumFinEquiv (.inl v), ?_⟩)
      simpa only [union, Equiv.symm_apply_apply, Sum.elim_inl] using hv
    · refine .inl (mem_iUnion.2 ⟨finSumFinEquiv (.inr v), ?_⟩)
      simpa only [union, unionKind_right, Equiv.symm_apply_apply, Sum.elim_inr] using hv
    · refine .inr (mem_iUnion.2 ⟨finSumFinEquiv (.inr v), ?_⟩)
      simpa only [union, Equiv.symm_apply_apply, Sum.elim_inr] using hv

/-- Adjacent constituents of the first clasper are adjacent in a union. -/
theorem adjacent_union_left (h : Disjoint G.region G'.region) {a b : Fin G.numConstituents}
    (hab : G.Adjacent a b) :
    (G.union G' h).Adjacent (finSumFinEquiv (.inl a)) (finSumFinEquiv (.inl b)) := by
  obtain ⟨i, j, e⟩ := hab
  let j' : Fin (G.unionKind G' (finSumFinEquiv (.inl b))).numEnds :=
    Fin.cast (by rw [unionKind_left]) j
  let i' : Fin (G.unionKind G' (finSumFinEquiv (.inl a))).numEnds :=
    Fin.cast (by rw [unionKind_left]) i
  exact ⟨i', j', (congrArg Prod.fst (unionEnds_left (G' := G') a i')).trans
    ((congrArg (fun e => finSumFinEquiv (Sum.inl e)) e).trans
      (congrArg Prod.fst (unionEnds_left (G' := G') b j')).symm)⟩

/-- Adjacent constituents of the second clasper are adjacent in a union. -/
theorem adjacent_union_right (h : Disjoint G.region G'.region) {a b : Fin G'.numConstituents}
    (hab : G'.Adjacent a b) :
    (G.union G' h).Adjacent (finSumFinEquiv (.inr a)) (finSumFinEquiv (.inr b)) := by
  obtain ⟨i, j, e⟩ := hab
  let j' : Fin (G.unionKind G' (finSumFinEquiv (.inr b))).numEnds :=
    Fin.cast (by rw [unionKind_right]) j
  let i' : Fin (G.unionKind G' (finSumFinEquiv (.inr a))).numEnds :=
    Fin.cast (by rw [unionKind_right]) i
  exact ⟨i', j', (congrArg Prod.fst (unionEnds_right (G := G) a i')).trans
    ((congrArg (fun e => finSumFinEquiv (Sum.inr e)) e).trans
      (congrArg Prod.fst (unionEnds_right (G := G) b j')).symm)⟩

variable [T2Space M]

/-- The taming maps of two claspers with disjoint neighbourhoods tame their union. -/
theorem IsTamingMap.union {ψ φ : M → M} (hψ : G.IsTamingMap ψ) (hφ : G'.IsTamingMap φ)
    (h : Disjoint G.region G'.region) : (G.union G' h).IsTamingMap (φ ∘ ψ) := by
  obtain ⟨τ, σ, hτ, g, hfix⟩ := hψ
  obtain ⟨τ', σ', hτ', g', hfix'⟩ := hφ
  let e : Fin (G.numEdges + G'.numEdges) × Bool ≃
      (Fin G.numEdges × Bool) ⊕ (Fin G'.numEdges × Bool) :=
    (finSumFinEquiv.symm.prodCongr (Equiv.refl Bool)).trans (Equiv.sumProdDistrib _ _ _)
  have key := g.combine_of_disjoint g' G.isCompact_region.isClosed G'.isCompact_region.isClosed h
    (fun i => (hτ.2 i).1.trans interior_subset) (fun i => (hτ'.2 i).1.trans interior_subset)
    hfix hfix' e
  refine ⟨_, _, ⟨key.link, fun i => ?_⟩, key, fun x hx => ?_⟩
  · obtain ⟨s, rfl⟩ := e.symm.surjective i
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    rcases s with a | a
    · refine ⟨(hτ.2 a).1.trans (interior_mono ?_), ?_⟩
      · rw [region_union]; exact subset_union_left
      · show coreCircle (τ a) = (G.union G' h).halfEdgeImage (finSumFinEquiv (.inl a.1),
            a.2) hairpin ∧
          ∀ z, ∀ t ∈ Icc (-1 : ℝ) 1, τ a (z, (t : ℂ)) ∈
            (G.union G' h).halfEdgeImage (finSumFinEquiv (.inl a.1), a.2) framingPlane
        rw [halfEdgeImage_union_left, halfEdgeImage_union_left]
        exact (hτ.2 a).2
    · refine ⟨(hτ'.2 a).1.trans (interior_mono ?_), ?_⟩
      · rw [region_union]; exact subset_union_right
      · show coreCircle (τ' a) = (G.union G' h).halfEdgeImage (finSumFinEquiv (.inr a.1),
            a.2) hairpin ∧
          ∀ z, ∀ t ∈ Icc (-1 : ℝ) 1, τ' a (z, (t : ℂ)) ∈
            (G.union G' h).halfEdgeImage (finSumFinEquiv (.inr a.1), a.2) framingPlane
        rw [halfEdgeImage_union_right, halfEdgeImage_union_right]
        exact (hτ'.2 a).2
  · rw [region_union, mem_union, not_or] at hx
    rw [Function.comp_apply, hfix x hx.1, hfix' x hx.2]

omit [T2Space M] in
/-- Each component of a union is one of the two claspers', with as many nodes and disk-leaves. -/
theorem aDegree_union (h : Disjoint G.region G'.region) {k : ℕ} (hk : G'.aDegree = k)
    (hle : k ≤ G.aDegree) (hne : 0 < G'.numConstituents) : (G.union G' h).aDegree = k := by
  classical
  have hl : ∀ v, Nat.card {w // (G.union G' h).InSameComponent (finSumFinEquiv (.inl v)) w ∧
      (G.union G' h).kind w ≠ .leaf} = Nat.card {w // G.InSameComponent v w ∧
          G.kind w ≠ .leaf} := by
    intro v
    refine (Nat.card_congr (Equiv.ofBijective
      (fun w : {w // G.InSameComponent v w ∧ G.kind w ≠ .leaf} =>
        (⟨finSumFinEquiv (.inl w.1), ?_, ?_⟩ : {w // (G.union G' h).InSameComponent
          (finSumFinEquiv (.inl v)) w ∧ (G.union G' h).kind w ≠ .leaf})) ⟨?_, ?_⟩)).symm
    · exact w.2.1.lift (fun u => finSumFinEquiv (.inl u)) fun _ _ => adjacent_union_left h
    · rw [show (G.union G' h).kind (finSumFinEquiv (.inl w.1)) = G.kind w.1 from unionKind_left _]
      exact w.2.2
    · intro a b e
      exact Subtype.ext (Sum.inl_injective (finSumFinEquiv.injective (congrArg Subtype.val e)))
    · rintro ⟨w, hw, hwk⟩
      obtain ⟨w', rfl⟩ := exists_of_inSameComponent_union h hw
      refine ⟨⟨w', ?_, ?_⟩, rfl⟩
      · suffices ∀ u, (G.union G' h).InSameComponent (finSumFinEquiv (.inl v)) u →
            ∀ u', u = finSumFinEquiv (.inl u') → G.InSameComponent v u' from this _ hw _ rfl
        intro u hu
        induction hu with
        | refl =>
          intro u' e
          obtain rfl := Sum.inl_injective (finSumFinEquiv.injective e)
          exact .refl
        | @tail b c hb hbc ih =>
          intro c' e
          subst e
          obtain ⟨b', rfl⟩ := exists_of_inSameComponent_union h hb
          obtain ⟨i, j, e⟩ := hbc
          replace e := (congrArg Prod.fst (unionEnds_left (G' := G') b' i)).symm.trans
            (e.trans (congrArg Prod.fst (unionEnds_left (G' := G') c' j)))
          exact (ih b' rfl).tail ⟨_, _, Sum.inl_injective (finSumFinEquiv.injective e)⟩
      · rwa [show (G.union G' h).kind (finSumFinEquiv (.inl w')) = G.kind w' from unionKind_left _]
          at hwk
  have hr : ∀ v, Nat.card {w // (G.union G' h).InSameComponent (finSumFinEquiv (.inr v)) w ∧
      (G.union G' h).kind w ≠ .leaf} =
        Nat.card {w // G'.InSameComponent v w ∧ G'.kind w ≠ .leaf} := by
    intro v
    refine (Nat.card_congr (Equiv.ofBijective
      (fun w : {w // G'.InSameComponent v w ∧ G'.kind w ≠ .leaf} =>
        (⟨finSumFinEquiv (.inr w.1), ?_, ?_⟩ : {w // (G.union G' h).InSameComponent
          (finSumFinEquiv (.inr v)) w ∧ (G.union G' h).kind w ≠ .leaf})) ⟨?_, ?_⟩)).symm
    · exact w.2.1.lift (fun u => finSumFinEquiv (.inr u)) fun _ _ => adjacent_union_right h
    · rw [show (G.union G' h).kind (finSumFinEquiv (.inr w.1)) = G'.kind w.1 from
        unionKind_right _]
      exact w.2.2
    · intro a b e
      exact Subtype.ext (Sum.inr_injective (finSumFinEquiv.injective (congrArg Subtype.val e)))
    · rintro ⟨w, hw, hwk⟩
      obtain ⟨w', rfl⟩ := exists_of_inSameComponent_union_right h hw
      refine ⟨⟨w', ?_, ?_⟩, rfl⟩
      · suffices ∀ u, (G.union G' h).InSameComponent (finSumFinEquiv (.inr v)) u →
            ∀ u', u = finSumFinEquiv (.inr u') → G'.InSameComponent v u' from this _ hw _ rfl
        intro u hu
        induction hu with
        | refl =>
          intro u' e
          obtain rfl := Sum.inr_injective (finSumFinEquiv.injective e)
          exact .refl
        | @tail b c hb hbc ih =>
          intro c' e
          subst e
          obtain ⟨b', rfl⟩ := exists_of_inSameComponent_union_right h hb
          obtain ⟨i, j, e⟩ := hbc
          replace e := (congrArg Prod.fst (unionEnds_right (G := G) b' i)).symm.trans
            (e.trans (congrArg Prod.fst (unionEnds_right (G := G) c' j)))
          exact (ih b' rfl).tail ⟨_, _, Sum.inr_injective (finSumFinEquiv.injective e)⟩
      · rwa [show (G.union G' h).kind (finSumFinEquiv (.inr w')) = G'.kind w' from
          unionKind_right _] at hwk
  have : Nonempty (Fin G'.numConstituents) := ⟨⟨0, hne⟩⟩
  have : Nonempty (Fin (G.union G' h).numConstituents) :=
    ⟨finSumFinEquiv (.inr ⟨0, hne⟩)⟩
  obtain ⟨v₀, hv₀⟩ := ciInf_mem fun v =>
    Nat.card {w // G'.InSameComponent v w ∧ G'.kind w ≠ .leaf}
  refine le_antisymm ?_ (le_ciInf fun v => ?_)
  · refine (ciInf_le ⟨0, fun _ _ => Nat.zero_le _⟩ (finSumFinEquiv (.inr v₀))).trans_eq ?_
    rw [hr]
    exact hv₀.trans hk
  · obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective v
    · rw [hl]
      exact hle.trans (ciInf_le ⟨0, fun _ _ => Nat.zero_le _⟩ a)
    · rw [hr, ← hk]
      exact ciInf_le ⟨0, fun _ _ => Nat.zero_le _⟩ b

omit [T2Space M] in
/-- A union of admissible claspers is admissible. -/
theorem isAdmissible_union (h : Disjoint G.region G'.region) (hG : G.IsAdmissible)
    (hG' : G'.IsAdmissible) : (G.union G' h).IsAdmissible := by
  intro v
  obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective v
  · obtain ⟨w, hw, hk⟩ := hG a
    exact ⟨finSumFinEquiv (.inl w),
      hw.lift (fun u => finSumFinEquiv (.inl u)) fun _ _ => adjacent_union_left h,
      (unionKind_left w).trans hk⟩
  · obtain ⟨w, hw, hk⟩ := hG' b
    exact ⟨finSumFinEquiv (.inr w),
      hw.lift (fun u => finSumFinEquiv (.inr u)) fun _ _ => adjacent_union_right h,
      (unionKind_right w).trans hk⟩

variable {c a : ℕ} {L L' : ProperLink J M c a} {ψ : M → M} {k : ℕ}

/-- Surgery of A-degree at least `k` is an `A_k`-move when a tame admissible clasper of A-degree
`k` fits in beside the clasper and the link. -/
theorem IsSurgeryResult.isAkMove_of_inert (hG : G.IsAdmissible) (hr : G.IsSurgeryResult L L')
    (hk : k ≤ G.aDegree) (hG' : G'.IsAdmissible) (hk' : G'.aDegree = k)
    (hne : 0 < G'.numConstituents) (hψ : G'.IsTamingMap ψ) (h : Disjoint G.region G'.region)
    (hL : Disjoint G'.region L.image) : L.IsAkMove o k L' := by
  obtain ⟨hfor, φ, hφ, L'', hc, ha, hiso⟩ := hr
  have hfix : ∀ x ∈ L.image, ψ (φ x) = φ x := fun x hx => by
    obtain ⟨τ, σ, hτ, g, hfx⟩ := hφ
    obtain ⟨_, -, -, -, hfy⟩ := hψ
    refine hfy _ fun hm => ?_
    by_cases hxr : x ∈ G.region
    · have hx' : ∀ y ∈ G'.region, φ y = y := fun y hy => hfx y (disjoint_right.1 h hy)
      by_cases hxU : x ∈ (⋃ i, coreCircle (τ i))ᶜ
      · have hcore : φ x ∈ (⋃ i, coreCircle (τ i))ᶜ := fun hmem => by
          obtain ⟨i, z, hz⟩ := mem_iUnion.1 hmem
          exact disjoint_right.1 h hm (hz ▸ (hτ.2 i).1.trans interior_subset (mem_range_self _))
        exact disjoint_left.1 h hxr (g.injOn hcore hxU (hx' _ hm) ▸ hm)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 (not_not.1 hxU)
        rw [(hτ.2 i).2.1] at hi
        exact (notMem_halfEdgeImage_hairpin hfor i hi) hx
    · rw [hfx x hxr] at hm
      exact disjoint_left.1 hL hm hx
  refine ⟨G.union G' h, isAdmissible_union h hG hG', aDegree_union h hk' hk hne, ?_, _,
    hφ.union hψ h, L'', fun i t => ?_, fun i t ht => ?_, hiso⟩
  · refine ⟨fun e => ?_, fun v => ?_⟩
    · obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective e <;>
        simp only [union, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
      · exact hfor.1 a
      · exact hL.mono_left fun x hx => .inr (mem_iUnion.2 ⟨b, hx⟩)
    · obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective v
      · rw [show (G.union G' h).kind (finSumFinEquiv (.inl a)) = G.kind a from unionKind_left a]
        simp only [DiskLeafMeets, union, Equiv.symm_apply_apply, Sum.elim_inl]
        exact hfor.2 a
      · rw [show (G.union G' h).kind (finSumFinEquiv (.inr b)) = G'.kind b from unionKind_right b]
        have hb : Disjoint (G'.constituentChart b '' (G'.kind b).region) L.image :=
          hL.mono_left fun x hx => .inl (mem_iUnion.2 ⟨b, hx⟩)
        simp only [DiskLeafMeets, union, Equiv.symm_apply_apply, Sum.elim_inr]
        refine ⟨fun hk'' => ⟨∅, by simp, fun p hp => ?_⟩, fun _ => hb⟩
        simp only [Finset.notMem_empty, iff_false]
        exact fun hm => disjoint_left.1 hb ⟨p, by rw [hk'']; exact hp, rfl⟩ hm
  · rw [hc]
    exact (hfix _ (.inl (mem_iUnion.2 ⟨i, mem_range_self t⟩))).symm
  · rw [ha i t ht]
    exact (hfix _ (.inr (mem_iUnion.2 ⟨i, t, ht, rfl⟩))).symm

end GraphClasper

end Canon
