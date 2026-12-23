/-
Composites of realised maps and the shift of representatives.
-/
import Canon.Lemmas.Surface.FatGraph.BlowUpComp
import Canon.Lemmas.Surface.FatGraph.Realised

/-!
# Composites of realised maps

The map of blown up spaces of a composite is homotopic to the composite of those of its parts, so
the realised maps are closed under composition and contain the identities, and representatives
may be shifted along them.

* `Surface.FatGraph.FatMap.IsBlowUpSpaceMap.homotopic_comp`: blow-ups of composites.
* `Surface.FatGraph.FatMap.isRealised_id`, `Surface.FatGraph.FatMap.IsRealised.comp_map`: the
  identity and composites are realised.
* `Surface.FatGraph.Represents.shift_comp`: shifting a representative along a realised map.
-/

noncomputable section

open scoped Manifold

namespace Surface

namespace FatGraph

variable {G H K : FatGraph}

/-- The identity is the map of spaces of the identity of a graph. -/
theorem WalkMap.isSpaceMap_id (G : FatGraph) :
    (WalkMap.id G).IsSpaceMap (ContinuousMap.id G.Space) := by
  intro d t
  simp only [ContinuousMap.id_apply, spaceFun, pathPoint, WalkMap.id_word, List.cons_ne_self,
    if_false, List.length_singleton, Nat.sub_self, Nat.min_zero, List.getD_cons_zero,
    CharP.cast_eq_zero, sub_zero, Nat.cast_one, one_mul, Set.projIcc_val]

namespace FatMap

/-- **The map of blown up spaces of a composite is homotopic to the composite of those of its
parts.** -/
theorem IsBlowUpSpaceMap.homotopic_comp {g : FatMap H K} {f : FatMap G H}
    {P : C(G.blowUp.Space, H.blowUp.Space)} {Q : C(H.blowUp.Space, K.blowUp.Space)}
    {M : C(G.blowUp.Space, K.blowUp.Space)} (hP : f.IsBlowUpSpaceMap P)
    (hQ : g.IsBlowUpSpaceMap Q) (hM : (g.comp f).IsBlowUpSpaceMap M) :
    M.Homotopic (Q.comp P) := by
  obtain ⟨fb, hfw, hfb, hP⟩ := hP
  obtain ⟨gb, hgw, hgb, hQ⟩ := hQ
  obtain ⟨pb, hpw, hpb, hM⟩ := hM
  obtain ⟨N, hN⟩ := (gb.comp fb).exists_isSpaceMap
  exact ((blowUp_comp g f hpw hpb hgw hgb hfw hfb).isSpaceMap hM hN).trans
    (WalkMap.homotopic_comp (g := fb) (g' := gb) (w := gb.comp fb)
      (fun _ => SameVertex.refl _ _) (fun _ => Relation.EqvGen.refl _) hP hQ hN)

/-- The identity is realised. -/
theorem isRealised_id (G : FatGraph) : (FatMap.id G).IsRealised := by
  obtain ⟨pb, hw, hb⟩ := (FatMap.id G).exists_blowUpMap
  obtain ⟨F, hF⟩ := pb.exists_isSpaceMap
  exact (isRealised_iff _).2 ⟨_, pb, hw, hb, WalkMap.isInducedBy_refl hF
    ((blowUp_id hw hb).isSpaceMap hF (WalkMap.isSpaceMap_id _))⟩

/-- Composites of realised maps are realised. -/
theorem IsRealised.comp_map {q : FatMap H K} {p : FatMap G H} (hq : q.IsRealised)
    (hp : p.IsRealised) : (q.comp p).IsRealised :=
  hp.comp hq fun _ _ _ hP hQ hM => hP.homotopic_comp hQ hM

end FatMap

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] {o : Manifold.Orientation (𝓡 2) S} {f : HomeoMod o (∅ : Set S)}

/-- **Shifting a representative.** If `h` after the realised map `p` represents a class, so does
`p` after `h`. -/
theorem Represents.shift_comp {p : FatMap G H} {h : FatMap H G}
    (hr : Represents (h.comp p) f) (hp : p.IsRealised) : Represents (p.comp h) f :=
  hr.shift hp (fun _ _ _ hP hQ hM => hP.homotopic_comp hQ hM)
    fun _ _ _ hP hQ hM => hQ.homotopic_comp hP hM

end FatGraph

end Surface

end
