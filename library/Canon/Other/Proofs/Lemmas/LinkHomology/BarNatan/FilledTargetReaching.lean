import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.HorizontalGluing
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Relabel
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.TargetReaching
import Canon.Other.Proofs.LinkHomology.BarNatan.ArcDiagramCobordism

/-!
# Filled cobordisms that reach their targets

An arc diagram filled with cobordisms that reach their targets gives one that reaches its target,
whatever the arcs, and so does renaming.

## Main results

* `ArcCode.reachesTarget_fillCobordism`, `ArcCode.flip_fillCobordism`,
  `ArcCode.reachesEnd_fillCobordism`;
* `Cobordism.reachesEnd_relabel`.
-/

namespace Canon

open Sum BarNatan BarNatan.ComponentData

namespace ArcCode

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : ArcCode k l) {S T : ∀ i, Smoothing (k i)}

/-- If the cobordisms in the holes reach their targets, so does the filled one. -/
theorem reachesTarget_fillCobordism {f : ∀ i, Cobordism (S i) (T i)}
    (hf : ∀ i, (f i).ReachesTarget) : (D.fillCobordism f).ReachesTarget := by
  classical
  intro q hq
  rw [fillCobordism_components] at hq
  obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hq
  suffices ∃ a, inl (inr a) ∈ Q.boundary from this.imp fun _ h => (mem_comap_boundary _).2 h
  -- a component over a marked point reaches the target along the path or loop of the target there
  have hpoint : ∀ x, D.pointLabel S T x ∈ Q.boundary → ∃ a, inl (inr a) ∈ Q.boundary := by
    intro x hx
    rw [← D.mem_componentPoints] at hx
    by_cases ho : ∃ o, inr o ∈ orbitSet [holePartner T, D.arc] x
    · obtain ⟨o, ho⟩ := ho
      exact ⟨inr o, D.mem_componentPoints.1
        (D.orbitSet_subset_componentPoints hQ (.inr rfl) hx ho)⟩
    · obtain ⟨C, hC⟩ := exists_loopPoints_eq (not_exists.1 ho)
      have hxC : x ∈ D.loopPoints T C := hC ▸ mem_orbitSet.2 (.refl _)
      refine ⟨inl (inr (inl C)), ?_⟩
      have hp : (⟨insert (inl (inr (inl (inr (inl C)))))
          ((D.loopPoints T C).image (D.pointLabel S T)), 0, 0⟩ :
          ComponentData (D.FillLabel S T)) ∈ D.gluingPieces f :=
        Multiset.mem_add.2 (.inr (D.mem_joiningPieces.2 (.inr (.inr (.inr ⟨C, rfl⟩)))))
      exact mem_boundary_of_share hQ hp (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hxC))
        (Finset.mem_insert_self _ _) (D.mem_componentPoints.1 hx)
  have hne : ∀ p ∈ D.holePieces S T (fun i => (f i).components) + D.joiningPieces S T,
      p.boundary.Nonempty := fun p hp => by
    rcases Multiset.mem_add.1 hp with hp | hp
    · obtain ⟨i, -, hp⟩ := Multiset.mem_bind.1 hp
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hp
      exact (hf i r hr).elim fun a ha => ⟨_, Finset.mem_image_of_mem _ ha⟩
    · rcases D.mem_joiningPieces.1 hp with ⟨x, rfl⟩ | ⟨c, rfl⟩ | ⟨C, rfl⟩ | ⟨C, rfl⟩
      · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)⟩
      all_goals exact Finset.insert_nonempty _ _
  obtain ⟨z, hz⟩ := nonempty_of_mem_amalgamate hne hQ
  obtain ⟨p, hp, hzp⟩ := exists_mem_amalgamate_iff.1 ⟨Q, hQ, hz⟩
  rcases Multiset.mem_add.1 hp with hp' | hp'
  · obtain ⟨i, -, hp'⟩ := Multiset.mem_bind.1 hp'
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hp'
    obtain ⟨a, ha⟩ := hf i r hr
    have haQ := mem_boundary_of_share hQ hp hzp
      (Finset.mem_image_of_mem (D.holeLabel S T i) ha) hz
    rcases a with c | x
    exacts [⟨inl (inl ⟨i, c⟩), haQ⟩, hpoint (inl ⟨i, x⟩) haQ]
  · rcases D.mem_joiningPieces.1 hp' with ⟨x, rfl⟩ | ⟨c, rfl⟩ | ⟨C, rfl⟩ | ⟨C, rfl⟩
    · exact hpoint x (mem_boundary_of_share hQ hp hzp
        (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)) hz)
    · exact ⟨inl (inr (inr c)), mem_boundary_of_share hQ hp hzp
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hz⟩
    · obtain ⟨x, hx⟩ := D.loopPoints_nonempty C
      exact hpoint x (mem_boundary_of_share hQ hp hzp
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)) hz)
    · exact ⟨inl (inr (inl C)), mem_boundary_of_share hQ hp hzp (Finset.mem_insert_self _ _) hz⟩

/-- Turning upside down commutes with filling. -/
theorem flip_fillCobordism (f : ∀ i, Cobordism (S i) (T i)) :
    (D.fillCobordism f).flip = D.fillCobordism fun i => (f i).flip := by
  let σ : D.FillLabel S T → D.FillLabel T S := Sum.map flipAtom id
  have hσ : Function.Injective σ := flipAtom_injective.sumMap Function.injective_id
  have hpoint : σ ∘ D.pointLabel S T = D.pointLabel T S := by
    funext x; rcases x with x | o <;> rfl
  have hhole : ∀ i, σ ∘ D.holeLabel S T i = D.holeLabel T S i ∘ flipAtom := fun i => by
    funext x; rcases x with x | x | x <;> rfl
  refine Cobordism.ext ?_
  rw [Cobordism.flip_components, fillCobordism_components, fillCobordism_components, fillComponents,
    fillComponents, Multiset.map_map]
  have e : (D.holePieces S T (fun i => (f i).components) + D.joiningPieces S T).map
      (ComponentData.map σ) =
      D.holePieces T S (fun i => (f i).flip.components) + D.joiningPieces T S := by
    rw [Multiset.map_add]
    congr 1
    · simp only [holePieces, Multiset.map_bind, Multiset.map_map, Cobordism.flip_components]
      refine Multiset.bind_congr fun i _ => Multiset.map_congr rfl fun p _ => ?_
      simp only [Function.comp_apply, ComponentData.map_map, hhole]
    · simp only [joiningPieces, Multiset.map_add, Multiset.map_map]
      conv_lhs => rw [add_assoc,
        add_comm (Multiset.map _ (Finset.univ : Finset (D.HoleLoop S)).val), ← add_assoc]
      congr 1
      · congr 1
        · congr 1
          · refine Multiset.map_congr rfl fun p _ => ComponentData.ext ?_ rfl rfl
            simp only [Function.comp_apply, map_boundary, Finset.image_image, hpoint]
          · refine Multiset.map_congr rfl fun p _ => ComponentData.ext ?_ rfl rfl
            simp only [Function.comp_apply, map_boundary, Finset.image_insert,
              Finset.image_singleton]
            exact Finset.pair_comm _ _
        · refine Multiset.map_congr rfl fun C _ => ComponentData.ext ?_ rfl rfl
          simp only [Function.comp_apply, map_boundary, Finset.image_insert, Finset.image_image,
            hpoint]
          rfl
      · refine Multiset.map_congr rfl fun C _ => ComponentData.ext ?_ rfl rfl
        simp only [Function.comp_apply, map_boundary, Finset.image_insert, Finset.image_image,
          hpoint]
        rfl
  rw [← e, amalgamate_map hσ, Multiset.map_map]
  refine Multiset.map_congr rfl fun p _ => ?_
  simp only [Function.comp_apply]
  refine map_comap_of_pullback inl (g := flipAtom) (h := σ) (f' := inl) (fun _ => rfl)
    (fun c b h => ?_) p
  rcases c with c | c
  · exact ⟨c, rfl, inl_injective h⟩
  · cases h

/-- If the cobordisms in the holes reach one end, so does the filled one. -/
theorem reachesEnd_fillCobordism {b : Bool} {f : ∀ i, Cobordism (S i) (T i)}
    (hf : ∀ i, (f i).ReachesEnd b) : (D.fillCobordism f).ReachesEnd b := by
  cases b
  · show (D.fillCobordism f).flip.ReachesTarget
    rw [flip_fillCobordism]
    exact D.reachesTarget_fillCobordism hf
  · exact D.reachesTarget_fillCobordism hf

end ArcCode

namespace BarNatan.Cobordism

variable {n : ℕ} {S T : Smoothing n}

/-- Renaming cylinders reach their target. -/
theorem reachesTarget_relabel (θ : S.Circle ≃ T.Circle) (hm : T.matching = S.matching) :
    (relabel θ hm).ReachesTarget := by
  intro p hp
  rw [relabel_components] at hp
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
  rcases Multiset.mem_add.1 hq with hq | hq <;> obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hq
  · exact ⟨inl (θ c), by simp [cylinder, atomMap]⟩
  · exact ⟨inr c, by simp [curtain, atomMap]⟩

/-- Renaming cylinders reach both ends. -/
theorem reachesEnd_relabel (θ : S.Circle ≃ T.Circle) (hm : T.matching = S.matching) (b : Bool) :
    (relabel θ hm).ReachesEnd b := by
  cases b
  · intro p hp
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hr
    rcases Multiset.mem_add.1 hq with hq | hq <;> obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hq
    · exact ⟨inl c, by simp [cylinder, atomMap, flipAtom]⟩
    · exact ⟨inr c, by simp [curtain, atomMap, flipAtom]⟩
  · exact reachesTarget_relabel θ hm

end BarNatan.Cobordism

end Canon
