/-
The collapse of a gluing without its vertices onto the dual spine.
-/
import Canon.Lemmas.Topology.SpineModels.ToggleCollapse
import Canon.Lemmas.Topology.TetrahedralGluing.ChainClasses
import Canon.Lemmas.Topology.TetrahedralGluing.DualSpine

/-!
# The collapse onto the dual spine

In the second barycentric subdivision of a gluing the faces without an original vertex collapse onto
the dual spine: the vertices are chains of cells, and the first chain with an original vertex that a
face contains is paired with what is left of it without this vertex.

## Main results

* `TetrahedralGluing.polyhedronCollapses_dualSpineComplex`: the collapse.
-/

open Equiv Geometry.SimplicialComplex

namespace TetrahedralGluing

variable {σ : Type} (K : TetrahedralGluing σ)

/-- The vertices of a tetrahedron are those at its corners. -/
theorem mem_facet {τ : Type} {H : TetrahedralGluing τ} {t : τ} {v : H.Vertices} :
    v ∈ H.facet t ↔ ∃ i, H.cornerVertex (t, i) = v := by
  simp [facet]

/-- An exchange of two consecutive labels keeps the vertices at the other corners. -/
theorem cornerVertex_swap (x : σ × Perm (Fin 4)) (ρ : Perm (Fin 4)) {a j : Fin 4} (ha : a ≠ 3)
    (hj : a ≠ j) : (secondSubdivision K).cornerVertex ((x, ρ * swap a (a + 1)), j) =
      (secondSubdivision K).cornerVertex ((x, ρ), j) := by
  have := (secondSubdivision K).endPair_map (t := (x, ρ)) hj hj
  exact Subtype.ext (by simpa [cornerVertex, cornerClass, subdivision, flagStep, ha] using this)

/-- The dimensions of the cells of the chain that is a vertex of the second subdivision. -/
theorem exists_chainLabels : ∃ D : (secondSubdivision K).Vertices → Finset (Fin 4), ∀ x ρ j,
    D ((secondSubdivision K).cornerVertex ((x, ρ), j)) = cellLabels ρ j := by
  choose c hc using fun v : (secondSubdivision K).Vertices => exists_cornerClass v.2
  exact ⟨fun v => cellLabels (c v).1.2 (c v).2, fun x ρ j =>
    have h := K.sameChain_of_cornerClass (hc ((secondSubdivision K).cornerVertex ((x, ρ), j)))
    h.2.1.trans (by rw [h.1])⟩

/-- A chain without its original vertex. -/
theorem exists_dropVertex : ∃ d : (secondSubdivision K).Vertices → (secondSubdivision K).Vertices,
    ∀ x ρ j, ρ j = 0 → j ≠ 0 → d ((secondSubdivision K).cornerVertex ((x, ρ), j)) =
      (secondSubdivision K).cornerVertex ((x, ρ), j - 1) := by
  have hj : ∀ j : Fin 4, j ≠ 0 → j - 1 ≠ 3 := by decide
  have hc : ∀ (ρ : Perm (Fin 4)) (j : Fin 4), ρ j = 0 → j ≠ 0 →
      cellLabels ρ (j - 1) = (cellLabels ρ j).erase 0 := by decide +kernel
  have h (v : (secondSubdivision K).Vertices) : ∃ w, ∀ x ρ j, ρ j = 0 → j ≠ 0 →
      (secondSubdivision K).cornerVertex ((x, ρ), j) = v →
        w = (secondSubdivision K).cornerVertex ((x, ρ), j - 1) := by
    by_cases h : ∃ x ρ j, ρ j = 0 ∧ j ≠ 0 ∧ (secondSubdivision K).cornerVertex ((x, ρ), j) = v
    · obtain ⟨x, ρ, j, h₁, h₂, rfl⟩ := h
      refine ⟨(secondSubdivision K).cornerVertex ((x, ρ), j - 1), fun y ρ' j' h₁' h₂' e => ?_⟩
      obtain ⟨rfl, h₃, h₄⟩ := K.sameChain_of_cornerClass (congrArg Subtype.val e.symm)
      exact Subtype.ext ((K.cornerClass_secondSubdivision_iff (hj j h₂)).2 ⟨rfl,
        by rw [hc ρ j h₁ h₂, hc ρ' j h₁' h₂, h₃], h₄.mono (by
          rw [hc ρ j h₁ h₂]
          exact Finset.erase_subset _ _)⟩)
    · exact ⟨v, fun x ρ j h₁ h₂ e => (h ⟨x, ρ, j, h₁, h₂, e⟩).elim⟩
  choose d hd using h
  exact ⟨d, fun x ρ j h₁ h₂ => hd _ x ρ j h₁ h₂ rfl⟩

/-- A face with an original vertex in one of its chains lies in a tetrahedron in which the first
such chain ends with this vertex. -/
theorem exists_facet_mem {s : Finset (secondSubdivision K).Vertices} {x : σ × Perm (Fin 4)}
    {ρ : Perm (Fin 4)} (hs : s ⊆ (secondSubdivision K).facet (x, ρ))
    (h : ∃ j, ρ.symm 0 ≤ j ∧ (secondSubdivision K).cornerVertex ((x, ρ), j) ∈ s) :
    ∃ ρ' : Perm (Fin 4), s ⊆ (secondSubdivision K).facet (x, ρ') ∧
      (secondSubdivision K).cornerVertex ((x, ρ'), ρ'.symm 0) ∈ s := by
  induction n : 3 - (ρ.symm 0).val generalizing ρ with
  | zero =>
    obtain ⟨j, hj, hjs⟩ := h
    obtain rfl : ρ.symm 0 = j := by omega
    exact ⟨ρ, hs, hjs⟩
  | succ n ih =>
    by_cases h₀ : (secondSubdivision K).cornerVertex ((x, ρ), ρ.symm 0) ∈ s
    · exact ⟨ρ, hs, h₀⟩
    · obtain ⟨a, ha⟩ : ∃ a, ρ.symm 0 = a := ⟨_, rfl⟩
      rw [ha] at h h₀ n
      have ha₃ : a ≠ 3 := by rintro rfl; simp at n
      have hlt : ∀ a j : Fin 4, a ≠ 3 → a ≤ j → a ≠ j → a + 1 ≤ j := by decide
      have hval : ∀ a : Fin 4, a ≠ 3 → (a + 1).val = a.val + 1 := by decide
      have hρ : (ρ * swap a (a + 1)).symm 0 = a + 1 := by
        rw [Equiv.symm_apply_eq, Perm.mul_apply, swap_apply_right, ← ha, Equiv.apply_symm_apply]
      have hne {j} (hj : (secondSubdivision K).cornerVertex ((x, ρ), j) ∈ s) : a ≠ j := by
        rintro rfl
        exact h₀ hj
      refine ih (ρ := ρ * swap a (a + 1)) (fun v hv => ?_) ?_ ?_
      · obtain ⟨j, rfl⟩ := mem_facet.1 (hs hv)
        exact mem_facet.2 ⟨j, K.cornerVertex_swap x ρ ha₃ (hne hv)⟩
      · obtain ⟨j, hj, hjs⟩ := h
        exact ⟨j, hρ.le.trans (hlt a j ha₃ hj (hne hjs)),
          (K.cornerVertex_swap x ρ ha₃ (hne hjs)).symm ▸ hjs⟩
      · rw [hρ, hval a ha₃]
        omega

variable [Fintype (secondSubdivision K).Vertices] [DecidableEq (secondSubdivision K).Vertices]

/-- **The collapse onto the dual spine**: what is left of a gluing without the open stars of its
vertices collapses onto the dual spine. -/
theorem polyhedronCollapses_dualSpineComplex :
    PolyhedronCollapses {x ∈ (SpineModels.realise
        (secondSubdivision K).simplicialComplex.toPreAbstractSimplicialComplex).space |
          ∀ v ∈ K.originalVertices, x v = 0} K.dualSpineComplex.space := by
  classical
  let G := secondSubdivision K
  obtain ⟨D, hD⟩ := K.exists_chainLabels
  obtain ⟨d, hd⟩ := K.exists_dropVertex
  have hmem : ∀ (ρ : Perm (Fin 4)) (j : Fin 4), 0 ∈ cellLabels ρ j ↔ ρ.symm 0 ≤ j := by
    decide +kernel
  have hcard : ∀ (ρ : Perm (Fin 4)) (j : Fin 4), (cellLabels ρ j).card = j + 1 := by decide +kernel
  have hcorner (v : G.Vertices) : ∃ x ρ j, G.cornerVertex ((x, ρ), j) = v :=
    (exists_cornerClass v.2).elim fun c hc => ⟨_, _, _, Subtype.ext hc⟩
  have horig (v : G.Vertices) : v ∈ K.originalVertices ↔ D v = {0} := by
    have h₁ : ∀ (ρ : Perm (Fin 4)) (j : Fin 4), cellLabels ρ j = {0} ↔ j = 0 ∧ ρ 0 = 0 := by
      decide +kernel
    constructor
    · rintro ⟨⟨⟨x, ρ⟩, j⟩, ⟨hj, hρ, -⟩, hv⟩
      obtain rfl : G.cornerVertex ((x, ρ), j) = v := Subtype.ext hv
      exact (hD x ρ j).trans ((h₁ ρ j).2 ⟨hj, hρ⟩)
    · obtain ⟨x, ρ, j, rfl⟩ := hcorner v
      rw [hD, h₁]
      exact fun h => ⟨((x, ρ), j), ⟨h.1, h.2, trivial⟩, rfl⟩
  have hspine (v : G.Vertices) : v ∈ K.dualSpineVertices ↔ 0 ∉ D v := by
    constructor
    · rintro ⟨⟨x, ρ⟩, j, hj, rfl⟩
      rw [hD, hmem, not_le]
      exact hj
    · obtain ⟨x, ρ, j, rfl⟩ := hcorner v
      rw [hD, hmem, not_le]
      exact fun h => ⟨(x, ρ), j, h, rfl⟩
  let P : PreAbstractSimplicialComplex G.Vertices :=
    { faces := {s | s ∈ G.simplicialComplex.faces ∧ ∀ v ∈ s, v ∉ K.originalVertices}
      isRelLowerSet_faces := fun {_} hs => ⟨hs.1.1, fun _ hts ht =>
        ⟨(G.simplicialComplex.isRelLowerSet_faces hs.1).2 hts ht, fun v hv => hs.2 v (hts hv)⟩⟩ }
  refine ⟨SpineModels.realise P, K.dualSpineComplex, SpineModels.finite_faces_realise P, ?_, rfl,
    ?_⟩
  · ext x
    refine SpineModels.mem_space_realise_iff.trans
      (Iff.trans ?_ (and_congr_left' SpineModels.mem_space_realise_iff).symm)
    constructor
    · rintro ⟨h₀, h₁, hf, ho⟩
      exact ⟨⟨h₀, h₁, hf⟩, fun v hv => by_contra fun h => ho v (by simp [h]) hv⟩
    · rintro ⟨⟨h₀, h₁, hf⟩, ho⟩
      exact ⟨h₀, h₁, hf, fun v hv hvo => (Finset.mem_filter.1 hv).2 (ho v hvo)⟩
  · have hQP : K.dualSpine.faces ⊆ P.faces := fun s hs => ⟨hs.1, fun v hv => by
      have := (hspine v).1 (hs.2 hv)
      rw [horig]
      rintro h
      exact this (h ▸ Finset.mem_singleton_self 0)⟩
    rcases isEmpty_or_nonempty G.Vertices with hV | hV
    · have h : P = K.dualSpine := PreAbstractSimplicialComplex.ext (Set.Subset.antisymm
        (fun s hs => hs.1.1.elim fun v => hV.elim v) hQP)
      exact h ▸ .refl
    · have hm (t : Finset G.Vertices) : ∃ v, t.Nonempty → v ∈ t ∧
          ∀ w ∈ t, (D v).card ≤ (D w).card := by
        by_cases ht : t.Nonempty
        · exact (t.exists_min_image (fun v => (D v).card) ht).imp fun v hv _ => hv
        · exact ⟨hV.some, fun h => (ht h).elim⟩
      choose m hm using hm
      let T (s : Finset G.Vertices) : Finset G.Vertices := s.filter fun v => 0 ∈ D v
      have hT {w : G.Vertices} (hw : 0 ∉ D w) (s : Finset G.Vertices) :
          T (insert w s) = T s ∧ T (s.erase w) = T s := by
        refine ⟨Finset.filter_insert .. |>.trans (if_neg hw), Finset.ext fun v => ?_⟩
        simp only [T, Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun e => hw (e ▸ h.2), h.1⟩, h.2⟩⟩
      have key (s : Finset G.Vertices) (hs : s ∈ P.faces) (hs' : s ∉ K.dualSpine.faces) :
          ∃ x ρ, s ⊆ G.facet (x, ρ) ∧ m (T s) ∈ s ∧ 0 ∈ D (m (T s)) ∧
            d (m (T s)) ∈ G.facet (x, ρ) ∧ 0 ∉ D (d (m (T s))) := by
        obtain ⟨⟨hne, ⟨x, ρ⟩, hf⟩, ho⟩ := id hs
        obtain ⟨v, hv, hv₀⟩ : ∃ v ∈ s, 0 ∈ D v := by
          by_contra! h
          exact hs' ⟨hs.1, fun v hv => (hspine v).2 (h v hv)⟩
        obtain ⟨j, rfl⟩ := mem_facet.1 (hf hv)
        rw [hD, hmem] at hv₀
        obtain ⟨ρ, hf, hp⟩ := K.exists_facet_mem hf ⟨j, hv₀, hv⟩
        obtain ⟨p, hρ⟩ : ∃ p, ρ.symm 0 = p := ⟨_, rfl⟩
        rw [hρ] at hp
        have hpT : G.cornerVertex ((x, ρ), p) ∈ T s :=
          Finset.mem_filter.2 ⟨hp, by rw [hD, hmem, hρ]⟩
        have hmT := hm (T s) ⟨_, hpT⟩
        obtain ⟨hms, hm₀⟩ := Finset.mem_filter.1 hmT.1
        obtain ⟨i, hi⟩ := mem_facet.1 (hf hms)
        have hip : i = p := by
          have h₁ := hmT.2 _ hpT
          rw [← hi, hD, hD, hcard, hcard] at h₁
          rw [← hi, hD, hmem, hρ] at hm₀
          exact le_antisymm (by simpa using h₁) hm₀
        subst hip
        have hi₀ : i ≠ 0 := fun h => ho _ hp ((horig _).2 (by
          rw [hD, h]
          exact (by decide +kernel : ∀ ρ : Perm (Fin 4), ρ.symm 0 = 0 → cellLabels ρ 0 = {0}) ρ
            (hρ.trans h)))
        have e := hd x ρ i (by rw [← hρ, Equiv.apply_symm_apply]) hi₀
        rw [hi] at e
        refine ⟨x, ρ, hf, hms, hm₀, e ▸ mem_facet.2 ⟨_, rfl⟩, ?_⟩
        rw [e, hD, hmem, hρ]
        exact (by decide : ∀ i : Fin 4, i ≠ 0 → ¬i ≤ i - 1) i hi₀
      refine SpineModels.reflTransGen_collapse_realise hQP (fun s => d (m (T s)))
        (fun s => 4 - (D (m (T s))).card) (fun s hs hs' => ?_) (fun s hs hs' he => ?_)
        fun s hs t ht hs' ht' hst => ?_
      · obtain ⟨x, ρ, hf, hms, hm₀, hd, hd₀⟩ := key s hs hs'
        simp only [(hT hd₀ s).1]
        refine ⟨⟨⟨Finset.insert_nonempty _ _, (x, ρ), Finset.insert_subset hd hf⟩, fun v hv => ?_⟩,
          trivial, trivial⟩
        rcases Finset.mem_insert.1 hv with rfl | hv
        · rw [horig]
          exact fun h => hd₀ (h ▸ Finset.mem_singleton_self 0)
        · exact hs.2 v hv
      · obtain ⟨x, ρ, hf, hms, hm₀, hd, hd₀⟩ := key s hs hs'
        simp only [(hT hd₀ s).2]
        have hm₁ : m (T s) ∈ s.erase (d (m (T s))) :=
          Finset.mem_erase.2 ⟨fun e => hd₀ (e ▸ hm₀), hms⟩
        exact ⟨(P.isRelLowerSet_faces hs).2 (Finset.erase_subset _ _) ⟨_, hm₁⟩,
          fun h => (hspine _).1 (h.2 hm₁) hm₀, trivial, trivial⟩
      · obtain ⟨-, -, -, hms, hm₀, -⟩ := key s hs hs'
        obtain ⟨x, ρ, hf, hmt, hm₀', -⟩ := key t ht ht'
        have h₁ : (D (m (T t))).card ≤ (D (m (T s))).card :=
          (hm (T t) ⟨_, Finset.mem_filter.2 ⟨hmt, hm₀'⟩⟩).2 _ (Finset.mem_filter.2 ⟨hst hms, hm₀⟩)
        refine ⟨by omega, fun h => congrArg d ?_⟩
        obtain ⟨i, hi⟩ := mem_facet.1 (hf (hst hms))
        obtain ⟨j, hj⟩ := mem_facet.1 (hf hmt)
        rw [← hi, ← hj, hD, hD, hcard, hcard] at h
        rw [← hi, ← hj, show i = j by omega]

end TetrahedralGluing
