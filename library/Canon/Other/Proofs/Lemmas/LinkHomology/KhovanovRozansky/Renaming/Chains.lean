import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Relabelling
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Renaming.Cube
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.StepMap

/-!
# Renaming the chains of a marked link diagram

A relabelling of marked link diagrams renames chains, with the signs by which it reorders the wide
edges and the rows. The renaming commutes with the two differentials and with the operators of all
marks, rows and crossings, and it keeps the three degrees.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

namespace LinkMarking

variable {D D' : LinkDiagram} {μ : LinkMarking D} {μ' : LinkMarking D'}
  (R : Marking.Relabelling μ μ') (n : ℕ)

/-- The bijection of the crossings of a relabelling. -/
abbrev crossingEquiv : Fin D.numCrossings ≃ Fin D'.numCrossings := R.crossing

/-- The isomorphism of the rings of a relabelling. -/
abbrev markRename : μ.Ring ≃ₐ[ℚ] μ'.Ring :=
  (renameEquiv (MvPolynomial (Fin 0) ℚ) R.mark).restrictScalars ℚ

/-- The chains of a relabelled marking: at the image of a resolution those at the resolution,
renamed, with the sign of the reordering of its wide edges. -/
def renameChains : μ.Chain ≃ₗ[ℚ] μ'.Chain :=
  renameCube (crossingEquiv R) (markRename R) R.rowEquiv

lemma renameChains_apply (v : μ.Chain) (s : Finset (Fin D.numCrossings))
    (S : Finset (Fin μ.numRows)) :
    renameChains R v (s.map (crossingEquiv R).toEmbedding) (S.map R.rowEquiv.toEmbedding) =
      (((orderUnit (crossingEquiv R) s * orderUnit R.rowEquiv S : ℤˣ) : ℤ) : ℚ) •
        rename R.mark (v s S) :=
  renameCube_apply_map_map v s S

lemma renameChains_smul (q : μ.Ring) (v : μ.Chain) :
    renameChains R (q • v) = rename R.mark q • renameChains R v := by
  funext t T
  obtain ⟨s, rfl⟩ := exists_map_eq (σ := crossingEquiv R) t
  obtain ⟨S, rfl⟩ := exists_map_eq (σ := R.rowEquiv) T
  refine (renameChains_apply R _ s S).trans ?_
  show _ = rename R.mark q * _
  rw [renameChains_apply, mul_smul_comm]
  exact congrArg _ (map_mul (rename R.mark) q (v s S))

lemma renameChains_X_smul (m : μ.InternalMark) (v : μ.Chain) :
    renameChains R ((X m : μ.Ring) • v) = (X (R.mark m) : μ'.Ring) • renameChains R v := by
  rw [renameChains_smul, rename_X]

lemma totalDifferential_renameChains (v : μ.Chain) :
    μ'.totalDifferential n (renameChains R v) = renameChains R (μ.totalDifferential n v) :=
  renameCube_pi (σ := crossingEquiv R) (φ := markRename R) (e := R.rowEquiv)
    (F := fun s => (koszulDifferential (μ.first n s) (μ.second s)).restrictScalars ℚ)
    (F' := fun t => (koszulDifferential (μ'.first n t) (μ'.second t)).restrictScalars ℚ)
    (fun s => koszulDifferential_relabel _ _ (R.first_rowEquiv n s) (R.second_rowEquiv s)) v

lemma rowUp_renameChains (r : Fin μ.numRows) (v : μ.Chain) :
    μ'.rowUp (R.rowEquiv r) (renameChains R v) = renameChains R (μ.rowUp r v) :=
  renameCube_pi (σ := crossingEquiv R) (φ := markRename R) (e := R.rowEquiv)
    (F := fun _ => (koszulDifferential (Pi.single r (1 : μ.Ring)) 0).restrictScalars ℚ)
    (F' := fun _ =>
      (koszulDifferential (Pi.single (R.rowEquiv r) (1 : μ'.Ring)) 0).restrictScalars ℚ)
    (fun _ => koszulDifferential_relabel _ _
      (fun i => by simp [Pi.single_apply])
      (fun i => by simp)) v

lemma rowDown_renameChains (r : Fin μ.numRows) (v : μ.Chain) :
    μ'.rowDown (R.rowEquiv r) (renameChains R v) = renameChains R (μ.rowDown r v) :=
  renameCube_pi (σ := crossingEquiv R) (φ := markRename R) (e := R.rowEquiv)
    (F := fun _ => (koszulDifferential 0 (Pi.single r (1 : μ.Ring))).restrictScalars ℚ)
    (F' := fun _ =>
      (koszulDifferential 0 (Pi.single (R.rowEquiv r) (1 : μ'.Ring))).restrictScalars ℚ)
    (fun _ => koszulDifferential_relabel _ _ (fun i => by simp)
      (fun i => by
        simp [Pi.single_apply])) v

lemma edgeSign_crossing (s : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings) :
    (Marking.edgeSign (VirtualTangleDiagram.ofLinkDiagram D) s c : ℚ) =
      ((koszulSign s c : ℤ) : ℚ) :=
  congrArg _ (by simp [Marking.edgeSign, koszulSign]; rfl)

lemma mem_map_crossing {c : Fin D.numCrossings} {s : Finset (Fin D.numCrossings)} :
    crossingEquiv R c ∈ s.map (crossingEquiv R).toEmbedding ↔ c ∈ s := by
  simp

lemma wideUp_renameChains (c : Fin D.numCrossings) (v : μ.Chain) :
    μ'.wideUp (crossingEquiv R c) (renameChains R v) = renameChains R (μ.wideUp c v) := by
  funext t
  obtain ⟨s, rfl⟩ := exists_map_eq (σ := crossingEquiv R) t
  refine Eq.trans ?_ (renameCube_apply_map (μ.wideUp c v) s).symm
  show (LinearMap.pi _ : μ'.Chain →ₗ[ℚ] μ'.Chain) _ _ = _ • relabel _ _
    ((LinearMap.pi _ : μ.Chain →ₗ[ℚ] μ.Chain) v s)
  rw [LinearMap.pi_apply, LinearMap.pi_apply]
  by_cases hc : c ∈ s
  · have he : (s.map (crossingEquiv R).toEmbedding).erase (crossingEquiv R c) =
        symmDiff (s.map (crossingEquiv R).toEmbedding) {crossingEquiv R c} := by
      ext a; by_cases ha : a = crossingEquiv R c <;> simp [ha, hc, Finset.mem_symmDiff]
    have he' : s.erase c = symmDiff s {c} := by
      ext a; by_cases ha : a = c <;> simp [ha, hc, Finset.mem_symmDiff]
    rw [if_pos ((mem_map_crossing R).2 hc), if_pos hc, LinearMap.smul_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, LinearMap.proj_apply, he, he']
    exact renameCube_edge (F := (LinearMap.id : (Finset (Fin μ.numRows) → μ.Ring) →ₗ[ℚ] _))
      (F' := (LinearMap.id : (Finset (Fin μ'.numRows) → μ'.Ring) →ₗ[ℚ] _)) (fun _ => rfl)
      (edgeSign_crossing s c) (edgeSign_crossing _ _) v
  · rw [if_neg fun h => hc ((mem_map_crossing R).1 h), if_neg hc]
    simp

lemma wideDown_renameChains (c : Fin D.numCrossings) (v : μ.Chain) :
    μ'.wideDown (crossingEquiv R c) (renameChains R v) = renameChains R (μ.wideDown c v) := by
  funext t
  obtain ⟨s, rfl⟩ := exists_map_eq (σ := crossingEquiv R) t
  refine Eq.trans ?_ (renameCube_apply_map (μ.wideDown c v) s).symm
  show (LinearMap.pi _ : μ'.Chain →ₗ[ℚ] μ'.Chain) _ _ = _ • relabel _ _
    ((LinearMap.pi _ : μ.Chain →ₗ[ℚ] μ.Chain) v s)
  rw [LinearMap.pi_apply, LinearMap.pi_apply]
  by_cases hc : c ∈ s
  · rw [if_pos ((mem_map_crossing R).2 hc), if_pos hc]
    simp
  · have he : insert (crossingEquiv R c) (s.map (crossingEquiv R).toEmbedding) =
        symmDiff (s.map (crossingEquiv R).toEmbedding) {crossingEquiv R c} := by
      ext a; by_cases ha : a = crossingEquiv R c <;> simp [ha, hc, Finset.mem_symmDiff]
    have he' : insert c s = symmDiff s {c} := by
      ext a; by_cases ha : a = c <;> simp [ha, hc, Finset.mem_symmDiff]
    rw [if_neg fun h => hc ((mem_map_crossing R).1 h), if_neg hc, LinearMap.smul_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, LinearMap.proj_apply, he, he']
    exact renameCube_edge (F := (LinearMap.id : (Finset (Fin μ.numRows) → μ.Ring) →ₗ[ℚ] _))
      (F' := (LinearMap.id : (Finset (Fin μ'.numRows) → μ'.Ring) →ₗ[ℚ] _)) (fun _ => rfl)
      (edgeSign_crossing s c) (edgeSign_crossing _ _) v

lemma relabel_markRename (x : Finset (Fin μ.numRows) → μ.Ring) :
    relabel (markRename R) R.rowEquiv x =
      relabel (renameEquiv (MvPolynomial (Fin 0) ℚ) R.mark) R.rowEquiv x :=
  rfl

lemma neighbourMap_markRename (s : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings)
    (x : Finset (Fin μ.numRows) → μ.Ring) :
    ((μ'.neighbourMap n (s.map (crossingEquiv R).toEmbedding)
        (crossingEquiv R c)).restrictScalars ℚ) (relabel (markRename R) R.rowEquiv x) =
      relabel (markRename R) R.rowEquiv ((μ.neighbourMap n s c).restrictScalars ℚ x) := by
  rw [relabel_markRename, relabel_markRename]
  exact R.neighbourMap_state n s c x

lemma edgeDifferential_renameChains (v : μ.Chain) :
    μ'.edgeDifferential n (renameChains R v) = renameChains R (μ.edgeDifferential n v) := by
  classical
  funext t
  obtain ⟨s, rfl⟩ := exists_map_eq (σ := crossingEquiv R) t
  refine Eq.trans ?_ (renameCube_apply_map (μ.edgeDifferential n v) s).symm
  show (LinearMap.pi _ : μ'.Chain →ₗ[ℚ] μ'.Chain) _ _ = _ • relabel _ _
    ((LinearMap.pi _ : μ.Chain →ₗ[ℚ] μ.Chain) v s)
  rw [LinearMap.pi_apply, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.sum_apply, map_sum,
    Finset.smul_sum]
  refine ((crossingEquiv R).sum_comp fun c => _).symm.trans (Finset.sum_congr rfl fun c _ => ?_)
  have hiff : (crossingEquiv R c ∈ s.map (crossingEquiv R).toEmbedding ↔
      D'.isPositive (crossingEquiv R c) = false) ↔ (c ∈ s ↔ D.isPositive c = false) :=
    iff_congr (mem_map_crossing R)
      (Iff.of_eq (congrArg (· = false) (R.isPositive_crossing c)))
  by_cases hc : c ∈ s ↔ D.isPositive c = false
  · rw [if_pos (hiff.2 hc), if_pos hc, LinearMap.smul_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.proj_apply]
    exact renameCube_edge (F := (μ.neighbourMap n s c).restrictScalars ℚ)
      (F' := (μ'.neighbourMap n (s.map (crossingEquiv R).toEmbedding)
        (crossingEquiv R c)).restrictScalars ℚ)
      (neighbourMap_markRename R n s c) (edgeSign_crossing s c) (edgeSign_crossing _ _) v
  · rw [if_neg fun h => hc (hiff.1 h), if_neg hc]
    simp

/-- Renaming keeps the three degrees. -/
lemma renameChains_mem_part_iff {p : ZMod 2} {i j : ℤ} {v : μ.Chain} :
    renameChains R v ∈ μ'.part n p i j ↔ v ∈ μ.part n p i j := by
  have key : ∀ (s : Finset (Fin D.numCrossings)) (S : Finset (Fin μ.numRows))
      (a : μ.InternalMark →₀ ℕ) (b : Fin 0 →₀ ℕ),
      ((renameChains R v (s.map (crossingEquiv R).toEmbedding)
          (S.map R.rowEquiv.toEmbedding)).coeff (a.mapDomain R.mark)).coeff b ≠ 0 ↔
        ((v s S).coeff a).coeff b ≠ 0 := by
    intro s S a b
    rw [renameChains_apply, coeff_smul, coeff_smul, coeff_rename_mapDomain _ R.mark.injective]
    simp
  have hdeg : ∀ (s : Finset (Fin D.numCrossings)) (S : Finset (Fin μ.numRows))
      (a : μ.InternalMark →₀ ℕ),
      ((S.map R.rowEquiv.toEmbedding).card : ZMod 2) = (S.card : ZMod 2) ∧
      resolutionHeight D' (s.map (crossingEquiv R).toEmbedding) = resolutionHeight D s ∧
      2 * ((a.mapDomain R.mark).degree : ℤ) +
          (∑ r ∈ S.map R.rowEquiv.toEmbedding,
            μ'.rowDegree n (s.map (crossingEquiv R).toEmbedding) r) -
          (s.map (crossingEquiv R).toEmbedding).card +
          resolutionShift n D' (s.map (crossingEquiv R).toEmbedding) =
        2 * (a.degree : ℤ) + (∑ r ∈ S, μ.rowDegree n s r) - s.card + resolutionShift n D s := by
    intro s S a
    refine ⟨by rw [Finset.card_map], R.height_state s, ?_⟩
    rw [Finsupp.degree_mapDomain, Finset.card_map, Finset.sum_map,
      show resolutionShift n D' (s.map (crossingEquiv R).toEmbedding) = resolutionShift n D s from
        R.quantumShift_state n s]
    exact congrArg (fun z => 2 * (a.degree : ℤ) + z - _ + _)
      (Finset.sum_congr rfl fun r _ => R.rowDegree_rowEquiv n s r)
  constructor
  · intro h s S a b hne
    obtain ⟨h₁, h₂, h₃⟩ := h _ _ _ b ((key s S a b).2 hne)
    obtain ⟨e₁, e₂, e₃⟩ := hdeg s S a
    exact ⟨e₁ ▸ h₁, e₂ ▸ h₂, e₃ ▸ h₃⟩
  · intro h t T a b hne
    obtain ⟨s, rfl⟩ := exists_map_eq (σ := crossingEquiv R) t
    obtain ⟨S, rfl⟩ := exists_map_eq (σ := R.rowEquiv) T
    obtain ⟨a, rfl⟩ := (Finsupp.mapDomain_surjective R.mark.surjective) a
    obtain ⟨h₁, h₂, h₃⟩ := h s S a b ((key s S a b).1 hne)
    obtain ⟨e₁, e₂, e₃⟩ := hdeg s S a
    exact ⟨e₁.trans h₁, e₂.trans h₂, e₃.trans h₃⟩

/-- A renaming keeps the empty chain. -/
lemma renameChains_baseChain : renameChains R μ.baseChain = μ'.baseChain := by
  classical
  funext t T
  obtain ⟨s, rfl⟩ := exists_map_eq (σ := crossingEquiv R) t
  obtain ⟨S, rfl⟩ := exists_map_eq (σ := R.rowEquiv) T
  rw [renameChains_apply]
  by_cases hs : s = ∅
  · subst hs
    by_cases hS : S = ∅
    · subst hS
      simp [baseChain, orderUnit, orderSign, embeddingSign_empty]
    · simp [baseChain, hS]
  · simp [baseChain, hs]

/-- A renaming takes the row of an arc to that of its image. -/
lemma renameChains_addArc (j : Fin μ.arcs.length) (v : μ.Chain) :
    renameChains R (μ.addArc j v) = μ'.addArc (R.arc j) (renameChains R v) := by
  rw [addArc, ← rowUp_renameChains, R.rowEquiv_natAdd]
  rfl

end LinkMarking

end Canon.LinkHomology.KhovanovRozansky
