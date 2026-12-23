/-
The listed pairing of integral transports, class by class.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.BoundarySign.ClassPairing
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.BoundarySign.Transports
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ListedGroup.Peripheral

/-!
# The classes of a signed surface

A class is the part of the space joined to its label, so homeomorphisms of the spaces carry
classes to classes, and the space retracts onto each.  The pairing of transports is the sum over
the classes of the pairings of their homomorphisms on loops.

## Main definitions and results

* `LowDimensionalTopology.BoundarySign.classInclusion`, `mem_classSpace_iff`, `exists_classHomeomorph`.
* `LowDimensionalTopology.BoundarySign.exists_classRetraction`: the space retracts onto a class.
* `LowDimensionalTopology.BoundarySign.chainEval_eq_sum_sublist`, `pairing_eq_sum`, `sum_eq_sum_classes`.
* `LowDimensionalTopology.BoundarySign.sum_classList_eq_cupPairing`: the part of one class.
-/

open Set Topology
open LowDimensionalTopology.ListedGroup
open Manifold3 (tetrahedraSpace)
open NormalSurfaces.Conjugacy (labelPoint_mem convex_faceSet mem_faceSet faceSet_subset
  mem_tetrahedraSpace exists_isStraight)

noncomputable section

namespace LowDimensionalTopology.BoundarySign

variable {n v : ℕ} {T U : List (List ℕ)} {s : List Bool}

theorem exists_superset_classList : ∀ m ∈ classList n U v, ∃ M ∈ U, m ⊆ M :=
  fun m hm => ⟨m, (mem_classList.1 hm).1, List.Subset.refl m⟩

/-- A class in the space of all the triangles. -/
def classInclusion (n : ℕ) (U : List (List ℕ)) (v : ℕ) :
    C(classSpace n U v, tetrahedraSpace (n, U)) :=
  ⟨Set.inclusion (tetrahedraSpace_subset (c := (n, U)) exists_superset_classList),
    continuous_inclusion _⟩

theorem coe_classInclusion (p : classSpace n U v) :
    (classInclusion n U v p : Fin (n + 1) → ℝ) = p :=
  rfl

/-- The straight steps of a class in the space of all the triangles. -/
theorem classInclusion_stepPath {a b : ℕ} (h : SameMember (n, classList n U v) a b)
    (t : unitInterval) :
    classInclusion n U v (stepPath h t) = stepPath (sameMember_of_classList h) t :=
  rfl

/-- **A class is the part of the space that is joined to its label.** -/
theorem mem_classSpace_iff (hS : IsSignedSurface n T s U) (hv : SameMember (n, U) v v)
    (p : tetrahedraSpace (n, U)) :
    (p : Fin (n + 1) → ℝ) ∈ classSpace n U v ↔ Joined (labelVertex hv) p := by
  constructor
  · intro hp
    obtain ⟨hpc, -⟩ := exists_isOrientation_classChain hS hv
    have hvL : SameMember (n, classList n U v) v v :=
      sameMember_classList hv ⟨[v], isWalk_singleton.2 ⟨rfl, rfl, hv⟩⟩
    exact (PathConnectedSpace.joined (labelVertex hvL) ⟨p, hp⟩).map
      (classInclusion n U v).continuous
  · intro hp
    obtain ⟨m, hm, hx, hz⟩ := mem_tetrahedraSpace.1 p.2
    obtain ⟨-, h3, hle⟩ := hS.sorted m hm
    have ha := getD_mem h3 0
    have hsame : SameMember (n, U) (m.getD 0 0) (m.getD 0 0) :=
      ⟨hle _ ha, hle _ ha, m, hm, ha, ha⟩
    have hjoin : Joined (labelVertex hsame) p :=
      ⟨(exists_isStraight (labelVertex hsame) p (((convex_faceSet n m).segment_subset
        (labelPoint_mem hsame.1 ha) (mem_faceSet.2 ⟨hx, hz⟩)).trans
          (faceSet_subset (c := (n, U)) hm (List.Subset.refl m)))).choose⟩
    exact mem_tetrahedraSpace.2 ⟨m, mem_classList.2
      ⟨hm, _, ha, (joined_iff_exists_walk hv hsame).1 (hp.trans hjoin.symm)⟩, hx, hz⟩

/-- **A homeomorphism of the spaces carries a class onto the class of the image of its label.** -/
theorem exists_classHomeomorph {n' v' : ℕ} {T' U' : List (List ℕ)} {s' : List Bool}
    (hS : IsSignedSurface n T s U) (hS' : IsSignedSurface n' T' s' U')
    (g : tetrahedraSpace (n, U) ≃ₜ tetrahedraSpace (n', U')) (hv : SameMember (n, U) v v)
    (hv' : SameMember (n', U') v' v')
    (hj : Joined (labelVertex hv') (g (labelVertex hv))) :
    ∃ k : classSpace n U v ≃ₜ classSpace n' U' v',
      ∀ p, classInclusion n' U' v' (k p) = g (classInclusion n U v p) := by
  have hfwd : ∀ p : classSpace n U v,
      (g (classInclusion n U v p) : Fin (n' + 1) → ℝ) ∈ classSpace n' U' v' := fun p =>
    (mem_classSpace_iff hS' hv' _).2
      (hj.trans (((mem_classSpace_iff hS hv _).1 p.2).map g.continuous))
  have hbwd : ∀ p : classSpace n' U' v',
      (g.symm (classInclusion n' U' v' p) : Fin (n + 1) → ℝ) ∈ classSpace n U v := fun p =>
    (mem_classSpace_iff hS hv _).2 (by
      have h := (hj.symm.trans ((mem_classSpace_iff hS' hv' (classInclusion n' U' v' p)).1
        p.2)).map g.symm.continuous
      rwa [g.symm_apply_apply] at h)
  refine ⟨
    { toFun := fun p => ⟨g (classInclusion n U v p), hfwd p⟩
      invFun := fun p => ⟨g.symm (classInclusion n' U' v' p), hbwd p⟩
      left_inv := fun p => Subtype.ext (show (g.symm (g (classInclusion n U v p)) :
        Fin (n + 1) → ℝ) = _ from congrArg Subtype.val (g.symm_apply_apply _))
      right_inv := fun p => Subtype.ext (show (g (g.symm (classInclusion n' U' v' p)) :
        Fin (n' + 1) → ℝ) = _ from congrArg Subtype.val (g.apply_symm_apply _))
      continuous_toFun := (continuous_subtype_val.comp
        (g.continuous.comp (classInclusion n U v).continuous)).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp
        (g.symm.continuous.comp (classInclusion n' U' v').continuous)).subtype_mk _ },
    fun p => rfl⟩

/-- **The space retracts onto each class**, the other classes going to one point. -/
theorem exists_classRetraction (hS : IsSignedSurface n T s U) (hv : SameMember (n, U) v v)
    (x₀ : classSpace n U v) :
    ∃ r : C(tetrahedraSpace (n, U), classSpace n U v),
      (∀ p, r (classInclusion n U v p) = p) ∧
        ∀ p : tetrahedraSpace (n, U), ¬ Joined (labelVertex hv) p → r p = x₀ := by
  classical
  obtain ⟨k, rep, hmem, -, hrep⟩ := exists_classReps (n, U) U
  set S : Set (tetrahedraSpace (n, U)) := Subtype.val ⁻¹' classSpace n U v with hSdef
  have hclosed : ∀ w, IsClosed (Subtype.val ⁻¹' classSpace n U w : Set (tetrahedraSpace (n, U))) :=
    fun w => ((classList n U w).finite_toSet.isCompact_biUnion fun m _ =>
      AbstractSimplicialComplex.isCompact_closedFace _).isClosed.preimage continuous_subtype_val
  have hcompl : Sᶜ = ⋃ j ∈ {j | ¬ Joined (labelVertex hv) (labelVertex (hmem j))},
      Subtype.val ⁻¹' classSpace n U (rep j) := by
    ext p
    simp only [hSdef, mem_compl_iff, mem_preimage, mem_iUnion, mem_ofPred_eq,
      mem_classSpace_iff hS hv, exists_prop]
    constructor
    · intro hp
      obtain ⟨j, hj, -⟩ := hrep p
      exact ⟨j, fun h => hp (h.trans hj), (mem_classSpace_iff hS (hmem j) p).2 hj⟩
    · rintro ⟨j, hj, hp⟩ h
      exact hj (h.trans ((mem_classSpace_iff hS (hmem j) p).1 hp).symm)
  have hclopen : IsClopen S :=
    ⟨hclosed v, isClosed_compl_iff.1 (hcompl ▸ (Set.toFinite _).isClosed_biUnion fun j _ =>
      hclosed (rep j))⟩
  let f : tetrahedraSpace (n, U) → Fin (n + 1) → ℝ := fun p => if p ∈ S then p else x₀
  have hf : Continuous f :=
    continuous_if (fun p hp => by simp [isClopen_iff_frontier_eq_empty.1 hclopen]
      at hp) continuous_subtype_val.continuousOn continuous_const.continuousOn
  have hfmem : ∀ p, f p ∈ classSpace n U v := fun p => by
    by_cases h : p ∈ S
    · simp only [f, if_pos h]
      exact h
    · simp only [f, if_neg h]
      exact x₀.2
  refine ⟨⟨fun p => ⟨f p, hfmem p⟩, hf.subtype_mk _⟩,
    fun p => Subtype.ext (if_pos p.2), fun p hp => Subtype.ext (if_neg ?_)⟩
  exact fun h => hp ((mem_classSpace_iff hS hv p).1 h)

/-- A boundary chain is evaluated on the triangles of the sublist. -/
theorem chainEval_eq_sum_sublist (h : boundsTest T s U = true) (f : List ℕ → ℤ) :
    chainEval (signedFaces T s) f =
      ∑ u ∈ U.toFinset, faceCoeff (signedFaces T s) u * f u := by
  classical
  rw [chainEval_eq_sum (F := ((signedFaces T s).map Prod.fst).toFinset ∪ U.toFinset)
      fun w hw => Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_map_of_mem hw))]
  refine (Finset.sum_subset Finset.subset_union_right fun w hwF hw => ?_).symm
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1
    ((Finset.mem_union.1 hwF).resolve_right hw))
  have hq' := List.all_eq_true.1 h q hq
  simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, exists_eq_right] at hq'
  rw [hq'.resolve_left fun h' => hw (List.mem_toFinset.2 h'), zero_mul]

/-- The pairing is a sum over the triangles. -/
theorem pairing_eq_sum (h : boundsTest T s U = true) (c e : ℕ → ℕ → ℤ) :
    pairing T s U c e = ∑ u ∈ U.toFinset, faceCoeff (signedFaces T s) u * cupValue c e u := by
  rw [pairing, chainEval_restrict h, chainEval_eq_sum_sublist h]

/-- A sum over the triangles is a sum over the classes. -/
theorem sum_eq_sum_classes (hS : IsSignedSurface n T s U) {k : ℕ} (rep : Fin k → ℕ)
    (hrep : ∀ w, SameMember (n, U) w w → ∃! j, ∃ l, isWalk (n, U) (rep j) w l)
    (F : List ℕ → ℤ) :
    ∑ u ∈ U.toFinset, F u = ∑ j, ∑ u ∈ (classList n U (rep j)).toFinset, F u := by
  classical
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr (Finset.ext fun u => ?_) fun _ _ => rfl
    simp only [List.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun hu => ?_, fun ⟨j, hj⟩ => (mem_classList.1 hj).1⟩
    obtain ⟨-, h3, hle⟩ := hS.sorted u hu
    have ha := getD_mem h3 0
    obtain ⟨j, hj, -⟩ := hrep _ ⟨hle _ ha, hle _ ha, u, hu, ha, ha⟩
    exact ⟨j, mem_classList.2 ⟨hu, _, ha, hj⟩⟩
  · intro j _ i _ hji
    refine Finset.disjoint_left.2 fun u huj hui => hji ?_
    rw [List.mem_toFinset] at huj hui
    obtain ⟨-, h3, hle⟩ := hS.sorted u (mem_classList.1 huj).1
    have ha := getD_mem h3 0
    exact (hrep _ ⟨hle _ ha, hle _ ha, u, (mem_classList.1 huj).1, ha, ha⟩).unique
      (exists_walk_of_mem hS huj ha) (exists_walk_of_mem hS hui ha)

variable {x₀ : classSpace n U v}

/-- **The part of one class is the pairing of the homomorphisms on its loops.** -/
theorem sum_classList_eq_cupPairing (hS : IsSignedSurface n T s U) (hv : SameMember (n, U) v v)
    (q : ∀ y, Path x₀ y) (σ τ : PathTransport (tetrahedraSpace (n, U)) (Multiplicative ℤ))
    (f g : ℕ → ℕ → ℤ) (hf : ∀ a b h, (σ.toFun (stepPath (a := a) (b := b) h)).toAdd = f a b)
    (hg : ∀ a b h, (τ.toFun (stepPath (a := a) (b := b) h)).toAdd = g a b) :
    ∑ u ∈ (classList n U v).toFinset, faceCoeff (signedFaces T s) u * cupValue f g u =
      cupPairing T s U (classLabel q) (loopValueHom (σ.comap (classInclusion n U v)) x₀)
        (loopValueHom (τ.comap (classInclusion n U v)) x₀) := by
  classical
  obtain ⟨hpc, -⟩ := exists_isOrientation_classChain hS hv
  have hlab := isLabelling_classLabel q hS (v := v)
  -- a value on the class is the value of its homomorphism up to a coboundary
  have hdec : ∀ (ρ : PathTransport (tetrahedraSpace (n, U)) (Multiplicative ℤ)),
      ∃ F : ℕ → ℤ, ∀ a b (h : SameMember (n, classList n U v) a b),
        (ρ.toFun (stepPath (sameMember_of_classList h))).toAdd =
          (loopValueHom (ρ.comap (classInclusion n U v)) x₀ (classLabel q a b)).toAdd +
            (F b - F a) := fun ρ =>
    ⟨fun a => if h : SameMember (n, classList n U v) a a then
        ((ρ.comap (classInclusion n U v)).toFun (q (labelVertex h))).toAdd else 0, fun a b h => by
      beta_reduce
      rw [dif_pos h.left, dif_pos h.right, classLabel, dif_pos h, sub_eq_add_neg, ← toAdd_inv,
        ← toAdd_mul, ← toAdd_mul]
      refine congrArg Multiplicative.toAdd (Eq.trans ?_
        (toFun_eq_loopValueHom (ρ.comap (classInclusion n U v)) q (stepPath h)))
      exact toFun_congr ρ _ _ fun t => (classInclusion_stepPath h t).symm⟩
  obtain ⟨F, hF⟩ := hdec σ
  obtain ⟨G, hG⟩ := hdec τ
  set C := fun a b => (loopValueHom (σ.comap (classInclusion n U v)) x₀ (classLabel q a b)).toAdd
    with hC
  set E := fun a b => (loopValueHom (τ.comap (classInclusion n U v)) x₀ (classLabel q a b)).toAdd
    with hE
  have hout : ∀ u ∈ U, u ∉ classList n U v → ∀ a ∈ u, ∀ b, C a b = 0 ∧ E a b = 0 :=
    fun u hu hul a ha b => by
      have h0 : classLabel q a b = 1 :=
        dif_neg fun h => hul (mem_classList_of_sameMember hS h hu ha)
      simp only [hC, hE, h0, map_one, toAdd_one, and_self]
  have hin : ∀ u ∈ classList n U v, cupValue f g u =
      cupValue (fun a b => C a b + (F b - F a)) (fun a b => E a b + (G b - G a)) u := fun u hu => by
    obtain ⟨-, h3, hle⟩ := hS.sorted u (mem_classList.1 hu).1
    have hsame : ∀ a b : Fin 3, SameMember (n, classList n U v) (u.getD a 0) (u.getD b 0) :=
      fun a b => ⟨hle _ (getD_mem h3 a), hle _ (getD_mem h3 b), u, hu, getD_mem h3 a, getD_mem h3 b⟩
    simp only [cupValue]
    have s₀₁ : SameMember (n, classList n U v) (u.getD 0 0) (u.getD 1 0) := hsame 0 1
    have s₁₂ : SameMember (n, classList n U v) (u.getD 1 0) (u.getD 2 0) := hsame 1 2
    rw [← hf _ _ (sameMember_of_classList s₀₁), ← hg _ _ (sameMember_of_classList s₁₂),
      hF _ _ s₀₁, hG _ _ s₁₂]
  -- the coboundaries pair to zero on the class
  have hcob : ∀ (K : ℕ → ℕ → ℤ) (P : ℕ → ℤ), (∀ u ∈ U, coboundary K u = 0) →
      ∀ u ∈ U, coboundary (fun a b => K a b + (P b - P a)) u = 0 := fun K P hK u hu => by
    have := hK u hu
    simp only [coboundary] at this ⊢
    linarith
  have hCc : ∀ u ∈ U, coboundary C u = 0 := fun u hu => hlab.coboundary_eq_zero _ hu
  have hEc : ∀ u ∈ U, coboundary E u = 0 := fun u hu => hlab.coboundary_eq_zero _ hu
  let P : (ℕ → ℤ) → ℕ → ℤ := fun F a => if ∃ u ∈ classList n U v, a ∈ u then F a else 0
  have hP : ∀ u ∈ U, ∀ a ∈ u, ∀ F, P F a = if u ∈ classList n U v then F a else 0 :=
    fun u hu a ha F => by
      have hiff : (∃ w ∈ classList n U v, a ∈ w) ↔ u ∈ classList n U v :=
        ⟨fun ⟨w, hw, haw⟩ => mem_classList_of_sameMember hS
          ⟨(hS.sorted u hu).2.2 a ha, (hS.sorted u hu).2.2 a ha, w, hw, haw, haw⟩ hu ha,
          fun h => ⟨u, h, ha⟩⟩
      simp only [P, hiff]
  calc ∑ u ∈ (classList n U v).toFinset, faceCoeff (signedFaces T s) u * cupValue f g u
      = pairing T s U (fun a b => C a b + (P F b - P F a))
          (fun a b => E a b + (P G b - P G a)) := by
        rw [pairing_eq_sum hS.bounds]
        refine Finset.sum_congr_of_eq_on_inter ?_ ?_ ?_ <;> intro u hu
        · exact fun h => absurd (List.mem_toFinset.2 (mem_classList.1
            (List.mem_toFinset.1 hu)).1) h
        · intro hul
          rw [List.mem_toFinset] at hu hul
          obtain ⟨-, h3, -⟩ := hS.sorted u hu
          have m₀ : u.getD 0 0 ∈ u := getD_mem h3 0
          have m₁ : u.getD 1 0 ∈ u := getD_mem h3 1
          simp only [cupValue, (hout u hu hul _ m₀ _).1, hP u hu _ m₀, hP u hu _ m₁, if_neg hul]
          simp
        · intro hu'
          rw [List.mem_toFinset] at hu hu'
          obtain ⟨-, h3, -⟩ := hS.sorted u hu'
          have m₀ : u.getD 0 0 ∈ u := getD_mem h3 0
          have m₁ : u.getD 1 0 ∈ u := getD_mem h3 1
          have m₂ : u.getD 2 0 ∈ u := getD_mem h3 2
          rw [hin u hu]
          simp only [cupValue]
          rw [hP u hu' _ m₀, hP u hu' _ m₁, hP u hu' _ m₁, hP u hu' _ m₂]
          simp only [if_pos hu]
    _ = pairing T s U C E := by
        rw [pairing_add_left, pairing_coboundary_left hS.bounds _ (hcob E _ hEc), add_zero,
          pairing_add_right, pairing_coboundary_right hS.bounds _ hCc, add_zero]
    _ = _ := rfl

end LowDimensionalTopology.BoundarySign
