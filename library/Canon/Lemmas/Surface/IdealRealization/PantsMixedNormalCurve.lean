/-
Normal curves of the mixed cone of a pants pattern under smooth isotopy in the closed surface.
-/
import Canon.Lemmas.Surface.IdealRealization.PantsNormalCurve
import Canon.Lemmas.Surface.IdealRealization.PantsTaut

/-!
# Normal curves of the mixed cone under smooth isotopy

Let `T` be a triangulation of an oriented surface `S` by the pattern of a pants decomposition
and `lam` its restriction to the complement `U` of the vertices, a smooth ideal triangulation.
Let `C` be a subset of `U` in normal position whose corner numbers lie in the mixed cone (no arc
around the corner `1` of a hole triangle), are positive on the loops and satisfy the triangle
inequalities in every pair of pants.  For a subset `C'` of `U` in normal position whose image in
`S` is smoothly isotopic to the image of `C`:

* `C` has at most as many points on the loop of every pants curve as `C'`;
* if `C'` has at most as many points on every loop as `C`, then it is taut: at every port of
  every pair of pants one of its five corner numbers vanishes.

## Main statements

In the namespace `Surface.IdealTriangulation`:

* `IsNormalSystem.encard_inter_edgeSet_le_of_equiv_loopHomotopic_of_mixedCone`: the numbers of
  points on the loops, for curve systems which correspond by free homotopies.
* `IsNormalCurve.apply_inl_le_of_smoothIsotopic_of_mixedCone`: the numbers on the loops of a
  triangular normal curve of the mixed cone are the least in its isotopy class.
* `IsNormalCurve.not_forall_portCorner_pos_of_smoothIsotopic_of_mixedCone`: an isotopic normal
  curve with at most these numbers on the loops is taut.
-/

open scoped Manifold ContDiff Topology
open Set Sum TopologicalSpace

namespace Surface

namespace IdealTriangulation

variable {P Γ : Type*} [DecidableEq Γ] [Finite Γ] {S : Type*} [TopologicalSpace S] {U : Opens S}
  {lam : IdealTriangulation U (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)} {Q : PantsPattern P Γ}
  [ChartedSpace (EuclideanHalfSpace 2) S] {V : Set S} {n : ℕ} {γ : Fin n → ℝ → U}
  {m : Fin n → ℕ} {t : Fin n → ℤ → ℝ} {f : Fin n → ℤ → P × (Bool ⊕ Fin 3)}
  {a b : Fin n → ℤ → Fin 3} {y : Fin n → ℤ → ℝ → Fin 3 → ℝ}
  {x x' : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}

/-- **A triangular system of the mixed cone meets the pants curves as seldom as possible.**  A
normal curve system of the triangulation of a pants pattern with corner numbers in the mixed
cone, positive on the loops and with the triangle inequalities, has at most as many points on
the loop of a pants curve as a curve system whose curves correspond bijectively to its curves,
each curve of the first being freely homotopic in the surface to its partner run forwards or
backwards. -/
theorem IsNormalSystem.encard_inter_edgeSet_le_of_equiv_loopHomotopic_of_mixedCone
    (T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool))
    (hT : T.side = Q.side) (hlam : lam.side = Q.side)
    (hface : ∀ g (z : idealTriangle), (lam.faceMap g z : S) = T.faceMap g (toSimplex z))
    (hn : lam.IsNormalSystem γ)
    (hcs : ∀ i, lam.IsCutStructure (γ i) (m i) (t i) (f i) (a i) (b i) (y i))
    (hN : ∀ g k, (lam.sideParams (⋃ i, range (γ i)) g k).ncard = x g k + x g (k + 1))
    (hcone : ∀ p j, x (p, inr j) 1 = 0) (hpos : ∀ p j, 0 < x (p, inr j) 2)
    (htri : ∀ p j, x (p, inr j) 2 ≤ x (p, inr (j + 1)) 2 + x (p, inr (j + 2)) 2)
    {n' : ℕ} {γ' : Fin n' → ℝ → U} (hγ' : IsCurveSystem γ') (σ : Fin n ≃ Fin n')
    {ε : Fin n → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hH : ∀ i, LoopHomotopic (fun τ => (γ i τ : S)) fun τ => (γ' (σ i) (ε i * τ) : S))
    (c : Γ) :
    ((⋃ i, range (γ i)) ∩ lam.edgeSet (inl c)).encard ≤
      ((⋃ i, range (γ' i)) ∩ lam.edgeSet (inl c)).encard := by
  obtain ⟨hsys, hU⟩ := hγ'.comp_equiv_mul σ hε
  have hdisj : ∀ {δ : Fin n → ℝ → U}, IsCurveSystem δ →
      Pairwise (Function.onFun Disjoint fun i => range (δ i) ∩ lam.edgeSet (inl c)) := by
    intro δ hδ i j hij
    refine Set.disjoint_left.2 ?_
    rintro z ⟨⟨τ, rfl⟩, -⟩ ⟨⟨τ', hτ'⟩, -⟩
    exact hij (hδ.eq_imp i j τ τ' hτ'.symm).1
  rw [← hU, Set.iUnion_inter, Set.iUnion_inter,
    Set.encard_iUnion_of_finite (hdisj hn.toIsCurveSystem),
    Set.encard_iUnion_of_finite (hdisj hsys), finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [(hcs i).encard_range_inter_edgeSet (hn.periodic i) (fun s s' h => (hn.eq_imp i i s s' h).2),
    ← encard_setOf_mem_Ico_eq_of_periodic (hsys.periodic i)
      (fun s s' h => (hsys.eq_imp i i s s' h).2)]
  exact hn.ncard_le_encard_of_loopHomotopic_of_mixedCone T hT hlam hface hcs hN hcone hpos htri i
    (hH i) c

variable [T2Space S] [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
  {C C' : Set U} {k k' : Γ ⊕ P × Fin 3 × Bool → ℤ}

/-- **A triangular normal curve of the mixed cone meets the pants curves as seldom as
possible.**  Let `C` be a subset of `U` in normal position whose corner numbers `x` lie in the
mixed cone, are positive on the loops and satisfy the triangle inequalities in every pair of
pants, and let `C'` be any subset of `U` in normal position whose image in the closed surface
`S` is smoothly isotopic to the image of `C`.  Then `C` has at most as many points on the loop
of every pants curve as `C'`. -/
theorem IsNormalCurve.apply_inl_le_of_smoothIsotopic_of_mixedCone
    (hST : IsSmoothClosedTriangulation o T lam) (hT : T.side = Q.side)
    (hC : lam.IsNormalCurve C k) (hx : ∀ g l, k (lam.side g l) = x g l + x g (l + 1))
    (hcone : ∀ p j, x (p, inr j) 1 = 0) (hpos : ∀ p j, 0 < x (p, inr j) 2)
    (htri : ∀ p j, x (p, inr j) 2 ≤ x (p, inr (j + 1)) 2 + x (p, inr (j + 2)) 2)
    (hC' : lam.IsNormalCurve C' k')
    (hiso : SmoothIsotopic (Subtype.val '' C : Set S) (Subtype.val '' C')) (c : Γ) :
    k (inl c) ≤ k' (inl c) := by
  obtain ⟨n, γ, hn, rfl, hk⟩ := hC
  obtain ⟨n', γ', hn', rfl, hk'⟩ := hC'
  rw [image_val_iUnion_range, image_val_iUnion_range] at hiso
  obtain ⟨σ, ε, hε, hH⟩ :=
    hn.toIsCurveSystem.coe_opens.exists_equiv_loopHomotopic_of_smoothIsotopic
      hn'.toIsCurveSystem.coe_opens hiso
  choose m t f a b y hcs using fun i =>
    (hn.isEdgeTransverse i).exists_isCutStructure hST.isSmooth (hn.contMDiff i) (hn.periodic i)
      (hn.exists_mem_edgeSet i)
  have hN : ∀ g l, (lam.sideParams (⋃ i, range (γ i)) g l).ncard = x g l + x g (l + 1) :=
    fun g l => by
      have h := hx g l
      rw [hk, ← ncard_sideParams] at h
      exact_mod_cast h
  have key := hn.encard_inter_edgeSet_le_of_equiv_loopHomotopic_of_mixedCone T hT
    (hST.side_eq.trans hT) hST.faceMap_eq hcs hN hcone hpos htri hn'.toIsCurveSystem σ hε hH c
  rw [← (hn.finite_iUnion_range_inter_edgeSet _).cast_ncard_eq,
    ← (hn'.finite_iUnion_range_inter_edgeSet _).cast_ncard_eq] at key
  rw [hk, hk']
  exact_mod_cast key

/-- **An isotopic normal curve with the least loop numbers is taut.**  Let `C` be a subset of
`U` in normal position whose corner numbers `x` lie in the mixed cone, are positive on the
loops and satisfy the triangle inequalities in every pair of pants.  Let `C'` be a subset of
`U` in normal position with corner numbers `x'` whose image in the closed surface `S` is
smoothly isotopic to the image of `C`, and which has at most as many points on the loop of
every pants curve as `C`.  Then at every port of every pair of pants one of the five corner
numbers of `C'` vanishes. -/
theorem IsNormalCurve.not_forall_portCorner_pos_of_smoothIsotopic_of_mixedCone
    (hST : IsSmoothClosedTriangulation o T lam) (hT : T.side = Q.side)
    (hC : lam.IsNormalCurve C k) (hx : ∀ g l, k (lam.side g l) = x g l + x g (l + 1))
    (hcone : ∀ p j, x (p, inr j) 1 = 0) (hpos : ∀ p j, 0 < x (p, inr j) 2)
    (htri : ∀ p j, x (p, inr j) 2 ≤ x (p, inr (j + 1)) 2 + x (p, inr (j + 2)) 2)
    (hC' : lam.IsNormalCurve C' k') (hx' : ∀ g l, k' (lam.side g l) = x' g l + x' g (l + 1))
    (hiso : SmoothIsotopic (Subtype.val '' C : Set S) (Subtype.val '' C'))
    (hle : ∀ c, k' (inl c) ≤ k (inl c)) (p : P) (j : Fin 3) :
    ¬ ∀ i : Fin 5, 0 < x' (Q.portCorner p j i).1 (Q.portCorner p j i).2 := by
  obtain ⟨n, γ, hn, rfl, hk⟩ := hC
  obtain ⟨n', γ', hn', rfl, hk'⟩ := hC'
  rw [image_val_iUnion_range, image_val_iUnion_range] at hiso
  obtain ⟨σ, ε, hε, hH⟩ :=
    hn.toIsCurveSystem.coe_opens.exists_equiv_loopHomotopic_of_smoothIsotopic
      hn'.toIsCurveSystem.coe_opens hiso
  choose m t f a b y hcs using fun i =>
    (hn.isEdgeTransverse i).exists_isCutStructure hST.isSmooth (hn.contMDiff i) (hn.periodic i)
      (hn.exists_mem_edgeSet i)
  choose m' t' f' a' b' y' hcs' using fun i =>
    (hn'.isEdgeTransverse i).exists_isCutStructure hST.isSmooth (hn'.contMDiff i)
      (hn'.periodic i) (hn'.exists_mem_edgeSet i)
  have hN : ∀ g l, (lam.sideParams (⋃ i, range (γ i)) g l).ncard = x g l + x g (l + 1) :=
    fun g l => by
      have h := hx g l
      rw [hk, ← ncard_sideParams] at h
      exact_mod_cast h
  have hN' : ∀ g l, (lam.sideParams (⋃ i, range (γ' i)) g l).ncard = x' g l + x' g (l + 1) :=
    fun g l => by
      have h := hx' g l
      rw [hk', ← ncard_sideParams] at h
      exact_mod_cast h
  refine hn.not_forall_portCorner_pos_of_equiv_loopHomotopic_of_mixedCone T hT
    (hST.side_eq.trans hT) hST.faceMap_eq hcs hN hcone hpos htri hn' hcs' hN' σ hε hH
    (fun c => ?_) p j
  rw [← (hn.finite_iUnion_range_inter_edgeSet _).cast_ncard_eq,
    ← (hn'.finite_iUnion_range_inter_edgeSet _).cast_ncard_eq]
  have h := hle c
  rw [hk, hk'] at h
  exact_mod_cast h

end IdealTriangulation

end Surface
