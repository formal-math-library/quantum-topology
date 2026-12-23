/-
Triangular curves of the mixed cone of a pants pattern are essential in the closed surface.
-/
import Canon.Lemmas.Surface.ClosedTriangulation
import Canon.Lemmas.Surface.IdealRealization.PantsMinimal
import Canon.Lemmas.Surface.NormalCurvePieces
import Canon.Lemmas.Surface.PantsPattern.MixedCone

/-!
# Triangular curves of the mixed cone are essential

Let `T` be a triangulation of a surface `S` by the pattern of a pants decomposition, with one
vertex on each pants curve, and `lam` its restriction to the complement `U` of the vertices.
Let a normal curve system of `lam` have corner numbers in the *mixed cone*: no arc of a hole
triangle cuts off its corner `1`, in every pair of pants, the numbers of points on the loops
being positive and satisfying the triangle inequalities in every pair of pants.  As in the cone
of `Surface.IdealTriangulation.IsNormalSystem.exists_isWallItinerary_forall_ne_of_cone`, an
arc of such a curve which enters a pair of pants through a loop leaves it through another loop
(`Surface.PantsPattern.exists_arc_of_mixedCone`).  So every curve of the system has a wall
itinerary without backtracking for the walls of the pants curves, it is not freely homotopic
in `S` to a constant curve, and the system sweeps out a smooth multicurve of `S`.

## Main statements

* `Surface.IdealTriangulation.IsNormalSystem.exists_isWallItinerary_forall_ne_of_mixedCone`:
  the wall itinerary of a triangular curve of the mixed cone.
* `Surface.IdealTriangulation.IsNormalSystem.ncard_le_encard_of_loopHomotopic_of_mixedCone`:
  a curve of a triangular system of the mixed cone has at most as many cut times on the loop
  of a pants curve as a freely homotopic closed curve has parameters on this loop.
* `Surface.IdealTriangulation.IsNormalSystem.not_loopHomotopic_const_of_mixedCone`: no curve of
  a triangular system of the mixed cone is freely homotopic to a constant curve in the
  surface.
* `Surface.IdealTriangulation.IsNormalSystem.isSmoothMulticurve_image_val_of_mixedCone`,
  `Surface.IdealTriangulation.IsNormalCurve.isSmoothMulticurve_image_val_of_mixedCone`: a
  triangular system of the mixed cone, and a subset in normal position with such corner
  numbers, is a smooth multicurve of the surface.
-/

open scoped Manifold ContDiff Topology
open Set Sum TopologicalSpace

noncomputable section

namespace Surface

namespace IdealTriangulation

variable {P Γ : Type*} [DecidableEq Γ] {S : Type*} [TopologicalSpace S] {U : Opens S}
  {lam : IdealTriangulation U (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)} {Q : PantsPattern P Γ}
  {μ s : Γ → S → ℝ} [ChartedSpace (EuclideanHalfSpace 2) S] {n : ℕ}
  {γ : Fin n → ℝ → U} {m : Fin n → ℕ} {t : Fin n → ℤ → ℝ} {f : Fin n → ℤ → P × (Bool ⊕ Fin 3)}
  {a b : Fin n → ℤ → Fin 3} {y : Fin n → ℤ → ℝ → Fin 3 → ℝ}
  {x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}

/-- **The wall itinerary of a triangular curve of the mixed cone.**  Let a normal curve system
of the triangulation of a pants pattern, cut at the edges, have corner numbers `x` in the mixed
cone (no arc around the corner `1` of a hole triangle), positive on the loops and with the
triangle inequalities in every pair of pants.  Then every curve of the system has a wall
itinerary for the pants curves, whose wall times are its cut times on the loops: it never
crosses a pants curve twice in a row, and it crosses every pants curve as often as it has cut
times on its loop in a period. -/
theorem IsNormalSystem.exists_isWallItinerary_forall_ne_of_mixedCone (hn : lam.IsNormalSystem γ)
    (hcs : ∀ i, lam.IsCutStructure (γ i) (m i) (t i) (f i) (a i) (b i) (y i))
    (hlam : lam.side = Q.side)
    (hμ : ∀ c g (z : idealTriangle), μ c (lam.faceMap g z : S) =
      ∑ k, if Q.vert g k = c then (z : Fin 3 → ℝ) k else 0)
    (hs : ∀ c g (z : idealTriangle), 1 / 2 < μ c (lam.faceMap g z : S) →
      s c (lam.faceMap g z : S) =
        (if Q.colour g.1 then -1 else 1) * (1 - μ c (lam.faceMap g z : S)))
    (hN : ∀ g k, (lam.sideParams (⋃ i, range (γ i)) g k).ncard = x g k + x g (k + 1))
    (hcone : ∀ p j, x (p, inr j) 1 = 0) (hpos : ∀ p j, 0 < x (p, inr j) 2)
    (htri : ∀ p j, x (p, inr j) 2 ≤ x (p, inr (j + 1)) 2 + x (p, inr (j + 2)) 2)
    (i : Fin n) :
    ∃ (m' : ℕ) (t' : ℤ → ℝ) (j : ℤ → Γ) (ε : ℤ → Bool),
      IsWallItinerary (fun c => {z | μ c z = 1}) s (fun τ => (γ i τ : S)) m' t' j ε ∧
      (∀ k, j (k + 1) ≠ j k) ∧
      ∀ c : Γ, {k : ℤ | 0 ≤ k ∧ k < m' ∧ j k = c}.ncard =
        {k : ℤ | 0 ≤ k ∧ k < m i ∧ lam.side (f i k) (a i k) = inl c}.ncard := by
  have hNf : (fun g k => (lam.sideParams (⋃ i, range (γ i)) g k).ncard) =
      fun g k => x g k + x g (k + 1) := funext fun g => funext fun k => hN g k
  have hb : ∀ g k, ¬ IdealRealization.IsBoundarySide lam.side g k := by
    rw [hlam]
    exact Q.not_isBoundarySide_side
  have hx : ∀ g k, x g k + x g (k + 1) =
      x (IdealRealization.partner Q.side g k).1 (IdealRealization.partner Q.side g k).2 +
        x (IdealRealization.partner Q.side g k).1
          ((IdealRealization.partner Q.side g k).2 + 1) := by
    intro g k
    rw [← hN, ← hN, ← hlam]
    exact (ncard_sideParams_partner hb _ g k).symm
  refine hn.exists_isWallItinerary_forall_ne hcs hlam hμ hs (fun p j ρ hρ => ?_) (fun B hB => ?_) i
  · rw [hNf]
    rw [hN, show (1 : Fin 3) + 1 = 2 from rfl, hcone p j, zero_add] at hρ
    exact Q.exists_arc_of_mixedCone hx hcone hpos htri p j hρ
  · rw [hNf]
    rw [hN] at hB
    obtain ⟨L, A, hA0, hAs, -, hAT⟩ := Q.exists_chain_inl_of_mixedCone hx hcone hpos htri hB
    exact ⟨L + 1, A, hA0, hAs, hAT⟩

variable [Finite Γ] {V : Set S}

/-- **A triangular curve of the mixed cone crosses the pants curves as seldom as possible.**
Let `T` be a triangulation of the surface `S` by a pants pattern and `lam` its restriction to
the complement `U` of the vertices.  Let a normal curve system of `lam`, cut at the edges, have
corner numbers `x` in the mixed cone, positive on the loops and with the triangle inequalities
in every pair of pants.  Then a closed curve of `U` which is freely homotopic in `S` to a curve
of the system lies on the loop of a pants curve, in a period, at least as often as this curve
has cut times on the loop. -/
theorem IsNormalSystem.ncard_le_encard_of_loopHomotopic_of_mixedCone
    (T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool))
    (hT : T.side = Q.side) (hlam : lam.side = Q.side)
    (hface : ∀ g (z : idealTriangle), (lam.faceMap g z : S) = T.faceMap g (toSimplex z))
    (hn : lam.IsNormalSystem γ)
    (hcs : ∀ i, lam.IsCutStructure (γ i) (m i) (t i) (f i) (a i) (b i) (y i))
    (hN : ∀ g k, (lam.sideParams (⋃ i, range (γ i)) g k).ncard = x g k + x g (k + 1))
    (hcone : ∀ p j, x (p, inr j) 1 = 0) (hpos : ∀ p j, 0 < x (p, inr j) 2)
    (htri : ∀ p j, x (p, inr j) 2 ≤ x (p, inr (j + 1)) 2 + x (p, inr (j + 2)) 2)
    (i : Fin n) {δ : ℝ → U} (hH : LoopHomotopic (fun τ => (γ i τ : S)) fun τ => (δ τ : S))
    (c : Γ) :
    ({k : ℤ | 0 ≤ k ∧ k < m i ∧ lam.side (f i k) (a i k) = inl c}.ncard : ℕ∞) ≤
      {τ ∈ Ico (0 : ℝ) 1 | δ τ ∈ lam.edgeSet (inl c)}.encard := by
  obtain ⟨μ, s, hμT, hsT, hW⟩ := T.exists_pantsWalls Q hT
  have hμ : ∀ c g (z : idealTriangle), μ c (lam.faceMap g z : S) =
      ∑ k, if Q.vert g k = c then (z : Fin 3 → ℝ) k else 0 := fun c g z => by
    rw [hface, hμT]
    rfl
  have hs : ∀ c g (z : idealTriangle), 1 / 2 < μ c (lam.faceMap g z : S) →
      s c (lam.faceMap g z : S) =
        (if Q.colour g.1 then -1 else 1) * (1 - μ c (lam.faceMap g z : S)) := fun c g z => by
    rw [hface]
    exact hsT c g (toSimplex z)
  obtain ⟨m', t', j, ε, hI, -, hcount⟩ :=
    hn.exists_isWallItinerary_forall_ne_of_mixedCone hcs hlam hμ hs hN hcone hpos htri i
  have h1 := hI.ncard_le_encard_of_loopHomotopic hW hH c
  rw [hcount c] at h1
  have h2 : {τ | τ ∈ Ico (0 : ℝ) 1 ∧ (δ τ : S) ∈ {z | μ c z = 1}} =
      {τ ∈ Ico (0 : ℝ) 1 | δ τ ∈ lam.edgeSet (inl c)} := by
    ext τ
    simp only [Set.mem_ofPred_eq]
    rw [mass_eq_one_iff_mem_edgeSet hlam hμ c (δ τ)]
  rw [h2] at h1
  exact h1

/-- **The curves of a triangular system of the mixed cone are essential.**  No curve of a
normal curve system of the triangulation of a pants pattern with corner numbers in the mixed
cone, positive on the loops and with the triangle inequalities, is freely homotopic in the
surface to a constant curve: it crosses two different pants curves, and a constant curve does
not lie on both. -/
theorem IsNormalSystem.not_loopHomotopic_const_of_mixedCone
    (T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool))
    (hT : T.side = Q.side) (hlam : lam.side = Q.side)
    (hface : ∀ g (z : idealTriangle), (lam.faceMap g z : S) = T.faceMap g (toSimplex z))
    (hn : lam.IsNormalSystem γ)
    (hcs : ∀ i, lam.IsCutStructure (γ i) (m i) (t i) (f i) (a i) (b i) (y i))
    (hN : ∀ g k, (lam.sideParams (⋃ i, range (γ i)) g k).ncard = x g k + x g (k + 1))
    (hcone : ∀ p j, x (p, inr j) 1 = 0) (hpos : ∀ p j, 0 < x (p, inr j) 2)
    (htri : ∀ p j, x (p, inr j) 2 ≤ x (p, inr (j + 1)) 2 + x (p, inr (j + 2)) 2)
    (i : Fin n) (z : S) : ¬ LoopHomotopic (fun τ => (γ i τ : S)) fun _ => z := by
  intro hH
  obtain ⟨μ, s, hμT, hsT, hW⟩ := T.exists_pantsWalls Q hT
  have hμ : ∀ c g (w : idealTriangle), μ c (lam.faceMap g w : S) =
      ∑ k, if Q.vert g k = c then (w : Fin 3 → ℝ) k else 0 := fun c g w => by
    rw [hface, hμT]
    rfl
  have hs : ∀ c g (w : idealTriangle), 1 / 2 < μ c (lam.faceMap g w : S) →
      s c (lam.faceMap g w : S) =
        (if Q.colour g.1 then -1 else 1) * (1 - μ c (lam.faceMap g w : S)) := fun c g w => by
    rw [hface]
    exact hsT c g (toSimplex w)
  obtain ⟨m', t', j, ε, hI, hne, -⟩ :=
    hn.exists_isWallItinerary_forall_ne_of_mixedCone hcs hlam hμ hs hN hcone hpos htri i
  -- the constant curve lies on every pants curve which the curve crosses
  have hz : ∀ k : ℤ, 0 ≤ k → k < m' → μ (j k) z = 1 := by
    intro k hk0 hkm
    by_contra hzk
    have h1 := hI.ncard_le_encard_of_loopHomotopic hW hH (j k)
    have h2 : {τ | τ ∈ Ico (0 : ℝ) 1 ∧ z ∈ {w | μ (j k) w = 1}} = ∅ :=
      Set.eq_empty_of_forall_notMem fun τ hτ => hzk hτ.2
    rw [h2, Set.encard_empty, nonpos_iff_eq_zero, Nat.cast_eq_zero] at h1
    have hfin : {k' : ℤ | 0 ≤ k' ∧ k' < m' ∧ j k' = j k}.Finite :=
      (Set.finite_Ico (0 : ℤ) m').subset fun k' hk' => ⟨hk'.1, hk'.2.1⟩
    have h3 : k ∈ {k' : ℤ | 0 ≤ k' ∧ k' < m' ∧ j k' = j k} := ⟨hk0, hkm, rfl⟩
    rw [(Set.ncard_eq_zero hfin).1 h1] at h3
    exact h3
  have hm' : (0 : ℤ) < m' := by exact_mod_cast hI.pos
  have hne0 : j 1 ≠ j 0 := by
    have := hne 0
    rwa [zero_add] at this
  by_cases h1m : m' = 1
  · have h1 := hI.j_add 0
    rw [h1m, Nat.cast_one, zero_add] at h1
    exact hne0 h1
  · have h0 := hz 0 le_rfl hm'
    have h1 := hz 1 zero_le_one (by omega)
    exact Set.disjoint_left.1 (hW.pairwise_disjoint hne0) (hW.subset _ h1) (hW.subset _ h0)

variable [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]

/-- **A triangular system of the mixed cone sweeps out a smooth multicurve of the surface.**
The image in the surface of the subset swept out by a normal curve system of the triangulation
of a pants pattern with corner numbers in the mixed cone, positive on the loops and with the
triangle inequalities, is a smooth multicurve: none of its components bounds a disc. -/
theorem IsNormalSystem.isSmoothMulticurve_image_val_of_mixedCone
    (T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool))
    (hT : T.side = Q.side) (hlam : lam.side = Q.side)
    (hface : ∀ g (z : idealTriangle), (lam.faceMap g z : S) = T.faceMap g (toSimplex z))
    (hn : lam.IsNormalSystem γ)
    (hcs : ∀ i, lam.IsCutStructure (γ i) (m i) (t i) (f i) (a i) (b i) (y i))
    (hN : ∀ g k, (lam.sideParams (⋃ i, range (γ i)) g k).ncard = x g k + x g (k + 1))
    (hcone : ∀ p j, x (p, inr j) 1 = 0) (hpos : ∀ p j, 0 < x (p, inr j) 2)
    (htri : ∀ p j, x (p, inr j) 2 ≤ x (p, inr (j + 1)) 2 + x (p, inr (j + 2)) 2) :
    IsSmoothMulticurve (Subtype.val '' (⋃ i, range (γ i)) : Set S) := by
  rw [image_val_iUnion_range]
  exact hn.toIsCurveSystem.coe_opens.isSmoothMulticurve_of_forall_not_loopHomotopic fun i z =>
    hn.not_loopHomotopic_const_of_mixedCone T hT hlam hface hcs hN hcone hpos htri i z

/-- **A triangular normal curve of the mixed cone is a smooth multicurve of the closed
surface.**  Let `T` be a triangulation of the oriented surface `S` by a pants pattern and
`lam` its restriction to the complement `U` of the vertices, a smooth ideal triangulation.  A
subset of `U` in normal position whose corner numbers `x` lie in the mixed cone (no arc around
the corner `1` of a hole triangle), are positive on the loops and satisfy the triangle
inequalities in every pair of pants, is a smooth multicurve of `S`. -/
theorem IsNormalCurve.isSmoothMulticurve_image_val_of_mixedCone
    {o : Manifold.Orientation (𝓡∂ 2) S}
    {T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
    (hST : IsSmoothClosedTriangulation o T lam) (hT : T.side = Q.side) {C : Set U}
    {k : Γ ⊕ P × Fin 3 × Bool → ℤ} (hC : lam.IsNormalCurve C k)
    (hx : ∀ g l, k (lam.side g l) = x g l + x g (l + 1))
    (hcone : ∀ p j, x (p, inr j) 1 = 0) (hpos : ∀ p j, 0 < x (p, inr j) 2)
    (htri : ∀ p j, x (p, inr j) 2 ≤ x (p, inr (j + 1)) 2 + x (p, inr (j + 2)) 2) :
    IsSmoothMulticurve (Subtype.val '' C : Set S) := by
  obtain ⟨n, γ, hγ, rfl, hk⟩ := hC
  choose m t f a b y hcs using fun i =>
    (hγ.isEdgeTransverse i).exists_isCutStructure hST.isSmooth (hγ.contMDiff i) (hγ.periodic i)
      (hγ.exists_mem_edgeSet i)
  have hN : ∀ g l, (lam.sideParams (⋃ i, range (γ i)) g l).ncard = x g l + x g (l + 1) :=
    fun g l => by
      rw [ncard_sideParams]
      have := (hk (lam.side g l)).symm.trans (hx g l)
      exact_mod_cast this
  exact hγ.isSmoothMulticurve_image_val_of_mixedCone T hT (hST.side_eq.trans hT) hST.faceMap_eq
    hcs hN hcone hpos htri

end IdealTriangulation

end Surface
