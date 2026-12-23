/-
The leading-term criterion for the skein algebra of a closed surface, on the triangulation of a
pants pattern.
-/
import Canon.Lemmas.Skein.ClosedDomain.ConeDomain
import Canon.Lemmas.Surface.ClosedTriangulation
import Canon.Lemmas.Surface.IdealRealization.PantsPattern
import Canon.Lemmas.Surface.NormalRealisation.Exists

/-!
# The cone of a pants pattern and the skein algebra of the closed surface

Let `Q` be a pants pattern and `lam` the ideal triangulation by its triangles of the closed
surface `S` without one point on each pants curve.  A subset in normal position has edge numbers
`k`, which are sums of corner numbers `x` of the triangles.  The *cone* of `Q` consists of the
edge numbers whose corner numbers vanish at the corner `1` of every hole triangle: the curve
leaves the loop at its vertex on one side only.

## Main definitions and results

* `Surface.PantsPattern.coneVectors`, `triangularConeVectors`: the edge numbers of the cone, and
  those which are positive on every pants curve and satisfy the triangle inequalities in every
  pair of pants.
* `Surface.PantsPattern.coneKey`: the numbers on the pants curves and, for every pants curve,
  twice the sum of the corner numbers of the front triangle of the one pair of pants and of the
  back triangle of the other at the vertex: the twist.
* `Surface.PantsPattern.coneDegree`: the total number on the pants curves, then the total
  number on all edges.
* `Skein.SkeinAlgebra.nonempty_leadingLift_of_pantsPattern`: the skein algebra of `S` has
  leading terms of lifts, so no zero divisors, provided the curves of the triangular cone are smooth
  multicurves of `S` with the
  least numbers in their isotopy class, the key is an isotopy invariant on the triangular cone
  and determines the class in the skein algebra on the cone, and automorphisms of the algebra
  that permute the classes of the multicurves carry finitely many of them into the cone.
-/

open scoped Manifold ContDiff
open TopologicalSpace Set Sum

noncomputable section

namespace Surface

namespace PantsPattern

variable {P Γ : Type*} (Q : PantsPattern P Γ)

/-- The edge numbers of the cone of a pants pattern: sums of corner numbers which vanish at the
corner `1` of every hole triangle. -/
def coneVectors : Set (Γ ⊕ P × Fin 3 × Bool → ℤ) :=
  {k | ∃ x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ,
    (∀ f j, k (Q.side f j) = x f j + x f (j + 1)) ∧ ∀ p j, x (p, inr j) 1 = 0}

/-- The edge numbers of the cone which are positive on every pants curve and satisfy the
triangle inequalities at the three curves of every pair of pants. -/
def triangularConeVectors : Set (Γ ⊕ P × Fin 3 × Bool → ℤ) :=
  {k | k ∈ Q.coneVectors ∧ (∀ c, 0 < k (inl c)) ∧
    ∀ p j, k (inl (Q.curve p j)) ≤ k (inl (Q.curve p (j + 1))) + k (inl (Q.curve p (j + 2)))}

/-- Twice the corner number at the corner `j` of the triangle `f`, from the edge numbers. -/
def cornerTwice (k : Γ ⊕ P × Fin 3 × Bool → ℤ) (f : P × (Bool ⊕ Fin 3)) (j : Fin 3) : ℤ :=
  k (Q.side f j) + k (Q.side f (j + 2)) - k (Q.side f (j + 1))

open Classical in
/-- The key of the edge numbers `k`: the numbers on the pants curves and, for the port `j` of a
pair of pants `p` of the colour `false` and the port `j'` of a pair of pants `p'` of the colour
`true` on the same curve, twice the sum of the corner numbers of the front triangle of `p` at
`j` and of the back triangle of `p'` at `j'`. -/
def coneKey (k : Γ ⊕ P × Fin 3 × Bool → ℤ) : Γ ⊕ (P × Fin 3) × (P × Fin 3) → ℤ
  | inl c => k (inl c)
  | inr q =>
    if Q.colour q.1.1 = false ∧ Q.colour q.2.1 = true ∧ Q.curve q.1.1 q.1.2 = Q.curve q.2.1 q.2.2
    then Q.cornerTwice k (q.1.1, inl false) q.1.2 + Q.cornerTwice k (q.2.1, inl true) q.2.2
    else 0

/-- The key is additive. -/
theorem coneKey_add (k k' : Γ ⊕ P × Fin 3 × Bool → ℤ) :
    Q.coneKey (k + k') = Q.coneKey k + Q.coneKey k' := by
  funext q
  rcases q with c | q
  · rfl
  · simp only [coneKey, Pi.add_apply, cornerTwice]
    split_ifs
    · ring
    · rfl

/-- Twice the corner number, for edge numbers that are sums of corner numbers. -/
theorem cornerTwice_eq {k : Γ ⊕ P × Fin 3 × Bool → ℤ} {x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}
    (hx : ∀ f j, k (Q.side f j) = x f j + x f (j + 1)) (f : P × (Bool ⊕ Fin 3)) (j : Fin 3) :
    Q.cornerTwice k f j = 2 * x f j := by
  have h0 := hx f j
  have h1 := hx f (j + 1)
  have h2 := hx f (j + 2)
  have e1 : j + 1 + 1 = j + 2 := by fin_cases j <;> rfl
  have e2 : j + 2 + 1 = j := by fin_cases j <;> rfl
  rw [e1] at h1
  rw [e2] at h2
  rw [cornerTwice, h0, h1, h2]
  ring

/-- The triangular cone is closed under addition. -/
theorem add_mem_triangularConeVectors {k k' : Γ ⊕ P × Fin 3 × Bool → ℤ}
    (hk : k ∈ Q.triangularConeVectors) (hk' : k' ∈ Q.triangularConeVectors) :
    k + k' ∈ Q.triangularConeVectors := by
  obtain ⟨⟨x, hx, hx0⟩, hpos, htri⟩ := hk
  obtain ⟨⟨x', hx', hx0'⟩, hpos', htri'⟩ := hk'
  refine ⟨⟨x + x', fun f j => ?_, fun p j => ?_⟩, fun c => add_pos (hpos c) (hpos' c),
    fun p j => ?_⟩
  · simp only [Pi.add_apply, hx f j, hx' f j, Nat.cast_add]
    ring
  · simp only [Pi.add_apply, hx0 p j, hx0' p j]
  · have h1 := htri p j
    have h2 := htri' p j
    simp only [Pi.add_apply]
    omega

/-- The edge numbers of the multiplier: `2` on every pants curve and on the arcs of the colour
of their pair of pants, `4` on the other arcs. -/
def omegaVector : Γ ⊕ P × Fin 3 × Bool → ℤ
  | inl _ => 2
  | inr (p, _, b) => if b = Q.colour p then 2 else 4

/-- The corner numbers of the multiplier. -/
def omegaCorner : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ
  | (p, inl b), _ => if b = Q.colour p then 1 else 2
  | (_, inr _), i => if i = 1 then 0 else 2

/-- The edge numbers of the multiplier are the sums of its corner numbers. -/
theorem omegaVector_side (f : P × (Bool ⊕ Fin 3)) (j : Fin 3) :
    Q.omegaVector (Q.side f j) = Q.omegaCorner f j + Q.omegaCorner f (j + 1) := by
  obtain ⟨p, b | i⟩ := f
  · simp only [side, omegaVector, omegaCorner]
    split_ifs <;> rfl
  · fin_cases j <;> simp [side, omegaVector, omegaCorner]

/-- The multiplier lies in the triangular cone. -/
theorem omegaVector_mem : Q.omegaVector ∈ Q.triangularConeVectors :=
  ⟨⟨Q.omegaCorner, Q.omegaVector_side, fun _ _ => rfl⟩, fun _ => by simp [omegaVector],
    fun _ _ => by simp [omegaVector]⟩

variable [Fintype Γ]

/-- Adding the multiplier often enough brings the cone into the triangular cone. -/
theorem exists_nsmul_omegaVector_add_mem {g : Γ ⊕ P × Fin 3 × Bool → ℤ}
    (hg : g ∈ Q.coneVectors) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → N • Q.omegaVector + g ∈ Q.triangularConeVectors := by
  obtain ⟨x, hx, hx0⟩ := hg
  have hnn : ∀ e, 0 ≤ g e := by
    intro e
    rcases e with c | ⟨p, j, b⟩
    · obtain ⟨p, j, -, rfl⟩ := Q.exists_curve_eq c false
      have h1 := hx (p, inr j) 1
      have e1 : Q.side (p, inr j) 1 = inl (Q.curve p j) := by simp [side]
      rw [e1] at h1
      omega
    · have h1 := hx (p, inl b) (if b = Q.colour p then j else Fin.rev j)
      have e1 : Q.side (p, inl b) (if b = Q.colour p then j else Fin.rev j) = inr (p, j, b) := by
        simp only [side]
        split_ifs
        · rfl
        · rw [Fin.rev_rev]
      rw [e1] at h1
      omega
  have hle : ∀ c, g (inl c) ≤ ∑ c', g (inl c') := fun c =>
    Finset.single_le_sum (fun c' _ => hnn (inl c')) (Finset.mem_univ c)
  refine ⟨1 + (∑ c, g (inl c)).toNat, fun N hN => ?_⟩
  have hval : ∀ e', (N • Q.omegaVector + g) e' = (N : ℤ) * Q.omegaVector e' + g e' :=
    fun e' => by rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
  have hcor : ∀ f j, (N • Q.omegaCorner + x) f j = N * Q.omegaCorner f j + x f j :=
    fun f j => by rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  have htwo : ∀ c, Q.omegaVector (inl c) = 2 := fun _ => rfl
  refine ⟨⟨N • Q.omegaCorner + x, fun f j => ?_, fun p j => ?_⟩, fun c => ?_, fun p j => ?_⟩
  · rw [hval, hcor, hcor, Q.omegaVector_side, hx]
    push_cast
    ring
  · rw [hcor, hx0]
    simp [omegaCorner]
  · have h1 := hnn (inl c)
    rw [hval, htwo]
    omega
  · have h1 := hle (Q.curve p j)
    have h2 := hnn (inl (Q.curve p (j + 1)))
    have h3 := hnn (inl (Q.curve p (j + 2)))
    rw [hval, hval, hval, htwo, htwo, htwo]
    omega

variable [Fintype P]

/-- The degree of edge numbers: the total number on the pants curves, then the total number on
all edges, in the lexicographic order. -/
def coneDegree (k : Γ ⊕ P × Fin 3 × Bool → ℤ) : ℕ ×ₗ ℕ :=
  toLex ((∑ c, k (inl c)).toNat, (∑ e, k e).toNat)

omit Q in
/-- The degree is additive on nonnegative edge numbers. -/
theorem coneDegree_add {k k' : Γ ⊕ P × Fin 3 × Bool → ℤ} (hk : 0 ≤ k) (hk' : 0 ≤ k') :
    coneDegree (k + k') = coneDegree k + coneDegree k' := by
  have h1 : 0 ≤ ∑ c, k (inl c) := Finset.sum_nonneg fun c _ => hk (inl c)
  have h2 : 0 ≤ ∑ c, k' (inl c) := Finset.sum_nonneg fun c _ => hk' (inl c)
  have h3 : 0 ≤ ∑ e, k e := Finset.sum_nonneg fun e _ => hk e
  have h4 : 0 ≤ ∑ e, k' e := Finset.sum_nonneg fun e _ => hk' e
  simp only [coneDegree, Pi.add_apply, Finset.sum_add_distrib, Int.toNat_add h1 h2,
    Int.toNat_add h3 h4]
  rfl

omit Q in
/-- The degree is strictly monotone on nonnegative edge numbers. -/
theorem coneDegree_lt {m k : Γ ⊕ P × Fin 3 × Bool → ℤ} (hm : 0 ≤ m) (h : m < k) :
    coneDegree m < coneDegree k := by
  obtain ⟨hle, e₀, he₀⟩ := Pi.lt_def.1 h
  have h1 : 0 ≤ ∑ c, m (inl c) := Finset.sum_nonneg fun c _ => hm (inl c)
  have h2 : ∑ c, m (inl c) ≤ ∑ c, k (inl c) := Finset.sum_le_sum fun c _ => hle (inl c)
  have h3 : 0 ≤ ∑ e, m e := Finset.sum_nonneg fun e _ => hm e
  have h4 : ∑ e, m e < ∑ e, k e :=
    Finset.sum_lt_sum (fun e _ => hle e) ⟨e₀, Finset.mem_univ _, he₀⟩
  rw [coneDegree, coneDegree, Prod.Lex.toLex_lt_toLex]
  by_cases h5 : ∑ c, m (inl c) = ∑ c, k (inl c)
  · right
    refine ⟨by rw [h5], ?_⟩
    change (∑ e, m e).toNat < (∑ e, k e).toNat
    omega
  · left
    change (∑ c, m (inl c)).toNat < (∑ c, k (inl c)).toNat
    omega

end PantsPattern

end Surface

namespace Skein

open Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S] [T2Space S] {P Γ : Type} [Fintype P]
  [Fintype Γ]

/-- **Leading terms of lifts, on the triangulation of a pants pattern.**  Let the closed surface `S`
be triangulated by the closed triangles of a pants pattern `Q`, with one vertex on every pants
curve, and let `lam` be the smooth ideal triangulation of the complement of the vertices by the
same triangles.  Suppose that

* the subsets in normal position with edge numbers in the triangular cone are smooth
  multicurves of `S`;
* if such a subset is isotopic in `S` to a subset in normal position, then its numbers on the
  pants curves are at most those of the other and, when these are equal, its total number is
  at most that of the other;
* two isotopic such subsets have the same key;
* two subsets in normal position with edge numbers in the cone and the same key have the same
  class in the skein algebra;
* every finite set of isotopy classes of smooth multicurves of `S` is carried to classes of
  subsets in normal position with edge numbers in the cone by an automorphism of the skein
  algebra that sends the class of every smooth multicurve to the class of a smooth multicurve.

Then the Kauffman bracket skein algebra of `S` at `A = w⁻²` over a domain has leading terms of
lifts. -/
theorem SkeinAlgebra.nonempty_leadingLift_of_pantsPattern {R : Type*} [CommRing R] [IsDomain R]
    (w : Rˣ) (o : Manifold.Orientation (𝓡∂ 2) S) {V : Set S}
    {T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
    {U : Opens S} {lam : IdealTriangulation U (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
    (hST : IsSmoothClosedTriangulation o T lam) {Q : PantsPattern P Γ} (hQ : T.side = Q.side)
    (htaut : ∀ C k, lam.IsNormalCurve C k → k ∈ Q.triangularConeVectors →
      IsSmoothMulticurve (Subtype.val '' C : Set S))
    (hmin : ∀ C k C' k', lam.IsNormalCurve C k → k ∈ Q.triangularConeVectors →
      lam.IsNormalCurve C' k' → SmoothIsotopic (Subtype.val '' C : Set S) (Subtype.val '' C') →
      (∀ c, k (inl c) ≤ k' (inl c)) ∧ ((∀ c, k (inl c) = k' (inl c)) → ∑ e, k e ≤ ∑ e, k' e))
    (hkey : ∀ C k C' k', lam.IsNormalCurve C k → k ∈ Q.triangularConeVectors →
      lam.IsNormalCurve C' k' → k' ∈ Q.triangularConeVectors →
      SmoothIsotopic (Subtype.val '' C : Set S) (Subtype.val '' C') →
      Q.coneKey k = Q.coneKey k')
    (hbox : ∀ C k C' k', lam.IsNormalCurve C k → k ∈ Q.coneVectors → lam.IsNormalCurve C' k' →
      k' ∈ Q.coneVectors → Q.coneKey k = Q.coneKey k' →
      curveClass o R (w⁻¹ ^ 2) (Subtype.val '' C : Set S) =
        curveClass o R (w⁻¹ ^ 2) (Subtype.val '' C'))
    (hT : ∀ s : Finset (SmoothMulticurveClass S),
      ∃ e : SkeinAlgebra o R (w⁻¹ ^ 2) ≃ₐ[R] SkeinAlgebra o R (w⁻¹ ^ 2),
        (∀ C, IsSmoothMulticurve C → ∃ C' : Set S, IsSmoothMulticurve C' ∧
          e (curveClass o R (w⁻¹ ^ 2) C) = curveClass o R (w⁻¹ ^ 2) C') ∧
        ∀ c ∈ s, ∀ C ∈ c, ∃ (C' : Set U) (k : Γ ⊕ P × Fin 3 × Bool → ℤ),
          lam.IsNormalCurve C' k ∧ k ∈ Q.coneVectors ∧
          e (curveClass o R (w⁻¹ ^ 2) C) = curveClass o R (w⁻¹ ^ 2) (Subtype.val '' C')) :
    Nonempty (GradedDomain.LeadingLift R (SkeinAlgebra o R (w⁻¹ ^ 2))) := by
  classical
  have hside : lam.side = Q.side := hST.side_eq.trans hQ
  have hU : ((U : Set S)ᶜ).Finite := by
    rw [hST.coe_eq, compl_compl]
    exact T.finite_punctures
  obtain ⟨C₀, hC₀⟩ := IdealTriangulation.exists_isNormalCurve_of_cornerNumbers hST.isSmooth
    (k := Q.omegaVector) Q.omegaCorner fun f j => by
      rw [hside]
      exact_mod_cast Q.omegaVector_side f j
  -- the key, in a linearly ordered group
  let e := Fintype.equivFin (Γ ⊕ (P × Fin 3) × (P × Fin 3))
  let κ : (Γ ⊕ P × Fin 3 × Bool → ℤ) →
      Lex (Fin (Fintype.card (Γ ⊕ (P × Fin 3) × (P × Fin 3))) → ℤ) :=
    fun k => toLex fun i => Q.coneKey k (e.symm i)
  have hκ : ∀ k k', κ k = κ k' → Q.coneKey k = Q.coneKey k' := by
    intro k k' h
    funext q
    have h1 := congrFun (toLex.injective h) (e q)
    simpa using h1
  have hκ' : ∀ k k', Q.coneKey k = Q.coneKey k' → κ k = κ k' := fun k k' h => by
    simp only [κ, h]
  refine SkeinAlgebra.nonempty_leadingLift_of_leading_isNormalCurve w o hU lam hST.isSmooth
    PantsPattern.coneDegree (fun k k' hk hk' => PantsPattern.coneDegree_add hk hk')
    (fun m k hm h => PantsPattern.coneDegree_lt hm h) Q.triangularConeVectors Q.coneVectors
    (fun k hk => hk.1) (fun k hk k' hk' => Q.add_mem_triangularConeVectors hk hk') htaut ?_
    κ (fun k k' => ?_)
    (fun C k C' k' hC hk hC' hk' hiso => hκ' _ _ (hkey C k C' k' hC hk hC' hk' hiso))
    (fun C k C' k' hC hk hC' hk' h => hbox C k C' k' hC hk hC' hk' (hκ _ _ h)) hC₀
    Q.omegaVector_mem (fun g hg => Q.exists_nsmul_omegaVector_add_mem hg) hT
  · intro C k C' k' hC hk hC' hiso
    obtain ⟨h1, h2⟩ := hmin C k C' k' hC hk hC' hiso
    have hnn : ∀ c, 0 ≤ k (inl c) := fun c => (hk.2.1 c).le
    have hs : ∑ c, k (inl c) ≤ ∑ c, k' (inl c) := Finset.sum_le_sum fun c _ => h1 c
    have hs0 : 0 ≤ ∑ c, k (inl c) := Finset.sum_nonneg fun c _ => hnn c
    rw [PantsPattern.coneDegree, PantsPattern.coneDegree, Prod.Lex.toLex_le_toLex]
    by_cases h5 : ∑ c, k (inl c) = ∑ c, k' (inl c)
    · right
      refine ⟨by rw [h5], ?_⟩
      have h6 : ∀ c, k (inl c) = k' (inl c) := by
        have := (Finset.sum_eq_sum_iff_of_le fun c _ => h1 c).1 h5
        exact fun c => this c (Finset.mem_univ c)
      have h7 := h2 h6
      change (∑ e, k e).toNat ≤ (∑ e, k' e).toNat
      omega
    · left
      change (∑ c, k (inl c)).toNat < (∑ c, k' (inl c)).toNat
      omega
  · change toLex (fun i => Q.coneKey (k + k') (e.symm i)) =
      toLex (fun i => Q.coneKey k (e.symm i)) + toLex (fun i => Q.coneKey k' (e.symm i))
    rw [Q.coneKey_add]
    rfl

end Skein
