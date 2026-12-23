import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.TangleComplex
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.LevelMap

/-!
# The complex of a marked tangle diagram as one module

For a marking without markless circles the terms of `C(D)` together are the functions of a
resolution and a set of rows. The differentials of the factorizations and of the cube act on them,
and the linear maps of a homological degree between two such modules are the families of maps
between the terms.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open GradedFreeModule MatrixFactorization

/-- A homogeneous map sends homogeneous vectors to homogeneous vectors. -/
lemma GradedFreeModule.IsHomogeneousMap.isHomogeneousVector_apply {σ : Type}
    {M N : GradedFreeModule σ} {f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier} {k : ℤ}
    {q p : ZMod 2} (hf : IsHomogeneousMap f k q) {x : M.Carrier} {d : ℤ}
    (hx : IsHomogeneousVector x d p) : IsHomogeneousVector (f x) (d + k) (p + q) := by
  have h := hf.apply_vectorPart d p x
  rw [hx.vectorPart_eq, if_pos ⟨rfl, rfl⟩] at h
  rw [h]
  exact isHomogeneousVector_vectorPart _ _ _

namespace Marking

variable {b : ℕ} {D D' : VirtualTangleDiagram b} (μ : Marking D) (μ' : Marking D') (n : ℕ)

/-- The chains of all resolutions of a marked diagram together. -/
abbrev StateChain : Type := Finset (Fin D.numCrossings) → Finset (Fin μ.numRows) → μ.Ring

/-- The differentials of the factorizations of the resolutions. -/
def stateTotal : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ.StateChain :=
  LinearMap.pi fun s =>
    ((koszulDifferential (μ.first n s) (μ.second s)).restrictScalars (MvPolynomial (Fin b) ℚ)).comp
      (LinearMap.proj s)

/-- The signed sum of the edges of the cube. -/
def stateEdgeSum : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ.StateChain :=
  LinearMap.pi fun s => ∑ c,
    if EndsAt D s c then
      edgeSign D s c •
        ((μ.neighbourMap n s c).restrictScalars (MvPolynomial (Fin b) ℚ)).comp
          (LinearMap.proj (symmDiff s {c}))
    else 0

lemma stateTotal_apply (v : μ.StateChain) (s : Finset (Fin D.numCrossings)) :
    μ.stateTotal n v s = koszulDifferential (μ.first n s) (μ.second s) (v s) :=
  rfl

lemma stateEdgeSum_apply (v : μ.StateChain) (s : Finset (Fin D.numCrossings)) :
    μ.stateEdgeSum n v s = ∑ c,
      if EndsAt D s c then edgeSign D s c • μ.neighbourMap n s c (v (symmDiff s {c})) else 0 := by
  rw [stateEdgeSum, LinearMap.pi_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> rfl

/-- The quantum degree of a monomial on a set of rows in a resolution. -/
def stateDegree (s : Finset (Fin D.numCrossings)) (S : Finset (Fin μ.numRows))
    (a : μ.InternalMark →₀ ℕ) : ℤ :=
  2 * (a.degree : ℤ) + (∑ r ∈ S, μ.rowDegree n s r) - s.card + quantumShift D n s

/-- A chain of parity `p`, homological degree `i` and quantum degree `j`. -/
def IsStateHomogeneous (v : μ.StateChain) (p : ZMod 2) (i j : ℤ) : Prop :=
  ∀ s S a e, ((v s S).coeff a).coeff e ≠ 0 →
    (S.card : ZMod 2) = p ∧ height D s = i ∧ 2 * (e.degree : ℤ) + μ.stateDegree n s S a = j

/-- The basis of the monomials on the sets of rows of the resolutions. -/
def stateBasis : Module.Basis
    (Σ _ : Finset (Fin D.numCrossings), Σ _ : Finset (Fin μ.numRows), μ.InternalMark →₀ ℕ)
    (MvPolynomial (Fin b) ℚ) μ.StateChain :=
  Pi.basis fun _ => Pi.basis fun _ => basisMonomials μ.InternalMark (MvPolynomial (Fin b) ℚ)

lemma stateBasis_apply (s : Finset (Fin D.numCrossings)) (S : Finset (Fin μ.numRows))
    (a : μ.InternalMark →₀ ℕ) :
    μ.stateBasis ⟨s, S, a⟩ = Pi.single s (Pi.single S (monomial a 1)) := by
  simp [stateBasis, Pi.basis_apply, coe_basisMonomials]

lemma isStateHomogeneous_stateBasis (s : Finset (Fin D.numCrossings)) (S : Finset (Fin μ.numRows))
    (a : μ.InternalMark →₀ ℕ) :
    μ.IsStateHomogeneous n (μ.stateBasis ⟨s, S, a⟩) S.card (height D s)
        (μ.stateDegree n s S a) := by
  classical
  intro t T c e h
  rw [stateBasis_apply] at h
  obtain rfl : t = s := by_contra fun hts => h (by simp [hts])
  rw [Pi.single_eq_same] at h
  obtain rfl : T = S := by_contra fun hTS => h (by simp [hTS])
  rw [Pi.single_eq_same, coeff_monomial] at h
  split at h
  · next hac =>
    subst hac
    rw [coeff_one] at h
    split at h
    · next he => simp [← he]
    · exact absurd rfl h
  · exact absurd (coeff_zero e) h

/-- A linear map of parity `p`, homological degree `k` and quantum degree `q`. -/
def IsStateMap (p : ZMod 2) (k q : ℤ)
    (g : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain) : Prop :=
  ∀ p₀ i j v, μ.IsStateHomogeneous n v p₀ i j →
    μ'.IsStateHomogeneous n (g v) (p₀ + p) (i + k) (j + q)

/-- A map of complexes of factorizations up to homotopy, of parity `p` and quantum degree `q`,
between the chains of two markings. -/
def IsStateMorphism (p : ZMod 2) (q : ℤ)
    (g : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain) : Prop :=
  μ.IsStateMap μ' n p 0 q g ∧
  μ'.stateTotal n ∘ₗ g = (-1 : ℤ) ^ p.val • g ∘ₗ μ.stateTotal n ∧
  ∃ K, μ.IsStateMap μ' n (p + 1) 1 (q - (n + 1)) K ∧
    μ'.stateEdgeSum n ∘ₗ g - g ∘ₗ μ.stateEdgeSum n =
      μ'.stateTotal n ∘ₗ K + (-1 : ℤ) ^ p.val • K ∘ₗ μ.stateTotal n

/-- A map that is null-homotopic as a map of complexes of factorizations up to homotopy. -/
def IsStateNull (p : ZMod 2) (q : ℤ)
    (g : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain) : Prop :=
  ∃ h K, μ.IsStateMap μ' n p (-1) q h ∧
    μ'.stateTotal n ∘ₗ h = (-1 : ℤ) ^ p.val • h ∘ₗ μ.stateTotal n ∧
    μ.IsStateMap μ' n (p + 1) 0 (q - (n + 1)) K ∧
    g = μ'.stateEdgeSum n ∘ₗ h + h ∘ₗ μ.stateEdgeSum n +
      (μ'.stateTotal n ∘ₗ K + (-1 : ℤ) ^ p.val • K ∘ₗ μ.stateTotal n)

/-! ### The terms of one homological degree -/

section Terms

variable {ε : Fin b → Bool} (hε : D.isInward = ε) (hε' : D'.isInward = ε)
  [IsEmpty μ.MarklessCircle] [IsEmpty μ'.MarklessCircle]

/-- The part of a chain in one homological degree. -/
def takeLevel (i : ℤ) :
    μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] (μ.chains n hε i).Carrier :=
  LinearMap.pi (φ := fun _ : μ.Summand n i => Finset (Fin μ.numRows) → μ.Ring)
    fun x => LinearMap.proj x.1.1

omit [IsEmpty μ.MarklessCircle] in
lemma takeLevel_apply (i : ℤ) (v : μ.StateChain) (x : μ.Summand n i) :
    μ.takeLevel n hε i v x = v x.1.1 :=
  rfl

/-- A chain of one homological degree as a chain of all resolutions. -/
def putLevel (i : ℤ) :
    (μ.chains n hε i).Carrier →ₗ[MvPolynomial (Fin b) ℚ] μ.StateChain :=
  LinearMap.pi fun s => if h : height D s = i then
    LinearMap.proj (R := MvPolynomial (Fin b) ℚ)
      (φ := fun _ : μ.Summand n i => Finset (Fin μ.numRows) → μ.Ring) (⟨s, h⟩, isEmptyElim)
    else 0

lemma putLevel_apply (i : ℤ) (v : (μ.chains n hε i).Carrier) (x : μ.Summand n i) :
    μ.putLevel n hε i v x.1.1 = v x := by
  obtain ⟨⟨s, h⟩, e⟩ := x
  obtain rfl : e = isEmptyElim := funext fun f => isEmptyElim f
  rw [putLevel, LinearMap.pi_apply]
  exact LinearMap.congr_fun (dif_pos h) v

lemma putLevel_apply_eq_zero (i : ℤ) (v : (μ.chains n hε i).Carrier)
    {s : Finset (Fin D.numCrossings)} (h : height D s ≠ i) : μ.putLevel n hε i v s = 0 := by
  rw [putLevel, LinearMap.pi_apply]
  exact LinearMap.congr_fun (dif_neg h) v

lemma takeLevel_putLevel (i : ℤ) (v : (μ.chains n hε i).Carrier) :
    μ.takeLevel n hε i (μ.putLevel n hε i v) = v :=
  funext fun x => μ.putLevel_apply n hε i v x

lemma putLevel_takeLevel {i : ℤ} {v : μ.StateChain} (h : ∀ s, height D s ≠ i → v s = 0) :
    μ.putLevel n hε i (μ.takeLevel n hε i v) = v := by
  funext s
  by_cases hs : height D s = i
  · exact μ.putLevel_apply n hε i _ (⟨s, hs⟩, isEmptyElim)
  · rw [μ.putLevel_apply_eq_zero n hε i _ hs, h s hs]

omit [IsEmpty μ.MarklessCircle] in
lemma repr_chains (i : ℤ) (v : (μ.chains n hε i).Carrier) (x : μ.Summand n i)
    (S : Finset (Fin μ.numRows)) (a : μ.InternalMark →₀ ℕ) :
    (μ.chains n hε i).basis.repr v ⟨x, S, a⟩ = ((v x : Finset (Fin μ.numRows) →
        μ.Ring) S).coeff a :=
  rfl

lemma parity_chains (i : ℤ) (x : μ.Summand n i) (S : Finset (Fin μ.numRows))
    (a : μ.InternalMark →₀ ℕ) :
    (μ.chains n hε i).parity ⟨x, S, a⟩ = (S.card : ZMod 2) := by
  show (S.card : ZMod 2) + (Fintype.card μ.MarklessCircle : ZMod 2) = _
  simp

lemma degree_chains (i : ℤ) (x : μ.Summand n i) (S : Finset (Fin μ.numRows))
    (a : μ.InternalMark →₀ ℕ) :
    (μ.chains n hε i).degree ⟨x, S, a⟩ = μ.stateDegree n x.1.1 S a := by
  show -(x.1.1.card : ℤ) + ∑ r ∈ S, μ.rowDegree n x.1.1 r + 2 * (a.degree : ℤ) +
    (quantumShift D n x.1.1 + μ.circleDegree n x.2) = _
  rw [show μ.circleDegree n x.2 = 0 from Fintype.sum_empty _, stateDegree]
  ring

lemma isHomogeneousVector_takeLevel {i j : ℤ} {p : ZMod 2} {v : μ.StateChain}
    (hv : μ.IsStateHomogeneous n v p i j) :
    IsHomogeneousVector (M := (μ.chains n hε i).toGradedFreeModule) (μ.takeLevel n hε i v) j p := by
  rintro ⟨x, S, a⟩ e h
  rw [repr_chains, takeLevel_apply] at h
  obtain ⟨h₁, -, h₃⟩ := hv _ _ _ _ h
  rw [parity_chains, degree_chains]
  exact ⟨h₁, h₃⟩

lemma isStateHomogeneous_putLevel {i j : ℤ} {p : ZMod 2} {v : (μ.chains n hε i).Carrier}
    (hv : IsHomogeneousVector (M := (μ.chains n hε i).toGradedFreeModule) v j p) :
    μ.IsStateHomogeneous n (μ.putLevel n hε i v) p i j := by
  intro s S a e h
  have hs : height D s = i := by_contra fun hs =>
    h (by rw [μ.putLevel_apply_eq_zero n hε i v hs]; simp)
  rw [μ.putLevel_apply n hε i v (⟨s, hs⟩, isEmptyElim)] at h
  obtain ⟨h₁, h₂⟩ := hv ⟨(⟨s, hs⟩, isEmptyElim), S, a⟩ e h
  rw [parity_chains] at h₁
  rw [degree_chains] at h₂
  exact ⟨h₁, hs, h₂⟩

/-- A map of the chains restricted to the terms of two homological degrees. -/
def levelComponent (g : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain) (i i' : ℤ) :
    (μ.chains n hε i).Carrier →ₗ[MvPolynomial (Fin b) ℚ] (μ'.chains n hε' i').Carrier :=
  μ'.takeLevel n hε' i' ∘ₗ g ∘ₗ μ.putLevel n hε i

lemma IsStateMap.isHomogeneousMap_levelComponent {p : ZMod 2} {k q : ℤ}
    {g : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain}
    (hg : μ.IsStateMap μ' n p k q g) (i i' : ℤ) (hi : i + k = i') :
    IsHomogeneousMap (M := (μ.chains n hε i).toGradedFreeModule)
      (N := (μ'.chains n hε' i').toGradedFreeModule) (μ.levelComponent μ' n hε hε' g i i') q p := by
  subst hi
  refine GradedFreeModule.isHomogeneousMap_of_basis fun x => ?_
  have hx := isHomogeneousMap_id (M := (μ.chains n hε i).toGradedFreeModule)
    |>.isHomogeneousVector_basis x
  rw [add_zero, add_zero] at hx
  exact μ'.isHomogeneousVector_takeLevel n hε'
    (hg _ _ _ _ (μ.isStateHomogeneous_putLevel n hε hx))

/-- The map of the chains of given components on the terms. -/
def assemble (k : ℤ)
    (G : ∀ i, (μ.chains n hε i).Carrier →ₗ[MvPolynomial (Fin b) ℚ]
      (μ'.chains n hε' (i + k)).Carrier) :
    μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain :=
  LinearMap.pi fun t =>
    (LinearMap.proj (R := MvPolynomial (Fin b) ℚ)
        (φ := fun _ : μ'.Summand n (height D' t - k + k) => Finset (Fin μ'.numRows) → μ'.Ring)
        (⟨t, (sub_add_cancel _ _).symm⟩, isEmptyElim)) ∘ₗ
      G (height D' t - k) ∘ₗ μ.takeLevel n hε _

omit [IsEmpty μ.MarklessCircle] in
lemma assemble_apply (k : ℤ)
    (G : ∀ i, (μ.chains n hε i).Carrier →ₗ[MvPolynomial (Fin b) ℚ]
      (μ'.chains n hε' (i + k)).Carrier)
    (v : μ.StateChain) (i : ℤ) (y : μ'.Summand n (i + k)) :
    μ.assemble μ' n hε hε' k G v y.1.1 = G i (μ.takeLevel n hε i v) y := by
  obtain ⟨⟨t, ht⟩, e⟩ := y
  obtain rfl : e = isEmptyElim := funext fun f => isEmptyElim f
  obtain rfl : i = height D' t - k := by omega
  rfl

lemma levelComponent_assemble (k : ℤ)
    (G : ∀ i, (μ.chains n hε i).Carrier →ₗ[MvPolynomial (Fin b) ℚ]
      (μ'.chains n hε' (i + k)).Carrier) (i : ℤ) :
    μ.levelComponent μ' n hε hε' (μ.assemble μ' n hε hε' k G) i (i + k) = G i :=
  LinearMap.ext fun v => funext fun y =>
    (μ.assemble_apply μ' n hε hε' k G _ i y).trans
      (by rw [μ.takeLevel_putLevel n hε i v])

lemma isStateMap_assemble {p : ZMod 2} {k q : ℤ}
    (G : ∀ i, (μ.chains n hε i).Carrier →ₗ[MvPolynomial (Fin b) ℚ]
      (μ'.chains n hε' (i + k)).Carrier)
    (hG : ∀ i, IsHomogeneousMap (M := (μ.chains n hε i).toGradedFreeModule)
      (N := (μ'.chains n hε' (i + k)).toGradedFreeModule) (G i) q p) :
    μ.IsStateMap μ' n p k q (μ.assemble μ' n hε hε' k G) := by
  intro p₀ i j v hv
  have hz : ∀ i', i' ≠ i → μ.takeLevel n hε i' v = 0 := fun i' hi' => funext fun x => by
    rw [takeLevel_apply]
    show v x.1.1 = 0
    refine funext fun S => MvPolynomial.ext _ _ fun a => MvPolynomial.ext _ _ fun e => ?_
    by_contra h
    exact hi' (x.1.2.symm.trans (hv x.1.1 S a e (by simpa using h)).2.1)
  have hput : μ.assemble μ' n hε hε' k G v =
      μ'.putLevel n hε' (i + k) (G i (μ.takeLevel n hε i v)) := by
    funext t
    by_cases ht : height D' t = i + k
    · exact (μ.assemble_apply μ' n hε hε' k G v i (⟨t, ht⟩, isEmptyElim)).trans
        (μ'.putLevel_apply n hε' (i + k) _ (⟨t, ht⟩, isEmptyElim)).symm
    · refine Eq.trans ?_ (μ'.putLevel_apply_eq_zero n hε' (i + k) _ ht).symm
      show G (height D' t - k) (μ.takeLevel n hε _ v) _ = _
      rw [hz _ (by omega), map_zero]
      rfl
  rw [hput]
  exact μ'.isStateHomogeneous_putLevel n hε'
    ((hG i).isHomogeneousVector_apply (μ.isHomogeneousVector_takeLevel n hε hv))

/-- A map of a homological degree is assembled from its components. -/
lemma IsStateMap.assemble_levelComponent {p : ZMod 2} {k q : ℤ}
    {g : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain}
    (hg : μ.IsStateMap μ' n p k q g) :
    μ.assemble μ' n hε hε' k (fun i => μ.levelComponent μ' n hε hε' g i (i + k)) = g := by
  refine μ.stateBasis.ext fun ⟨s, S, a⟩ => funext fun t => ?_
  have hb := μ.isStateHomogeneous_stateBasis n s S a
  obtain ⟨i, hi⟩ : ∃ i, height D' t = i + k := ⟨height D' t - k, by ring⟩
  refine (μ.assemble_apply μ' n hε hε' k _ _ i (⟨t, hi⟩, isEmptyElim)).trans ?_
  show g (μ.putLevel n hε i (μ.takeLevel n hε i (μ.stateBasis ⟨s, S, a⟩))) t = _
  by_cases hs : height D s = i
  · rw [μ.putLevel_takeLevel n hε fun u hu => ?_]
    rw [stateBasis_apply, Pi.single_eq_of_ne]
    rintro rfl
    exact hu hs
  · have h0 : μ.takeLevel n hε i (μ.stateBasis ⟨s, S, a⟩) = 0 := funext fun x => by
      rw [takeLevel_apply, stateBasis_apply, Pi.single_eq_of_ne]
      · rfl
      · rintro h
        exact hs (h ▸ x.1.2)
    rw [h0, map_zero, map_zero]
    refine funext fun T => MvPolynomial.ext _ _ fun c => MvPolynomial.ext _ _ fun e => ?_
    by_contra h
    exact hs (by have := (hg _ _ _ _ hb t T c e (by simpa using Ne.symm h)).2.1; omega)

/-- The differential of the terms is that of the resolutions. -/
lemma takeLevel_stateTotal (i : ℤ) (v : μ.StateChain) :
    μ.takeLevel n hε i (μ.stateTotal n v) =
      (μ.chains n hε i).differential (μ.takeLevel n hε i v) := by
  funext x
  show μ.stateTotal n v x.1.1 = (μ.summand n hε i x).differential (v x.1.1)
  have h : (Fintype.card μ.MarklessCircle : ZMod 2) = 0 := by simp
  exact (LinearMap.congr_fun ((MatrixFactorization.shift_differential (μ.koszulPart n hε x.1.1)
    _ (quantumShift D n x.1.1 + μ.circleDegree n x.2)).trans (if_pos h)) (v x.1.1)).symm

omit [IsEmpty μ.MarklessCircle] in
/-- The differential of the cube is the signed sum of its edges. -/
lemma takeLevel_stateEdge (i : ℤ) (v : μ.StateChain) :
    μ.takeLevel n hε (i + 1) (μ.stateEdgeSum n v) =
      μ.cubeMap n hε i (μ.takeLevel n hε i v) := by
  funext y
  rw [takeLevel_apply, stateEdgeSum_apply]
  refine Eq.trans ?_ (μ.cubeMap_apply n hε i _ y).symm
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> rfl

lemma putLevel_differential (i : ℤ) (v : (μ.chains n hε i).Carrier) :
    μ.putLevel n hε i ((μ.chains n hε i).differential v) = μ.stateTotal n
        (μ.putLevel n hε i v) := by
  conv_lhs => rw [← μ.takeLevel_putLevel n hε i v]
  rw [← takeLevel_stateTotal, μ.putLevel_takeLevel n hε fun s hs => ?_]
  rw [stateTotal_apply, μ.putLevel_apply_eq_zero n hε i v hs, map_zero]

lemma putLevel_cubeMap (i : ℤ) (v : (μ.chains n hε i).Carrier) :
    μ.putLevel n hε (i + 1) (μ.cubeMap n hε i v) = μ.stateEdgeSum n (μ.putLevel n hε i v) := by
  conv_lhs => rw [← μ.takeLevel_putLevel n hε i v]
  rw [← takeLevel_stateEdge, μ.putLevel_takeLevel n hε fun s hs => ?_]
  rw [stateEdgeSum_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  split_ifs with h
  · rw [μ.putLevel_apply_eq_zero n hε i v fun h' => hs (by rw [height_symmDiff h, h']), map_zero,
      smul_zero]
  · rfl

end Terms

end Marking

end Canon.LinkHomology.KhovanovRozansky

end
