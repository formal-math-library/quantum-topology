/-
The integrand of a Feynman amplitude is the form of a graph with named slots.
-/
import Canon.Lemmas.StatementNotions.AxelrodSinger.GrassmannTrace
import Canon.Lemmas.StatementNotions.AxelrodSinger.SlotNames

/-!
# The integrand of a Feynman amplitude

The Feynman amplitude of a trivalent graph puts the indices of the Lie algebra in a Grassmann
algebra.  Give each end of an edge a slot at its vertex.  Then the integrand is the form of the
graph with these named slots, up to the factor `(-36)^n`: the product over the edges is expanded
over the colourings of the slots by a basis of the Lie algebra, and each colouring is contracted
with the structure constants.

## Main results

* `StatementNotions.AxelrodSinger.sum_totalTrace_eq_graphForm`: the two integrands.
-/

open Module Gauge Gauge.AxelrodSinger Jacobi
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.AxelrodSinger

/-- The sign of a permutation carried over by two bijections. -/
theorem sign_equivCongr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e f : α ≃ β) (σ : Equiv.Perm α) :
    Equiv.Perm.sign (Equiv.equivCongr e f σ : Equiv.Perm β) =
      Equiv.Perm.sign σ * Equiv.Perm.sign (e.trans f.symm) := by
  have h : Equiv.equivCongr e f σ = (e.symm.trans (σ.trans (e.trans f.symm).symm)).trans e := by
    ext x
    simp
  rw [h, Equiv.Perm.sign_symm_trans_trans, Equiv.Perm.sign_trans, Equiv.Perm.sign_symm, mul_comm]

/-- A product over the edges of a graph, written by the ends of the edges. -/
theorem prod_tailSlots {m : ℕ} {D : Diagram (Fin m) Empty} {κ : Type*} [Fintype κ]
    (β : κ × Fin 2 ≃ Fin m × Fin 3) (hD : ∀ e, D.slotPair (β (e, 0)) = β (e, 1))
    {f : Fin m × Fin 3 → ℝ} (hf : ∀ h, f (D.slotPair h) = f h) :
    ∏ h ∈ D.tailSlots, f h = ∏ e, f (β (e, 0)) := by
  have hD' : ∀ e, D.slotPair (β (e, 1)) = β (e, 0) := fun e => by
    rw [← hD, slotPair_slotPair]
  refine Finset.prod_nbij' (fun h => (β.symm h).1)
    (fun e => if β (e, 0) ∈ D.tailSlots then β (e, 0) else β (e, 1)) (fun _ _ => Finset.mem_univ _)
    (fun e _ => ?_) (fun h hh => ?_) (fun e _ => ?_) fun h hh => ?_
  · split_ifs with h
    · exact h
    · rwa [← hD, slotPair_mem_tailSlots]
  · obtain ⟨⟨e, k⟩, rfl⟩ := β.surjective h
    fin_cases k
    · simpa using hh
    · have h1 := mt (slotPair_mem_tailSlots D (β (e, 1))).1 (not_not.2 hh)
      rw [hD'] at h1
      simp [h1]
  · split_ifs <;> simp
  · obtain ⟨⟨e, k⟩, rfl⟩ := β.surjective h
    fin_cases k
    · simp
    · exact (congrArg f (hD e)).symm.trans ((hf _).trans (by simp))

/-- The component of a vector of the frame in the factor of a vertex. -/
theorem frameVector_apply {n : ℕ} (u : Fin (2 * n) × Fin 3 → EuclideanSpace ℝ (Fin 3))
    (h : Fin (3 * n) × Fin 2) (t : Fin (2 * n)) :
    frameVector u h t = Diagram.slotVector t u (standardSlot n h) :=
  (Pi.single_apply _ _ _).trans (if_congr eq_comm rfl rfl)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] {B : LinearMap.BilinForm ℝ E}
  {N V : ℕ}

/-- The contraction of a product over the edges, expanded over the terms of the factors. -/
theorem totalTrace_prod_sum (T : Basis (Fin N) ℝ E) {m : ℕ} {κ : Type*} [Fintype κ]
    (k : Fin m → κ → ℝ) (z : Fin m → κ → ExteriorAlgebra ℝ (Fin V → E)) :
    totalTrace I G B T (List.ofFn fun e => ∑ p, k e p • z e p).prod =
      ∑ r : Fin m → κ,
        (∏ e, k e (r e)) * totalTrace I G B T (List.ofFn fun e => z e (r e)).prod := by
  let F : ExteriorAlgebra ℝ (Fin V → E) →ₗ[ℝ] ℝ := ExteriorAlgebra.algebraMapInv.toLinearMap ∘ₗ
    (List.ofFn fun i : Fin V => vertexTrace I G B T i).prod
  let μ := F.compMultilinearMap (MultilinearMap.mkPiAlgebraFin ℝ m (ExteriorAlgebra ℝ (Fin V → E)))
  have hμ : ∀ f, totalTrace I G B T (List.ofFn f).prod = μ f := fun f => rfl
  rw [hμ, μ.map_sum]
  exact Finset.sum_congr rfl fun r _ => (μ.map_smul_univ (fun e => k e (r e)) _).trans rfl

variable {M : Type*} [TopologicalSpace M] {P : PrincipalBundle G M}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}

/-- On an edge from a vertex to itself only the part of the smooth part antisymmetric in the indices
matters, so the form on every edge is read from the kernel `L`. -/
theorem edgeForm_eq {T : Basis (Fin N) ℝ E}
    (hdiag : ∀ (p : P.E) (v w : EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
      L p p ![(v, v), (w, w)] ξ ζ = (ρ p ![v, w] ξ ζ - ρ p ![v, w] ζ ξ) / 2)
    (q : M → P.E) (x : Fin V → M) (i j : Fin V) (w w' : Fin V → EuclideanSpace ℝ (Fin 3)) :
    edgeForm T L ρ q x i j w w' = ∑ p : Fin N × Fin N,
      (2⁻¹ * L (q (x i)) (q (x j)) ![(w i, w j), (w' i, w' j)] (T p.1) (T p.2)) •
        (vertexGenerator T i p.1 * vertexGenerator T j p.2) := by
  simp only [mul_smul, ← Finset.smul_sum, Fintype.sum_prod_type]
  rcases eq_or_ne i j with rfl | hij
  · have h : ∑ a, ∑ b, ρ (q (x i)) ![w i, w' i] (T b) (T a) •
          (vertexGenerator T i a * vertexGenerator T i b) =
        -∑ a, ∑ b, ρ (q (x i)) ![w i, w' i] (T a) (T b) •
          (vertexGenerator T i a * vertexGenerator T i b) := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib, ← smul_neg]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => congrArg _ ?_
      exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    simp only [edgeForm, if_true, hdiag, div_eq_inv_mul, mul_sub, sub_smul, mul_smul,
      Finset.sum_sub_distrib, ← Finset.smul_sum, h]
    module
  · simp only [edgeForm, if_neg hij]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [FiniteDimensional ℝ E]
  [LieGroup I ∞ G] {T : Basis (Fin (finrank ℝ E)) ℝ E} {n : ℕ}

/-- The integrand of the Feynman amplitude is `(-36)^n` times the form of the graph with named
slots. Here `β` gives to each end of an edge its slot. -/
theorem sum_totalTrace_eq_graphForm
    (hB : ∀ x y, B x y = B y x) (hinv : IsInvariantUnderAdjointAction I G B)
    (hT : ∀ a b, B (T a) (T b) = if a = b then 1 else 0)
    (hanti : ∀ p q : P.E, P.proj p ≠ P.proj q → ∀ (v : Fin 2 → EuclideanSpace ℝ (Fin 3)
      × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E), L q p (fun i => (v i).swap) ζ ξ = -L p q v ξ ζ)
    (hdiag : ∀ (p : P.E) (v w : EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
      L p p ![(v, v), (w, w)] ξ ζ = (ρ p ![v, w] ξ ζ - ρ p ![v, w] ζ ξ) / 2)
    {q : M → P.E} (hq : ∀ x, P.proj (q x) = x)
    (β : Fin (3 * n) × Fin 2 ≃ Fin (2 * n) × Fin 3) {D : Diagram (Fin (2 * n)) Empty}
    (hD : ∀ e, D.slotPair (β (e, 0)) = β (e, 1)) {x : Fin (2 * n) → M} (hx : Function.Injective x)
    (u : Fin (2 * n) × Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    ∑ σ : Equiv.Perm (Fin (3 * n) × Fin 2), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      totalTrace I G B T (List.ofFn fun e : Fin (3 * n) => edgeForm T L ρ q x (β (e, 0)).1
        (β (e, 1)).1 (frameVector u (σ (e, 0))) (frameVector u (σ (e, 1)))).prod =
      (-36) ^ n * graphForm I D B T L q x fun a t => Diagram.slotVector t u a := by
  have hbr := isBracketTensor_structureConstant (G := G) hB hinv hT
  have hbc : ∀ a b c, bracketConstant I G B T a b c = structureConstant I (G := G) B T a b c :=
    fun a b c => (hB _ _).trans (hbr.cycle c a b)
  -- the value of the kernel on the edge with the end `h`
  let F : (Fin (2 * n) × Fin 3 → Fin (finrank ℝ E)) → Equiv.Perm (Fin (2 * n) × Fin 3) →
      Fin (2 * n) × Fin 3 → ℝ := fun c τ h =>
    L (q (x h.1)) (q (x (D.slotPair h).1))
      ![(Diagram.slotVector h.1 u (τ h), Diagram.slotVector (D.slotPair h).1 u (τ h)),
        (Diagram.slotVector h.1 u (τ (D.slotPair h)),
          Diagram.slotVector (D.slotPair h).1 u (τ (D.slotPair h)))]
      (T (c h)) (T (c (D.slotPair h)))
  have hF : ∀ c τ h, F c τ (D.slotPair h) = F c τ h := fun c τ h => by
    have hswap : ∀ (p p' : P.E) (a b : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
        (ξ ζ : E), L p p' ![b, a] ξ ζ = -L p p' ![a, b] ξ ζ := fun p p' a b ξ ζ => by
      rw [ContinuousAlternatingMap.vec2_eq_neg_swap (V := E →L[ℝ] E →L[ℝ] ℝ) (L p p')]
      rfl
    simp only [F, slotPair_slotPair]
    by_cases hv : (D.slotPair h).1 = h.1
    · rw [hv, hswap, hdiag, hdiag]
      ring
    · have h1 := hanti (q (x h.1)) (q (x (D.slotPair h).1))
        (by simpa only [hq] using hx.ne (Ne.symm hv))
      exact (hswap _ _ _ _ _ _).trans (neg_eq_iff_eq_neg.2 ((congrArg
        (fun v => L (q (x (D.slotPair h).1)) (q (x h.1)) v (T (c (D.slotPair h))) (T (c h)))
        (funext fun k => by fin_cases k <;> rfl)).trans (h1 ![_, _] _ _)))
  have hterm : ∀ σ : Equiv.Perm (Fin (3 * n) × Fin 2),
      totalTrace I G B T (List.ofFn fun e : Fin (3 * n) => edgeForm T L ρ q x (β (e, 0)).1
        (β (e, 1)).1 (frameVector u (σ (e, 0))) (frameVector u (σ (e, 1)))).prod =
      ∑ c, ((2 ^ (3 * n))⁻¹ * ∏ h ∈ D.tailSlots, F c (Equiv.equivCongr β (standardSlot n) σ) h) *
        ((-36) ^ n * ((Equiv.Perm.sign (β.trans (standardSlot n).symm) : ℤ) : ℝ) *
          ∏ v, structureConstant I (G := G) B T (c (v, 0)) (c (v, 1)) (c (v, 2))) := fun σ => by
    simp only [edgeForm_eq hdiag]
    refine (totalTrace_prod_sum T _ _).trans ?_
    let Θ : (Fin (2 * n) × Fin 3 → Fin (finrank ℝ E)) ≃
        (Fin (3 * n) → Fin (finrank ℝ E) × Fin (finrank ℝ E)) :=
      ((Equiv.arrowCongr β.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)).trans
        (Equiv.piCongrRight fun _ => finTwoArrowEquiv _)
    refine (Equiv.sum_comp Θ _).symm.trans (Finset.sum_congr rfl fun c _ => ?_)
    have hΘ : ∀ e, Θ c e = (c (β (e, 0)), c (β (e, 1))) := fun e => rfl
    have hτ : ∀ h, Equiv.equivCongr β (standardSlot n) σ (β h) = standardSlot n (σ h) := by simp
    simp only [hΘ]
    congr 1
    · rw [prod_tailSlots β hD (hF c _), Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, inv_pow]
      refine congrArg _ (Finset.prod_congr rfl fun e _ => ?_)
      simp only [F, hD, frameVector_apply, hτ]
    · refine (totalTrace_prod (fun a b d => ?_) β c).trans (by simp only [hbc])
      rw [hbc, hbc, hbc]
      exact ⟨(hbr.cycle b a d).trans (hbr.swap a d b), (hbr.cycle a b d).symm⟩
  have hcard : D.tailSlots.card = 3 * n := by
    have h := prod_tailSlots β hD (f := fun _ => 2) fun _ => rfl
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    exact Nat.pow_right_injective le_rfl (by exact_mod_cast h)
  have hgraph : graphForm I D B T L q x (fun a t => Diagram.slotVector t u a) =
      ∑ c, (∏ v, structureConstant I (G := G) B T (c (v, 0)) (c (v, 1)) (c (v, 2))) *
        ((2 ^ (3 * n))⁻¹ * ∑ τ : Equiv.Perm (Fin (2 * n) × Fin 3),
          ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ h ∈ D.tailSlots, F c τ h) := by
    simp only [graphForm, Diagram.edgeWedge, hcard]
    rfl
  simp only [hgraph, ← Equiv.sum_comp (Equiv.equivCongr β (standardSlot n)), sign_equivCongr,
    hterm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun σ _ => ?_
  push_cast
  ring

end StatementNotions.AxelrodSinger

end
