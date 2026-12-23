/-
Spin-c structures with every characteristic class, from an integral lift of the sign of the frames.
-/
import Canon.Lemmas.Manifold.CechDeRham.BallCover
import Canon.Lemmas.Manifold.CechDeRham.Evaluation
import Canon.Lemmas.Manifold.HermitianLineConnection.ChernSquare
import Canon.Lemmas.Manifold.SpincFour.Existence.FrameCover
import Canon.Lemmas.Manifold.SpincFour.Existence.LiftCriterion
import Canon.Lemmas.SingularCohomology.IntegralClasses
import Canon.Manifold.Diagonalisation.Proofs.IntersectionForm

/-!
# Every characteristic class is a first Chern class

Let the sign of the lifts of the changes of frames be, on nearby triples of points, the reduction
of an integral cocycle, with class `c₀`.  Every class `c₀ + 2 e` gives a spin-c structure with a
connection whose Chern form is the form of a cocycle of that class, so `c₁² = Q(c₀+2e, c₀+2e)`.
If two such squares differ by a multiple of eight then `c₀` is characteristic, and by unimodularity
the classes `c₀ + 2 e` are all the characteristic ones.

## Main results

* `BordismB.ClosedOrientedManifold.exists_isChernSquare_of_lift`: the characteristic classes.
* `BordismB.ClosedOrientedManifold.exists_isChernSquare_of_parity`: the same from the parity of
  the products with torsion classes.
-/

open Bundle Set Metric AlgebraicTopology CechDeRham Manifold
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.ClosedOrientedManifold

open Manifold.SpincStructureFour

variable {M : ClosedOrientedManifold (2 + 2)}
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M.carrier => TangentSpace (𝓡 4) x)}

/-- A lift of the sign gives, for every integral cocycle `Ψ`, a spin-c structure and a connection
whose Chern square is the square of the class of `Φ + 2 Ψ`, for one cocycle `Φ`. -/
theorem exists_cocycle_forall_isChernSquare (R : CechDeRham.Retract 4 M.carrier)
    {W : M.carrier → Set M.carrier} {sgn : M.carrier → M.carrier → M.carrier → ZMod 2}
    (hW : ∀ p, IsOpen (W p) ∧ p ∈ W p)
    (hlift : ∀ (ι : Type) (pt : ι → M.carrier) (O : ι → Set M.carrier), (∀ i, IsOpen (O i)) →
      (∀ i, ∃ z, pt i ∈ W z ∧ O i ⊆ W z) →
        ∃ L : Existence.FrameLifts g M.orientation ι, L.baseSet = O ∧
          ∀ i j k, (O i ∩ O j ∩ O k).Nonempty → L.sign i j k = sgn (pt i) (pt j) (pt k))
    {δ : ℝ} (hδ : 0 < δ) {n₀ : (Fin 3 → M.carrier) → ℤ}
    (hn : ∀ v, R.Near δ v → coboundary n₀ v = 0)
    (hpar : ∀ v, R.Near δ v → (n₀ v : ZMod 2) = sgn (v 0) (v 1) (v 2))
    {β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ M.carrier ℤ 2)}
    (hβ : M.IsCupPairing ℤ β) :
    ∃ Φ : singularCocyclesB ℤ M.carrier ℤ 2, ∀ Ψ : singularCocyclesB ℤ M.carrier ℤ 2,
      ∃ (S : SpincStructureFour g M.orientation) (A : DeterminantConnection S),
        A.lineConnection.IsChernSquare M.orientation
          (β (Submodule.Quotient.mk (Φ + (2 : ℤ) • Ψ))
            (Submodule.Quotient.mk (Φ + (2 : ℤ) • Ψ)) : ℝ) := by
  have : Nonempty M.carrier := ⟨R.proj 0⟩
  obtain ⟨δ₁, hδ₁, hball⟩ := R.exists_ball_subset hW
  set δ₀ := min δ R.radius with hδ₀
  have hδ₀pos : 0 < δ₀ := lt_min hδ R.radius_pos
  obtain ⟨e, he, hea⟩ := R.exists_cocycle_eq_toSingular hδ₀pos n₀
    fun v hv => hn v (hv.mono (min_le_left _ _))
  obtain ⟨δ₂, hδ₂, hδ₂r, hstr⟩ := R.exists_isSmallSimplex_straight hδ₀pos
  set r := min (min δ₁ δ₂) δ₀ / 2 with hr
  have hrpos : 0 < r := half_pos (lt_min (lt_min hδ₁ hδ₂) hδ₀pos)
  have hr₂ : 2 * r ≤ δ₂ := by
    rw [hr]; linarith [min_le_left (min δ₁ δ₂) δ₀, min_le_right δ₁ δ₂]
  have hr₁ : r ≤ δ₁ := by
    rw [hr]; linarith [min_le_left (min δ₁ δ₂) δ₀, min_le_left δ₁ δ₂]
  have hr₀ : 2 * r ≤ δ := by
    rw [hr]; linarith [min_le_right (min δ₁ δ₂) δ₀, min_le_left δ R.radius]
  refine ⟨⟨e, he⟩, fun Ψ => ?_⟩
  set χ : singularCochain M.carrier ℤ 2 := e + (2 : ℤ) • Ψ.1 with hχdef
  have hχ : χ ∈ singularCocyclesB ℤ M.carrier ℤ 2 :=
    Submodule.add_mem _ he (Submodule.smul_mem _ _ Ψ.2)
  obtain ⟨ι, _, p, ρ, hρ, hp⟩ := R.exists_isPartition hrpos
  set O : ι → Set M.carrier := fun i => R.emb ⁻¹' ball (R.emb (p i)) r with hO
  obtain ⟨L, hLO, hLs⟩ := hlift ι p O
    (fun i => isOpen_ball.preimage R.smooth_emb.continuous) fun i => by
      obtain ⟨z, hz⟩ := hball (p i)
      exact ⟨z, hz (mem_ball_self hδ₁), fun y hy => hz (ball_subset_ball hr₁ hy)⟩
  have hnear : ∀ {k : ℕ} (a : Fin k → ι) (x : M.carrier), (∀ i, x ∈ L.baseSet (a i)) →
      R.Near (2 * r) (p ∘ a) := by
    intro k a x hx i j
    have hi : x ∈ O (a i) := hLO ▸ hx i
    have hj : x ∈ O (a j) := hLO ▸ hx j
    calc dist (R.emb (p (a i))) (R.emb (p (a j)))
        ≤ dist (R.emb x) (R.emb (p (a i))) + dist (R.emb x) (R.emb (p (a j))) :=
          dist_triangle_left _ _ _
      _ < 2 * r := by linarith [mem_ball.1 (mem_preimage.1 hi), mem_ball.1 (mem_preimage.1 hj)]
  set nn : ι → ι → ι → ℤ := fun i j k => R.pull χ ![p i, p j, p k] with hnn
  have hlifts : Existence.IsLift L ρ univ nn := by
    refine ⟨hρ, fun i x hx => hLO ▸ mem_preimage.2 (mem_ball.2 (hp i x hx)), isOpen_univ, ?_, ?_⟩
    · intro i j k x _ hi hj hk
      have hv := hnear ![i, j, k] x (fun l => by fin_cases l <;> assumption)
      rw [comp_vec_three] at hv
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [hLs i j k ⟨x, ⟨hLO ▸ hi, hLO ▸ hj⟩, hLO ▸ hk⟩]
      refine Eq.trans ?_ (hpar _ (hv.mono hr₀))
      rw [← R.pull_toSingular n₀ (hv.mono (hr₂.trans hδ₂r))]
      simp [hnn, hχdef, Retract.pull, h2, hea _ (hstr 2 _ (hv.mono hr₂))]
    · intro i j k l x _ hi hj hk hl
      have hv := hnear ![i, j, k, l] x (fun m => by fin_cases m <;> assumption)
      have h0 := R.coboundary_pull_eq_zero hχ (hv.mono (hr₂.trans hδ₂r))
      rw [coboundary, Fin.sum_univ_four] at h0
      have e0 : Fin.removeNth (0 : Fin 4) (p ∘ ![i, j, k, l]) = ![p j, p k, p l] := by
        funext m; fin_cases m <;> rfl
      have e1 : Fin.removeNth (1 : Fin 4) (p ∘ ![i, j, k, l]) = ![p i, p k, p l] := by
        funext m; fin_cases m <;> rfl
      have e2 : Fin.removeNth (2 : Fin 4) (p ∘ ![i, j, k, l]) = ![p i, p j, p l] := by
        funext m; fin_cases m <;> rfl
      have e3 : Fin.removeNth (3 : Fin 4) (p ∘ ![i, j, k, l]) = ![p i, p j, p k] := by
        funext m; fin_cases m <;> rfl
      rw [e0, e1, e2, e3] at h0
      norm_num at h0
      simp only [hnn]
      linarith
  refine ⟨hlifts.toStructure, hlifts.toConnection,
    (hlifts.hasCurvature.isChernSquare_iff _ _).2 ?_⟩
  obtain ⟨z, hz⟩ := M.exists_isFundamentalCycle
  have hform : cochainForm (𝓡 4) ρ 2 (Existence.realCochain nn) =
      R.form ρ p (intCochain χ) := by
    refine congrArg (cochainForm (𝓡 4) ρ 2) (funext fun t => ?_)
    show ((R.pull χ ![p (t 0), p (t 1), p (t 2)] : ℤ) : ℝ) = ((R.pull χ (p ∘ t) : ℤ) : ℝ)
    rw [show p ∘ t = ![p (t 0), p (t 1), p (t 2)] by funext m; fin_cases m <;> rfl]
  have hreal : singularCoboundary ℝ M.carrier ℝ 2 (intCochain χ) = 0 :=
    mem_singularCocycles_iff.1 (intCochain_mem_singularCocycles hχ)
  rw [hform, R.integral_wedgeForms_form M.orientation hρ hp (hr₂.trans hδ₂r) hreal hreal hz,
    cochainCup_intCochain, linearCombination_intCochain,
    ← IsCupPairing.apply_mk_mk (k := 2) hβ hz ⟨χ, hχ⟩ ⟨χ, hχ⟩]
  rfl

/-- **Every characteristic class is a first Chern class**: if the sign of the lifts of the changes
of frames lifts to an integral cocycle and Chern squares differ by multiples of eight, every
characteristic class has a spin-c structure and a connection with `c₁² = Q(w, w)`. -/
theorem exists_isChernSquare_of_lift (R : CechDeRham.Retract 4 M.carrier)
    {W : M.carrier → Set M.carrier} {sgn : M.carrier → M.carrier → M.carrier → ZMod 2}
    (hW : ∀ p, IsOpen (W p) ∧ p ∈ W p)
    (hlift : ∀ (ι : Type) (pt : ι → M.carrier) (O : ι → Set M.carrier), (∀ i, IsOpen (O i)) →
      (∀ i, ∃ z, pt i ∈ W z ∧ O i ⊆ W z) →
        ∃ L : Existence.FrameLifts g M.orientation ι, L.baseSet = O ∧
          ∀ i j k, (O i ∩ O j ∩ O k).Nonempty → L.sign i j k = sgn (pt i) (pt j) (pt k))
    {δ : ℝ} (hδ : 0 < δ) {n₀ : (Fin 3 → M.carrier) → ℤ}
    (hn : ∀ v, R.Near δ v → coboundary n₀ v = 0)
    (hpar : ∀ v, R.Near δ v → (n₀ v : ZMod 2) = sgn (v 0) (v 1) (v 2))
    (hidx : ∀ (S S' : SpincStructureFour g M.orientation) (A : DeterminantConnection S)
      (A' : DeterminantConnection S') (q q' : ℝ),
      A.lineConnection.IsChernSquare M.orientation q →
        A'.lineConnection.IsChernSquare M.orientation q' → ∃ k : ℤ, q' - q = 8 * k)
    {Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ M.carrier ℤ 2 ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2))}
    (hQ : M.IsCupPairing ℤ (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)))
    {w : singularCohomologyB ℤ M.carrier ℤ 2 ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2)}
    (hw : ∀ x, Even (Q w x + Q x x)) :
    ∃ (S : SpincStructureFour g M.orientation) (A : DeterminantConnection S),
      A.lineConnection.IsChernSquare M.orientation (Q w w : ℝ) := by
  obtain ⟨Φ, hΦ⟩ := exists_cocycle_forall_isChernSquare R hW hlift hδ hn hpar hQ
  set c := Submodule.mkQ (Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2))
    (Submodule.Quotient.mk Φ) with hc
  have hsq : ∀ x, ∃ (S : SpincStructureFour g M.orientation) (A : DeterminantConnection S),
      A.lineConnection.IsChernSquare M.orientation
        ((Q (c + (2 : ℤ) • x) (c + (2 : ℤ) • x) : ℤ) : ℝ) := by
    intro x
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨Ψ, rfl⟩ := singularCohomologyB.exists_mk_eq a
    obtain ⟨S, A, hA⟩ := hΦ Ψ
    refine ⟨S, A, ?_⟩
    rw [hc]
    exact hA
  have hexp : ∀ x, Q (c + (2 : ℤ) • x) (c + (2 : ℤ) • x) = Q c c + 4 * Q c x + 4 * Q x x := by
    intro x
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      intersectionForm_comm hQ x c]
    ring
  have hchar : ∀ x, Even (Q c x + Q x x) := fun x => by
    obtain ⟨S, A, hA⟩ := hsq 0
    obtain ⟨S', A', hA'⟩ := hsq x
    obtain ⟨k, hk⟩ := hidx S S' A A' _ _ hA hA'
    have hk' : Q (c + (2 : ℤ) • x) (c + (2 : ℤ) • x) -
        Q (c + (2 : ℤ) • (0 : _)) (c + (2 : ℤ) • 0) = 8 * k := by exact_mod_cast hk
    rw [hexp, hexp, map_zero, map_zero] at hk'
    exact ⟨k, by linarith⟩
  choose f hf using fun x => (hw x).sub (hchar x)
  have hf' : ∀ x, 2 * f x = Q w x - Q c x := fun x => by linarith [hf x]
  obtain ⟨x, hx⟩ := (intersectionForm_bijective hQ).2 (AddMonoidHom.mk' f fun a b => by
    have h1 := hf' (a + b)
    rw [map_add, map_add] at h1
    linarith [hf' a, hf' b]).toIntLinearMap
  have hwx : w = c + (2 : ℤ) • x := (intersectionForm_bijective hQ).1 (LinearMap.ext fun y => by
    have h1 : Q x y = f y := LinearMap.congr_fun hx y
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h1]
    linarith [hf' y])
  obtain ⟨S, A, hA⟩ := hsq x
  exact ⟨S, A, hwx ▸ hA⟩

/-- **Every characteristic class is a first Chern class, from parity and integrality**: if the
products of the sign of a frame system with the torsion classes vanish modulo two and Chern squares differ by multiples of eight, every
characteristic class has a spin-c structure and a connection with `c₁² = Q(w, w)`. -/
theorem exists_isChernSquare_of_parity (R : CechDeRham.Retract 4 M.carrier)
    {W : M.carrier → Set M.carrier} {sgn : M.carrier → M.carrier → M.carrier → ZMod 2}
    (hW : ∀ p, IsOpen (W p) ∧ p ∈ W p)
    (hcoc : ∀ z a b c d, a ∈ W z → b ∈ W z → c ∈ W z → d ∈ W z →
      sgn b c d - sgn a c d + sgn a b d - sgn a b c = 0)
    (hlift : ∀ (ι : Type) (pt : ι → M.carrier) (O : ι → Set M.carrier), (∀ i, IsOpen (O i)) →
      (∀ i, ∃ z, pt i ∈ W z ∧ O i ⊆ W z) →
        ∃ L : Existence.FrameLifts g M.orientation ι, L.baseSet = O ∧
          ∀ i j k, (O i ∩ O j ∩ O k).Nonempty → L.sign i j k = sgn (pt i) (pt j) (pt k))
    (hparity : ∀ δ, 0 < δ → ∀ x : (Fin 3 → M.carrier) → ℤ,
      (∀ v, R.Near δ v → coboundary x v = 0) →
        (∃ m : ℤ, m ≠ 0 ∧ ∃ y : (Fin 2 → M.carrier) → ℤ,
          ∀ v, R.Near δ v → m * x v = coboundary y v) →
        ∃ δ', 0 < δ' ∧ δ' ≤ δ ∧ ∀ z : singularChain M.carrier (2 + 2),
          Manifold.IsFundamentalCycle M.orientation z →
            (∀ σ ∈ z.support, R.IsSmallSimplex δ' σ) →
              Finsupp.linearCombination ℤ (toSingular (k := 4)
                (cupTwo (fun v => sgn (v 0) (v 1) (v 2)) fun v => (x v : ZMod 2))) z = 0)
    (hidx : ∀ (S S' : SpincStructureFour g M.orientation) (A : DeterminantConnection S)
      (A' : DeterminantConnection S') (q q' : ℝ),
      A.lineConnection.IsChernSquare M.orientation q →
        A'.lineConnection.IsChernSquare M.orientation q' → ∃ k : ℤ, q' - q = 8 * k)
    {Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ M.carrier ℤ 2 ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2))}
    (hQ : M.IsCupPairing ℤ (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)))
    {w : singularCohomologyB ℤ M.carrier ℤ 2 ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2)}
    (hw : ∀ x, Even (Q w x + Q x x)) :
    ∃ (S : SpincStructureFour g M.orientation) (A : DeterminantConnection S),
      A.lineConnection.IsChernSquare M.orientation (Q w w : ℝ) := by
  obtain ⟨δ₁, hδ₁, hball⟩ := R.exists_ball_subset hW
  obtain ⟨δ, hδ, -, n₀, hn, hpar⟩ := exists_int_cocycle_lift R hδ₁
    (fun v => sgn (v 0) (v 1) (v 2)) (fun v hv => by
      obtain ⟨z, hz⟩ := hball (v 0)
      rw [coboundary, Fin.sum_univ_four]
      have h := hcoc z (v 0) (v 1) (v 2) (v 3) (hz (mem_ball_self hδ₁)) (hz (hv 1 0))
        (hz (hv 2 0)) (hz (hv 3 0))
      have e0 : Fin.removeNth (0 : Fin 4) v = ![v 1, v 2, v 3] := by
        funext m; fin_cases m <;> rfl
      have e1 : Fin.removeNth (1 : Fin 4) v = ![v 0, v 2, v 3] := by
        funext m; fin_cases m <;> rfl
      have e2 : Fin.removeNth (2 : Fin 4) v = ![v 0, v 1, v 3] := by
        funext m; fin_cases m <;> rfl
      have e3 : Fin.removeNth (3 : Fin 4) v = ![v 0, v 1, v 2] := by
        funext m; fin_cases m <;> rfl
      rw [e0, e1, e2, e3]
      show (-1) ^ 0 * sgn (v 1) (v 2) (v 3) + (-1) ^ 1 * sgn (v 0) (v 2) (v 3) +
        (-1) ^ 2 * sgn (v 0) (v 1) (v 3) + (-1) ^ 3 * sgn (v 0) (v 1) (v 2) = 0
      linear_combination h)
    fun δ' hδ' _ x hx hm => hparity δ' hδ' x hx hm
  exact exists_isChernSquare_of_lift R hW hlift hδ hn hpar hidx hQ hw

end BordismB.ClosedOrientedManifold

end
