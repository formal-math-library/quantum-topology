/-
Mismatched degrees at a seam point where two representatives meet.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossingVanishing
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedForms
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.KernelPair

/-!
# Representatives of other degrees meeting at a seam point

A seam point at which a piece has a residual variable is seen by one factor of the piece only, the
representative of that variable, so doubling the vectors at this point multiplies the fibre
integral of the piece by the power of two of the degree of the representative.  Where two
representatives meet in degrees that do not add up to that of the seam, the pairing of the fibre
integrals of the pieces and the value of the pair thus vanish.

## Main results

* `QuantisationTheory.BVBFV.fibreForm_comp_blockScale`: the fibre integral of one piece.
* `QuantisationTheory.BVBFV.configurationIntegral_frontPairIntegrand_eq_zero_of_mismatch`
* `QuantisationTheory.BVBFV.crossValue_eq_zero_of_mismatch`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Function Set
open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Factors

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- A map fixing all factors but one, which sees it as a multiple, multiplies the product by the
power of the multiple of the degree of this factor. -/
theorem wedgeValue_map_comp_eq_pow_mul {α : Type*} (f : α → HomForm V) (l : List α)
    (hl : l.Nodup) {z₀ : α} (hz : z₀ ∈ l) (Φ : V →L[ℝ] V)
    (hfix : ∀ z ∈ l, z ≠ z₀ → (f z).comp Φ = f z) {a : HomForm W} {B : V →L[ℝ] W}
    (ha : f z₀ = a.comp B) {s : ℝ} (hB : B.comp Φ = s • B) {N : ℕ} (w : Fin N → V) :
    wedgeValue ((l.map f).map (·.comp Φ)) w = s ^ a.1 * wedgeValue (l.map f) w := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hz
  rw [List.nodup_append] at hl
  have hpre : (pre.map f).map (·.comp Φ) = pre.map f := by
    rw [List.map_map]
    exact List.map_congr_left fun z hz' => hfix z (List.mem_append_left _ hz')
      (hl.2.2 z hz' z₀ (List.mem_cons_self ..))
  have hpost : (post.map f).map (·.comp Φ) = post.map f := by
    rw [List.map_map]
    exact List.map_congr_left fun z hz' => hfix z
      (List.mem_append_right _ (List.mem_cons_of_mem _ hz'))
      fun h => (List.nodup_cons.1 hl.2.1).1 (h ▸ hz')
  have h := wedgeValue_append_map_comp_smul s B [a] (pre.map f) (post.map f) w
  simp only [List.map_cons, List.map_nil, List.append_assoc, List.singleton_append, degreeSum,
    Nat.add_zero, ← hB] at h
  rw [List.map_append, List.map_cons, List.map_append, List.map_cons, hpre, hpost, ha]
  exact h

end Factors

section Piece

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N} {k K : ℕ}
  {inA : Bool} {i : Fin k → ι} {a : List (G.variables ι).Point} {τ : Fin K → V.Monomial}
  {p : GraphEnd V G τ a ⊕ Fin k → GraphEnd V G τ a ⊕ Fin k} (hp : Involutive p)
  {r : Fin k} {j : ResidualPosition a} (hpr : p (Sum.inr r) = Sum.inl (Sum.inr j))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- An insertion at the vertex of a field in front is that field's insertion. -/
theorem eq_seamInsertion {b : Fin (boundaryCount G (frontRef inA i a))}
    {q : Fin (blockAt G (frontRef inA i a) b).2.length} (hb : (b : ℕ) = r) :
    (Sum.inr ⟨b, q⟩ : HalfEdge V G τ (frontRef inA i a)) = seamInsertion inA i a τ r := by
  have hv : b = frontSeamVertex inA i a (fun _ => 0) 0 r := Fin.ext (by simp [frontSeamVertex, hb])
  subst hv
  have hq := q.2
  refine congrArg Sum.inr (sigma_blockAt_ext _ _ rfl ?_)
  simp only [blockAt_frontSeamVertex, List.length_singleton] at hq
  show (q : ℕ) = 0
  omega

include hp hpr in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- An insertion joined to another is not joined to the field of a leaf. -/
theorem ne_seamInsertion_of_frontGraph {h h' : HalfEdge V G τ (frontRef inA i a)}
    (e : frontGraph inA i a τ p h = Sum.inl h') : h' ≠ seamInsertion inA i a τ r := by
  rintro rfl
  set φ := frontEndEquiv inA i a τ (fun _ => 0) 0
  have hseam : φ (Sum.inl (seamInsertion inA i a τ r)) = Sum.inr r := (Equiv.eq_symm_apply _).1 rfl
  have h1 : φ.symm (p (φ (Sum.inl h))) = Sum.inl (seamInsertion inA i a τ r) := by
    rcases e' : φ.symm (p (φ (Sum.inl h))) with g | g <;>
      simp_all [φ, frontGraph, pairingGraph]
  have h2 : φ (Sum.inl h) = Sum.inl (Sum.inr j) := by
    rw [← hp (φ (Sum.inl h)), (Equiv.symm_apply_eq _).1 h1, hseam, hpr]
  exact Bool.noConfusion (congrArg Sum.isLeft ((Equiv.eq_symm_apply φ).2 h2) : true = false)

variable (x : Fin K → M) (y : Fin (boundaryCount G (frontRef inA i a)) → N) {m : ℕ}
  (hm : k + m = boundaryCount G (frontRef inA i a))

/-- The doubling at a point of a tuple in front. -/
abbrev frontDoubling (n K m : ℕ) {k : ℕ} (r : Fin k) :
    PowerVector n k × ConfigurationVector n K m →L[ℝ] PowerVector n k × ConfigurationVector n K m :=
  (blockScale (update (fun _ => 1) r 2)).prodMap (ContinuousLinearMap.id ℝ _)

/-- The tangent vectors of a configuration with fields in front from those in front and others. -/
abbrev frontVectors : PowerVector n k × ConfigurationVector n K m →L[ℝ]
    ConfigurationVector n K (boundaryCount G (frontRef inA i a)) :=
  (configurationCast n K hm).comp seamJoin

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Only the boundary point of the field at `r` sees the doubling. -/
theorem boundaryProjection_frontDoubling (b : Fin (boundaryCount G (frontRef inA i a))) :
    ((boundaryProjection n b).comp (frontVectors hm)).comp (frontDoubling n K m r) =
      (if (b : ℕ) = r then (2 : ℝ) else 1) • (boundaryProjection n b).comp (frontVectors hm) := by
  refine ContinuousLinearMap.ext fun z => ?_
  obtain ⟨b', rfl⟩ : ∃ b' : Fin (k + m), Fin.cast hm b' = b := ⟨Fin.cast hm.symm b, by simp⟩
  simp only [ContinuousLinearMap.comp_apply, smul_apply]
  show (seamJoin (blockScale (update (fun _ => 1) r 2) z.1, z.2)).2 b' =
    (if (b' : ℕ) = r then (2 : ℝ) else 1) • (seamJoin z).2 b'
  rw [seamJoin_snd, seamJoin_snd]
  induction b' using Fin.addCases with
  | left b' =>
    rw [Fin.append_left, Fin.append_left]
    show update (fun _ => (1 : ℝ)) r 2 b' • z.1 b' = _
    simp [update_apply, Fin.ext_iff]
  | right b' =>
    rw [Fin.append_right, Fin.append_right,
      if_neg (fun h => by have := r.2; simp at h; omega), one_smul]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The differential of the position of an insertion off the field at `r`. -/
theorem pointDeriv_frontDoubling {h : HalfEdge V G τ (frontRef inA i a)}
    (hh : h ≠ seamInsertion inA i a τ r) :
    ((h.pointDeriv y).comp (frontVectors hm)).comp (frontDoubling n K m r) =
      (h.pointDeriv y).comp (frontVectors hm) := by
  rcases h with g | ⟨b, q⟩
  · rfl
  · have hb : ¬ (b : ℕ) = r := fun hb => hh (eq_seamInsertion hb)
    refine ContinuousLinearMap.ext fun z => ?_
    have h1 := congr($(boundaryProjection_frontDoubling hm b (r := r)) z)
    rw [if_neg hb, one_smul] at h1
    exact congrArg (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) G.incl (y b)) h1

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The differential of the position of the insertion at `r`. -/
theorem pointDeriv_frontDoubling_self :
    (((seamInsertion inA i a τ r).pointDeriv y).comp (frontVectors hm)).comp
        (frontDoubling n K m r) =
      (2 : ℝ) • ((seamInsertion inA i a τ r).pointDeriv y).comp (frontVectors hm) := by
  refine ContinuousLinearMap.ext fun z => ?_
  set b := frontSeamVertex inA i a (fun _ => 0) 0 r
  have h1 := congr($(boundaryProjection_frontDoubling hm b (r := r)) z)
  rw [if_pos (show (b : ℕ) = r from rfl)] at h1
  let L := (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
    mfderiv (𝓡 n) (𝓡∂ (n + 1)) G.incl (y b))
  exact (congrArg L h1).trans (map_smul L _ _)

set_option maxHeartbeats 400000 in
include hp hpr in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The slots in front of a leaf are multiplied by the power of two of its degree. -/
theorem wedgeValue_frontRest_frontDoubling {D : ℕ}
    (w : Fin D → PowerVector n k × ConfigurationVector n K m) :
    wedgeValue (((frontRest V G τ (frontRef inA i a) k (frontGraph inA i a τ p)).map fun z =>
        (slotHom (frontGraph inA i a τ p) x y z).comp (frontVectors hm)).map
          (·.comp (frontDoubling n K m r))) w =
      2 ^ variableFormDegree G (a.get j.1).1 *
        wedgeValue ((frontRest V G τ (frontRef inA i a) k (frontGraph inA i a τ p)).map fun z =>
          (slotHom (frontGraph inA i a τ p) x y z).comp (frontVectors hm)) w := by
  set P := frontGraph inA i a τ p with hP
  set h₀ := seamInsertion inA i a τ r
  have hs : P h₀ = Sum.inr (behindPosition inA i a j.1) := by
    rw [hP, frontGraph_seam, hpr]; rfl
  have hdeg : variableFormDegree G ((frontRef inA i a).get (behindPosition inA i a j.1)).1 =
      variableFormDegree G (a.get j.1).1 := by
    rw [get_frontList_behind inA i a _ _ _ j.1 rfl]
  have hself : (slotHom P x y (Sum.inr h₀)).comp (frontVectors hm) =
      HomForm.comp (⟨insertionDegree (Sum.inr (behindPosition inA i a j.1) : HalfEdge V G τ _ ⊕ _),
        residualFieldForm (behindPosition inA i a j.1) (h₀.point x y)⟩ :
          HomForm (EuclideanSpace ℝ (Fin (n + 1)))) ((h₀.pointDeriv y).comp (frontVectors hm)) := by
    show HomForm.comp (⟨insertionDegree (P h₀), insertionFormAt x y h₀ (P h₀)⟩ : HomForm _) _ = _
    rw [hs]; rfl
  rw [← hdeg]
  refine wedgeValue_map_comp_eq_pow_mul (fun z => (slotHom P x y z).comp (frontVectors hm)) _
    ?_ (z₀ := Sum.inr h₀) ?_ (frontDoubling n K m r) (fun z hz hne => ?_) hself
    (pointDeriv_frontDoubling_self y hm) w
  · refine List.Nodup.append (List.Nodup.append ((List.nodup_finRange _).map ?_)
      (((List.nodup_finRange _).filter _).map ?_) ?_) ((nodup_insertionList.filter _).map ?_) ?_
    · exact fun u v h => by simpa using h
    · exact fun u v h => by simpa using h
    · intro u hu hv; simp at hu hv; grind
    · exact Sum.inr_injective
    · intro u hu hv; simp at hu hv; grind
  · exact List.mem_append_right _ (List.mem_map.2 ⟨h₀, List.mem_filter.2
      ⟨mem_insertionList h₀, by simp [HalfEdge.hasFactor, hs]⟩, rfl⟩)
  · rcases z with (v | b) | h
    · rfl
    · have hb : k ≤ (b : ℕ) := by simpa [frontRest] using hz
      show HomForm.comp (⟨_, (boundaryFieldForm b (y b)).compContinuousLinearMap
        ((boundaryProjection n b).comp (frontVectors hm))⟩ : HomForm _) _ = _
      exact congrArg (fun A => HomForm.comp (⟨_, boundaryFieldForm b (y b)⟩ : HomForm _) A)
        ((boundaryProjection_frontDoubling hm b).trans (by
          rw [if_neg (fun h => by have := r.2; omega), one_smul]))
    · have hh : h ≠ h₀ := fun e => hne (e ▸ rfl)
      have he : ∀ q, P h = q → HomForm.comp (HomForm.comp (⟨insertionDegree q,
          insertionFormAt x y h q⟩ : HomForm _) (frontVectors hm)) (frontDoubling n K m r) =
          HomForm.comp (⟨insertionDegree q, insertionFormAt x y h q⟩ : HomForm _)
            (frontVectors hm) := by
        rintro (h' | q) e
        · refine congrArg (fun A => HomForm.comp (⟨n, (show (EuclideanSpace ℝ (Fin (n + 1)) ×
            EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ from
              G.eta (h.point x y, h'.point x y))⟩ : HomForm _) A) ?_
            (a₁ := ((((h.pointDeriv y).prod (h'.pointDeriv y)).comp (frontVectors hm)).comp
              (frontDoubling n K m r)))
            (a₂ := (((h.pointDeriv y).prod (h'.pointDeriv y)).comp (frontVectors hm)))
          have h1 := pointDeriv_frontDoubling y hm (r := r) hh
          have h2 := pointDeriv_frontDoubling y hm
            (ne_seamInsertion_of_frontGraph hp hpr e)
          exact ContinuousLinearMap.ext fun z => Prod.ext congr($h1 z) congr($h2 z)
        · exact congrArg (fun A => HomForm.comp (⟨_, residualFieldForm q (h.point x y)⟩ :
            HomForm (EuclideanSpace ℝ (Fin (n + 1)))) A)
            (pointDeriv_frontDoubling y hm hh)
      exact he _ rfl

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N) {D : ℕ}

include hp hpr in
/-- The fibre integral is multiplied by the power of two of the degree of the leaf. -/
theorem fibreForm_comp_blockScale (z : Fin k → N) :
    (fibreForm oM oN (frontFactors (frontGraph inA i a τ p)) D z).compContinuousLinearMap
        (blockScale (update (fun _ => 1) r 2)) =
      (2 : ℝ) ^ variableFormDegree G (a.get j.1).1 •
        fibreForm oM oN (frontFactors (frontGraph inA i a τ p)) D z := by
  have := finiteDimensional_blockForms (n := n) (k := k) (D := D)
  let _ : CompleteSpace (PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) := FiniteDimensional.complete ℝ _
  set R := frontFactors (frontGraph inA i a τ p)
  set L : (PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) →L[ℝ] PowerVector n k [⋀^Fin D]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (blockScale (update (fun _ => 1) r 2))
  set c : ℝ := 2 ^ variableFormDegree G (a.get j.1).1
  have hval : ∀ ce : (Fin K → M) × (Fin (boundaryCount G a) → N), ∀ u,
      L (fibreValue oM oN R D ce.1 ce.2 z u) = c • fibreValue oM oN R D ce.1 ce.2 z u := by
    intro ce u
    show (fibreValue oM oN R D ce.1 ce.2 z u).compContinuousLinearMap
      (blockScale (update (fun _ => 1) r 2)) = _
    simp only [fibreValue]
    set f := configurationFrame (n := n) ce.1 (configurationBulkPoint ce.1 u) ce.2
      (configurationBoundaryPoint ce.2 u)
    set η := wedgeForm (D + (K * (n + 1) + boundaryCount G a * n))
      ((R (configurationBulkPoint ce.1 u) (Fin.append z (configurationBoundaryPoint ce.2 u))).map
        (·.comp seamJoin))
    have hη : η.compContinuousLinearMap ((blockScale (update (fun _ => 1) r 2)).prodMap
        (ContinuousLinearMap.id ℝ (ConfigurationVector n K (boundaryCount G a)))) = c • η := by
      refine ContinuousAlternatingMap.ext fun w => ?_
      show η (_ ∘ w) = c • η w
      simp only [η, wedgeForm_apply, smul_eq_mul]
      refine (_root_.BVBFV.wedgeValue_map_comp _ ((blockScale (update (fun _ => 1) r 2)).prodMap
        (ContinuousLinearMap.id ℝ _)) w).symm.trans ?_
      have h := wedgeValue_frontRest_frontDoubling hp hpr (configurationBulkPoint ce.1 u)
        (Fin.append z (configurationBoundaryPoint ce.2 u) ∘
          Fin.cast (boundaryCount_frontList inA i a (fun _ => 0) 0))
        (boundaryCount_frontList inA i a (fun _ => 0) 0).symm w
      simp only [R, frontFactors, List.map_map] at h ⊢
      exact h
    refine ContinuousAlternatingMap.ext fun v => ?_
    have h := congr($(secondSlot_compContinuousLinearMap η (blockScale (update (fun _ => 1) r 2))
      (ContinuousLinearMap.id ℝ _) f) v)
    rw [hη, ContinuousAlternatingMap.compContinuousLinearMap_apply] at h
    simp only [ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul,
      secondSlot_apply] at h ⊢
    rw [show ⇑(ContinuousLinearMap.id ℝ (ConfigurationVector n K (boundaryCount G a))) ∘ f = f
      from rfl] at h
    rw [← h]
    ring
  obtain ⟨S, hS, -⟩ := _root_.BVBFV.exists_finset_partitionWeight n K (boundaryCount G a) M N
  show L (fibreForm oM oN R D z) = _
  rw [fibreForm_eq_sum hS, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ce _ => ?_
  by_cases hI : IntegrableOn (fibreValue oM oN R D ce.1 ce.2 z) (fibreTarget ce.1 ce.2 z)
  · rw [← L.integral_comp_comm hI, ← integral_smul]
    simp only [hval]
  · rw [integral_undef hI, map_zero, smul_zero]

end Piece

/-- Pullbacks to tuples commute with scaling the points. -/
theorem powerDeriv_comp_blockScale {n k : ℕ} {N S : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) S] (σ : S → N) (y : Fin k → S) (c : Fin k → ℝ) :
    (powerDeriv σ y).comp (blockScale (n := n) c) = (blockScale c).comp (powerDeriv σ y) := by
  refine ContinuousLinearMap.ext fun v => funext fun i => ?_
  exact map_smul (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
    mfderiv (𝓡 n) (𝓡 n) σ (y i)) _ _

/-- A pulled back form is scaled as the form is. -/
theorem compContinuousLinearMap_powerDeriv_blockScale {n k D : ℕ} {N S : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) S] (σ : S → N) (y : Fin k → S) (c : Fin k → ℝ)
    {A : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ} {t : ℝ}
    (h : A.compContinuousLinearMap (blockScale c) = t • A) :
    (A.compContinuousLinearMap (powerDeriv σ y)).compContinuousLinearMap (blockScale c) =
      t • A.compContinuousLinearMap (powerDeriv σ y) :=
  ContinuousAlternatingMap.ext fun v =>
    (congrArg A (funext fun i => congr($(powerDeriv_comp_blockScale σ y c) (v i)))).trans
      congr($h (powerDeriv σ y ∘ v))

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (Gl : BoundaryGluing P₁ P₂ P)
  {G₁ : GaugeData n P₁.M P₁.N} {G₂ : GaugeData n P₂.M P₂.N}
  {ι : Type} {V₁ : Interaction n P₁.M ι} {V₂ : Interaction n P₂.M ι}
  {K₁ K₂ : ℕ} {τ₁ : Fin K₁ → V₁.Monomial} {a : List (G₁.variables ι).Point}
  {τ₂ : Fin K₂ → V₂.Monomial} {c : List (G₂.variables ι).Point} {k : ℕ}
  (D : SeamPairings (endField (V := V₁) (τ := τ₁) (l := a))
    (endField (V := V₂) (τ := τ₂) (l := c)) endOk endOk k)
  {r : Fin k} {j : ResidualPosition c} {j' : ResidualPosition a}
  (h₂ : D.end₂ r = Sum.inr j) (h₁ : D.end₁ r = Sum.inr j')
  (hne : variableFormDegree G₂ (c.get j.1).1 + variableFormDegree G₁ (a.get j'.1).1 ≠ n)

include h₁ h₂ hne in
/-- **The product of the fibre integrals vanishes.** -/
theorem frontPairIntegrand_eq_zero_of_mismatch {D₁ D₂ : ℕ} (x : Fin 0 → P.M) (s : Fin k → Gl.S)
    (w : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) :
    frontPairIntegrand Gl (graphFst D) (graphSnd D) D₁ D₂ x s w = 0 := by
  refine Complex.ofReal_eq_zero.2 (wedgeValue_eq_zero_of_doubling (r := r) [true, false]
    (fun b => if b then
      (⟨D₁, (fibreForm P₁.orientation P₁.boundaryOrientation (frontFactors (graphFst D)) D₁
        (Gl.seam₁ ∘ s)).compContinuousLinearMap (powerDeriv Gl.seam₁ s)⟩ :
          HomForm (PowerVector n k))
      else ⟨D₂, (fibreForm P₂.orientation P₂.boundaryOrientation (frontFactors (graphSnd D)) D₂
        (Gl.seam₂ ∘ s)).compContinuousLinearMap (powerDeriv Gl.seam₂ s)⟩)
    (fun b => if b then variableFormDegree G₁ (a.get j'.1).1
      else variableFormDegree G₂ (c.get j.1).1)
    (List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ?_⟩) ?_ fun i => (w i).2)
  · exact compContinuousLinearMap_powerDeriv_blockScale _ _ _
      (fibreForm_comp_blockScale (inA := false) (i := D.1.1) (fun x => (D.2.1 x).1)
        ((D.apply_inr₁ r).trans (congrArg Sum.inl h₁)) P₁.orientation P₁.boundaryOrientation
        (Gl.seam₁ ∘ s))
  · exact compContinuousLinearMap_powerDeriv_blockScale _ _ _
      (fibreForm_comp_blockScale (inA := true) (i := D.1.1) (fun x => (D.2.2 x).1)
        ((D.apply_inr₂ r).trans (congrArg Sum.inl h₂)) P₂.orientation P₂.boundaryOrientation
        (Gl.seam₂ ∘ s))
  · exact fun h => hne ((Nat.add_comm _ _).trans h)

include h₁ h₂ hne in
/-- **The pairing of the fibre integrals vanishes.** -/
theorem configurationIntegral_frontPairIntegrand_eq_zero_of_mismatch (D₁ D₂ : ℕ) :
    configurationIntegral P.orientation Gl.seamOrientation
      (frontPairIntegrand Gl (graphFst D) (graphSnd D) D₁ D₂) = 0 := by
  have h : frontPairIntegrand Gl (graphFst D) (graphSnd D) D₁ D₂ = fun _ _ _ => 0 :=
    funext fun x => funext fun s => funext fun w =>
      frontPairIntegrand_eq_zero_of_mismatch Gl D h₂ h₁ hne x s w
  rw [h]
  simp [configurationIntegral, configurationIntegrand]

include h₁ h₂ hne in
/-- The value of the pair vanishes. -/
theorem crossValue_eq_zero_of_mismatch : crossValue Gl D r = 0 := by
  simp only [crossValue, h₂, h₁, seamFibre]
  refine (congrArg (fun f : PointVector n [⋀^Fin 0]→L[ℝ] ℝ => f Fin.elim0)
    (finsum_eq_zero_of_forall_eq_zero fun q =>
      setIntegral_eq_zero_of_forall_eq_zero fun z _ => ?_)).trans rfl
  refine smul_eq_zero_of_right _ (ContinuousAlternatingMap.ext fun v => ?_)
  rw [secondSlot_apply, wedgeForm_apply, wedgeValue_of_degreeSum_ne]
  · rfl
  · simp only [degreeSum, HomForm.comp, residualForm_degree j.2, residualForm_degree j'.2]
    omega

end QuantisationTheory.BVBFV
