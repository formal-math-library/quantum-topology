import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.CrossingMoves
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.CrossingPairs

/-!
# The legs of a pair crossing a band

In band coordinates a pair crosses a band in three legs: the second point slides sideways on the
lower leg, the two climb across the cocore, and on the upper leg the second point moves back above
the first. Each leg, and the crossing of one point, goes to its jumps.

## Main definitions

* `Canon.GluingPattern.bandPoint`: places in band coordinates.
* `Canon.GluingPattern.climbJumps`: both points of the pair jump.

## Main results

* `Canon.GluingPattern.map_slide`, `Canon.GluingPattern.map_climb`,
  `Canon.GluingPattern.map_raise`, `Canon.GluingPattern.map_crossing`: the values.
-/

open CategoryTheory MonoidalCategory Set Topology Filter Complex
open scoped unitInterval

noncomputable section

namespace Canon.GluingPattern

variable {r : ℕ} {ν : Equiv.Perm (Fin (r + 1))} {k : ℕ}

/-- The place with band coordinates `1/2 - a` and `b`. -/
def bandPoint (a b : ℝ) : ℂ := ((1 / 2 - a : ℝ) : ℂ) + (b : ℂ) * Complex.I

@[simp]
theorem bandPoint_re (a b : ℝ) : (bandPoint a b).re = 1 / 2 - a := by simp [bandPoint]

@[simp]
theorem bandPoint_im (a b : ℝ) : (bandPoint a b).im = b := by simp [bandPoint]

theorem dist_bandPoint_le (a b : ℝ) : dist (bandPoint a b) (1 / 2) ≤ |a| + |b| := by
  rw [dist_eq_norm]
  refine (norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
  simp [bandPoint, abs_neg]

variable (ν) in
/-- A place for the first point, the others standard. -/
def singlePositions (x : ℂ) : Fin (r + 1) → ℂ :=
  Fin.cons x fun i => (HalfPlaneTuple.standard ν).1 i.succ

variable (ν) in
/-- Two places for the pair, the others standard. -/
def pairPositions (x₀ x₁ : ℂ) : Fin (r + 2) → ℂ :=
  Fin.cons x₀ (Fin.cons x₁ fun i => (HalfPlaneTuple.standard ν).1 i.succ)

theorem isNearMiddle_singlePositions {x : ℂ} (h : |x.re - (2 * k + 1 / 2)| < 1 / 2) :
    IsNearMiddle ν k id (singlePositions ν x) :=
  Fin.cases ⟨fun _ => h, fun h' => absurd rfl h'⟩
    fun i => ⟨fun h' => absurd h' (Fin.succ_ne_zero i), fun _ => rfl⟩

theorem isNearMiddle_pairPositions {x₀ x₁ : ℂ} (h₀ : |x₀.re - (2 * k + 1 / 2)| < 1 / 2)
    (h₁ : |x₁.re - (2 * k + 1 / 2)| < 1 / 2) :
    IsNearMiddle ν k (Fin.cons 0 id) (pairPositions ν x₀ x₁) :=
  Fin.cases ⟨fun _ => h₀, fun h' => absurd rfl h'⟩ (Fin.cases ⟨fun _ => h₁, fun h' => absurd rfl h'⟩
    fun i => ⟨fun h' => absurd h' (Fin.succ_ne_zero i), fun _ => rfl⟩)

/-- Pairs near the middle of one leg in the same order compare in the same way. -/
theorem pairPositions_lt_imp {x₀ x₁ y₀ y₁ : ℂ}
    (hx : IsNearMiddle ν k (Fin.cons 0 id) (pairPositions ν x₀ x₁))
    (hy : IsNearMiddle ν k (Fin.cons 0 id) (pairPositions ν y₀ y₁))
    (h : lexKey x₀ < lexKey x₁ → lexKey y₀ < lexKey y₁)
    (h' : lexKey x₁ < lexKey x₀ → lexKey y₁ < lexKey y₀) (i j : Fin (r + 2))
    (hij : lexKey (pairPositions ν x₀ x₁ i) < lexKey (pairPositions ν x₀ x₁ j)) :
    lexKey (pairPositions ν y₀ y₁ i) < lexKey (pairPositions ν y₀ y₁ j) := by
  refine hx.lt_imp hy ?_ i j hij
  refine Fin.cases (Fin.cases (fun _ _ e => absurd e (lt_irrefl _)) (Fin.cases (fun _ _ e => h e)
    fun i _ e => absurd e (Fin.succ_ne_zero i))) (Fin.cases (Fin.cases (fun _ _ e => h' e)
    (Fin.cases (fun _ _ e => absurd e (lt_irrefl _)) fun i _ e => absurd e (Fin.succ_ne_zero i)))
    fun i _ e => absurd e (Fin.succ_ne_zero i))

universe v u

variable {n : ℕ} {P : GluingPattern n} (p : Fin n)

theorem abs_re_lowerEnd_sub {z : ℂ} (h : |z.re - 1 / 2| < 1 / 2) :
    |(P.lowerEnd p z).re - (2 * ((P.fst p : ℕ) : ℝ) + 1 / 2)| < 1 / 2 := by
  rw [abs_sub_comm] at h
  convert h using 2
  simp [lowerEnd]
  ring

theorem abs_re_upperEnd_sub {z : ℂ} (h : |z.re - 1 / 2| < 1 / 2) :
    |(P.upperEnd p z).re - (2 * ((P.snd p : ℕ) : ℝ) + 1 / 2)| < 1 / 2 := by
  convert h using 2
  simp [upperEnd]
  ring

theorem dist_lowerEnd (z w : ℂ) : dist (P.lowerEnd p z) (P.lowerEnd p w) = dist z w := by
  rw [dist_comm z, dist_eq_norm, dist_eq_norm]
  congr 1
  simp [lowerEnd]
  ring

theorem dist_upperEnd (z w : ℂ) : dist (P.upperEnd p z) (P.upperEnd p w) = dist z w := by
  simp [upperEnd]

/-- At short lengths a crossing family has an upright pair. -/
theorem isUprightLength_crossingFamily
    (hw : IsBystander 0 (HalfPlaneTuple.standard (r := r + 1) ν).1) (s : I) {ε : ℝ} (hε : 0 < ε)
    (hε₁ : ε < 1) : P.IsUprightLength (P.crossingFamily p hw s) ε := by
  have key : ∀ k N : ℕ, (N : ℝ) ≠ 2 * (k : ℝ) + 1 / 2 := fun k N e => by
    have : ((2 * N : ℕ) : ℝ) = ((4 * k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_injective this
    omega
  refine ⟨⟨hε, hε₁⟩, Fin.cases (fun _ h => absurd h (lt_irrefl _)) fun i h => ?_⟩
  rw [P.position_crossingFamily_of_ne _ _ _ (Fin.succ_ne_zero i), P.point_crossingFamily_self,
    position_bandMap, bandPosition] at h
  split_ifs at h <;> simp [HalfPlaneTuple.standard, lowerEnd, upperEnd, bandMiddle] at h
  · exact absurd (by linarith) (key (P.fst p : ℕ) (ν.symm i.succ : ℕ))
  · exact absurd (by linarith) (key (P.snd p : ℕ) (ν.symm i.succ : ℕ))

variable {p} {hw : IsBystander 0 (HalfPlaneTuple.standard (r := r + 1) ν).1}

theorem mem_crossingPairSet {y : I} {a b : ℝ} (hy : (y : ℝ) / 2 ≤ |b|) (ha : 0 ≤ a)
    (hd : a + |b| < P.crossingRadius p hw) (hs : 0 < a ∨ (y : ℝ) / 2 < |b|) :
    (y, bandPoint a b) ∈ P.crossingPairSet p hw := by
  have hq := (P.isCrossingRadius p hw).le_quarter
  refine ⟨by linarith [abs_nonneg b], (dist_bandPoint_le a b).trans_lt (by rwa [abs_of_nonneg ha]),
    ?_⟩
  rw [coe_bandMiddle]
  refine P.bandDevelop_chord_im_pos p (by simp; linarith [abs_nonneg b])
    (by simpa using ha) ?_ ?_ ?_
  · rwa [bandPoint_im, abs_of_nonneg (by linarith [y.2.1])]
  · simp; linarith
  · rwa [bandPoint_re, bandPoint_im, sub_lt_self_iff, abs_of_nonneg (by linarith [y.2.1])]

theorem position_crossingPair_lower (v : P.CrossingPairs p hw) (h₀ : v.1.1 = 0)
    (h₁ : v.1.2.im ≤ 0) (j : Fin (r + 2)) : P.position ((P.crossingPair p hw v).point j) =
      pairPositions ν (P.lowerEnd p (bandPoint 0 0)) (P.lowerEnd p v.1.2) j := by
  refine Fin.cases ?_ (Fin.cases ?_ fun i => position_crossingPair_succ_succ v i) j
  · rw [point_crossingPair_zero, position_bandMap, h₀,
      P.bandPosition_of_nonpos (by simp [bandMiddle])]
    simp [pairPositions, bandPoint, bandMiddle]
  · show P.position ((P.crossingPair p hw v).point 1) = _
    rw [point_crossingPair_one, position_bandMap]
    exact P.bandPosition_of_nonpos h₁

theorem position_crossingPair_upper (v : P.CrossingPairs p hw) (h₀ : 0 < (v.1.1 : ℝ))
    (h₁ : 0 < v.1.2.im) (j : Fin (r + 2)) : P.position ((P.crossingPair p hw v).point j) =
      pairPositions ν (P.upperEnd p (bandPoint 0 ((v.1.1 : ℝ) / 2))) (P.upperEnd p v.1.2) j := by
  refine Fin.cases ?_ (Fin.cases ?_ fun i => position_crossingPair_succ_succ v i) j
  · rw [point_crossingPair_zero, position_bandMap,
      P.bandPosition_of_pos (by simp [bandMiddle]; exact h₀)]
    simp [pairPositions, bandPoint, bandMiddle]
  · show P.position ((P.crossingPair p hw v).point 1) = _
    rw [point_crossingPair_one, position_bandMap]
    exact P.bandPosition_of_pos h₁

theorem position_crossingFamily_lower (j : Fin (r + 1)) :
    P.position ((P.crossingFamily p hw 0).point j) =
      singlePositions ν (P.lowerEnd p (bandPoint 0 0)) j := by
  refine Fin.cases ?_ (fun i => P.position_crossingFamily_of_ne _ _ _ (Fin.succ_ne_zero i)) j
  rw [P.point_crossingFamily_self, position_bandMap,
    P.bandPosition_of_nonpos (by simp [bandMiddle])]
  simp [singlePositions, bandPoint, bandMiddle]

theorem position_crossingFamily_upper {s : I} (hs : 0 < (s : ℝ)) (j : Fin (r + 1)) :
    P.position ((P.crossingFamily p hw s).point j) =
      singlePositions ν (P.upperEnd p (bandPoint 0 ((s : ℝ) / 2))) j := by
  refine Fin.cases ?_ (fun i => P.position_crossingFamily_of_ne _ _ _ (Fin.succ_ne_zero i)) j
  rw [P.point_crossingFamily_self, position_bandMap,
    P.bandPosition_of_pos (by simp [bandMiddle]; exact hs)]
  simp [singlePositions, bandPoint, bandMiddle]


/-- The places above the start of a crossing on the lower leg are a pair near its middle. -/
theorem isNearMiddle_lower {b b' a' : ℝ} (h₀ : 0 ≤ a') (h₁ : a' < 1 / 2) :
    IsNearMiddle ν (P.fst p : ℕ) (Fin.cons 0 id)
      (pairPositions ν (P.lowerEnd p (bandPoint 0 b)) (P.lowerEnd p (bandPoint a' b'))) :=
  isNearMiddle_pairPositions (abs_re_lowerEnd_sub p (by simp))
    (abs_re_lowerEnd_sub p (by simp [abs_of_nonneg h₀]; linarith))

/-- A pair on the upper leg is near its middle. -/
theorem isNearMiddle_upper {b b' a' : ℝ} (h₀ : 0 ≤ a') (h₁ : a' < 1 / 2) :
    IsNearMiddle ν (P.snd p : ℕ) (Fin.cons 0 id)
      (pairPositions ν (P.upperEnd p (bandPoint 0 b)) (P.upperEnd p (bandPoint a' b'))) :=
  isNearMiddle_pairPositions (abs_re_upperEnd_sub p (by simp))
    (abs_re_upperEnd_sub p (by simp [abs_of_nonneg h₀]; linarith))

variable (P p) in
/-- On the lower leg the bottom of the middle comes before the places sideways or above. -/
theorem lexKey_lowerEnd_lt {a' b' : ℝ} (h₀ : 0 ≤ a') (h₁ : 0 < a' ∨ b' < 0) :
    lexKey (P.lowerEnd p (bandPoint 0 0)) < lexKey (P.lowerEnd p (bandPoint a' b')) := by
  rw [lexKey_lt_lexKey]
  rcases h₀.lt_or_eq with e | rfl
  · left; simp [lowerEnd, e]
  · right
    have := h₁.resolve_left (lt_irrefl _)
    simp [lowerEnd, this]

variable (P p) in
/-- On the upper leg the places sideways come before the middle. -/
theorem lexKey_upperEnd_lt {a' b b' : ℝ} (h : 0 < a') :
    lexKey (P.upperEnd p (bandPoint a' b')) < lexKey (P.upperEnd p (bandPoint 0 b)) :=
  lexKey_lt_lexKey.2 (.inl (by simp [upperEnd, h]))

/-- Nearby band coordinates are nearby at either end. -/
theorem dist_lt_of_bandPoint {f : ℂ → ℂ} (hf : ∀ x y, dist (f x) (f y) = dist x y) {a a' b b' : ℝ}
    (ha : |a - a'| ≤ 1 / 4) (hb : |b - b'| < 1 / 2) :
    dist (f (bandPoint a b)) (f (bandPoint a' b')) < 3 / 4 := by
  rw [hf, dist_eq_norm]
  refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
  simp only [sub_re, sub_im, bandPoint_re, bandPoint_im]
  rw [show 1 / 2 - a - (1 / 2 - a') = -(a - a') by ring, abs_neg]
  linarith

theorem continuous_bandPoint {Z : Type*} [TopologicalSpace Z] {f g : Z → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun t => bandPoint (f t) (g t) := by
  unfold bandPoint
  fun_prop

theorem key_eq_lexKey {m : ℕ} {c : P.PointFamily m} {z : Fin m → ℂ}
    (h : ∀ j, P.position (c.point j) = z j) : P.key c = fun j => lexKey (z j) :=
  funext fun j => congrArg lexKey (h j)

theorem framing_crossingPair_eq (v v' : P.CrossingPairs p hw) (j : Fin (r + 2)) :
    (P.crossingPair p hw v).framing j = (P.crossingPair p hw v').framing j :=
  (framing_crossingPair v j).trans (framing_crossingPair v' j).symm

variable (p) in
/-- Both points of the pair jump across the band. -/
def climbJumps : Fin (r + 2) → Option (Fin n) :=
  Function.update (Function.update (fun _ => none) 1 (some p)) 0 (some p)

theorem climbJumps_apply : climbJumps (r := r) p 0 = some p ∧ climbJumps (r := r) p 1 = some p ∧
    ∀ i : Fin r, climbJumps p i.succ.succ = none :=
  ⟨Function.update_self .., by simp [climbJumps],
    fun i => by simp [climbJumps, Function.update_of_ne, Fin.ext_iff]⟩

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {a : Mon A} {J : Fin n → (freeModule a ≅ freeModule a)}
  (hJ : P.JumpsExchange J) {s : I} {ε : ℝ} {v₀ v₁ v₂ v₃ : P.CrossingPairs p hw}

open ListedMove

/-- The second point slides from above the first to beside it on the lower leg. -/
theorem map_slide (hε : 0 < ε) (hε₁ : ε < 1 / 4) (e₀ : v₀.1 = (0, bandPoint 0 (-ε)))
    (e₁ : v₁.1 = (0, bandPoint ε 0)) (γ : Path v₀ v₁)
    (hγ : ∀ t : I, (γ t).1 = (0, bandPoint ((t : ℝ) * ε) (-((1 - (t : ℝ)) * ε)))) :
    (patternValue J hJ (r + 2)).map (pathHom (γ.map (P.crossingPair p hw).continuous)) =
      (braid a (P.key (P.crossingPair p hw v₀)) (P.key (P.crossingPair p hw v₁))).hom := by
  have := patternValue_map_eq_chain hJ (γ.map (P.crossingPair p hw).continuous) (fun _ => none)
    (fun _ => trivial) (fun t j => framing_crossingPair_eq _ _ j)
    (fun j t => pairPositions ν (P.lowerEnd p (bandPoint 0 0))
      (P.lowerEnd p (bandPoint ((t : ℝ) * ε) (-((1 - (t : ℝ)) * ε)))) j) ?_ ?_ ?_ ?_
  · rw [this,
      show jumpList (fun _ : Fin (r + 2) => (none : Option (Fin n))) = [] by simp [jumpList]]
    rfl
  · exact Fin.cases continuous_const (Fin.cases
      ((P.continuous_lowerEnd p).comp (continuous_bandPoint (by fun_prop) (by fun_prop)))
      fun i => continuous_const)
  · intro j t ht
    refine (position_crossingPair_lower (γ t) (congrArg Prod.fst (hγ t)) ?_ j).trans ?_
    · rw [hγ, bandPoint_im, neg_nonpos]
      nlinarith [t.2.2]
    · rw [hγ]
  · intro j t
    show dist _ (P.position _) < _
    rw [position_crossingPair_lower v₀ (congrArg Prod.fst e₀)
      (by rw [e₀, bandPoint_im]; linarith), e₀]
    have := t.2.1
    have := t.2.2
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) j
    · simp [pairPositions]
    · refine dist_lt_of_bandPoint (dist_lowerEnd p) ?_ ?_
      · rw [sub_zero, abs_of_nonneg (by positivity)]; nlinarith
      · rw [show -((1 - (t : ℝ)) * ε) - -ε = t * ε by ring, abs_of_nonneg (by positivity)]
        nlinarith
    · simp [pairPositions]
  · intro t ht i j hij
    rw [key_eq_lexKey (position_crossingPair_lower v₁ (congrArg Prod.fst e₁)
      (by rw [e₁, bandPoint_im])), e₁] at hij
    have h₀ : 0 < (t : ℝ) * ε := mul_pos ht hε
    have h₁ : (t : ℝ) * ε ≤ ε := mul_le_of_le_one_left hε.le t.2.2
    refine pairPositions_lt_imp (isNearMiddle_lower hε.le (by linarith))
      (isNearMiddle_lower h₀.le (by linarith)) (fun _ => P.lexKey_lowerEnd_lt p h₀.le (.inl h₀))
      (fun e => ?_) i j hij
    exact absurd e (P.lexKey_lowerEnd_lt p hε.le (.inl hε)).not_gt

/-- Both points of the pair beside each other can jump. -/
theorem canLand_climbJumps (e₁ : v₁.1 = (0, bandPoint ε 0)) (j : Fin (r + 2)) :
    P.CanLand (P.crossingPair p hw v₁) j (climbJumps p j) := by
  refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) j
  · rw [climbJumps_apply.1]
    show (P.crossingPair p hw v₁).point 0 ∈ P.cocore p
    rw [point_crossingPair_zero, e₁]
    exact ⟨bandMiddle 0, by simp [bandMiddle], rfl⟩
  · show P.CanLand _ 1 (climbJumps p 1)
    rw [climbJumps_apply.2.1]
    show (P.crossingPair p hw v₁).point 1 ∈ P.cocore p
    rw [point_crossingPair_one]
    exact ⟨secondPoint v₁, show v₁.1.2.im = 0 by rw [e₁, bandPoint_im], rfl⟩
  · rw [climbJumps_apply.2.2]
    trivial

/-- Where the pair lands. -/
theorem landing_climbJumps (e₁ : v₁.1 = (0, bandPoint ε 0)) (j : Fin (r + 2)) :
    P.landing (P.crossingPair p hw v₁) j (climbJumps p j) =
      pairPositions ν (P.upperEnd p (bandPoint 0 0)) (P.upperEnd p (bandPoint ε 0)) j := by
  have pos₁ := position_crossingPair_lower v₁ (congrArg Prod.fst e₁) (by rw [e₁, bandPoint_im])
  rw [e₁] at pos₁
  refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) j
  · rw [climbJumps_apply.1]
    show P.across p _ = _
    rw [pos₁]
    exact congrArg (P.upperEnd p) (P.lowerEnd_lowerEnd p _)
  · show P.landing _ 1 (climbJumps p 1) = _
    rw [climbJumps_apply.2.1]
    show P.across p _ = _
    rw [pos₁]
    exact congrArg (P.upperEnd p) (P.lowerEnd_lowerEnd p _)
  · rw [climbJumps_apply.2.2]
    exact pos₁ _

/-- The pair climbs the band, both jumping, the second one first. -/
theorem map_climb (hs : 0 < (s : ℝ)) (hs₁ : (s : ℝ) / 2 < 1 / 4) (hε : 0 < ε) (hε₁ : ε < 1 / 4)
    (e₁ : v₁.1 = (0, bandPoint ε 0)) (e₂ : v₂.1 = (s, bandPoint ε ((s : ℝ) / 2))) (γ : Path v₁ v₂)
    (ρ : I → I) (hρc : Continuous ρ) (hρ : ∀ t : I, (ρ t : ℝ) = (t : ℝ) * s)
    (hγ : ∀ t : I, (γ t).1 = (ρ t, bandPoint ε ((t : ℝ) * s / 2))) :
    (patternValue J hJ (r + 2)).map (pathHom (γ.map (P.crossingPair p hw).continuous)) =
      (step (J p) (keysOf (P.landKey (P.crossingPair p hw v₁)) fun _ => none)
          (keysOf (P.landKey (P.crossingPair p hw v₁)) (Function.update (fun _ => none) 1 (some p)))
          1 ≪≫
        step (J p)
          (keysOf (P.landKey (P.crossingPair p hw v₁)) (Function.update (fun _ => none) 1 (some p)))
          (keysOf (P.landKey (P.crossingPair p hw v₁)) (climbJumps p)) 0 ≪≫
        braid a (keysOf (P.landKey (P.crossingPair p hw v₁)) (climbJumps p))
          (P.key (P.crossingPair p hw v₂))).hom := by
  have := patternValue_map_eq_chain hJ (γ.map (P.crossingPair p hw).continuous) (climbJumps p)
    (canLand_climbJumps e₁) (fun t j => framing_crossingPair_eq _ _ j)
    (fun j t => pairPositions ν (P.upperEnd p (bandPoint 0 ((ρ t : ℝ) / 2)))
      (P.upperEnd p (bandPoint ε ((t : ℝ) * s / 2))) j) ?_ ?_ ?_ ?_
  · rw [this]
    refine congrArg Iso.hom ((chain_perm J (P.landKey (P.crossingPair p hw v₁))
      (fun i o => P.CanLand (P.crossingPair p hw v₁) i o)
      (fun o ho => lexKey_injective.comp (P.injective_landing ho))
      (fun i j x y hij _ _ hi hj => hJ.comm _ hij hi hj)
      (l' := [(1, p), (0, p)]) ?_ (fun _ => none) (nodup_map_fst_jumpList _) (fun _ => trivial)
      ?_).trans rfl)
    · refine (List.perm_ext_iff_of_nodup ((nodup_map_fst_jumpList _).of_map _) (by simp)).2 ?_
      rintro ⟨j, x⟩
      rw [mem_jumpList]
      refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) j
      · simp [climbJumps_apply.1, eq_comm]
      · simp [show climbJumps (r := r) p 1 = some p from climbJumps_apply.2.1, eq_comm]
      · simp [climbJumps_apply.2.2, Fin.ext_iff]
    · intro x hx
      exact ⟨mem_jumpList.1 hx ▸ canLand_climbJumps e₁ x.1, rfl⟩
  · refine Fin.cases ?_ (Fin.cases ((P.continuous_upperEnd p).comp
      (continuous_bandPoint (by fun_prop) (by fun_prop))) fun i => continuous_const)
    exact (P.continuous_upperEnd p).comp (continuous_bandPoint continuous_const
      ((continuous_subtype_val.comp hρc).div_const 2))
  · intro j t ht
    have h₀ : 0 < (t : ℝ) * s := mul_pos ht hs
    refine (position_crossingPair_upper (γ t) ?_ ?_ j).trans ?_
    · rw [hγ, hρ]; exact h₀
    · rw [hγ, bandPoint_im]; linarith
    · rw [hγ]
  · intro j t
    rw [landing_climbJumps e₁]
    have := t.2.1
    have := t.2.2
    have h₁ : |(t : ℝ) * s / 2 - 0| < 1 / 2 := by
      rw [sub_zero, abs_of_nonneg (by positivity)]; nlinarith
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) j
    · refine dist_lt_of_bandPoint (dist_upperEnd p) (by simp) ?_
      rw [hρ]
      exact h₁
    · exact dist_lt_of_bandPoint (dist_upperEnd p) (by simp) h₁
    · simp [pairPositions]
  · intro t ht i j hij
    rw [key_eq_lexKey (position_crossingPair_upper v₂ (by rw [e₂]; exact hs)
      (by rw [e₂, bandPoint_im]; linarith)), e₂] at hij
    exact pairPositions_lt_imp (isNearMiddle_upper hε.le (by linarith))
      (isNearMiddle_upper hε.le (by linarith))
      (fun e => absurd e (P.lexKey_upperEnd_lt p hε).not_gt)
      (fun _ => P.lexKey_upperEnd_lt p hε) i j hij

/-- The second point moves on the upper leg from above the first to beside it. -/
theorem map_raise (hs : 0 < (s : ℝ)) (hε : 0 < ε) (hε₁ : ε < 1 / 4)
    (e₃ : v₃.1 = (s, bandPoint 0 ((s : ℝ) / 2 + ε))) (e₂ : v₂.1 = (s, bandPoint ε ((s : ℝ) / 2)))
    (γ : Path v₃ v₂)
    (hγ : ∀ t : I, (γ t).1 =
      (s, bandPoint ((t : ℝ) * ε) ((s : ℝ) / 2 + (1 - (t : ℝ)) * ε))) :
    (patternValue J hJ (r + 2)).map (pathHom (γ.map (P.crossingPair p hw).continuous)) =
      (braid a (P.key (P.crossingPair p hw v₃)) (P.key (P.crossingPair p hw v₂))).hom := by
  have := patternValue_map_eq_chain hJ (γ.map (P.crossingPair p hw).continuous) (fun _ => none)
    (fun _ => trivial) (fun t j => framing_crossingPair_eq _ _ j)
    (fun j t => pairPositions ν (P.upperEnd p (bandPoint 0 ((s : ℝ) / 2)))
      (P.upperEnd p (bandPoint ((t : ℝ) * ε) ((s : ℝ) / 2 + (1 - (t : ℝ)) * ε))) j) ?_ ?_ ?_ ?_
  · rw [this,
      show jumpList (fun _ : Fin (r + 2) => (none : Option (Fin n))) = [] by simp [jumpList]]
    rfl
  · exact Fin.cases continuous_const (Fin.cases
      ((P.continuous_upperEnd p).comp (continuous_bandPoint (by fun_prop) (by fun_prop)))
      fun i => continuous_const)
  · intro j t ht
    refine (position_crossingPair_upper (γ t) ?_ ?_ j).trans ?_
    · rw [hγ]; exact hs
    · rw [hγ, bandPoint_im]; nlinarith [t.2.2]
    · rw [hγ]
  · intro j t
    show dist _ (P.position _) < _
    rw [position_crossingPair_upper v₃ (by rw [e₃]; exact hs)
      (by rw [e₃, bandPoint_im]; linarith), e₃]
    have := t.2.1
    have := t.2.2
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) j
    · simp [pairPositions]
    · refine dist_lt_of_bandPoint (dist_upperEnd p) ?_ ?_
      · rw [sub_zero, abs_of_nonneg (by positivity)]; nlinarith
      · rw [show (s : ℝ) / 2 + (1 - (t : ℝ)) * ε - ((s : ℝ) / 2 + ε) = -((t : ℝ) * ε) by ring,
          abs_neg, abs_of_nonneg (by positivity)]
        nlinarith
    · simp [pairPositions]
  · intro t ht i j hij
    rw [key_eq_lexKey (position_crossingPair_upper v₂ (by rw [e₂]; exact hs)
      (by rw [e₂, bandPoint_im]; linarith)), e₂] at hij
    have h₀ : 0 < (t : ℝ) * ε := mul_pos ht hε
    have h₁ : (t : ℝ) * ε ≤ ε := mul_le_of_le_one_left hε.le t.2.2
    exact pairPositions_lt_imp (isNearMiddle_upper hε.le (by linarith))
      (isNearMiddle_upper h₀.le (by linarith))
      (fun e => absurd e (P.lexKey_upperEnd_lt p hε).not_gt)
      (fun _ => P.lexKey_upperEnd_lt p h₀) i j hij

/-- The crossing of one point a little way is its jump. -/
theorem map_crossing (hs : 0 < (s : ℝ)) (hs₁ : (s : ℝ) / 2 < 1 / 4)
    (q : Path (P.crossingFamily p hw 0) (P.crossingFamily p hw s)) (ρ : I → I) (hρc : Continuous ρ)
    (hρ : ∀ t : I, (ρ t : ℝ) = (t : ℝ) * s) (hq : ∀ t, q t = P.crossingFamily p hw (ρ t)) :
    (patternValue J hJ (r + 1)).map (pathHom q) =
      (step (J p) (P.key (P.crossingFamily p hw 0)) (P.key (P.crossingFamily p hw s)) 0).hom := by
  let o₁ : Fin (r + 1) → Option (Fin n) := Function.update (fun _ => none) 0 (some p)
  have land₁ : ∀ j, P.landing (P.crossingFamily p hw 0) j (o₁ j) =
      singlePositions ν (P.upperEnd p (bandPoint 0 0)) j := by
    refine Fin.cases ?_ fun i => ?_
    · rw [show o₁ 0 = some p from Function.update_self ..]
      show P.across p _ = _
      rw [position_crossingFamily_lower]
      exact congrArg (P.upperEnd p) (P.lowerEnd_lowerEnd p _)
    · rw [show o₁ i.succ = none from Function.update_of_ne (Fin.succ_ne_zero i) _ _]
      exact position_crossingFamily_lower _
  have can₁ : ∀ j, P.CanLand (P.crossingFamily p hw 0) j (o₁ j) := by
    refine Fin.cases ?_ fun i => ?_
    · rw [show o₁ 0 = some p from Function.update_self ..]
      show (P.crossingFamily p hw 0).point 0 ∈ P.cocore p
      rw [P.point_crossingFamily_self]
      exact ⟨bandMiddle 0, by simp [bandMiddle], rfl⟩
    · rw [show o₁ i.succ = none from Function.update_of_ne (Fin.succ_ne_zero i) _ _]
      trivial
  have near₁ : ∀ y : ℝ, IsNearMiddle ν (P.snd p : ℕ) id
      (singlePositions ν (P.upperEnd p (bandPoint 0 y))) := fun y =>
    isNearMiddle_singlePositions (abs_re_upperEnd_sub p (by simp))
  have kₛ := key_eq_lexKey (c := P.crossingFamily p hw s) fun j =>
    position_crossingFamily_upper hs j
  have := patternValue_map_eq_chain hJ q o₁ can₁ (fun t j => by rw [hq]; rfl)
    (fun j t => singlePositions ν (P.upperEnd p (bandPoint 0 ((ρ t : ℝ) / 2))) j) ?_ ?_ ?_ ?_
  · rw [this, show jumpList o₁ = [(0, p)] from List.perm_singleton.1
      ((List.perm_ext_iff_of_nodup ((nodup_map_fst_jumpList _).of_map _) (by simp)).2 (by
        rintro ⟨j, x⟩
        rw [mem_jumpList]
        refine Fin.cases ?_ (fun i => ?_) j
        · simp [o₁, eq_comm]
        · simp [o₁]))]
    refine congrArg Iso.hom (step_trans_of_keyList_eq (J p) 0 ?_)
    have hk : keysOf (P.landKey (P.crossingFamily p hw 0)) o₁ = fun j => lexKey
        (singlePositions ν (P.upperEnd p (bandPoint 0 0)) j) :=
      funext fun j => congrArg lexKey (land₁ j)
    rw [kₛ, show keysOf (P.landKey (P.crossingFamily p hw 0))
      (Function.update (fun _ => none) 0 (some p)) = _ from hk]
    refine keyList_eq_keyList (kₛ ▸ P.injective_key _)
      (hk ▸ lexKey_injective.comp (P.injective_landing can₁)) fun i j hij => ?_
    exact (near₁ _).lt_imp (near₁ _) (fun x y (hx : x = 0) (hy : y = 0) e =>
      absurd (hx ▸ hy ▸ e) (lt_irrefl _)) i j hij
  · exact Fin.cases ((P.continuous_upperEnd p).comp (continuous_bandPoint continuous_const
      ((continuous_subtype_val.comp hρc).div_const 2))) fun i => continuous_const
  · intro j t ht
    rw [hq]
    exact position_crossingFamily_upper (hw := hw) (by rw [hρ]; exact mul_pos ht hs) j
  · intro j t
    rw [land₁]
    refine Fin.cases ?_ (fun i => ?_) j
    · refine dist_lt_of_bandPoint (dist_upperEnd p) (by simp) ?_
      rw [hρ, sub_zero, abs_of_nonneg (by have := t.2.1; positivity)]
      nlinarith [t.2.2, t.2.1]
    · simp [singlePositions]
  · intro t ht i j hij
    rw [kₛ] at hij
    exact (near₁ _).lt_imp (near₁ _) (fun x y (hx : x = 0) (hy : y = 0) e =>
      absurd (hx ▸ hy ▸ e) (lt_irrefl _)) i j hij

end Canon.GluingPattern

end
