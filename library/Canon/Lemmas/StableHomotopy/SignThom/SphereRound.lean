import Canon.AlgebraicTopology.StableHomotopy.SuspensionSpectrum
import Canon.Lemmas.StableHomotopy.SignThom.Round
import Canon.Lemmas.StableHomotopy.SuspensionBack

/-!
# The suspension of the sphere spectrum and the round spheres

The suspension of the sphere spectrum, whose `n`-th space is the smash product of `I^n / ∂I^n` with
the circle `I / ∂I`, maps to the spectrum of the round spheres `S^{n+1}` by the coordinates
`2 u - 1` of the cube `[-1, 1]^{n+1}`.  Stretching the cube from its centre gives an inverse up to
homotopy on every level.

## Main definitions

* `GSpectrum.SignThom.sphereRoundHom`: the map of spectra from the suspension of the sphere
  spectrum to the round spheres.
-/

open CategoryTheory Matrix SequentialSpectrum GenLoop
open scoped unitInterval Topology

noncomputable section

namespace GSpectrum.SignThom

variable {n : ℕ}

/-- The point of the interval with coordinate `x`, cut off at the ends of `[-1, 1]`. -/
def clip (x : ℝ) : I := Set.projIcc 0 1 zero_le_one ((x + 1) / 2)

theorem continuous_clip : Continuous clip :=
  continuous_projIcc.comp (by fun_prop)

theorem clip_coord (t : I) : clip (2 * (t : ℝ) - 1) = t := by
  refine (congrArg (Set.projIcc 0 1 zero_le_one) ?_).trans (Set.projIcc_val zero_le_one t)
  ring

theorem clip_of_one_le {x : ℝ} (h : 1 ≤ x) : clip x = 1 :=
  Set.projIcc_of_right_le zero_le_one (by linarith)

theorem clip_of_le_neg_one {x : ℝ} (h : x ≤ -1) : clip x = 0 :=
  Set.projIcc_of_le_left zero_le_one (by linarith)

theorem clip_of_one_le_abs {x : ℝ} (h : 1 ≤ |x|) : clip x = 0 ∨ clip x = 1 :=
  (le_abs.1 h).symm.imp (fun h => clip_of_le_neg_one (by linarith)) clip_of_one_le

theorem coord_clip {x : ℝ} (h : |x| ≤ 1) : 2 * (clip x : ℝ) - 1 = x := by
  rw [abs_le] at h
  rw [clip, Set.projIcc_of_mem zero_le_one ⟨by linarith [h.1], by linarith [h.2]⟩]
  ring

theorem clip_mul_mem {t : I} (ht : t = 0 ∨ t = 1) {l : ℝ} (hl : 1 ≤ l) :
    clip (l * (2 * (t : ℝ) - 1)) = t := by
  rcases ht with rfl | rfl
  · exact clip_of_le_neg_one (by simpa using hl)
  · exact clip_of_one_le (by norm_num [hl])

/-- The vector of the coordinates `2 u_i - 1` of a point of the cube. -/
def coords (u : Fin n → I) : Fin n → ℝ := fun i => 2 * (u i : ℝ) - 1

theorem continuous_coords : Continuous (coords : (Fin n → I) → Fin n → ℝ) := by
  unfold coords
  fun_prop

theorem one_le_coords {u : Fin n → I} (h : ∃ i, u i = 0 ∨ u i = 1) :
    1 ≤ coords u ⬝ᵥ coords u := by
  obtain ⟨i, hi⟩ := h
  refine (one_le_sq_of_mem hi).trans ((sq _).le.trans ?_)
  exact Finset.single_le_sum (f := fun i => coords u i * coords u i) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ i)

theorem one_le_coords_clip {w : Fin n → ℝ} (h : 1 ≤ w ⬝ᵥ w) :
    1 ≤ coords (fun i => clip (w i)) ⬝ᵥ coords fun i => clip (w i) := by
  by_cases hw : ∀ i, |w i| ≤ 1
  · rwa [show coords (fun i => clip (w i)) = w from funext fun i => coord_clip (hw i)]
  · obtain ⟨i, hi⟩ := not_forall.1 hw
    exact one_le_coords ⟨i, clip_of_one_le_abs (not_le.1 hi).le⟩

/-- The map from the `n`-th space of the suspension of the sphere spectrum to the round sphere
`S^{n+1}`: the cube and the circle become the cube `[-1, 1]^{n+1}`. -/
def sphereRound (n : ℕ) (p : sphereSpectrum.{0}.space n × I) : RoundSphere n :=
  Quotient.liftOn p.1 (fun q : (Fin n → I) × ULift Bool => if q.2.down then
    round (coords (Fin.snoc q.1 p.2 : Fin (n + 1) → I)) else round 1) (by
      have key (q : (Fin n → I) × ULift Bool)
          (hq : q ∈ smashSphereCollapsed n (ULift Bool) ⟨false⟩) :
          (if q.2.down then round (coords (Fin.snoc q.1 p.2 : Fin (n + 1) → I)) else round 1) =
            round 1 := by
        rcases hq with ⟨i, hi⟩ | hq
        · split_ifs
          · exact round_eq_round (one_le_coords ⟨i.castSucc, by simpa using hi⟩)
              one_le_one_dotProduct
          · rfl
        · rw [hq]; rfl
      rintro q q' (h | h)
      · rw [h]
      · exact (key q h.1).trans (key q' h.2).symm)

theorem continuous_sphereRound (n : ℕ) : Continuous (sphereRound n) := by
  refine (isQuotientMap_quotient_mk' (s := smashSphereSetoid n (ULift.{0} Bool)
    ⟨false⟩)).continuous_lift_prod_left ?_
  have h : Continuous fun p : ((Fin n → I) × ULift.{0} Bool) × I => p.1.2 :=
    continuous_snd.comp continuous_fst
  refine Continuous.if (fun p hp => ?_) (continuous_round.comp (continuous_coords.comp ?_))
    continuous_const
  · have hc : IsClopen {p : ((Fin n → I) × ULift.{0} Bool) × I | p.1.2.down = true} :=
      (isClopen_discrete {b : ULift.{0} Bool | b.down = true}).preimage h
    rw [isClopen_iff_frontier_eq_empty.1 hc] at hp
    exact hp.elim
  · exact Continuous.finSnoc (A := fun _ => I) (continuous_fst.comp continuous_fst) continuous_snd

theorem sphereRound_base (t : I) : sphereRound n (sphereSpectrum.base n, t) = round 1 := rfl

/-- The suspension of the sphere spectrum maps to the spectrum of the round spheres. -/
def sphereRoundHom : sphereSpectrum.{0}.suspension ⟶ roundSpectrum where
  app n := ⟨Quot.lift (sphereRound n) fun _ _ h =>
      have key (p : sphereSpectrum.{0}.space n × I)
          (hp : sphereSpectrum.{0}.IsCollapsed I {0, 1} n p) : sphereRound n p = round 1 := by
        obtain ⟨x, t⟩ := p
        rcases hp with h | h
        · obtain rfl : x = sphereSpectrum.base n := h
          exact sphereRound_base t
        · induction x using Quotient.inductionOn with
          | _ q =>
            obtain ⟨u, ⟨b⟩⟩ := q
            cases b
            · rfl
            · exact round_eq_round (one_le_coords ⟨Fin.last n, by
                rw [Fin.snoc_last]; exact h⟩) one_le_one_dotProduct
      (key _ h.1).trans (key _ h.2).symm,
    continuous_quot_lift _ (continuous_sphereRound n)⟩
  app_base n := sphereRound_base 0
  app_structMap n s := Quot.ind fun p => by
    obtain ⟨x, t⟩ := p
    induction x using Quotient.inductionOn with
    | _ q =>
      obtain ⟨u, ⟨b⟩⟩ := q
      cases b
      · exact (roundSpectrum.structMap_base n s).symm
      · refine congrArg round ?_
        refine (congrArg coords (Fin.cons_snoc_eq_snoc_cons (β := I) s u t).symm).trans ?_
        exact funext (Fin.cases rfl fun _ => rfl)

/-- The factor `1 + (n + 1) r`. -/
def factor (n : ℕ) (r : I) : ℝ := 1 + (n + 1) * (r : ℝ)

theorem continuous_factor (n : ℕ) : Continuous (factor n) := by
  unfold factor
  fun_prop

theorem one_le_factor (n : ℕ) (r : I) : 1 ≤ factor n r :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) r.2.1)

theorem factor_zero (n : ℕ) : factor n 0 = 1 := by simp [factor]

theorem factor_one (n : ℕ) : factor n 1 = n + 2 := by
  simp [factor]
  ring

/-- The point of the interval stretched from the centre and cut off at the ends. -/
def stretch (n : ℕ) (r u : I) : I := clip (factor n r * (2 * (u : ℝ) - 1))

theorem continuous_stretch (n : ℕ) : Continuous fun p : I × I => stretch n p.1 p.2 :=
  continuous_clip.comp (((continuous_factor n).comp continuous_fst).mul (by fun_prop))

theorem stretch_zero (n : ℕ) (u : I) : stretch n 0 u = u := by
  rw [stretch, factor_zero, one_mul, clip_coord]

theorem stretch_mem (r : I) {u : I} (hu : u = 0 ∨ u = 1) :
    stretch n r u = 0 ∨ stretch n r u = 1 := by
  rwa [stretch, clip_mul_mem hu (one_le_factor n r)]

/-- The stretching of the spheres of the sphere spectrum. -/
def stretchSphere (n : ℕ) (r : I) : sphereSpectrum.{0}.space n → sphereSpectrum.{0}.space n :=
  Quotient.map (fun q : (Fin n → I) × ULift.{0} Bool => (fun i => stretch n r (q.1 i), q.2)) (by
    have key (q : (Fin n → I) × ULift.{0} Bool)
        (hq : q ∈ smashSphereCollapsed n (ULift Bool) ⟨false⟩) :
        ((fun i => stretch n r (q.1 i), q.2) : (Fin n → I) × ULift.{0} Bool) ∈
          smashSphereCollapsed n (ULift Bool) ⟨false⟩ :=
      hq.imp (fun ⟨i, hi⟩ => ⟨i, stretch_mem r hi⟩) id
    rintro q q' (h | h)
    · exact Or.inl (by rw [h])
    · exact Or.inr ⟨key q h.1, key q' h.2⟩)

theorem continuous_stretchSphere (n : ℕ) :
    Continuous fun p : I × sphereSpectrum.{0}.space n => stretchSphere n p.1 p.2 :=
  (isQuotientMap_quotient_mk' (s := smashSphereSetoid n (ULift.{0} Bool)
    ⟨false⟩)).continuous_lift_prod_right (continuous_quotient_mk'.comp (Continuous.prodMk
      (continuous_pi fun i => (continuous_stretch n).comp (continuous_fst.prodMk
        ((continuous_apply i).comp (continuous_fst.comp continuous_snd))))
      (continuous_snd.comp continuous_snd)))

theorem exists_one_le_abs {w : Fin (n + 1) → ℝ} (h : 1 ≤ w ⬝ᵥ w) :
    ∃ i, 1 ≤ |(n + 2 : ℝ) * w i| := by
  by_contra! hw
  exact (one_le_norm_smul h (c := n + 2) (by push_cast; linarith)).not_gt
    ((pi_norm_lt_iff one_pos).2 hw)

/-- The map from the round sphere `S^{n+1}` to the `n`-th space of the suspension of the sphere
spectrum. -/
def roundSphere (n : ℕ) : C(RoundSphere n, sphereSpectrum.{0}.suspension.space n) :=
  ⟨Quot.lift (fun w => sphereSpectrum.{0}.suspensionMk n
      (SmashSphere.mk (fun i => clip ((n + 2) * w i.castSucc)) ⟨true⟩,
        clip ((n + 2) * w (Fin.last n)))) fun v w h => by
      have key {w : Fin (n + 1) → ℝ} (h : 1 ≤ w ⬝ᵥ w) : sphereSpectrum.{0}.suspensionMk n
          (SmashSphere.mk (fun i => clip ((n + 2) * w i.castSucc)) ⟨true⟩,
            clip ((n + 2) * w (Fin.last n))) = sphereSpectrum.suspension.base n := by
        obtain ⟨i, hi⟩ := exists_one_le_abs h
        refine sphereSpectrum.suspensionMk_eq_base ?_
        induction i using Fin.lastCases with
        | last => exact Or.inr (clip_of_one_le_abs hi)
        | cast i => exact Or.inl (Quotient.sound
            (Or.inr ⟨Or.inl ⟨i, clip_of_one_le_abs hi⟩, Or.inr rfl⟩))
      exact (key h.1).trans (key h.2).symm,
    continuous_quot_lift _ ((sphereSpectrum.suspensionMk n).continuous.comp (Continuous.prodMk
      (continuous_quotient_mk'.comp (Continuous.prodMk (continuous_pi fun i => continuous_clip.comp
        (continuous_const.mul (continuous_apply i.castSucc))) continuous_const))
      (continuous_clip.comp (continuous_const.mul (continuous_apply (Fin.last n))))))⟩

theorem roundSphere_base (n : ℕ) : roundSphere n (round 1) = sphereSpectrum.suspension.base n := by
  refine sphereSpectrum.suspensionMk_eq_base (Or.inr (clip_of_one_le_abs ?_))
  rw [Pi.one_apply, mul_one, abs_of_nonneg (by positivity)]
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem stretchSphere_base (n : ℕ) (r : I) :
    stretchSphere n r (sphereSpectrum.base n) = sphereSpectrum.base n :=
  Quotient.sound (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩)

/-- The stretching of the suspension of the sphere spectrum. -/
def stretchSuspension (n : ℕ) (r : I) :
    sphereSpectrum.{0}.suspension.space n → sphereSpectrum.{0}.suspension.space n :=
  Quot.map (fun p => (stretchSphere n r p.1, stretch n r p.2)) fun p q h =>
    have key (p : sphereSpectrum.{0}.space n × I)
        (h : sphereSpectrum.{0}.IsCollapsed I {0, 1} n p) :
        sphereSpectrum.{0}.IsCollapsed I {0, 1} n (stretchSphere n r p.1, stretch n r p.2) :=
      h.imp (fun h => (congrArg (stretchSphere n r) h).trans (stretchSphere_base n r))
        (stretch_mem r)
    ⟨key p h.1, key q h.2⟩

theorem continuous_stretchSuspension (n : ℕ) : Continuous
    fun p : I × sphereSpectrum.{0}.suspension.space n => stretchSuspension n p.1 p.2 := by
  have h : Continuous fun p : I × (sphereSpectrum.{0}.space n × I) =>
      (stretchSphere n p.1 p.2.1, stretch n p.1 p.2.2) :=
    ((continuous_stretchSphere n).comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).prodMk
        ((continuous_stretch n).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  have h' : Continuous fun p : I × (sphereSpectrum.{0}.space n × I) =>
      stretchSuspension n p.1 (Quot.mk _ p.2) :=
    (sphereSpectrum.{0}.suspensionMk n).continuous.comp h
  exact isQuotientMap_quot_mk.continuous_lift_prod_right h'

theorem stretchSuspension_zero (n : ℕ) (z : sphereSpectrum.{0}.suspension.space n) :
    stretchSuspension n 0 z = z := by
  induction z using Quot.ind with
  | _ p =>
    obtain ⟨x, t⟩ := p
    induction x using Quotient.inductionOn with
    | _ q =>
      exact congrArg (Quot.mk _) (Prod.ext (congrArg (Quotient.mk _) (Prod.ext
        (funext fun i => stretch_zero n (q.1 i)) rfl)) (stretch_zero n t))

theorem stretchSuspension_one (n : ℕ) (z : sphereSpectrum.{0}.suspension.space n) :
    stretchSuspension n 1 z = roundSphere n (Hom.app sphereRoundHom n z) := by
  induction z using Quot.ind with
  | _ p =>
    obtain ⟨x, t⟩ := p
    induction x using Quotient.inductionOn with
    | _ q =>
      obtain ⟨u, ⟨b⟩⟩ := q
      cases b
      · refine Eq.trans (sphereSpectrum.suspensionMk_eq_base (Or.inl ?_)) (roundSphere_base n).symm
        exact Quotient.sound (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩)
      · refine congrArg (Quot.mk _) (Prod.ext (congrArg (Quotient.mk _)
          (Prod.ext (funext fun i => ?_) rfl)) ?_)
        · simp [stretch, factor_one, coords]
        · simp [stretch, factor_one, coords]

theorem homotopicRel_roundSphere_comp (n : ℕ) : (ContinuousMap.id _).HomotopicRel
    ((roundSphere n).comp (Hom.app sphereRoundHom n)) {sphereSpectrum.suspension.base n} :=
  ⟨{ toFun := fun p => stretchSuspension n p.1 p.2
     continuous_toFun := continuous_stretchSuspension n
     map_zero_left := stretchSuspension_zero n
     map_one_left := stretchSuspension_one n
     prop' := by
      rintro r z rfl
      exact sphereSpectrum.suspensionMk_eq_base (Or.inl (stretchSphere_base n r)) }⟩

theorem homotopicRel_comp_roundSphere (n : ℕ) : (ContinuousMap.id _).HomotopicRel
    ((Hom.app sphereRoundHom n).comp (roundSphere n)) {round 1} := by
  have hK (r : I) {w : Fin (n + 1) → ℝ} (h : 1 ≤ w ⬝ᵥ w) :
      round (coords fun i => clip (factor n r * w i)) = round 1 := by
    refine round_eq_round (one_le_coords_clip (w := factor n r • w) ?_) one_le_one_dotProduct
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    exact h.trans (le_mul_of_one_le_left (zero_le_dotProduct_self w)
      (one_le_mul_of_one_le_of_one_le (one_le_factor n r) (one_le_factor n r)))
  refine ⟨{
    toFun := fun p => Quot.lift (fun w : Fin (n + 1) → ℝ =>
      round (coords fun i => clip (factor n p.1 * w i))) (fun _ _ h => (hK _ h.1).trans
        (hK _ h.2).symm) p.2
    continuous_toFun := isQuotientMap_quot_mk.continuous_lift_prod_right (continuous_round.comp
      (continuous_coords.comp (continuous_pi fun i => continuous_clip.comp
        (((continuous_factor n).comp continuous_fst).mul
          ((continuous_apply i).comp continuous_snd)))))
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · refine Quot.ind fun w => ?_
    by_cases hw : ∀ i, |w i| ≤ 1
    · refine congrArg round (funext fun i => ?_)
      show 2 * (clip (factor n 0 * w i) : ℝ) - 1 = w i
      rw [factor_zero, one_mul, coord_clip (hw i)]
    · obtain ⟨i, hi⟩ := not_forall.1 hw
      have hw' := one_le_dotProduct_of_norm ((not_le.1 hi).le.trans (norm_le_pi_norm w i))
      exact (hK 0 hw').trans (round_eq_round hw' one_le_one_dotProduct).symm
  · refine Quot.ind fun w => ?_
    show round (coords fun i => clip (factor n 1 * w i)) = round (coords (Fin.snoc
      (fun i => clip ((n + 2) * w i.castSucc)) (clip ((n + 2) * w (Fin.last n))) : Fin (n + 1) → I))
    rw [factor_one]
    exact congrArg (fun v => round (coords v))
      (Fin.snoc_init_self (α := fun _ => I) fun i => clip ((n + 2) * w i)).symm
  · rintro r z rfl
    exact hK r one_le_one_dotProduct

theorem weakEquivalences_sphereRoundHom : weakEquivalences sphereRoundHom :=
  weakEquivalences_of_levelInverse _ roundSphere roundSphere_base homotopicRel_roundSphere_comp
    homotopicRel_comp_roundSphere

end GSpectrum.SignThom
