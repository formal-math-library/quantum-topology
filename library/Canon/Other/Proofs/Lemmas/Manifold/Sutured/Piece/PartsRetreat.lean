import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Band
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Incompressible

/-!
# The parts of a taut piece off the filled sutures

The band pushes a part of the edge off the sutures, within itself and taking no further point to
a filled suture. So in a taut piece with sutures a loop of either part off the filled sutures
that bounds a disc in the piece bounds one there, whether or not it meets the other sutures.

## Main results

* `Canon.Sutured.Piece.exists_rPlus_push`
* `Canon.Sutured.Piece.IsTaut.discsRetreat_rPlus_diff_filled`
* `Canon.Sutured.Piece.IsTaut.discsRetreat_rMinus_diff_filled`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff unitInterval

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- `R₊` deforms within itself to where the suture function is positive, at once. -/
theorem exists_rPlus_push (P : Piece N) :
    ∃ H : C(I × P.rPlus, P.rPlus), (∀ x, H (0, x) = x) ∧
      ∀ t x, t ≠ 0 → 0 < P.sign (H (t, x) : N) := by
  classical
  obtain ⟨e, hesign, -⟩ := P.exists_band
  have hband : ∀ x : P.rPlus, P.sign x.1 ≤ 1 →
      P.height x.1 = 0 ∧ |P.sign x.1| ≤ 1 := fun x hx =>
    ⟨x.2.1, abs_le.2 ⟨by linarith [x.2.2], hx⟩⟩
  let B : Set (I × P.rPlus) := {p | P.sign p.2.1 ≤ 1}
  let v : B → P.sutures × Icc (-1 : ℝ) 1 := fun p => e.symm ⟨p.1.2.1, hband _ p.2⟩
  have hv : ∀ p : B, ((v p).2 : ℝ) = P.sign p.1.2.1 := fun p => by
    rw [← hesign, show e (v p) = _ from e.apply_symm_apply _]
  let u : B → P.sutures × Icc (-1 : ℝ) 1 := fun p =>
    ((v p).1, ⟨max (P.sign p.1.2.1) p.1.1.1,
      le_max_of_le_left (by linarith [p.1.2.2.2]), max_le p.2 p.1.1.2.2⟩)
  have hus : ∀ p : B, P.sign (e (u p) : N) = max (P.sign p.1.2.1) p.1.1.1 := fun p => hesign _
  let F : I × P.rPlus → P.rPlus := fun p =>
    if h : p ∈ B then ⟨(e (u ⟨p, h⟩) : N), (e _).2.1, by
      rw [hus]; exact le_max_of_le_left p.2.2.2⟩ else p.2
  have hF₁ : ∀ p (h : p ∈ B), (F p : N) = (e (u ⟨p, h⟩) : N) := fun p h => by
    simp [F, h]
  have htop : ∀ p (h : p ∈ B), P.sign p.2.1 = 1 → (e (u ⟨p, h⟩) : N) = p.2.1 := fun p h h1 => by
    have : u ⟨p, h⟩ = v ⟨p, h⟩ := Prod.ext rfl (Subtype.ext <| by
      show max (P.sign p.2.1) p.1.1 = ((v ⟨p, h⟩).2 : ℝ)
      rw [hv, h1, max_eq_left p.1.2.2])
    rw [this]
    exact congrArg Subtype.val (e.apply_symm_apply _)
  have hcs : Continuous fun p : I × P.rPlus => P.sign p.2.1 :=
    P.continuous_sign.comp (continuous_subtype_val.comp continuous_snd)
  have hcont : Continuous F := by
    refine continuousOn_univ.1 (ContinuousOn.mono (ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_le hcs continuous_const) (isClosed_le continuous_const hcs))
      (fun p _ => show p ∈ B ∪ {p : I × P.rPlus | 1 ≤ P.sign p.2.1} from le_total (P.sign p.2.1) 1))
    · refine continuousOn_iff_continuous_domRestrict.2 (IsInducing.subtypeVal.continuous_iff.2 ?_)
      have hvc : Continuous v := e.symm.continuous.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
      have huc : Continuous u := (hvc.fst).prodMk (((hcs.comp continuous_subtype_val).max
        (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).subtype_mk _)
      exact (continuous_subtype_val.comp (e.continuous.comp huc)).congr fun p =>
        (hF₁ p.1 p.2).symm
    · refine continuous_snd.continuousOn.congr fun p hp => ?_
      by_cases h : p ∈ B
      · exact Subtype.ext ((hF₁ p h).trans (htop p h (le_antisymm h hp)))
      · simp [F, h]
  refine ⟨⟨F, hcont⟩, fun x => ?_, fun t x ht => ?_⟩
  · show F (0, x) = x
    by_cases h : ((0 : I), x) ∈ B
    · refine Subtype.ext ((hF₁ _ h).trans ?_)
      have : u ⟨_, h⟩ = v ⟨_, h⟩ := Prod.ext rfl (Subtype.ext <| by
        show max (P.sign x.1) 0 = ((v ⟨_, h⟩).2 : ℝ)
        rw [hv, max_eq_left x.2.2])
      rw [this]
      exact congrArg Subtype.val (e.apply_symm_apply _)
    · simp [F, h]
  · show 0 < P.sign (F (t, x) : N)
    by_cases h : (t, x) ∈ B
    · rw [hF₁ _ h, hus]
      exact lt_max_of_lt_right (lt_of_le_of_ne t.2.1 fun e' => ht (Subtype.ext e'.symm))
    · rw [show F (t, x) = x by simp [F, h]]
      exact lt_of_lt_of_le one_pos (le_of_lt (not_le.1 h))

variable [SigmaCompactSpace N] {P : Piece N}

/-- In a taut piece with sutures the loops of `R₊` off some of the sutures that bound discs in the
piece bound discs there. -/
private theorem IsTaut.discsRetreat_rPlus_diff (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    (hne : P.sutures.Nonempty) {A : Set N} (hA : A ⊆ P.sutures) :
    Chartwise.DiscsRetreat P.side (P.rPlus \ A) := by
  refine Chartwise.DiscsRetreat.of_nullhomotopic fun γ γ' hγ hnull => ?_
  obtain ⟨H, h0, hpos⟩ := P.exists_rPlus_push
  have hnf : ∀ y : P.rPlus, 0 < P.sign y.1 → (y : N) ∈ P.rPlus \ A := fun y hy =>
    ⟨y.2, fun hf => hy.ne' (hA hf).2⟩
  let incl : C(↥(P.rPlus \ A), P.rPlus) := ⟨inclusion sdiff_subset, continuous_inclusion _⟩
  let push : C(P.rPlus, ↥(P.rPlus \ A)) := ⟨fun x => ⟨H (1, x), hnf _ (hpos 1 x one_ne_zero)⟩,
    (continuous_subtype_val.comp (H.continuous.comp (Continuous.prodMk_right 1))).subtype_mk _⟩
  have hHS : ∀ p : I × ↥(P.rPlus \ A), (H (p.1, incl p.2) : N) ∈ P.rPlus \ A := fun p => by
    by_cases h : p.1 = 0
    · rw [h, h0]
      exact p.2.2
    · exact hnf _ (hpos _ _ h)
  have hid : (ContinuousMap.id ↥(P.rPlus \ A)).Homotopic (push.comp incl) := ⟨
    { toFun := fun p => ⟨H (p.1, incl p.2), hHS p⟩
      continuous_toFun := (continuous_subtype_val.comp (H.continuous.comp
        (continuous_fst.prodMk (incl.continuous.comp continuous_snd)))).subtype_mk hHS
      map_zero_left := fun x => Subtype.ext (congrArg (fun w : P.rPlus => (w : N)) (h0 (incl x)) :)
      map_one_left := fun _ => rfl }⟩
  set γ₁ : C(Circle, ↥(P.rPlus \ A)) := (push.comp incl).comp γ
  have h01 : γ.Homotopic γ₁ := hid.comp (ContinuousMap.Homotopic.refl γ)
  let ι : C(↥(P.rPlus \ A), P.side) :=
    ⟨inclusion fun x (hx : x ∈ P.rPlus \ A) => hx.1.1.ge, continuous_inclusion _⟩
  obtain ⟨y, hy⟩ := hnull
  rw [show γ' = ι.comp γ from ContinuousMap.ext fun θ => Subtype.ext (hγ θ).symm] at hy
  obtain ⟨f, hf, hfside, hfe⟩ := Chartwise.exists_disc_of_nullhomotopic (ι.comp γ₁)
    ⟨y, ((ContinuousMap.Homotopic.refl ι).comp h01).symm.trans hy⟩
  have hb : MapsTo f (sphere 0 1) (P.rPlus \ P.sutures) := fun w hw => by
    rw [show f w = _ from hfe ⟨w, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 hw)⟩]
    exact ⟨(H _).2, fun hs => (hpos 1 _ one_ne_zero).ne' hs.2⟩
  -- a disc in the part
  obtain ⟨f', hf', hf'R, hf'e⟩ : ∃ f' : ℂ → N, ContinuousOn f' (closedBall 0 1) ∧
      MapsTo f' (closedBall 0 1) P.rPlus ∧ (sphere 0 1).EqOn f' f := by
    by_cases hs : Disjoint (connectedComponentIn P.rPlus (f 1)) P.sutures
    · have h1 : f 1 ∈ P.rPlus := (hb (mem_sphere_zero_iff_norm.2 norm_one)).1
      have hCe : connectedComponentIn P.rPlus (f 1) ≠ P.edge := fun he => by
        obtain ⟨x, hx⟩ := hne
        exact disjoint_left.1 hs (he.symm ▸ hx.1) hx
      have hrim : IsPreconnected (f '' sphere 0 1) :=
        ((isConnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0 zero_le_one).image f
          (hf.mono sphere_subset_closedBall)).isPreconnected
      obtain ⟨f', h₁, h₂, h₃⟩ := hP.discsRetreat_of_closed_component hN h1 hs hCe f hf hfside
        fun w hw => hrim.subset_connectedComponentIn
          (mem_image_of_mem f (mem_sphere_zero_iff_norm.2 norm_one))
          (image_subset_iff.2 fun v hv => (hb hv).1 : f '' sphere 0 1 ⊆ P.rPlus)
          (mem_image_of_mem f hw)
      exact ⟨f', h₁, h₂.mono_right (connectedComponentIn_subset _ _), h₃⟩
    · exact hP.exists_disc_extension_rPlus hN hf hfside hb (not_disjoint_iff_nonempty_inter.1 hs)
  obtain ⟨p, hp⟩ := Chartwise.nullhomotopic_of_disc hf' hf'R (incl.comp γ₁) fun θ =>
    ((hf'e (mem_sphere_zero_iff_norm.2 (Circle.norm_coe θ))).trans (hfe θ)).symm
  refine ⟨push p, h01.trans (((hid.comp (ContinuousMap.Homotopic.refl γ₁))).trans ?_)⟩
  exact (ContinuousMap.Homotopic.refl push).comp hp

/-- In a taut piece with sutures the loops of `R₊` off the filled sutures that bound discs in the
piece bound discs there. -/
theorem IsTaut.discsRetreat_rPlus_diff_filled (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    (hne : P.sutures.Nonempty) : Chartwise.DiscsRetreat P.side (P.rPlus \ P.filled) :=
  hP.discsRetreat_rPlus_diff hN hne P.filled_subset

/-- In a taut piece with sutures the loops of `R₋` off the filled sutures that bound discs in the
piece bound discs there. -/
theorem IsTaut.discsRetreat_rMinus_diff_filled (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    (hne : P.sutures.Nonempty) : Chartwise.DiscsRetreat P.side (P.rMinus \ P.filled) := by
  obtain ⟨Q, hQ, hQh, hQs⟩ := hP.exists_reverse
  have hside : Q.side = P.side := by simp only [side, hQh]
  have hR : Q.rPlus = P.rMinus := by
    ext y
    simp [rPlus, rMinus, hQh, hQs]
  have hsut : Q.sutures = P.sutures := by
    ext y
    simp [sutures, hQh, hQs]
  have := hQ.discsRetreat_rPlus_diff hN (hsut ▸ hne) (A := P.filled) (hsut ▸ P.filled_subset)
  rwa [hside, hR] at this

end Canon.Sutured.Piece

end
