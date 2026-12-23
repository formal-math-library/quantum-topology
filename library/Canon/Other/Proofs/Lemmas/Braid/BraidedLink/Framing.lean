import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.FreeArc
import Canon.Other.Proofs.Lemmas.Knot.GenericProjection

/-!
# Braided links with blackboard framing

Every framed braided link is isotopic to a braided link in general position with its blackboard
framing: the components are twisted one after another, with a small shear in between.
-/

noncomputable section

open scoped ContDiff Topology
open Real Set Filter Function

namespace Canon.BraidTwist

open SpatialFramedLink GeneralPosition

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The framing of the component `j` is deformed to its blackboard field. -/
def IsBlackboardAt (F : SpatialFramedLink) (j : Fin F.numComponents) : Prop :=
  AreFramingsHomotopic (F.curve j) (F.framing j) (blackboardField (F.curve j))

/-- The shear as a continuous linear map. -/
def shearMap (v : ℝ × ℝ) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := shearBy v
      map_add' := fun a b => by ext j; fin_cases j <;> simp [shearBy] <;> ring
      map_smul' := fun c a => by ext j; fin_cases j <;> simp [shearBy] <;> ring }

lemma deriv_shearBy_comp {γ : ℝ → E} (hγ : ContDiff ℝ ∞ γ) (v : ℝ × ℝ) (t : ℝ) :
    deriv (fun t => shearBy v (γ t)) t = shearBy v (deriv γ t) :=
  ((shearMap v).hasFDerivAt.comp_hasDerivAt t (hγ.differentiable (by simp) t).hasDerivAt).deriv

lemma fderiv_shearBy (v : ℝ × ℝ) (x y : E) : fderiv ℝ (shearBy v) x y = shearBy v y := by
  rw [show shearBy v = shearMap v from rfl, (shearMap v).fderiv]

/-- The angular momentum of the shadow of a sheared component. -/
def shearedMomentum (γ : ℝ → E) (v : ℝ × ℝ) (t : ℝ) : ℝ :=
  Link.planeCross (tilt v (γ t)) (tilt v (deriv γ t))

lemma continuous_shearedMomentum {γ : ℝ → E} (hγ : ContDiff ℝ ∞ γ) :
    Continuous fun p : (ℝ × ℝ) × ℝ => shearedMomentum γ p.1 p.2 := by
  have hc := fun l => (contDiff_euclidean.1 hγ l).continuous
  have hc' := fun l => (contDiff_euclidean.1 (contDiff_infty_iff_deriv.mp hγ).2 l).continuous
  have h := fun l => (hc l).comp (continuous_snd (X := ℝ × ℝ))
  have h' := fun l => (hc' l).comp (continuous_snd (X := ℝ × ℝ))
  have v1 : Continuous fun p : (ℝ × ℝ) × ℝ => p.1.1 := continuous_fst.comp continuous_fst
  have v2 : Continuous fun p : (ℝ × ℝ) × ℝ => p.1.2 := continuous_snd.comp continuous_fst
  simp only [shearedMomentum, tilt, Link.planeCross]
  exact (((h 0).add (v1.mul (h 2))).mul ((h' 1).add (v2.mul (h' 2)))).sub
    (((h 1).add (v2.mul (h 2))).mul ((h' 0).add (v1.mul (h' 2))))

lemma periodic_shearedMomentum {γ : ℝ → E} (hγ : Periodic γ 1) (v : ℝ × ℝ) :
    Periodic (shearedMomentum γ v) 1 := fun t => by
  have hd : deriv γ (t + 1) = deriv γ t := by
    rw [← deriv_comp_add_const]
    exact congrArg (fun g => deriv g t) (funext hγ)
  simp [shearedMomentum, hγ t, hd]

/-- Shearing by a small vector keeps a link braided. -/
lemma exists_ball_isBraided {L : Link} (hb : L.IsBraided) :
    ∃ r > (0 : ℝ), ∀ v ∈ Metric.ball (0 : ℝ × ℝ) r, (shearLink L v).IsBraided := by
  have hev : ∀ᶠ v in 𝓝 (0 : ℝ × ℝ),
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, 0 < shearedMomentum (L.curve j) v t := by
    refine eventually_all.2 fun j => isCompact_Icc.eventually_forall_of_forall_eventually
      fun t _ => (continuous_shearedMomentum (L.smooth j)).continuousAt.eventually
        (lt_mem_nhds ?_)
    have h := hb j t
    rw [L.deriv_shadow] at h
    simpa [shearedMomentum, tilt, Link.shadow] using h
  obtain ⟨r, hr, hU⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨r, hr, fun v hv j t => ?_⟩
  change Fin L.numComponents at j
  rw [shadow_shearLink, deriv_shadow_shearLink]
  have e := (periodic_shearedMomentum (L.periodic j) v).sub_int_mul_eq ⌊t⌋ (x := t)
  rw [mul_one] at e
  have h := hU v hv j (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  rw [show Int.fract t = t - ⌊t⌋ from rfl, e] at h
  exact h

/-- Along a family of shears that keep a link braided the blackboard field stays a framing of
the sheared curve. -/
lemma areFramingsHomotopic_shear_blackboardField {L : Link} {v : ℝ × ℝ}
    (hbr : ∀ c ∈ Icc (0 : ℝ) 1, (shearLink L (c • v)).IsBraided) (j : Fin L.numComponents) :
    AreFramingsHomotopic (fun t => shearBy v (L.curve j t))
      (fun t => shearBy v (blackboardField (L.curve j) t))
      (blackboardField fun t => shearBy v (L.curve j t)) := by
  set σ := Real.smoothTransition with hσ
  refine ⟨fun u => blackboardField fun t => shearBy (σ u • v) (L.curve j t), ?_, fun u => ?_,
    ?_, by simp [hσ]⟩
  · have hd := contDiff_euclidean.1 ((contDiff_infty_iff_deriv.mp (L.smooth j)).2.comp
      (contDiff_snd (E := ℝ) (F := ℝ) (𝕜 := ℝ) (n := ∞)))
    have hσs : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    refine contDiff_euclidean.2 fun l => ?_
    have h0 := hd 0
    have h1 := hd 1
    have h2 := hd 2
    simp only [uncurry_def, blackboardField, deriv_shearBy_comp (L.smooth j)]
    fin_cases l <;> simp [shearBy]
    · exact ((hσs.mul contDiff_const).mul h2).neg.add h1.neg
    · exact h0.add ((hσs.mul contDiff_const).mul h2)
    · exact contDiff_const
  · set w := σ u • v with hw
    have him : ∀ i t, deriv ((shearLink L w).shadow i) t ≠ 0 := fun i t h0 => by
      have h : 0 < Link.planeCross _ (deriv ((shearLink L w).shadow i) t) :=
        hbr _ ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩ i t
      simp [h0, Link.planeCross] at h
    have h := (((shearLink L w).blackboard him).isFraming j).map
      (shearMap (v - w)).contDiff (shearMap (-(v - w))).contDiff
      (fun x => show shearBy _ (shearBy _ x) = x by rw [shearBy_shearBy, neg_add_cancel,
        shearBy_zero])
      ((shearLink L w).smooth j) ((shearLink L w).periodic j)
    have hcurve : (fun t => shearMap (v - w) ((shearLink L w).curve j t)) =
        fun t => shearBy v (L.curve j t) := funext fun t => by
      show shearBy _ (shearBy w (L.curve j t)) = _
      rw [shearBy_shearBy, sub_add_cancel]
    have hfield : (fun t => fderiv ℝ (shearMap (v - w)) ((shearLink L w).curve j t)
        (((shearLink L w).blackboard him).framing j t)) =
        blackboardField fun t => shearBy w (L.curve j t) := funext fun t => by
      rw [(shearMap (v - w)).fderiv]
      show shearBy (v - w) (blackboardField (fun t => shearBy w (L.curve j t)) t) = _
      ext l
      fin_cases l <;> simp [blackboardField, shearBy]
    show IsFraming _ (blackboardField fun t => shearBy w (L.curve j t))
    rw [← hcurve, ← hfield]
    exact h
  · funext t
    simp [hσ, shearBy_zero]
    ext l
    fin_cases l <;> simp [blackboardField, shearBy]

/-- A braided framed link becomes generic by a small shear, which keeps it braided and keeps
blackboard framings. -/
theorem exists_isGeneric {F : SpatialFramedLink} (hb : F.toLink.IsBraided) :
    ∃ (G : SpatialFramedLink) (e : Fin F.numComponents ≃ Fin G.numComponents),
      F.IsIsotopic G ∧ G.toLink.IsBraided ∧ G.toLink.IsGeneric ∧
        ∀ j, IsBlackboardAt F j → IsBlackboardAt G (e j) := by
  obtain ⟨r, hr, hbr⟩ := exists_ball_isBraided hb
  obtain ⟨v, hv, hgen⟩ := exists_mem_isGeneric_shearLink F.toLink Metric.isOpen_ball
    (Metric.nonempty_ball.2 hr)
  have hs : ∀ w, ContDiff ℝ ∞ (shearBy w) := fun w => (shearMap w).contDiff
  have hinv : ∀ x, shearBy (-v) (shearBy v x) = x := fun x => by
    rw [shearBy_shearBy, neg_add_cancel, shearBy_zero]
  let G : SpatialFramedLink :=
    { toLink := shearLink F.toLink v
      framing := fun j t => shearBy v (F.framing j t)
      isFraming := fun j => by
        have h := (F.isFraming j).map (hs v) (hs (-v)) hinv (F.smooth j) (F.periodic j)
        simp only [fderiv_shearBy] at h
        exact h }
  refine ⟨G, Equiv.refl _, ⟨Equiv.refl _, shearIsotopy v, fun _ => .id, fun j t => ?_,
    fun j => ?_⟩, hbr v hv, hgen, fun j hj => ?_⟩
  · show shearBy ((1 : ℝ) • v) (F.curve j t) = shearBy v (F.curve j t)
    rw [one_smul]
  · show AreFramingsHomotopic (fun t => shearBy v (F.curve j t))
      (fun t => fderiv ℝ (shearBy ((1 : ℝ) • v)) (F.curve j t) (F.framing j t))
      fun t => shearBy v (F.framing j t)
    simp only [one_smul, fderiv_shearBy]
    exact (G.isFraming j).homotopic_refl
  · show AreFramingsHomotopic (fun t => shearBy v (F.curve j t))
      (fun t => shearBy v (F.framing j t)) (blackboardField fun t => shearBy v (F.curve j t))
    have h1 := hj.map (hs v) (hs (-v)) hinv (F.smooth j) (F.periodic j)
    simp only [fderiv_shearBy] at h1
    refine h1.trans (areFramingsHomotopic_shear_blackboardField (fun c hc => hbr _ ?_) j)
    rw [mem_ball_zero_iff] at hv ⊢
    rw [norm_smul, Real.norm_of_nonneg hc.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) hc.2) hv

lemma isBlackboardAt_replace_self {F : SpatialFramedLink} {i : Fin F.numComponents} {c : ℝ → E}
    (h : FitsAt F i c (blackboardField c)) : IsBlackboardAt (replace h) i := by
  unfold IsBlackboardAt
  rw [replace_curve_self, replace_framing_self]
  exact h.isFraming.homotopic_refl

lemma IsBlackboardAt.replace {F : SpatialFramedLink} {i j : Fin F.numComponents}
    {c w : ℝ → E} (h : FitsAt F i c w) (hj : j ≠ i) (hF : IsBlackboardAt F j) :
    IsBlackboardAt (SpatialFramedLink.replace h) j := by
  unfold IsBlackboardAt
  rw [replace_curve_of_ne h hj, replace_framing_of_ne h hj]
  exact hF

/-- Every framed braided link is isotopic to a braided link in general position with its
blackboard framing. -/
theorem exists_isIsotopic_blackboard {F : SpatialFramedLink} (hb : F.toLink.IsBraided) :
    ∃ (L : Link) (_ : L.IsBraided) (hg : L.IsGeneric),
      F.IsIsotopic (L.blackboard hg.immersed) := by
  classical
  suffices key : ∀ (n : ℕ) (F : SpatialFramedLink), F.toLink.IsBraided → F.toLink.IsGeneric →
      Nat.card {j // ¬ IsBlackboardAt F j} ≤ n → ∃ (L : Link) (_ : L.IsBraided) (hg : L.IsGeneric),
        F.IsIsotopic (L.blackboard hg.immersed) by
    obtain ⟨G, -, hFG, hGb, hGg, -⟩ := exists_isGeneric hb
    obtain ⟨L, hL, hg, h⟩ := key _ G hGb hGg le_rfl
    exact ⟨L, hL, hg, hFG.trans h⟩
  intro n
  induction n with
  | zero =>
    intro F hb hg hcard
    have hall : ∀ j, IsBlackboardAt F j := fun j => by
      by_contra h
      have : Nonempty {j // ¬ IsBlackboardAt F j} := ⟨⟨j, h⟩⟩
      have := Nat.card_pos (α := {j // ¬ IsBlackboardAt F j})
      omega
    refine ⟨F.toLink, hb, hg, Equiv.refl _, .refl, fun _ => .id, fun j t => rfl, fun j => ?_⟩
    show AreFramingsHomotopic (F.curve j)
      (fun t => fderiv ℝ (fun x => x) (F.curve j t) (F.framing j t)) (blackboardField (F.curve j))
    simp only [fderiv_fun_id, ContinuousLinearMap.coe_id', id_eq]
    exact hall j
  | succ n ih =>
    intro F hb hg hcard
    by_cases hex : ∃ i, ¬ IsBlackboardAt F i
    swap
    · push Not at hex
      have : IsEmpty {j // ¬ IsBlackboardAt F j} := ⟨fun j => j.2 (hex j.1)⟩
      exact ih F hb hg (by simp)
    obtain ⟨i, hi⟩ := hex
    obtain ⟨H, hfit, hiso, hb', harc, -⟩ :=
      exists_hasFreeArc hb hg i isClosed_empty ⟨0, not_false⟩
    obtain ⟨C, hc, hiso', hb'', -⟩ :=
      exists_blackboard_of_hasFreeArc (F := replace hfit) hb' harc 0
    obtain ⟨G, e, hiso'', hGb, hGg, hkeep⟩ := exists_isGeneric hb''
    obtain ⟨L, hL, hLg, hfin⟩ := ih G hGb hGg <| by
      have hgood : ∀ j : Fin F.numComponents, j = i ∨ IsBlackboardAt F j →
          IsBlackboardAt G (e j) := fun j hj => hkeep j <| by
        rcases eq_or_ne j i with rfl | hne
        · exact isBlackboardAt_replace_self hc
        · exact ((hj.resolve_left hne).replace hfit hne).replace hc hne
      have hlt : Nat.card {j // ¬ IsBlackboardAt G j} <
          Nat.card {j // ¬ IsBlackboardAt F j} := by
        let φ : {j // ¬ IsBlackboardAt G j} → {j // ¬ IsBlackboardAt F j} := fun j =>
          ⟨e.symm j.1, fun h => j.2 (by simpa using hgood _ (.inr h))⟩
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        refine Fintype.card_lt_of_injective_of_notMem φ
          (fun j k h => Subtype.ext (e.symm.injective (congrArg Subtype.val h))) (b := ⟨i, hi⟩) ?_
        rintro ⟨j, hj⟩
        have hv : e.symm j.1 = i := congrArg Subtype.val hj
        have hgi := hgood i (.inl rfl)
        have hej : e i = j.1 := (congrArg e hv).symm.trans (e.apply_symm_apply _)
        exact j.2 ((congrArg (IsBlackboardAt G) hej).mp hgi)
      omega
    have h : F.IsIsotopic (replace hc) := ⟨_, hiso.trans hiso'⟩
    exact ⟨L, hL, hLg, (h.trans hiso'').trans hfin⟩

end Canon.BraidTwist
