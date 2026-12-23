import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.OfArcs
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.OfOpenArcs
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.LinkRuns
import Canon.Other.Proofs.Lemmas.Knot.Tangle.TracedBraid

/-!
# Arcs of a link that are traced

A path whose velocity is a positive multiple of that of the link, or a negative one, is traced
by the times of its double points; whether a point is simple is a question about the points of
the link over its place in the plane.

## Main definitions

* `Canon.Link.Follows`: the link runs along a path, forwards or backwards.

## Main results

* `Canon.Link.Follows.visits`, `Canon.Link.Follows.dirLeads`, `Canon.Link.Follows.turnsLeft`
-/

noncomputable section

namespace Canon.Link

open Set

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable (L : Link)

/-- The link runs along the path `c` on `I`, forwards for `d` true and backwards otherwise. -/
def Follows (d : Bool) (c : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∃ i u, ∃ r : ℝ, 0 < r ∧ L.curve i u = c t ∧
    HasDerivAt c ((if d then r else -r) • deriv (L.curve i) u) t

variable {L}

/-- A point over whose place the link has no other point is simple. -/
theorem isSimplePoint_of_forall {p : E}
    (h : ∀ q ∈ L.image, groundPoint q = groundPoint p → q = p) : L.IsSimplePoint p := by
  rintro i u rfl hd
  obtain ⟨y, hy, hne, he⟩ := (L.isDoublePoint_iff_mem i u).1 hd
  exact hne (h y hy he)

/-- A differentiable curve in the link along which it runs in a direction is followed so. -/
theorem RunsAlong.follows {c : ℝ → E} {I : Set ℝ} {d : Bool} (h : L.RunsAlong c I d)
    (hc : Differentiable ℝ c) (hmem : ∀ t ∈ I, c t ∈ L.image) : L.Follows d c I := fun t ht => by
  obtain ⟨i, u, hu⟩ := mem_iUnion.1 (hmem t ht)
  obtain ⟨r, hr, hd⟩ := h i u t ht hu
  have hr0 : r ≠ 0 := by
    cases d
    exacts [(show r < 0 from by simpa using hr).ne, (show 0 < r from by simpa using hr).ne']
  refine ⟨i, u, |r|⁻¹, inv_pos.2 (abs_pos.2 hr0), hu, (hc t).hasDerivAt.congr_deriv ?_⟩
  rw [hd, smul_smul]
  cases d
  · have hr' : r < 0 := by simpa using hr
    simp [abs_of_neg hr', inv_mul_cancel₀ hr0]
  · have hr' : 0 < r := by simpa using hr
    simp [abs_of_pos hr', inv_mul_cancel₀ hr0]

theorem hasDerivAt_groundPoint {c : ℝ → E} {v : E} {t : ℝ} (h : HasDerivAt c v t) :
    HasDerivAt (fun s => groundPoint (c s)) (groundPoint v) t :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t h).prodMk
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t h)

theorem deriv_shadow_eq_groundPoint (i : Fin L.numComponents) (u : ℝ) :
    deriv (L.shadow i) u = groundPoint (deriv (L.curve i) u) :=
  (hasDerivAt_groundPoint ((L.smooth i).differentiable (by simp) u).hasDerivAt).deriv

/-- Two points of a link over one another are not simple. -/
theorem not_isSimplePoint_of_groundPoint_eq {p q : E} (hp : p ∈ L.image) (hq : q ∈ L.image)
    (hne : p ≠ q) (e : groundPoint p = groundPoint q) : ¬L.IsSimplePoint p := fun h => by
  obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hp
  exact h i u rfl ((L.isDoublePoint_iff_mem i u).2 ⟨q, hq, hne.symm, e.symm⟩)

namespace Follows

variable {d e : Bool} {c c' : ℝ → E} {I J : Set ℝ} {a b t t' : ℝ}

theorem mono (h : L.Follows d c I) (hJ : J ⊆ I) : L.Follows d c J := fun t ht => h t (hJ ht)

theorem mem_image (h : L.Follows d c I) (ht : t ∈ I) : c t ∈ L.image := by
  obtain ⟨i, u, -, -, hu, -⟩ := h t ht
  exact mem_iUnion.2 ⟨i, u, hu⟩

theorem continuousOn (h : L.Follows d c I) : ContinuousOn c I := fun t ht => by
  obtain ⟨_, _, _, _, _, hd⟩ := h t ht
  exact hd.continuousAt.continuousWithinAt

theorem comp_neg (h : L.Follows d c I) : L.Follows (!d) (fun s => c (-s)) (Neg.neg ⁻¹' I) :=
  fun t ht => by
    obtain ⟨i, u, r, hr, hu, hd⟩ := h (-t) ht
    refine ⟨i, u, r, hr, hu, ?_⟩
    refine (hd.scomp t (hasDerivAt_neg t)).congr_deriv ?_
    cases d <;> simp

/-- A link follows any differentiable path that agrees with a followed one on a set in which the
times have unique derivatives. -/
theorem congr (h : L.Follows d c I) {S : Set ℝ} (hS : UniqueDiffOn ℝ S) (hI : I ⊆ S)
    (he : EqOn c' c S) (hd : ∀ t ∈ I, DifferentiableAt ℝ c' t) : L.Follows d c' I := fun t ht => by
  obtain ⟨i, u, r, hr, hu, hv⟩ := h t ht
  have hw := (hd t ht).hasDerivAt
  refine ⟨i, u, r, hr, hu.trans (he (hI ht)).symm, ?_⟩
  rwa [← (hS t (hI ht)).eq_deriv _ hw.hasDerivWithinAt
    (hv.hasDerivWithinAt.congr he (he (hI ht)))]

/-- A connected stretch that the link follows stays in one component. -/
theorem mem_range (h : L.Follows d c I) (hI : IsPreconnected I) (hs : t ∈ I) (ht : t' ∈ I)
    {i : Fin L.numComponents} (e : c t ∈ range (L.curve i)) : c t' ∈ range (L.curve i) := by
  obtain ⟨k, hk⟩ := L.exists_subset_range (hI.image c h.continuousOn) ⟨c t, t, hs, rfl⟩
    (image_subset_iff.2 fun u hu => h.mem_image hu)
  obtain ⟨u, hu⟩ := e
  obtain ⟨w, hw⟩ := hk (mem_image_of_mem c hs)
  obtain ⟨rfl, -⟩ := L.eq_imp _ _ _ _ (hu.trans hw.symm)
  exact hk (mem_image_of_mem c ht)

/-- A path that the link follows backwards or forwards runs between two of its points. -/
theorem leads (h : L.Follows true c I) (hab : a < b) (hI : Icc a b ⊆ I)
    (hfree : ∀ s ∈ Ioo a b, L.IsSimplePoint (c s)) : L.Leads (c a) (c b) := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab.le
  obtain ⟨k, v, -, -, hv, -⟩ := h a (hI ha)
  obtain ⟨φ, hφ, -, hcurve⟩ := L.exists_lift (k := k) ha (h.continuousOn.mono hI)
    (fun s hs => h.mem_image (hI hs)) hv
  have hmono := strictMonoOn_lift hφ hcurve fun s hs => by
    obtain ⟨i, u, r, hr, hu, hd⟩ := h s (hI (Ioo_subset_Icc_self hs))
    refine ⟨r, hr, ?_⟩
    rw [← L.deriv_eq_of_curve_eq (hu.trans (hcurve s (Ioo_subset_Icc_self hs)).symm)]
    simpa using hd
  refine ⟨k, φ a, φ b, hmono ha hb hab, hcurve a ha, hcurve b hb, fun w hw hd => ?_⟩
  obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hab.le hφ (Ioo_subset_Icc_self hw)
  refine hfree s ⟨lt_of_le_of_ne hs.1 fun e => ?_, lt_of_le_of_ne hs.2 fun e => ?_⟩ k (φ s)
    (hcurve s hs) hd
  · exact hw.1.ne (congrArg φ e)
  · exact hw.2.ne (congrArg φ e)

theorem dirLeads (h : L.Follows d c I) (hab : a < b) (hI : Icc a b ⊆ I)
    (hfree : ∀ s ∈ Ioo a b, L.IsSimplePoint (c s)) : L.DirLeads d (c a) (c b) := by
  cases d
  · have := h.comp_neg.leads (a := -b) (b := -a) (by linarith)
      (fun s hs => hI ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      fun s hs => hfree (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simpa [DirLeads] using this
  · exact h.leads hab hI hfree

/-- An arc of a followed path with the times `ts` of its double points is a run by them. -/
theorem visits (h : L.Follows d c I) (hI : Icc a b ⊆ I) {ts : List ℝ} (hts : ts ≠ [])
    (hsorted : (a :: (ts ++ [b])).Pairwise (· < ·))
    (hfree : ∀ s ∈ Ioo a b, s ∉ ts → L.IsSimplePoint (c s)) (hb : L.IsSimplePoint (c b)) :
    L.Visits d (c a) (ts.map c) (c b) := by
  refine visits_of_isChain hb (by simpa using hts) ?_
  suffices key : (a :: (ts ++ [b])).IsChain fun x y => L.DirLeads d (c x) (c y) by
    simpa only [List.map_cons, List.map_append, List.map_nil] using
      (List.isChain_map c (R := L.DirLeads d)).2 key
  rw [List.isChain_iff_getElem]
  intro k hk
  have hlt := List.pairwise_iff_getElem.1 hsorted
  obtain ⟨hA, hB⟩ := List.pairwise_cons.1 hsorted
  have hmem : ∀ x ∈ a :: (ts ++ [b]), x ∈ Icc a b := fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨le_rfl, (hA b (by simp)).le⟩
    refine ⟨(hA x hx).le, ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact ((List.pairwise_append.1 hB).2.2 x hx b (by simp)).le
    · exact (List.mem_singleton.1 hx).le
  obtain ⟨h₀, -⟩ := hmem _ (List.getElem_mem (l := a :: (ts ++ [b])) (n := k) (by omega))
  obtain ⟨-, h₁⟩ := hmem _ (List.getElem_mem (l := a :: (ts ++ [b])) (n := k + 1) hk)
  refine h.dirLeads (hlt k (k + 1) (by omega) hk (by omega)) ((Icc_subset_Icc h₀ h₁).trans hI)
    fun s hs => hfree s ⟨h₀.trans_lt hs.1, hs.2.trans_le h₁⟩ fun hs' => ?_
  obtain ⟨n, hn, e⟩ := List.getElem_of_mem
    (show s ∈ a :: (ts ++ [b]) from List.mem_cons_of_mem _ (List.mem_append_left _ hs'))
  rw [← e] at hs
  rcases lt_trichotomy n k with hn' | rfl | hn'
  · exact lt_asymm hs.1 (hlt n k hn _ hn')
  · exact lt_irrefl _ hs.1
  · rcases (Nat.succ_le_iff.2 hn').eq_or_lt with rfl | hn''
    · exact lt_irrefl _ hs.2
    · exact lt_asymm hs.2 (hlt (k + 1) n hk hn hn'')

/-- The velocity in the plane of the link at a point of a followed path. -/
theorem exists_deriv_shadow (h : L.Follows d c I) (ht : t ∈ I) {v : ℝ × ℝ}
    (hv : HasDerivAt (fun s => groundPoint (c s)) v t) :
    ∃ r : ℝ, 0 < r ∧ ∀ i u, L.curve i u = c t →
      (if d then v else -v) = r • deriv (L.shadow i) u := by
  obtain ⟨j, w, r, hr, hw, hd⟩ := h t ht
  refine ⟨r, hr, fun i u hu => ?_⟩
  have := hv.unique (hasDerivAt_groundPoint hd)
  rw [this, deriv_shadow_eq_groundPoint, L.deriv_eq_of_curve_eq (hu.trans hw.symm)]
  cases d <;> simp [groundPoint, Prod.smul_def]

/-- Where two followed paths have an anticlockwise pair of velocities they turn left. -/
theorem turnsLeft (h : L.Follows d c I) (h' : L.Follows e c' J) (ht : t ∈ I) (ht' : t' ∈ J)
    {v v' : ℝ × ℝ} (hv : HasDerivAt (fun s => groundPoint (c s)) v t)
    (hv' : HasDerivAt (fun s => groundPoint (c' s)) v' t') (hpos : 0 < planeCross v v') :
    L.TurnsLeft d e (c t) (c' t') := by
  intro i u j w hu hw
  obtain ⟨r, hr, hr'⟩ := h.exists_deriv_shadow ht hv
  obtain ⟨s, hs, hs'⟩ := h'.exists_deriv_shadow ht' hv'
  have e₁ := congrArg₂ planeCross (hr' i u hu) (hs' j w hw)
  have e₂ : ∀ a b : ℝ × ℝ, planeCross (r • a) (s • b) = r * s * planeCross a b := fun a b => by
    simp [planeCross]; ring
  rw [e₂] at e₁
  have hrs : 0 < r * s := mul_pos hr hs
  have hflip : ∀ a b : ℝ × ℝ, planeCross (-a) b = -planeCross a b ∧
      planeCross a (-b) = -planeCross a b ∧ planeCross (-a) (-b) = planeCross a b := fun a b => by
    refine ⟨?_, ?_, ?_⟩ <;> simp [planeCross] <;> ring
  cases d <;> cases e <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, hflip] at e₁ ⊢ <;>
    nlinarith

end Follows

end Canon.Link
