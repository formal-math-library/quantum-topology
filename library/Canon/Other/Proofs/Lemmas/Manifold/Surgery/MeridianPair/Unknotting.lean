import Canon.Other.Proofs.Knot.Link.Sublink
import Canon.Other.Proofs.Lemmas.Knot.GenericProjection
import Canon.Other.Proofs.Lemmas.Knot.GenericPlane
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.HeightIsotopy
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.SlabLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.Switch

/-!
# Unknotting a component that has a zero-framed meridian

Over a zero-framed meridian of a component every crossing of that component may be switched. So
the component may be made to lie above the rest of the link with one maximum and one minimum,
where it bounds a disc that misses the rest of the link.

## Main results

* `Canon.SpatialFramedLink.exists_unknotted`
* `Canon.SpatialFramedLink.eventually_isKirbyEquivalent_lifted`
-/

noncomputable section

open Set Function Metric
open scoped ContDiff

namespace Canon

open GeneralPosition

private abbrev E := EuclideanSpace ℝ (Fin 3)

namespace SpatialFramedLink

variable {L : SpatialFramedLink} {M : Link} {i : Fin M.numComponents}
  {g : Fin M.numComponents → ℤ}

/-- A ringed link may be moved along with the link under it. -/
private lemma exists_moved {M' : Link} (h : L.IsRinged M i g 0) (ψ : AmbientIsotopy)
    (e : Fin M.numComponents ≃ Fin M'.numComponents)
    (hM : ∀ k, ψ.toFun 1 '' range (M.curve k) = range (M'.curve (e k))) :
    ∃ L' : SpatialFramedLink, L'.IsRinged M' (e i) (g ∘ e.symm) 0 ∧ L.IsKirbyEquivalent L' := by
  obtain ⟨L', h'⟩ := exists_isRinged M' (e i) (g ∘ e.symm) 0
  exact ⟨L', h', .rel _ _ (.inl
    (h.isIsotopicUnoriented_of_isotopy ψ e h' hM fun k => by simp))⟩

/-- The pairs of visits of double points that the heights `f` and `T` order differently. -/
private def misordered (M : Link) (f T : Fin M.numComponents → ℝ → ℝ) :
    Set ((Fin M.numComponents × ℝ) × (Fin M.numComponents × ℝ)) :=
  {x | x.1.2 ∈ Ico (0 : ℝ) 1 ∧ x.2.2 ∈ Ico (0 : ℝ) 1 ∧ M.shadow x.1.1 x.1.2 = M.shadow x.2.1 x.2.2 ∧
    f x.1.1 x.1.2 < f x.2.1 x.2.2 ∧ T x.2.1 x.2.2 < T x.1.1 x.1.2}

private lemma finite_misordered (hM : M.IsGeneric) (f T : Fin M.numComponents → ℝ → ℝ) :
    (misordered M f T).Finite := by
  refine Finite.subset (Set.finite_iUnion fun k => Set.finite_iUnion fun l =>
    (hM.planeDiagram.finite_meetingPairs k l).image fun x : ℝ × ℝ => ((k, x.1), (l, x.2))) ?_
  rintro ⟨p, q⟩ ⟨hp, hq, hs, hlt, -⟩
  have hne : ¬SameParam p q := fun h => by
    have e : p = q := M.eq_of_sameParam_of_mem hp hq h
    simp [e] at hlt
  refine mem_iUnion₂.2 ⟨p.1, q.1, _, hM.planeDiagram.mem_meetingPairs hs hne, ?_⟩
  simp only [Int.fract_eq_self.2 (show 0 ≤ p.2 ∧ p.2 < 1 from hp),
    Int.fract_eq_self.2 (show 0 ≤ q.2 ∧ q.2 < 1 from hq)]

variable (hM : M.IsGeneric) {T : Fin M.numComponents → ℝ → ℝ}
  (hT : ∀ k, ContDiff ℝ ∞ (T k)) (hTp : ∀ k, Periodic (T k) 1)
  (hTs : M.SeparatesDoublePoints T)

/-- A ringed link over heights that order every double point as `T` does is isotopic to one
over `T`. -/
private lemma exists_of_misordered_eq_empty {f : Fin M.numComponents → ℝ → ℝ}
    (hf : ∀ k, ContDiff ℝ ∞ (f k)) (hp : ∀ k, Periodic (f k) 1) (hs : M.SeparatesDoublePoints f)
    (hL : L.IsRinged (M.withHeight hM f hf hp hs) i g 0) (h0 : misordered M f T = ∅) :
    ∃ L' : SpatialFramedLink,
      L'.IsRinged (M.withHeight hM T hT hTp hTs) i g 0 ∧ L.IsKirbyEquivalent L' := by
  set F : ℝ → Fin M.numComponents → ℝ → ℝ := fun u k t => (1 - u) * f k t + u * T k t
  have hFs : ∀ u k, ContDiff ℝ ∞ (F u k) := fun u k =>
    (contDiff_const.mul (hf k)).add (contDiff_const.mul (hT k))
  have hFp : ∀ u k, Periodic (F u k) 1 := fun u k t => by simp [F, hp k t, hTp k t]
  have hsep : ∀ u ∈ Icc (0 : ℝ) 1, M.SeparatesDoublePoints (F u) := fun u hu p q hp' hq hsh e => by
    by_contra hne
    rcases lt_or_gt_of_ne (fun e => hne (hs p q hp' hq hsh e)) with hlt | hlt <;>
    rcases lt_or_gt_of_ne (fun e => hne (hTs p q hp' hq hsh e)) with hlt' | hlt'
    · rcases hu.1.eq_or_lt with rfl | hu0
      · simp [F] at e
        exact hlt.ne e
      · simp only [F] at e
        nlinarith [mul_le_mul_of_nonneg_left hlt.le (sub_nonneg.2 hu.2)]
    · exact eq_empty_iff_forall_notMem.1 h0 (p, q) ⟨hp', hq, hsh, hlt, hlt'⟩
    · exact eq_empty_iff_forall_notMem.1 h0 (q, p) ⟨hq, hp', hsh.symm, hlt, hlt'⟩
    · rcases hu.1.eq_or_lt with rfl | hu0
      · simp [F] at e
        exact hlt.ne' e
      · simp only [F] at e
        nlinarith [mul_le_mul_of_nonneg_left hlt.le (sub_nonneg.2 hu.2)]
  obtain ⟨ψ, hψ⟩ := Link.exists_ambientIsotopy_of_family
    (H := fun k u t => (!₂[M.curve k t 0, M.curve k t 1, F u k t] : E)) (a := 0) (b := 1)
    (fun k => by
      have hx := fun j => (contDiff_euclidean.1 (M.smooth k) j).comp
        (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ))
      refine contDiff_euclidean.2 fun j => ?_
      fin_cases j <;> simp [uncurry, F]
      · exact hx 0
      · exact hx 1
      · exact ((contDiff_const.sub contDiff_fst).mul ((hf k).comp contDiff_snd)).add
          (contDiff_fst.mul ((hT k).comp contDiff_snd)))
    (fun u hu => ⟨M.withHeight hM (F u) (hFs u) (hFp u)
      (hsep u (by rwa [uIcc_of_le zero_le_one] at hu)), Equiv.refl _, fun k => rfl⟩)
  refine exists_moved hL ψ (Equiv.refl _) (M' := M.withHeight hM T hT hTp hTs) fun k => ?_
  rw [← range_comp]
  refine congrArg range (funext fun t => ?_)
  have h1 := hψ k t
  simp [F] at h1
  exact h1

/-- Switching crossings of `i` orders every double point as `T` does, if the heights `f` order
those away from `i` so. -/
private lemma exists_switched (n : ℕ) : ∀ {f : Fin M.numComponents → ℝ → ℝ}
    (hf : ∀ k, ContDiff ℝ ∞ (f k)) (hp : ∀ k, Periodic (f k) 1) (hs : M.SeparatesDoublePoints f)
    {L : SpatialFramedLink} {g : Fin M.numComponents → ℤ},
    L.IsRinged (M.withHeight hM f hf hp hs) i g 0 →
    (misordered M f T).ncard ≤ n → (∀ x ∈ misordered M f T, x.1.1 = i ∨ x.2.1 = i) →
    ∃ (g' : Fin M.numComponents → ℤ) (L' : SpatialFramedLink), (∀ k, k ≠ i → g' k = g k) ∧
      ((∀ x ∈ misordered M f T, x.1.1 ≠ i ∨ x.2.1 ≠ i) → g' i = g i) ∧
      L'.IsRinged (M.withHeight hM T hT hTp hTs) i g' 0 ∧ L.IsKirbyEquivalent L' := by
  induction n with
  | zero =>
    intro f hf hp hs L g hL hn _
    obtain ⟨L', h', h''⟩ := exists_of_misordered_eq_empty hM hT hTp hTs hf hp hs hL
      ((ncard_eq_zero (finite_misordered hM f T)).1 (Nat.le_zero.1 hn))
    exact ⟨g, L', fun k _ => rfl, fun _ => rfl, h', h''⟩
  | succ n ih =>
    intro f hf hp hs L g hL hn hi
    rcases (misordered M f T).eq_empty_or_nonempty with h0 | ⟨⟨p, q⟩, hpq⟩
    · obtain ⟨L', h', h''⟩ := exists_of_misordered_eq_empty hM hT hTp hTs hf hp hs hL h0
      exact ⟨g, L', fun k _ => rfl, fun _ => rfl, h', h''⟩
    obtain ⟨a, b, hab, ha⟩ : ∃ a b, ((a = p ∧ b = q) ∨ (a = q ∧ b = p)) ∧ a.1 = i :=
      (hi _ hpq).elim (fun h => ⟨p, q, .inl ⟨rfl, rfl⟩, h⟩) fun h => ⟨q, p, .inr ⟨rfl, rfl⟩, h⟩
    obtain ⟨haI, hbI, hsh, hne⟩ : a.2 ∈ Ico (0 : ℝ) 1 ∧ b.2 ∈ Ico (0 : ℝ) 1 ∧
        M.shadow a.1 a.2 = M.shadow b.1 b.2 ∧ a ≠ b := by
      obtain ⟨h1, h2, h3, h4, -⟩ := hpq
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h1, h2, h3, fun e => lt_irrefl _ (e ▸ h4)⟩
      · exact ⟨h2, h1, h3.symm, fun e => lt_irrefl _ (e ▸ h4)⟩
    set N := M.withHeight hM f hf hp hs
    have hshN : N.shadow = M.shadow := Link.shadow_withHeight
    obtain ⟨f', hf', hp', hs', hkeep, hside, hsw⟩ := exists_switch (M := N)
      Link.isGeneric_withHeight (a := a.1) (b := b.1) (t₀ := a.2) (u₀ := b.2)
      (fun e => hne (N.eq_of_sameParam_of_mem haI hbI e)) (by rw [hshN]; exact hsh) g
    rw [Link.withHeight_apply_two, Link.withHeight_apply_two] at hside
    have hs₁ : M.SeparatesDoublePoints f' := fun x y hx hy e =>
      hs' x y hx hy (by rw [hshN]; exact e)
    obtain ⟨g', L₁, hg', hg'', hL₁, hLL₁⟩ := hsw L (ha ▸ hL)
    -- the heights at the other visits stay
    have hsame : ∀ x y : Fin M.numComponents × ℝ, x.2 ∈ Ico (0 : ℝ) 1 → y.2 ∈ Ico (0 : ℝ) 1 →
        x ≠ y → M.shadow x.1 x.2 = M.shadow y.1 y.2 → x ≠ b → f' x.1 x.2 = f x.1 x.2 := by
      intro x y hx hy hxy hxs hxb
      refine (hkeep x.1 x.2 ((Link.isDoublePoint_withHeight _).2
        ⟨y, hy, fun h => hxy (M.eq_of_sameParam_of_mem hy hx h).symm, hxs.symm⟩) ?_).trans
        (Link.withHeight_apply_two _ _)
      exact fun h => hxb (M.eq_of_sameParam_of_mem hbI hx ⟨h.1.symm, h.2⟩).symm
    have hfa : f' a.1 a.2 = f a.1 a.2 := hsame a b haI hbI hne hsh hne
    have hsub : misordered M f' T ⊆ misordered M f T \ {(p, q)} := by
      rintro ⟨x, y⟩ ⟨hx, hy, hxs, hxy, hTxy⟩
      have hxy' : x ≠ y := fun e => lt_irrefl _ (e ▸ hxy)
      obtain ⟨-, -, -, hpq₁, hpq₂⟩ := hpq
      simp only at hxs hxy hTxy hpq₁ hpq₂
      have hxb : x ≠ b := by
        rintro rfl
        obtain rfl : y = a := ((hM.double x y a hx hy haI hxs hsh.symm).resolve_left hxy'
          |>.resolve_left hne.symm)
        rw [hfa] at hxy
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · linarith
        · nlinarith
      have hyb : y ≠ b := by
        rintro rfl
        obtain rfl : x = a := ((hM.double y x a hy hx haI hxs.symm hsh.symm).resolve_left
          hxy'.symm |>.resolve_left hne.symm)
        rw [hfa] at hxy
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · nlinarith
        · linarith
      rw [hsame x y hx hy hxy' hxs hxb, hsame y x hy hx hxy'.symm hxs.symm hyb] at hxy
      refine ⟨⟨hx, hy, hxs, hxy, hTxy⟩, fun e => ?_⟩
      rw [mem_singleton_iff, Prod.mk.injEq] at e
      rcases hab with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [hyb e.2, hxb e.1]
    obtain ⟨g₂, L₂, hg₂, hgi, hL₂, hLL₂⟩ := ih hf' hp' hs₁ (L := L₁) (g := g') (ha ▸ hL₁) (by
      have h1 := ncard_le_ncard hsub ((finite_misordered hM f T).sdiff)
      rw [ncard_sdiff_singleton_of_mem hpq] at h1
      omega) fun x hx => hi x (hsub hx).1
    refine ⟨g₂, L₂, fun k hk => (hg₂ k hk).trans ?_, fun hmix =>
      (hgi fun x hx => hmix x (hsub hx).1).trans (hg' i fun hib => ?_), hL₂,
      hLL₁.trans _ _ _ hLL₂⟩
    · by_cases hkb : k = b.1
      · rw [hkb] at hk ⊢
        exact hg'' (ha.symm ▸ hk)
      · exact hg' k hkb
    · -- a self crossing of `i` would be misordered
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(hmix _ hpq).elim (· ha) (· hib.symm), (hmix _ hpq).elim (· hib.symm) (· ha)]

end SpatialFramedLink

namespace SlabLink

/-- A shadow at the heights `H + cos 2π(t - s)` gives an extra curve of a link below `H - 1`. -/
private lemma isExtraCurve_raised {G : Link} {σ : ℝ → ℂ} (h : IsShadow σ) (s : ℝ) {H : ℝ}
    (hG : ∀ k t, G.curve k t 2 < H - 1) :
    G.IsExtraCurve fun t => point (σ (t - s)) (H + turnCos (t - s)) := by
  let C : Link := ofShadows (Equiv.refl (Fin 1)) fun _ => h
  have hc : (fun t => point (σ (t - s)) (H + turnCos (t - s))) =
      fun t => C.curve (0 : Fin 1) (t - s) + !₂[0, 0, H] := funext fun t => by
    ext j
    fin_cases j <;> simp [C, ofShadows, point]
    ring
  rw [hc]
  refine ⟨((C.smooth (0 : Fin 1)).comp (contDiff_id.sub contDiff_const)).add contDiff_const,
    fun t => ?_, fun t => ?_, fun a b e => ?_, fun k a t e => ?_⟩
  · simp only [show t + 1 - s = t - s + 1 by ring, C.periodic (0 : Fin 1) (t - s)]
  · rw [deriv_add_const, deriv_comp_sub_const]
    exact C.deriv_ne_zero (0 : Fin 1) _
  · obtain ⟨-, m, hm⟩ := C.eq_imp (0 : Fin 1) (0 : Fin 1) _ _ (add_right_cancel e)
    exact ⟨m, by linarith⟩
  · have h2 := congrArg (fun p : E => p 2) e
    simp [C, ofShadows, point] at h2
    have := (abs_le.1 (show |turnCos (a - s)| ≤ 1 from Real.abs_cos_le_one _)).1
    linarith [hG k t]

/-- A nowhere vanishing path spans a disc at the heights about `H`. -/
private lemma exists_raisedDisc {q : ℝ → ℂ} (hq : ContDiff ℝ ∞ q)
    (h0 : ∀ x ∈ Icc (-1 : ℝ) 1, q x ≠ 0) (H : ℝ) :
    ∃ d : ℂ → E, ContDiff ℝ ∞ d ∧ (∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z)) ∧
      InjOn d (closedBall 0 1) ∧ (∀ z, ‖z‖ ≤ 1 → H - 1 ≤ d z 2) ∧
      range (fun t => point (turnSin t * q (turnCos t)) (H + turnCos t)) = d '' sphere 0 1 := by
  have hre : ∀ {z : ℂ}, ‖z‖ ≤ 1 → z.re ∈ Icc (-1 : ℝ) 1 := fun hz =>
    abs_le.1 ((Complex.abs_re_le_norm _).trans hz)
  refine ⟨fun z => point (z.im * q z.re) (H + z.re), ?_, fun z hz => ?_, fun z hz z' hz' e => ?_,
    fun z hz => by simp [point]; linarith [(hre hz).1], ?_⟩
  · exact contDiff_point ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul
      (hq.comp Complex.reCLM.contDiff)) (contDiff_const.add Complex.reCLM.contDiff)
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hline : HasDerivAt (fun t : ℝ => z + (t : ℂ) * v) v 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const v).const_add z
    have hr : HasDerivAt (fun t : ℝ => (z + (t : ℂ) * v).re) v.re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hline
    have hm : HasDerivAt (fun t : ℝ => (z + (t : ℂ) * v).im) v.im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hline
    have hd := hasDerivAt_point (hm.ofReal_comp.mul
      (((hq.differentiable (by simp) _).hasDerivAt).scomp 0 hr)) (hr.const_add H)
    have hdiff : DifferentiableAt ℝ (fun z : ℂ => point (z.im * q z.re) (H + z.re)) z :=
      (contDiff_point ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul
        (hq.comp Complex.reCLM.contDiff))
          (contDiff_const.add Complex.reCLM.contDiff)).differentiable (by simp) z
    have hd' := (hdiff.hasFDerivAt.congr_fderiv rfl).comp_hasDerivAt_of_eq 0 hline (by simp)
    rw [hd'.unique hd, show (0 : E) = point 0 0 by ext j; fin_cases j <;> simp [point],
      point_eq_iff] at hv
    obtain ⟨h1, h2⟩ := hv
    simp [h2, h0 _ (hre hz)] at h1
    exact Complex.ext h2 h1
  · rw [mem_closedBall_zero_iff] at hz
    obtain ⟨e1, e2⟩ := point_eq_iff.1 e
    have hx : z'.re = z.re := by linarith
    rw [hx] at e1
    exact Complex.ext hx.symm (Complex.ofReal_injective (mul_right_cancel₀ (h0 _ (hre hz)) e1))
  · rw [← range_rimPoint, ← range_comp]
    refine congrArg range (funext fun t => ?_)
    simp only [Function.comp_apply, rimPoint_eq, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    rfl

end SlabLink

namespace SpatialFramedLink

open SlabLink in
/-- In general position, switching makes the component with the meridian bound a disc that
misses the others, which stay. -/
private lemma exists_unknotted_of_isGeneric {L : SpatialFramedLink} {M : Link}
    (hM : M.IsGeneric) {i : Fin M.numComponents} {g : Fin M.numComponents → ℤ}
    (h : L.IsRinged M i g 0) :
    ∃ (T : Fin M.numComponents → ℝ → ℝ) (hT : ∀ k, ContDiff ℝ ∞ (T k))
      (hTp : ∀ k, Periodic (T k) 1) (hTs : M.SeparatesDoublePoints T)
      (g' : Fin M.numComponents → ℤ) (L' : SpatialFramedLink) (d : ℂ → E),
      (∀ k, k ≠ i → g' k = g k ∧ ∀ t, T k t = M.curve k t 2) ∧
      (ContDiff ℝ ∞ d ∧ (∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z)) ∧
        InjOn d (closedBall 0 1) ∧
        range ((M.withHeight hM T hT hTp hTs).curve i) = d '' sphere 0 1 ∧
        ∀ z, ‖z‖ ≤ 1 → ∀ k, k ≠ i → d z ∉ range (M.curve k)) ∧
      L'.IsRinged (M.withHeight hM T hT hTp hTs) i g' 0 ∧ L.IsKirbyEquivalent L' := by
  classical
  obtain ⟨B, hB⟩ := M.isCompact_image.bddAbove_image
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousOn
  have hlow : ∀ k t, M.curve k t 2 < B + 2 - 1 := fun k t => by
    have : M.curve k t 2 ≤ B := hB ⟨_, mem_iUnion.2 ⟨k, t, rfl⟩, rfl⟩
    linarith
  set H : ℝ := B + 2
  -- a phase at which no double point of `i` has both visits at one height
  set S : Set ℝ := ⋃ x ∈ hM.planeDiagram.meetingPairs i i, range fun m : ℤ =>
    (x.1 + x.2 + m) / 2
  have hS : S.Countable :=
    (hM.planeDiagram.finite_meetingPairs i i).countable.biUnion fun x _ => countable_range _
  obtain ⟨φ, hφ⟩ : Sᶜ.Nonempty :=
    nonempty_compl.2 fun h =>
      absurd ((h ▸ hS).measure_zero MeasureTheory.volume) (by simp)
  set T : Fin M.numComponents → ℝ → ℝ := fun k t =>
    if k = i then H + turnCos (t - φ) else M.curve k t 2
  have hTi : ∀ t, T i t = H + turnCos (t - φ) := fun t => if_pos rfl
  have hTk : ∀ k, k ≠ i → ∀ t, T k t = M.curve k t 2 := fun k hk t => if_neg hk
  have hTge : ∀ t, H - 1 ≤ T i t := fun t => by
    rw [hTi]
    linarith [(abs_le.1 (show |turnCos (t - φ)| ≤ 1 from Real.abs_cos_le_one _)).1]
  have hT : ∀ k, ContDiff ℝ ∞ (T k) := fun k => by
    rcases eq_or_ne k i with rfl | hk
    · rw [funext hTi]
      exact contDiff_const.add (contDiff_turnCos.comp (contDiff_id.sub contDiff_const))
    · rw [funext (hTk k hk)]
      exact contDiff_euclidean.1 (M.smooth k) 2
  have hTp : ∀ k, Periodic (T k) 1 := fun k t => by
    rcases eq_or_ne k i with rfl | hk
    · rw [hTi, hTi, show t + 1 - φ = t - φ + 1 by ring, turnCos_periodic]
    · rw [hTk k hk, hTk k hk, M.periodic k]
  have hTs : M.SeparatesDoublePoints T := by
    rintro ⟨k, s⟩ ⟨l, t⟩ hs ht hsh e
    rcases eq_or_ne k i with hk | hk <;> rcases eq_or_ne l i with hl | hl
    · subst hk hl
      by_contra hne
      simp only [hTi, add_right_inj, turnCos_eq_iff] at e
      rcases e with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact hne (M.eq_of_sameParam_of_mem hs ht ⟨rfl, m, by linarith⟩)
      refine hφ (mem_iUnion₂.2 ⟨(Int.fract s, Int.fract t), hM.planeDiagram.mem_meetingPairs hsh
        fun h => hne (M.eq_of_sameParam_of_mem hs ht h), -m, ?_⟩)
      simp only [Int.fract_eq_self.2 (show 0 ≤ s ∧ s < 1 from hs),
        Int.fract_eq_self.2 (show 0 ≤ t ∧ t < 1 from ht)]
      push_cast
      linarith
    · have h1 := hTge s
      simp only [hTk l hl, hk] at e
      linarith [hlow l t]
    · have h1 := hTge t
      simp only [hTk k hk, hl] at e
      linarith [hlow k s]
    · simp only [hTk k hk, hTk l hl] at e
      refine M.eq_of_sameParam_of_mem hs ht (M.eq_imp _ _ _ _ ?_)
      simp only [Link.shadow, Prod.mk.injEq] at hsh
      ext j
      fin_cases j
      exacts [hsh.1, hsh.2, e]
  -- the heights of `M` themselves
  have hzs : M.SeparatesDoublePoints fun k t => M.curve k t 2 :=
    Link.separatesDoublePoints_of_lt fun _ _ _ _ _ h => h
  obtain ⟨L₀, hL₀, hLL₀⟩ := exists_moved h (M' := M.withHeight hM _
      (fun k => contDiff_euclidean.1 (M.smooth k) 2)
      (fun k t => by simp only [M.periodic k t]) hzs) .refl (Equiv.refl _) fun k => by
    show id '' range (M.curve k) = _
    rw [image_id]
    exact congrArg range (funext fun t => by
      ext j; fin_cases j <;> rfl)
  obtain ⟨g', L', hg', -, hL', hLL'⟩ := exists_switched hM hT hTp hTs _ _ _ hzs hL₀ le_rfl
    fun x ⟨_, _, _, h1, h2⟩ => by
      by_contra hx
      rw [not_or] at hx
      rw [hTk _ hx.1, hTk _ hx.2] at h2
      exact lt_asymm h1 h2
  refine ⟨T, hT, hTp, hTs, g', L', ?_⟩
  set N := M.withHeight hM T hT hTp hTs
  have hN : ∀ k, k ≠ i → N.curve k = M.curve k := fun k hk => funext fun t => by
    ext j
    fin_cases j <;> simp [N, Link.withHeight, hTk k hk]
  -- the shadow of `i` from its highest point
  set σ : ℝ → ℂ := fun t => ⟨M.curve i (t + φ) 0, M.curve i (t + φ) 1⟩
  have hσeq : σ = Complex.equivRealProdCLM.symm ∘ fun t => M.shadow i (t + φ) :=
    funext fun t => by
      refine Complex.ext ?_ ?_ <;> simp [σ, Link.shadow,
        Complex.equivRealProdCLM_symm_apply_re, Complex.equivRealProdCLM_symm_apply_im]
  have hσc : ∀ t, N.curve i t = point (σ (t - φ)) (H + turnCos (t - φ)) := fun t => by
    ext j
    fin_cases j <;> simp [N, Link.withHeight, point, σ, hTi]
  have hσ : IsShadow σ := by
    refine ⟨?_, fun t => ?_, fun t ht e => ?_, fun t _ e => ?_⟩
    · rw [hσeq]
      exact Complex.equivRealProdCLM.symm.contDiff.comp
        ((M.contDiff_shadow_infty i).comp (contDiff_id.add contDiff_const))
    · simp only [σ, show t + 1 + φ = t + φ + 1 by ring, M.periodic i (t + φ)]
    · obtain ⟨-, m, hm⟩ := N.eq_imp i i (t + φ) (-t + φ) (by
        rw [hσc, hσc, add_sub_cancel_right, add_sub_cancel_right, e]
        simp [turnCos])
      exact ht (turnSin_eq_zero_iff.2 ⟨-m, by push_cast; linarith⟩)
    · refine hM.immersed i (t + φ) ?_
      rw [hσeq] at e
      have hd := Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        (((M.contDiff_shadow_infty i).differentiable (by simp) (t + φ)).hasDerivAt.comp_add_const
          t φ)
      exact Complex.equivRealProdCLM.symm.injective
        ((hd.deriv.symm.trans e).trans (map_zero _).symm)
  obtain ⟨q, hq, hq0, hseg⟩ := exists_polynomial_path hσ
  -- the others
  set G := M.sublink (Finset.univ.erase i)
  set P : ℝ → ℝ → ℂ := fun u t => ((1 - u : ℝ) : ℂ) * σ t + (u : ℂ) * (turnSin t * q (turnCos t))
  set Q : ℝ → ℝ → E := fun u t => point (P u (t - φ)) (H + turnCos (t - φ))
  have hQ : ContDiff ℝ ∞ (uncurry Q) := by
    have hx : ContDiff ℝ ∞ fun x : ℝ × ℝ => x.2 - φ := contDiff_snd.sub contDiff_const
    refine contDiff_point (((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.sub contDiff_fst)).mul (hσ.smooth.comp hx)).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
        ((isShadow_mul hq hq0).smooth.comp hx))) ?_
    exact contDiff_const.add (contDiff_turnCos.comp hx)
  obtain ⟨ψ, hψ, hψQ⟩ := G.exists_ambientIsotopy_of_extraFamily hQ fun u hu =>
    isExtraCurve_raised (hseg u hu) φ fun k t => hlow _ t
  obtain ⟨d, hd, himm, hinj, hdH, hrange⟩ := exists_raisedDisc hq hq0 H
  have hfix : ∀ k, k ≠ i → ∀ t, ψ.toFun 1 (M.curve k t) = M.curve k t := fun k hk t => by
    obtain ⟨l, hl⟩ : k ∈ range ((Finset.univ.erase i).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      simp [hk]
    rw [← hl]
    exact hψ l t
  have hrim : range (N.curve i) = (ψ.invFun 1 ∘ d) '' sphere 0 1 := by
    rw [image_comp, ← hrange, ← range_comp]
    refine Eq.trans (congrArg range (funext fun t => ?_))
      ((Equiv.subRight φ).surjective.range_comp _)
    have h1 := hψQ t
    simp [Q, P] at h1
    simp [hσc, ← h1, ψ.left_inv]
  refine ⟨ψ.invFun 1 ∘ d, fun k hk => ⟨hg' k hk, hTk k hk⟩,
    ⟨(ψ.smooth_inv_at 1).comp hd, fun z hz => ?_,
    ((LeftInverse.injective (ψ.right_inv 1)).comp_injOn hinj), hrim, fun z hz k hk ⟨t, ht⟩ => ?_⟩,
      hL',
    hLL₀.trans _ _ _ hLL'⟩
  · have h1 : d = ψ.toFun 1 ∘ (ψ.invFun 1 ∘ d) := funext fun z => (ψ.right_inv 1 (d z)).symm
    have h2 := himm z hz
    rw [h1, fderiv_comp z ((ψ.smooth_at 1).differentiable (by simp) _)
      (((ψ.smooth_inv_at 1).comp hd).differentiable (by simp) z)] at h2
    exact Injective.of_comp (f := fderiv ℝ (ψ.toFun 1) _) h2
  · have h1 : d z = M.curve k t := by
      rw [← hfix k hk t, ht]
      exact (ψ.right_inv 1 (d z)).symm
    have h2 := hdH z hz
    rw [h1] at h2
    linarith [hlow k t]

/-- A component with a zero-framed meridian may be unknotted from the rest of the link by
switching its crossings over the meridian. -/
theorem exists_unknotted {L : SpatialFramedLink} {M : Link} {i : Fin M.numComponents}
    {g : Fin M.numComponents → ℤ} (h : L.IsRinged M i g 0) :
    ∃ (M' : Link) (e : Fin M.numComponents ≃ Fin M'.numComponents)
      (g' : Fin M'.numComponents → ℤ) (L' : SpatialFramedLink) (d : ℂ → E),
      (∀ k, k ≠ i → range (M'.curve (e k)) = range (M.curve k) ∧ g' (e k) = g k) ∧
      (ContDiff ℝ ∞ d ∧ (∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z)) ∧
        InjOn d (closedBall 0 1) ∧ range (M'.curve (e i)) = d '' sphere 0 1 ∧
        ∀ z, ‖z‖ ≤ 1 → ∀ k, k ≠ i → d z ∉ range (M.curve k)) ∧
      L'.IsRinged M' (e i) g' 0 ∧ L.IsKirbyEquivalent L' := by
  obtain ⟨v, -, hgen⟩ := exists_mem_isGeneric_shearLink M isOpen_univ univ_nonempty
  obtain ⟨L₁, hL₁, hLL₁⟩ := exists_moved h (M' := shearLink M v) (shearIsotopy v)
    (Equiv.refl _) fun k => by
      rw [← range_comp]
      exact congrArg range (funext fun t => by
        show shearBy ((1 : ℝ) • v) _ = shearBy v (M.curve k t)
        rw [one_smul])
  obtain ⟨T, hT, hTp, hTs, g', L₂, d, hkeep, ⟨hd, himm, hinj, hrim, hdis⟩, hL₂, hLL₂⟩ :=
    exists_unknotted_of_isGeneric hgen hL₁
  set N := (shearLink M v).withHeight hgen T hT hTp hTs
  obtain ⟨L₃, hL₃, hLL₃⟩ := exists_moved hL₂ (M' := shearLink N (-v)) (shearIsotopy (-v))
    (Equiv.refl _) fun k => by
      rw [← range_comp]
      exact congrArg range (funext fun t => by
        show shearBy ((1 : ℝ) • -v) _ = shearBy (-v) (N.curve k t)
        rw [one_smul])
  have hback : ∀ k, k ≠ i → ∀ t, shearBy (-v) (N.curve k t) = M.curve k t := fun k hk t => by
    rw [show N.curve k t = shearBy v (M.curve k t) from ?_, shearBy_shearBy, neg_add_cancel,
      shearBy_zero]
    ext j
    fin_cases j <;> simp [N, Link.withHeight, (hkeep k hk).2 t, shearLink]
  have hP : ContDiff ℝ ∞ (shearBy (-v)) := contDiff_euclidean.2 fun j => by
    fin_cases j <;> simp [shearBy] <;> fun_prop
  have hQ : ContDiff ℝ ∞ (shearBy v) := contDiff_euclidean.2 fun j => by
    fin_cases j <;> simp [shearBy] <;> fun_prop
  have hPQ : ∀ x, shearBy v (shearBy (-v) x) = x := fun x => by
    rw [shearBy_shearBy, add_neg_cancel, shearBy_zero]
  refine ⟨shearLink N (-v), Equiv.refl _, g', L₃, shearBy (-v) ∘ d,
    fun k hk => ⟨congrArg range (funext (hback k hk)), (hkeep k hk).1⟩,
    ⟨hP.comp hd, fun z hz => ?_, (LeftInverse.injective hPQ).comp_injOn hinj, ?_,
      fun z hz k hk ⟨t, ht⟩ => hdis z hz k hk ⟨t, ?_⟩⟩, hL₃,
        (hLL₁.trans _ _ _ hLL₂).trans _ _ _ hLL₃⟩
  · have h1 : d = shearBy v ∘ (shearBy (-v) ∘ d) := funext fun z => (hPQ (d z)).symm
    have h2 := himm z hz
    rw [h1, fderiv_comp z (hQ.differentiable (by simp) _)
      ((hP.comp hd).differentiable (by simp) z)] at h2
    exact Injective.of_comp (f := fderiv ℝ (shearBy v) _) h2
  · show range (shearBy (-v) ∘ N.curve i) = _
    rw [range_comp, image_comp]
    exact congrArg _ hrim
  · show shearBy v (M.curve k t) = d z
    rw [ht]
    exact hPQ (d z)

/-- A component with a zero-framed meridian passes through the other components, keeping all
framing numbers: it may be moved far away in the direction of a generic projection. -/
theorem eventually_isKirbyEquivalent_lifted {M : Link} {v : ℝ × ℝ}
    (hv : (shearLink M v).IsGeneric) (i : Fin M.numComponents) :
    ∀ᶠ C : ℝ in Filter.atTop, ∀ {g : Fin M.numComponents → ℤ} {L L' : SpatialFramedLink}
      {M' : Link} (e : Fin M.numComponents ≃ Fin M'.numComponents),
      L.IsRinged M i g 0 → L'.IsRinged M' (e i) (g ∘ e.symm) 0 →
      (∀ k, k ≠ i → range (M'.curve (e k)) = range (M.curve k)) →
      range (M'.curve (e i)) = range (fun t => M.curve i t + C • (!₂[-v.1, -v.2, 1] : E)) →
      L.IsKirbyEquivalent L' := by
  obtain ⟨B, hB⟩ := (M.isCompact_image.image_of_continuousOn
    (EuclideanSpace.proj (𝕜 := ℝ)
      (2 : Fin 3)).continuous.continuousOn).isBounded.subset_closedBall 0
  have hz : ∀ k t, |(shearLink M v).curve k t 2| ≤ B := fun k t => by
    simpa [shearLink, shearBy] using hB ⟨_, mem_iUnion.2 ⟨k, t, rfl⟩, rfl⟩
  filter_upwards [Filter.eventually_gt_atTop (2 * B)] with C hC g L L' M' e hL hL' hk hi
  set N := shearLink M v
  set z : Fin M.numComponents → ℝ → ℝ := fun k t => N.curve k t 2
  set T : Fin M.numComponents → ℝ → ℝ := fun k t => if k = i then z k t + C else z k t
  have hz' : ∀ k, ContDiff ℝ ∞ (z k) := fun k => contDiff_euclidean.1 (N.smooth k) 2
  have hzp : ∀ k, Periodic (z k) 1 := fun k t => congrArg (fun p : E => p 2) (N.periodic k t)
  have hT : ∀ k, ContDiff ℝ ∞ (T k) := fun k => by
    by_cases h : k = i
    · rw [show T k = fun t => z k t + C from funext fun t => if_pos h]
      exact (hz' k).add contDiff_const
    · rw [show T k = z k from funext fun t => if_neg h]
      exact hz' k
  have hTp : ∀ k, Periodic (T k) 1 := fun k t => by simp only [T, hzp k t]
  have hTi : ∀ k : Fin M.numComponents, k = i → ∀ t, T k t = z k t + C :=
    fun k h t => if_pos h
  have hTn : ∀ k : Fin M.numComponents, k ≠ i → ∀ t, T k t = z k t := fun k h t => if_neg h
  have hzs : N.SeparatesDoublePoints z := Link.separatesDoublePoints_of_lt fun _ _ _ _ _ h => h
  have hTs : N.SeparatesDoublePoints T := fun p q hp hq hsh e => by
    have := abs_le.1 (hz p.1 p.2)
    have := abs_le.1 (hz q.1 q.2)
    refine hzs p q hp hq hsh ?_
    simp only [T, z] at e ⊢
    split_ifs at e <;> linarith
  obtain ⟨L₁, hL₁, hLL₁⟩ := exists_moved hL (M' := N.withHeight hv z hz' hzp hzs)
    (shearIsotopy v) (Equiv.refl _) fun k => by
      rw [← range_comp]
      refine congrArg range (funext fun t => ?_)
      show shearBy ((1 : ℝ) • v) _ = _
      rw [one_smul]
      ext j
      fin_cases j <;> rfl
  obtain ⟨g', L₂, hg', hgi, hL₂, hLL₂⟩ := exists_switched hv hT hTp hTs _ _ _ hzs hL₁ le_rfl
    fun x ⟨_, _, _, h1, h2⟩ => by
      by_contra hx
      rw [not_or] at hx
      exact lt_asymm h1 (((hTn _ hx.2 _).symm.trans_lt h2).trans_eq (hTn _ hx.1 _))
  have hpt : ∀ (k : Fin M.numComponents) t,
      shearBy (-v) ((N.withHeight hv T hT hTp hTs).curve k t) =
        M.curve k t + if k = i then C • (!₂[-v.1, -v.2, 1] : E) else 0 := fun k t => by
    have hk2 : T k t = M.curve k t 2 + if k = i then C else 0 := by
      show (if k = i then N.curve k t 2 + C else N.curve k t 2) = _
      by_cases h : k = i
      · rw [if_pos h, if_pos h]
        rfl
      · rw [if_neg h, if_neg h, add_zero]
        rfl
    ext j
    by_cases h : k = i
    · rw [if_pos h] at hk2 ⊢
      fin_cases j <;> simp [N, shearBy, shearLink, Link.withHeight, hk2] <;> ring
    · rw [if_neg h, add_zero] at hk2 ⊢
      fin_cases j <;> simp [N, shearBy, shearLink, Link.withHeight, hk2]
  obtain ⟨L₃, hL₃, hLL₃⟩ := exists_moved hL₂ (M' := M') (shearIsotopy (-v)) e fun k => by
    rw [← range_comp]
    change Fin M.numComponents at k
    refine (congrArg range (funext fun t => show shearBy ((1 : ℝ) • -v) _ = _ by
      rw [one_smul, hpt k t])).trans ?_
    rcases eq_or_ne k i with rfl | h
    · simp only [if_true]
      exact hi.symm
    · simp only [if_neg h, add_zero]
      exact (hk k h).symm
  have hg : ∀ k, g' k = g k := fun k => by
    by_cases h : k = i
    · subst h
      refine hgi fun x ⟨_, _, _, h1, h2⟩ => ?_
      by_contra hx
      rw [not_or, not_not, not_not] at hx
      linarith [((hTi _ hx.2 _).symm.trans_lt h2).trans_eq (hTi _ hx.1 _)]
    · exact hg' k h
  have hLL₄ : L₃.IsIsotopicUnoriented L' :=
    hL₃.isIsotopicUnoriented_of_isotopy .refl (Equiv.refl _) hL'
      (fun k => image_id _) fun k => (hg (e.symm k)).symm
  exact ((hLL₁.trans _ _ _ hLL₂).trans _ _ _ hLL₃).trans _ _ _ (.rel _ _ (.inl hLL₄))

end SpatialFramedLink

end Canon
