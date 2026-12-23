/-
The code of a link with an auxiliary loop along a ray, and its reduction.
-/
import Canon.Lemmas.Diagram.AnnularRay
import Canon.Lemmas.Reidemeister.GenericReadOff
import Canon.Lemmas.Reidemeister.LabelledReadOff
import Canon.Lemmas.Reidemeister.Weighted.KillArcs
import Canon.Lemmas.Reidemeister.Weighted.RayLoop

/-!
# A link with an auxiliary loop along a ray

An annular link is enlarged by an auxiliary strand along a ray and its two markers.  The labelled
code of the enlarged family has marks, and its reduction is the code of the link with the
alternating sums of the meetings with the ray.

## Main results

* `Reidemeister.IsRayLoop.exists_gaussReadOff`.
* `Reidemeister.IsRayLoop.marks_and_reduced`.
-/

open scoped Manifold
open Diagram (vertProj)

namespace Reidemeister

/-- The steps along a permutation give a path. -/
theorem isPath_ofFn {α : Type*} {σ : Equiv.Perm α} {N : ℕ} {F : ℕ → α}
    (h : ∀ i ≤ N, σ (F i) = F (i + 1)) :
    IsPath σ (F 0) (F (N + 1)) (List.ofFn fun m : Fin N => F (m + 1)) := by
  induction N generalizing F with
  | zero => exact h 0 le_rfl
  | succ N ih =>
    rw [List.ofFn_succ]
    exact ⟨h 0 (Nat.zero_le _), ih (F := fun i => F (i + 1)) fun i hi => h (i + 1) (by omega)⟩

/-- The alternating sign along a list of different entries. -/
theorem altSign_ofFn {α : Type*} [DecidableEq α] {N : ℕ} {f : Fin N → α}
    (hf : Function.Injective f) (m : Fin N) : altSign (List.ofFn f) (f m) = (-1) ^ (m : ℕ) := by
  induction N with
  | zero => exact m.elim0
  | succ N ih =>
    rw [List.ofFn_succ, altSign]
    induction m using Fin.cases with
    | zero => simp
    | succ j =>
      rw [if_neg (fun e => Fin.succ_ne_zero j (hf e)),
        ih (f := fun i => f i.succ) (fun a b e => Fin.succ_injective _ (hf e)) j]
      simp [pow_succ]

/-- The passage after `q` is `q'` when they follow each other on their circle. -/
theorem GaussReadOff.nxt_eq_of_between {κ C : Type*} {T : κ → ℝ}
    {γ : κ → ℝ → EuclideanSpace ℝ (Fin 3)} {pt : C → Bool → κ × ℝ} {sgn : C → Bool}
    {nxt : C × Bool → C × Bool} {loops : ℕ} (h : GaussReadOff T γ pt sgn nxt loops) {i : κ}
    {q q' : C × Bool} {t t' : ℝ} (hq : SamePoint T (pt q.1 q.2) (i, t))
    (hq' : SamePoint T (pt q'.1 q'.2) (i, t')) (h1 : t < t') (h2 : t' ≤ t + T i)
    (hb : ∀ (r : C × Bool), ∀ u ∈ Set.Ioo t t', ¬ SamePoint T (pt r.1 r.2) (i, u)) :
    nxt q = q' := by
  refine IsNextPassage.unique h.inj' (h.next q) ?_
  obtain ⟨e1, ka, ha⟩ := hq
  obtain ⟨e2, kb, hkb⟩ := hq'
  dsimp only at e1 e2 ha hkb
  refine ⟨e2.trans e1.symm, kb - ka, ?_, ?_, fun c l hc hcon => ?_⟩
  · dsimp only
    rw [e1] at ha ⊢
    rw [e2] at hkb
    push_cast
    linarith
  · dsimp only
    rw [e1] at ha ⊢
    rw [e2] at hkb
    push_cast
    linarith
  · dsimp only at hc hcon
    rw [e1] at hc hcon ha
    rw [e2] at hkb
    refine hb c ((pt c.1 c.2).2 + ((l + ka : ℤ) : ℝ) * T i)
      ⟨by push_cast at hcon ⊢; linarith [hcon.1], by push_cast at hcon ⊢; linarith [hcon.2]⟩
      ⟨hc, l + ka, ?_⟩
    dsimp only
    rw [hc]

namespace IsRayLoop

variable {k : ℕ} {P : Diagram.PlaneDiagram k} {α : ℝ}
  {S : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3)} {tV tW : ℝ}
  {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}

/-- The projection of a point of the thickened annulus is in the open annulus. -/
theorem norm_vertProj_mem (hK : K.IsAnnular) (i : Fin k) (t : ℝ) :
    (1 < ‖vertProj (K i t)‖ ∧ ‖vertProj (K i t)‖ < 2) ∧ 0 < K i t 2 := by
  obtain ⟨⟨h1, h2⟩, h3, -⟩ := hK i t
  have e : ‖vertProj (K i t)‖ ^ 2 = K i t 0 ^ 2 + K i t 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [vertProj]
  have := norm_nonneg (vertProj (K i t))
  exact ⟨⟨by nlinarith, by nlinarith⟩, h3⟩

/-- The enlarged family lies in the regions. -/
theorem mem_rayRegion (hS : IsRayLoop P α S tV tW) (hK : K.IsAnnular) (x : (Fin k ⊕ Fin 3) × ℝ) :
    Sum.elim (fun i => K i) S x.1 x.2 ∈ rayRegion k x.1 := by
  obtain ⟨i | a, t⟩ := x
  · obtain ⟨⟨h1, h2⟩, h3⟩ := norm_vertProj_mem hK i t
    simp only [rayRegion, Sum.elim_inl, Set.mem_ofPred_eq]
    exact ⟨by linarith, by linarith, by linarith⟩
  · exact hS.mem a t

/-- In the regions, a double point with the first branch higher is one of the link, of the link
over the strand, or of a marker over the strand. -/
theorem double_cases (hS : IsRayLoop P α S tV tW) (hK : K.IsAnnular) {x y : (Fin k ⊕ Fin 3) × ℝ}
    (hsh : vertProj (Sum.elim (fun i => K i) S x.1 x.2) =
      vertProj (Sum.elim (fun i => K i) S y.1 y.2))
    (hz : Sum.elim (fun i => K i) S y.1 y.2 2 < Sum.elim (fun i => K i) S x.1 x.2 2) :
    (∃ i j, x.1 = .inl i ∧ y.1 = .inl j) ∨ (∃ i, x.1 = .inl i ∧ y.1 = .inr 0) ∨
      ∃ a, a ≠ 0 ∧ x.1 = .inr a ∧ y.1 = .inr 0 := by
  have hP := hS.mem_rayRegion hK x
  have hQ := hS.mem_rayRegion hK y
  obtain ⟨i | a, s⟩ := x <;> obtain ⟨j | b, t⟩ := y
  · exact Or.inl ⟨i, j, rfl, rfl⟩
  · refine Or.inr (Or.inl ⟨i, rfl, ?_⟩)
    obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    · rfl
    all_goals
      simp [rayRegion] at hP hQ
      simp only [Sum.elim_inl, Sum.elim_inr] at hsh
      rw [hsh] at hP
      linarith [hP.1, hP.2.1, hQ.1]
  · exfalso
    obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    all_goals
      simp [rayRegion] at hP hQ
      simp only [Sum.elim_inl, Sum.elim_inr] at hz
      linarith [hQ.2.2]
  · simp only [Sum.elim_inr] at hsh hz
    have hab : a ≠ b := by
      rintro rfl
      obtain ⟨-, l, hl⟩ := hS.simple a s t hsh
      dsimp only at hl
      rw [hl, show S a (s + l * (2 * Real.pi)) = S a s from (hS.periodic a).int_mul l s] at hz
      exact lt_irrefl _ hz
    refine Or.inr (Or.inr ⟨a, ?_, rfl, ?_⟩)
    · rintro rfl
      obtain rfl | rfl : b = 1 ∨ b = 2 := by omega
      all_goals
        simp [rayRegion] at hP hQ
        linarith [hQ.2.1]
    · by_contra hb
      have hb0 : b ≠ 0 := fun e => hb (congrArg Sum.inr e)
      have ha0 : a ≠ 0 := by
        rintro rfl
        obtain rfl | rfl : b = 1 ∨ b = 2 := by omega
        all_goals
          simp [rayRegion] at hP hQ
          linarith [hQ.2.1]
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by omega
      all_goals
        simp [rayRegion] at hP hQ
        rw [hsh] at hP
        linarith [hP.1, hQ.1]

/-- The vertical projection of the enlarged family. -/
theorem vertProj_sumElim (hP : P.IsProjectionOf K) :
    (fun a t => vertProj (Sum.elim (fun i => K i) S a t)) =
      Sum.elim (fun i => P i) fun a t => vertProj (S a t) := by
  funext a t
  rcases a with i | a
  · exact (hP.1 i t).symm
  · rfl

/-- **The enlarged family has Gauss data.** -/
theorem exists_gaussReadOff (hS : IsRayLoop P α S tV tW) (hP : P.IsProjectionOf K)
    (hK : K.IsAnnular) :
    ∃ (n : ℕ) (pt : Fin n → Bool → (Fin k ⊕ Fin 3) × ℝ) (sgn : Fin n → Bool)
      (nxt : Fin n × Bool → Fin n × Bool) (loops : ℕ),
      GaussReadOff (fun _ => 2 * Real.pi) (Sum.elim (fun i => K i) S) pt sgn nxt loops := by
  refine IsGeneric.exists_gaussReadOff (by rw [vertProj_sumElim hP]; exact hS.generic)
    (fun a => ?_) (fun a => ?_) fun a b s t hc hz => ?_
  · rcases a with i | a
    · exact ((K.contDiff i).differentiable (by simp))
    · exact (hS.contDiff a).differentiable (by simp)
  · rcases a with i | a
    · exact K.periodic i
    · exact hS.periodic a
  · obtain ⟨hsh, hns⟩ := hc
    have hpt : Sum.elim (fun i => K i) S a s = Sum.elim (fun i => K i) S b t := by
      ext j
      fin_cases j
      · simpa [vertProj] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hsh
      · simpa [vertProj] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hsh
      · exact hz
    have ha := hS.mem_rayRegion hK (a, s)
    have hb := hS.mem_rayRegion hK (b, t)
    rcases a with i | a <;> rcases b with j | b
    · obtain ⟨rfl, hl⟩ := K.injective (i := i) (j := j) hpt
      exact hns ⟨rfl, hl⟩
    · obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      all_goals
        simp only [Sum.elim_inl, Sum.elim_inr] at hpt
        simp [rayRegion, hpt] at ha hb
        linarith [ha.2.2]
    · obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      all_goals
        simp only [Sum.elim_inl, Sum.elim_inr] at hpt
        simp [rayRegion, hpt] at ha hb
        linarith [hb.2.2]
    · by_cases hab : a = b
      · subst hab
        exact hns ⟨rfl, (samePoint_iff.1 (hS.simple a s t hsh)).2⟩
      · simp only [Sum.elim_inr] at hpt
        exact hab (eq_of_mem_rayRegion (hS.mem a s) (by rw [hpt]; exact hS.mem b t))

variable {n n' : ℕ} {pt : Fin n → Bool → Fin k × ℝ} {sgn : Fin n → Bool}
  {nxt : Fin n × Bool → Fin n × Bool} {loops : ℕ}
  {pt' : Fin n' → Bool → (Fin k ⊕ Fin 3) × ℝ} {sgn' : Fin n' → Bool}
  {nxt' : Fin n' × Bool → Fin n' × Bool} {loops' : ℕ}

/-- A double point of the enlarged family, first branch higher, is a crossing. -/
theorem exists_crossing (hS : IsRayLoop P α S tV tW)
    (hp : GaussReadOff (fun _ => 2 * Real.pi) (Sum.elim (fun i => K i) S) pt' sgn' nxt' loops')
    {x y : (Fin k ⊕ Fin 3) × ℝ} (hsh : SameShadowAt (Sum.elim (fun i => K i) S) x y)
    (hz : Sum.elim (fun i => K i) S y.1 y.2 2 < Sum.elim (fun i => K i) S x.1 x.2 2) :
    ∃ c, SamePoint (fun _ => 2 * Real.pi) (pt' c true) x ∧
      SamePoint (fun _ => 2 * Real.pi) (pt' c false) y := by
  have hper : ∀ a, Function.Periodic (Sum.elim (fun i => K i) S a) (2 * Real.pi) := fun a => by
    rcases a with i | a
    · exact K.periodic i
    · exact hS.periodic a
  have hns : ¬ SamePoint (fun _ => 2 * Real.pi) x y := fun hs => by
    rw [hs.apply_eq hper] at hz
    exact lt_irrefl _ hz
  obtain ⟨c, b, h1, h2⟩ := hp.complete x y hsh hns
  cases b
  · have := hp.height c
    rw [Bool.not_false] at h2
    rw [h1.apply_eq hper, h2.apply_eq (γ := Sum.elim (fun i => K i) S) hper] at this
    linarith
  · exact ⟨c, h1, h2⟩

/-- The data of the two ends and of the hits along the strand. -/
theorem exists_hit_crossings (hS : IsRayLoop P α S tV tW) (hP : P.IsProjectionOf K)
    (hK : K.IsAnnular) {N : ℕ} {x : Fin N → Fin k × ℝ} (hx : IsRayHits P α x)
    (hp : GaussReadOff (fun _ => 2 * Real.pi) (Sum.elim (fun i => K i) S) pt' sgn' nxt' loops') :
    ∃ (cr : Fin N → Fin n') (a b : Fin n') (tm : Fin N → ℝ),
      (∀ m, SamePoint (fun _ => 2 * Real.pi) (pt' (cr m) true) (.inl (x m).1, (x m).2) ∧
        SamePoint (fun _ => 2 * Real.pi) (pt' (cr m) false) (.inr 0, tm m) ∧ tm m ∈ Set.Ioo tV tW) ∧
      StrictMono tm ∧
      ((pt' a true).1 = .inr 1 ∧ sgn' a = false ∧
        SamePoint (fun _ => 2 * Real.pi) (pt' a false) (.inr 0, tV)) ∧
      ((pt' b true).1 = .inr 2 ∧ sgn' b = false ∧
        SamePoint (fun _ => 2 * Real.pi) (pt' b false) (.inr 0, tW)) ∧
      ∀ (r : Fin n' × Bool), ∀ u ∈ Set.Ioo tV tW,
        SamePoint (fun _ => 2 * Real.pi) (pt' r.1 r.2) (.inr 0, u) → ∃ m, u = tm m := by
  set γ := Sum.elim (fun i => K i) S with hγ
  have hper : ∀ a, Function.Periodic (γ a) (2 * Real.pi) := fun a => by
    rcases a with i | a
    · exact K.periodic i
    · exact hS.periodic a
  set f : ℝ → ℝ := fun t => ‖vertProj (S 0 t)‖ with hf
  have hfc : ContinuousOn f (Set.Icc tV tW) := by
    refine (Continuous.norm ?_).continuousOn
    rw [show (fun t => vertProj (S 0 t)) = fun t => Diagram.vertProjL (S 0 t) from rfl]
    exact Diagram.vertProjL.continuous.comp (hS.contDiff 0).continuous
  have hray : ∀ t ∈ Set.Icc tV tW, vertProj (S 0 t) = Diagram.AnnularPD.rayPoint α (f t) := by
    intro t ht
    obtain ⟨r, hr, e⟩ := hS.onRay t ht
    rw [hf]
    simp only [e, Diagram.norm_rayPoint α hr.le]
  have hnorm : ∀ m, 1 < ‖P (x m).1 (x m).2‖ ∧ ‖P (x m).1 (x m).2‖ < 2 := fun m => by
    rw [hP.1]
    exact (norm_vertProj_mem hK _ _).1
  have htm : ∀ m, ∃ t ∈ Set.Ioo tV tW, f t = ‖P (x m).1 (x m).2‖ := fun m =>
    intermediate_value_Ioo hS.lt_add.1.le hfc
      ⟨by linarith [hS.norm_ends.1, hnorm m], by linarith [hS.norm_ends.2, hnorm m]⟩
  choose tm htmI htmf using htm
  have hPt : ∀ m, vertProj (S 0 (tm m)) = vertProj (K (x m).1 (x m).2) := fun m => by
    obtain ⟨r, hr, e⟩ := hx.onRay m
    rw [hray _ (Set.Ioo_subset_Icc_self (htmI m)), htmf, e, Diagram.norm_rayPoint α hr.le, ← e,
      hP.1]
  have hhit : ∀ m, ∃ c, SamePoint (fun _ => 2 * Real.pi) (pt' c true) (.inl (x m).1, (x m).2) ∧
      SamePoint (fun _ => 2 * Real.pi) (pt' c false) (.inr 0, tm m) := by
    intro m
    refine hS.exists_crossing hp (sameShadowAt_iff.2 (hPt m).symm) ?_
    have h1 := (norm_vertProj_mem hK (x m).1 (x m).2).2
    have h2 : S 0 (tm m) ∈ rayRegion k (.inr 0) := hS.mem 0 (tm m)
    simp [rayRegion] at h2 ⊢
    linarith
  choose cr hcr using hhit
  have hmarker : ∀ {a : Fin 3} {s t : ℝ}, a ≠ 0 → vertProj (S a s) = vertProj (S 0 t) →
      turn S (a, s) (0, t) < 0 → ∃ c, (pt' c true).1 = .inr a ∧ sgn' c = false ∧
        SamePoint (fun _ => 2 * Real.pi) (pt' c false) (.inr 0, t) := by
    intro a s t ha hsh hturn
    have h1 : S a s ∈ rayRegion k (.inr a) := hS.mem a s
    have h2 : S 0 t ∈ rayRegion k (.inr 0) := hS.mem 0 t
    obtain ⟨c, hc1, hc2⟩ := hS.exists_crossing (x := (.inr a, s)) (y := (.inr 0, t)) hp
      (sameShadowAt_iff.2 hsh) (by
        obtain rfl | rfl : a = 1 ∨ a = 2 := by omega
        all_goals
          simp [rayRegion] at h1 h2 ⊢
          linarith [h1.2.1])
    refine ⟨c, hc1.1, ?_, hc2⟩
    have e := turn_congr hper hc1 hc2
    have hsg := hp.sgn_iff c
    rw [e] at hsg
    have : turn γ (.inr a, s) (.inr 0, t) = turn S (a, s) (0, t) := rfl
    rw [this] at hsg
    exact Bool.eq_false_iff.2 fun ht => absurd (hsg.1 ht) (not_lt.2 hturn.le)
  obtain ⟨sV, hsV, htV⟩ := hS.start
  obtain ⟨sW, hsW, htW⟩ := hS.stop
  obtain ⟨a, ha⟩ := hmarker (by decide) hsV htV
  obtain ⟨b, hb⟩ := hmarker (by decide) hsW htW
  refine ⟨cr, a, b, tm, fun m => ⟨(hcr m).1, (hcr m).2, htmI m⟩, fun m m' hmm => ?_, ha, hb,
    fun r u hu hr => ?_⟩
  · refine (hS.strictMonoOn.lt_iff_lt (Set.Ioo_subset_Icc_self (htmI m))
      (Set.Ioo_subset_Icc_self (htmI m'))).1 ?_
    show f (tm m) < f (tm m')
    rw [htmf, htmf]
    exact hx.strictMono hmm
  · -- the other passage is on the link
    set q := pt' r.1 (!r.2) with hq
    have hrval : γ (pt' r.1 r.2).1 (pt' r.1 r.2).2 = S 0 u := hr.apply_eq hper
    have hsh : vertProj (γ q.1 q.2) = vertProj (S 0 u) := by
      rw [← hrval]
      exact (hp.isCrossing r.1 r.2).1.symm
    rcases hqe : q with ⟨i | a, s⟩ <;> rw [hqe] at hsh
    · simp only [hγ, Sum.elim_inl] at hsh
      have hfu : 0 < f u := by
        simp only [hf, ← hsh]
        linarith [(norm_vertProj_mem hK i s).1.1]
      obtain ⟨m, hm⟩ := hx.exhaust i s ⟨f u, hfu,
        by rw [hP.1, hsh, hray u (Set.Ioo_subset_Icc_self hu)]⟩
      refine ⟨m, hS.strictMonoOn.injOn (Set.Ioo_subset_Icc_self hu)
          (Set.Ioo_subset_Icc_self (htmI m)) ?_⟩
      show f u = f (tm m)
      obtain ⟨hi, l, hl⟩ := hm
      rw [htmf, hf]
      simp only [← hsh, ← hP.1, ← hi]
      rw [show s = (x m).2 + l * (2 * Real.pi) by linarith]
      exact congrArg norm ((P.periodic i).int_mul l _)
    · exfalso
      simp only [hγ, Sum.elim_inr] at hsh
      by_cases ha : a = 0
      · subst ha
        have hs : SamePoint (fun _ => 2 * Real.pi) q (pt' r.1 r.2) := by
          refine SamePoint.trans ?_ hr.symm
          obtain ⟨-, hl⟩ := hS.simple 0 s u hsh
          rw [hqe]
          exact ⟨rfl, hl⟩
        have := (hp.inj _ _ _ _ hs).2
        simp at this
      · exact hS.avoid u hu a ha s hsh

/-- **Marks and reduction.**  The code of the enlarged family has marks, and the code of the link
with the weights of the meetings with the ray is its reduction. -/
theorem marks_and_reduced (hS : IsRayLoop P α S tV tW) (hP : P.IsProjectionOf K)
    (hK : K.IsAnnular) {N : ℕ} {x : Fin N → Fin k × ℝ} (hx : IsRayHits P α x)
    (h : GaussReadOff (fun _ => 2 * Real.pi) (fun i => K i) pt sgn nxt loops) [h.toGaussCode.Planar]
    (hp : GaussReadOff (fun _ => 2 * Real.pi) (Sum.elim (fun i => K i) S) pt' sgn' nxt' loops')
    [hp.toGaussCode.Planar] :
    (rayMarkers k).Marks hp.labelledCode ∧
      (rayMarkers k).Reduced hp.labelledCode (h.hitCode x) := by
  classical
  set μ := rayMarkers k with hμ
  set G := hp.toGaussCode with hG
  set γ := Sum.elim (fun i => K i) S with hγ
  have hper : ∀ a, Function.Periodic (γ a) (2 * Real.pi) := fun a => by
    rcases a with i | a
    · exact K.periodic i
    · exact hS.periodic a
  have hcases := fun c => hS.double_cases hK (x := pt' c true) (y := pt' c false)
    (hp.isCrossing c true).1 (hp.height c)
  have hlab : ∀ q, hp.labelledCode.label q = (pt' q.1 q.2).1 := fun _ => rfl
  -- the marks
  have hmarks : μ.Marks hp.labelledCode := by
    refine ⟨fun c => ?_, fun a ha b => ?_⟩
    · simp only [hlab, Markers.IsLinkCrossing, hμ, isLink_rayMarkers_iff]
      rcases hcases c with ⟨i, j, h1, h2⟩ | ⟨i, h1, h2⟩ | ⟨a, ha, h1, h2⟩
      · exact Or.inl ⟨⟨i, h1⟩, ⟨j, h2⟩⟩
      · exact Or.inr (Or.inl ⟨⟨i, h1⟩, h2⟩)
      · obtain rfl | rfl : a = 1 ∨ a = 2 := by omega
        · exact Or.inr (Or.inr ⟨Or.inl h1, h2⟩)
        · exact Or.inr (Or.inr ⟨Or.inr h1, h2⟩)
    · obtain ⟨a, ha0, rfl⟩ : ∃ a', a' ≠ 0 ∧ a = Sum.inr a' := by
        rcases ha with rfl | rfl
        · exact ⟨1, by decide, rfl⟩
        · exact ⟨2, by decide, rfl⟩
      obtain ⟨s, t, hst, hb⟩ := hS.exists_meeting a ha0 b
      have hex : ∃ c, (pt' c true).1 = .inr a ∧ sgn' c = b ∧
          SamePoint (fun _ => 2 * Real.pi) (pt' c true) (.inr a, s) ∧
          SamePoint (fun _ => 2 * Real.pi) (pt' c false) (.inr 0, t) := by
        have h1 : S a s ∈ rayRegion k (.inr a) := hS.mem a s
        have h2 : S 0 t ∈ rayRegion k (.inr 0) := hS.mem 0 t
        obtain ⟨c, hc1, hc2⟩ := hS.exists_crossing (x := (.inr a, s)) (y := (.inr 0, t)) hp
          (sameShadowAt_iff.2 hst) (by
            obtain rfl | rfl : a = 1 ∨ a = 2 := by omega
            all_goals
              simp [rayRegion] at h1 h2 ⊢
              linarith [h1.2.1])
        refine ⟨c, hc1.1, ?_, hc1, hc2⟩
        have hsg := hp.sgn_iff c
        rw [turn_congr hper hc1 hc2] at hsg
        exact Bool.eq_iff_iff.2 (hsg.trans hb.symm)
      obtain ⟨c, hc, hsc, hcs, hct⟩ := hex
      refine ⟨c, ⟨hc, hsc⟩, fun c' hc' => ?_⟩
      obtain ⟨hc'1, hc'2⟩ := hc'
      change (pt' c' true).1 = _ at hc'1
      change sgn' c' = b at hc'2
      rcases hcases c' with ⟨i, j, h1, h2⟩ | ⟨i, h1, h2⟩ | ⟨a', -, h1, h2⟩
      · rw [hc'1] at h1; simp at h1
      · rw [hc'1] at h1; simp at h1
      · have hv : SamePoint (fun _ => 2 * Real.pi) (pt' c' true) (.inr a, (pt' c' true).2) :=
          ⟨hc'1, 0, by simp⟩
        have hu : SamePoint (fun _ => 2 * Real.pi) (pt' c' false) (.inr 0, (pt' c' false).2) :=
          ⟨h2, 0, by simp⟩
        have hsh := (hp.isCrossing c' true).1
        simp only [Bool.not_true, hv.apply_eq hper, hu.apply_eq hper] at hsh
        have hsg := hp.sgn_iff c'
        rw [turn_congr hper hv hu] at hsg
        obtain ⟨e1, -⟩ := hS.meeting_unique a ha0 (pt' c' true).2 (pt' c' false).2 s t hsh hst
          (hsg.symm.trans ((iff_of_eq (by rw [hc'2])).trans hb))
        exact (hp.inj _ _ _ _ ((hv.trans (show SamePoint (fun _ => 2 * Real.pi)
          ((Sum.inr a : Fin k ⊕ Fin 3), (pt' c' true).2) (.inr a, s)
          from ⟨rfl, e1.2⟩)).trans hcs.symm)).1
  obtain ⟨cr, ca, cb, tm, hcr, htm, hca, hcb, honly⟩ := hS.exists_hit_crossings hP hK hx hp
  -- the crossings of the link
  have hlinkc : ∀ c, ∃ c', ∀ b,
      SamePoint (fun _ => 2 * Real.pi) (pt' c' b) (.inl (pt c b).1, (pt c b).2) := by
    intro c
    obtain ⟨c', h1, h2⟩ := hS.exists_crossing (x := (.inl (pt c true).1, (pt c true).2))
      (y := (.inl (pt c false).1, (pt c false).2)) hp (h.shadow c) (h.height c)
    exact ⟨c', fun b => by cases b <;> assumption⟩
  choose g hg using hlinkc
  have hinl : ∀ {y y' : Fin k × ℝ},
      SamePoint (fun _ => 2 * Real.pi) (Sum.inl (β := Fin 3) y.1, y.2) (.inl y'.1, y'.2) →
      SamePoint (fun _ => 2 * Real.pi) y y' := fun hs => ⟨Sum.inl_injective hs.1, hs.2⟩
  have hginj : Function.Injective g := fun c c' e =>
    (h.inj c true c' true (hinl ((hg c true).symm.trans (e ▸ hg c' true)))).1
  set cs : List (Fin n') := μ.auxList hp.labelledCode with hcs
  have hgrange : ∀ c', c' ∈ cs ↔ ∀ c, g c ≠ c' := by
    intro c'
    refine (μ.mem_auxList (X := hp.labelledCode) (c := c')).trans ?_
    constructor
    · rintro hc c rfl
      exact hc ⟨(isLink_rayMarkers_iff _).2 ⟨_, (hg c true).1⟩,
        (isLink_rayMarkers_iff _).2 ⟨_, (hg c false).1⟩⟩
    · rintro hc ⟨h1, h2⟩
      obtain ⟨i, hi⟩ := (isLink_rayMarkers_iff _).1 h1
      obtain ⟨j, hj⟩ := (isLink_rayMarkers_iff _).1 h2
      change (pt' c' true).1 = _ at hi
      change (pt' c' false).1 = _ at hj
      have hv : SamePoint (fun _ => 2 * Real.pi) (pt' c' true) (.inl i, (pt' c' true).2) :=
        ⟨hi, 0, by simp⟩
      have hu : SamePoint (fun _ => 2 * Real.pi) (pt' c' false) (.inl j, (pt' c' false).2) :=
        ⟨hj, 0, by simp⟩
      have hsh := (hp.isCrossing c' true).1
      simp only [Bool.not_true, hv.apply_eq hper, hu.apply_eq hper] at hsh
      have hns : ¬ SamePoint (fun _ => 2 * Real.pi) (i, (pt' c' true).2) (j, (pt' c' false).2) :=
          fun hs => by
        have := hp.inj c' true c' false (hv.trans
          ((show SamePoint (fun _ => 2 * Real.pi) (Sum.inl (β := Fin 3) i, (pt' c' true).2)
            (.inl j, (pt' c' false).2) from ⟨congrArg Sum.inl hs.1, hs.2⟩).trans hu.symm))
        simp at this
      obtain ⟨c, b, e1, e2⟩ := h.complete (i, (pt' c' true).2) (j, (pt' c' false).2)
        (sameShadowAt_iff.2 hsh) hns
      have h3 : SamePoint (fun _ => 2 * Real.pi) (pt' (g c) b) (pt' c' true) :=
        ((hg c b).trans (show SamePoint (fun _ => 2 * Real.pi)
          (Sum.inl (β := Fin 3) (pt c b).1, (pt c b).2)
          (.inl i, (pt' c' true).2) from ⟨congrArg Sum.inl e1.1, e1.2⟩)).trans hv.symm
      exact hc c (hp.inj _ _ _ _ h3).1
  have hsgn : ∀ c, sgn' (g c) = sgn c := fun c => by
    have hsg := hp.sgn_iff (g c)
    rw [turn_congr hper (hg c true) (hg c false)] at hsg
    exact Bool.eq_iff_iff.2 (hsg.trans (h.sgn_iff c).symm)
  have hcrinj : Function.Injective cr := fun m m' e => by
    refine hx.strictMono.injective (show (fun m => ‖P (x m).1 (x m).2‖) m = _ from ?_)
    obtain ⟨hi, l, hl⟩ := hinl ((hcr m).1.symm.trans (e ▸ (hcr m').1))
    dsimp only at hi hl ⊢
    rw [hl, ← hi, (P.periodic _).int_mul l]
  have hcrg : ∀ m c, g c ≠ cr m := fun m c e => by
    have h1 := (hg c false).1
    rw [e, (hcr m).2.1.1] at h1
    simp at h1
  -- positions
  let pos : Fin n' × Bool → (Fin k ⊕ Fin 3) × ℝ := fun r =>
    if hr : ∃ q : Fin n × Bool, (g q.1, q.2) = r then
      (.inl (pt hr.choose.1 hr.choose.2).1, (pt hr.choose.1 hr.choose.2).2)
    else if hr' : ∃ m, (cr m, true) = r then (.inl (x hr'.choose).1, (x hr'.choose).2)
    else pt' r.1 r.2
  have hposg : ∀ q : Fin n × Bool, pos (g q.1, q.2) = (.inl (pt q.1 q.2).1, (pt q.1 q.2).2) := by
    intro q
    have he : ∃ q' : Fin n × Bool, (g q'.1, q'.2) = (g q.1, q.2) := ⟨q, rfl⟩
    have e : he.choose = q := Prod.ext (hginj (congrArg Prod.fst he.choose_spec :))
      (congrArg Prod.snd he.choose_spec :)
    simp only [pos, dif_pos he, e]
  have hposc : ∀ m, pos (cr m, true) = (.inl (x m).1, (x m).2) := by
    intro m
    have hn : ¬ ∃ q : Fin n × Bool, (g q.1, q.2) = (cr m, true) :=
      fun ⟨q, hq⟩ => hcrg m q.1 (congrArg Prod.fst hq)
    have he : ∃ m', (cr m', true) = (cr m, true) := ⟨m, rfl⟩
    have e : he.choose = m := hcrinj (congrArg Prod.fst he.choose_spec :)
    simp only [pos, dif_neg hn, dif_pos he, e]
  have hpos : ∀ r, SamePoint (fun _ => 2 * Real.pi) (pt' r.1 r.2) (pos r) := by
    intro r
    simp only [pos]
    split_ifs with h1 h2
    · have e := h1.choose_spec
      generalize h1.choose = q at e ⊢
      subst e
      exact hg q.1 q.2
    · have e := h2.choose_spec
      generalize h2.choose = m at e ⊢
      subst e
      exact (hcr m).1
    · exact SamePoint.refl _ _
  have hposlab : ∀ r, (pos r).1 = (pt' r.1 r.2).1 := fun r => (hpos r).1.symm
  have hnext : ∀ r, IsNextPassage (fun _ => 2 * Real.pi) pos r (G.nxt r) := fun r =>
    IsNextPassage.congr hpos (hp.next r)
  have hinj : ∀ r r', SamePoint (fun _ => 2 * Real.pi) (pos r) (pos r') → r = r' := fun r r' e =>
    hp.inj' r r' ((hpos r).trans (e.trans (hpos r').symm))
  have hT : ∀ i : Fin k ⊕ Fin 3, (0 : ℝ) < ((fun _ => 2 * Real.pi) : (Fin k ⊕ Fin 3) → ℝ) i :=
    fun _ => Real.two_pi_pos
  -- the path
  set l : List (Fin n' × Bool) := List.ofFn fun m => (cr m, false) with hl
  have hlpath : μ.IsHitPath hp.labelledCode l := by
    refine ⟨ca, cb, ⟨hca.1, hca.2.1⟩, ⟨hcb.1, hcb.2.1⟩, ?_, ?_, ?_⟩
    · let F : ℕ → Fin n' × Bool := fun i => if i = 0 then (ca, false)
        else if hi : i - 1 < N then (cr ⟨i - 1, hi⟩, false) else (cb, false)
      let tt : ℕ → ℝ := fun i => if i = 0 then tV
        else if hi : i - 1 < N then tm ⟨i - 1, hi⟩ else tW
      have hF : ∀ i, SamePoint (fun _ => 2 * Real.pi) (pt' (F i).1 (F i).2) (.inr 0, tt i) := by
        intro i
        simp only [F, tt]
        split_ifs
        exacts [hca.2.2, (hcr _).2.1, hcb.2.2]
      have hmono : ∀ i ≤ N, tt i < tt (i + 1) ∧ tV ≤ tt i ∧ tt (i + 1) ≤ tW := by
        intro i hi
        simp only [tt, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero i)]
        by_cases h0 : i = 0
        · subst h0
          simp only [if_pos]
          split_ifs with h1
          · exact ⟨(hcr _).2.2.1, le_rfl, (hcr _).2.2.2.le⟩
          · exact ⟨hS.lt_add.1, le_rfl, le_rfl⟩
        · rw [if_neg h0, dif_pos (show i - 1 < N by omega)]
          split_ifs with h1
          · exact ⟨htm (show (i - 1 : ℕ) < i by omega), (hcr _).2.2.1.le, (hcr _).2.2.2.le⟩
          · exact ⟨(hcr _).2.2.2, (hcr _).2.2.1.le, le_rfl⟩
      have hstep : ∀ i ≤ N, G.nxt (F i) = F (i + 1) := by
        intro i hi
        obtain ⟨h1, h2, h3⟩ := hmono i hi
        refine hp.nxt_eq_of_between (hF i) (hF (i + 1)) h1 (by linarith [hS.lt_add.2]) ?_
        intro r u hu hr
        obtain ⟨m, rfl⟩ := honly r u ⟨by linarith [hu.1], by linarith [hu.2]⟩ hr
        obtain ⟨hu1, hu2⟩ := hu
        simp only [tt, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero i)] at hu1 hu2
        have hlt : (i : ℕ) ≤ m := by
          by_contra hcon
          rw [if_neg (by omega), dif_pos (show i - 1 < N by omega)] at hu1
          exact absurd hu1 (not_lt.2 (htm.monotone (show (m : ℕ) ≤ i - 1 by omega)))
        rw [dif_pos (show i < N by omega)] at hu2
        exact absurd hu2 (not_lt.2 (htm.monotone (show i ≤ (m : ℕ) from hlt)))
      have := isPath_ofFn hstep
      simp only [F, Nat.add_sub_cancel, if_pos, if_neg (Nat.succ_ne_zero _), dif_neg (lt_irrefl N),
        Fin.is_lt, dif_pos, Fin.eta] at this
      exact this
    · intro hm
      obtain ⟨m, hm⟩ := List.mem_ofFn.1 hm
      have := congrArg (fun r : Fin n' × Bool => (pt' r.1 true).1) hm
      simp only [(hcr m).1.1, hcb.1] at this
      simp at this
    · intro p hp'
      obtain ⟨m, rfl⟩ := List.mem_ofFn.1 hp'
      exact (isLink_rayMarkers_iff _).2 ⟨_, (hcr m).1.1⟩
  refine ⟨hmarks, l, g, hlpath, ?_⟩
  -- the weights
  set ω : Fin n' × Bool → ℤ × ℤ := μ.hitWeight hp.labelledCode l with hω
  obtain ⟨hd, H⟩ := exists_skipHead G.nxt ω
    (GaussCode.nodup_passagesOf (cs := cs) (μ.nodup_auxList hp.labelledCode))
  have hlink_of : ∀ {r : Fin n' × Bool} {i : Fin k}, (pos r).1 = .inl i →
      μ.IsLink (pt' r.1 true).1 := fun {r i} e =>
    hmarks.isLink_true (q := r) ((isLink_rayMarkers_iff _).2 ⟨i, (hposlab r).symm.trans e⟩)
  have hωl : ∀ r : Fin n' × Bool, μ.IsLink (pt' r.1 true).1 → (ω r).2 = 0 ∧
      (ω r).1 = ∑ m, if (cr m, true) = r then (-1) ^ (m : ℕ) else 0 := by
    intro r hr
    have hr' : μ.IsLink (hp.labelledCode.label (r.1, true)) := hr
    have e : ω r = (if r.2 then altSign l (r.1, false) else 0, 0) := if_pos hr'
    rw [e]
    refine ⟨rfl, ?_⟩
    obtain ⟨c, b⟩ := r
    cases b
    · simp
    · simp only [if_true]
      by_cases hc : ∃ m, cr m = c
      · obtain ⟨m, rfl⟩ := hc
        have hfi : Function.Injective fun m => (cr m, false) := fun a b e =>
          hcrinj (congrArg Prod.fst e)
        rw [hl, altSign_ofFn hfi m, Finset.sum_eq_single m (fun b _ hb => if_neg fun e =>
          hb (hcrinj (congrArg Prod.fst e))) (by simp), if_pos rfl]
      · rw [altSign_of_notMem, Finset.sum_eq_zero]
        · exact fun m _ => if_neg fun e => hc ⟨m, congrArg Prod.fst e⟩
        · intro hm
          obtain ⟨m, hm⟩ := List.mem_ofFn.1 hm
          exact hc ⟨m, congrArg Prod.fst hm⟩
  have hsum : ∀ (s : Finset (Fin n' × Bool)) {i : Fin k}, (∀ r ∈ s, (pos r).1 = .inl i) →
      (∑ r ∈ s, ω r) = (∑ m, if (cr m, true) ∈ s then (-1) ^ (m : ℕ) else 0, 0) := by
    intro s i hs
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum, Finset.sum_congr rfl fun r hr => (hωl r (hlink_of (hs r hr))).2,
        Finset.sum_comm]
      simp only [Finset.sum_ite_eq]
    · rw [Prod.snd_sum]
      exact Finset.sum_eq_zero fun r hr => (hωl r (hlink_of (hs r hr))).1
  have harc : ∀ (m : Fin N) (q : Fin n × Bool),
      hd (cr m, true) = (g q.1, q.2) ↔
        ArcContains (fun _ => 2 * Real.pi) (fun q : Fin n × Bool => pt q.1 q.2) q (x m) := by
    intro m q
    rw [GaussCode.head_eq_iff_arcContains hT hinj hnext H hginj hgrange
      ((hgrange _).2 fun c => hcrg m c) q, hposc]
    simp only [ArcContains, hposg, Sum.inl.injEq]
  refine ⟨μ.nodup_auxList _, hginj, hgrange, ?_, hsgn, fun q => ?_, ?_⟩
  · refine (GaussCode.killList_nxt_map_of_pos G
      (p₀ := fun q : Fin n × Bool => pos (g q.1, q.2)) (nxt₀ := nxt) (T₀ := (fun _ => 2 * Real.pi))
      (p := pos)
      (fun q => ?_) rfl hinj hnext ?_ (cs := cs) (μ.nodup_auxList hp.labelledCode)
      (fun q => (g q.1, q.2))
      (fun q hq => (hgrange _).1 hq q.1 rfl) (fun c hc => ?_) (fun q => rfl)
      (fun q q' l _ => Iff.rfl)).1
    · obtain ⟨e, j, e2, e3, e4⟩ := h.next q
      refine ⟨?_, j, ?_⟩
      · simp only [hposg]
        exact congrArg Sum.inl e
      · simp only [hposg]
        exact ⟨e2, e3, fun c l hc => e4 c l (Sum.inl_injective hc)⟩
    · rw [show G.loops = loops' from rfl, hp.loops_eq]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun i => ⟨fun hi q => by
        rw [hposlab]; exact hi q.1 q.2, fun hi c b => by
        have := hi (c, b); rw [hposlab] at this; exact this⟩)
    · by_contra hcon
      exact hc ((hgrange c.1).2 fun a ha => hcon ⟨(a, c.2), Prod.ext ha rfl⟩)
  · change Fin n × Bool at q
    change skipListWeight G.nxt ω (GaussCode.passagesOf cs) (g q.1, q.2) =
      (arcHitWeight (fun _ => 2 * Real.pi) (fun q : Fin n × Bool => pt q.1 q.2) x q, 0)
    rw [H.weight _ fun hm => (hgrange _).1 (GaussCode.mem_passagesOf.1 hm) q.1 rfl,
      hsum _ (i := (pt q.1 q.2).1) fun r hr => ?_]
    · refine Prod.ext ?_ rfl
      simp only [arcHitWeight]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [harc]
    · rw [← GaussCode.comp_head hnext H r, (Finset.mem_filter.1 hr).2, hposg]
  · -- the curves without crossings
    have hcard : G.loops = ({i | ∀ r, (pos r).1 ≠ i} : Finset (Fin k ⊕ Fin 3)).card := by
      rw [show G.loops = loops' from rfl, hp.loops_eq, Nat.card_eq_fintype_card,
        Fintype.card_subtype]
      congr 1
      ext i
      simp [hposlab, Prod.forall]
    change loopHitWeights (fun q : Fin n × Bool => pt q.1 q.2) x =
      Multiset.replicate G.loops 0 + keptWeights (G.killListLoopWeight ω cs)
    rw [GaussCode.killListLoopWeight_eq_map hT hinj hnext (cs := cs)
      (μ.nodup_auxList hp.labelledCode) ω]
    set A : Finset (Fin k) := {i | ∀ q : Fin n × Bool, (pt q.1 q.2).1 ≠ i} with hA
    set F : Finset (Fin k ⊕ Fin 3) :=
      {i | (∃ r, (pos r).1 = i) ∧ ∀ r, (pos r).1 = i → r.1 ∈ cs}
    -- an auxiliary circle is not kept
    have haux : ∀ a : Fin 3, 0 < (∑ r with (pos r).1 = Sum.inr a, ω r).2 := by
      intro a
      rw [Prod.snd_sum]
      have hnonneg : ∀ r, 0 ≤ (ω r).2 := fun r => by
        simp only [hω, Markers.hitWeight]
        split_ifs <;> simp
      obtain ⟨r, hr, hrw⟩ : ∃ r, (pos r).1 = Sum.inr a ∧ (ω r).2 = 1 := by
        have hone : ∀ (c : Fin n') (b : Bool) (a' : Fin 3), (pt' c true).1 = .inr a' →
            (ω (c, b)).2 = 1 := fun c b a' e => by
          have hn : ¬ μ.IsLink (hp.labelledCode.label (c, true)) := fun hl' => by
            obtain ⟨i, hi⟩ := (isLink_rayMarkers_iff _).1 hl'
            exact Sum.inr_ne_inl (e.symm.trans hi)
          have e' : ω (c, b) = (0, 1) := if_neg hn
          rw [e']
        obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
        · exact ⟨(ca, false), (hposlab _).trans hca.2.2.1, hone _ _ _ hca.1⟩
        · exact ⟨(ca, true), (hposlab _).trans hca.1, hone _ _ _ hca.1⟩
        · exact ⟨(cb, true), (hposlab _).trans hcb.1, hone _ _ _ hcb.1⟩
      have hmem : r ∈ ({r | (pos r).1 = Sum.inr a} : Finset (Fin n' × Bool)) := by simp [hr]
      have := Finset.single_le_sum (fun r _ => hnonneg r) hmem
      omega
    have hkept : F.filter (fun i => (∑ r with (pos r).1 = i, ω r).2 = 0) =
        (A.filter fun i => ∃ r, (pos r).1 = .inl i).map Function.Embedding.inl := by
      ext i
      simp only [F, hA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.inl_apply]
      constructor
      · rintro ⟨⟨⟨r, rfl⟩, hall⟩, hz⟩
        rcases hpr : (pos r).1 with i | a
        · refine ⟨i, ⟨fun q hq => (hgrange _).1 (hall (g q.1, q.2) ?_) q.1 rfl, r, hpr⟩, rfl⟩
          rw [hposg, hpr]
          exact congrArg Sum.inl hq
        · rw [hpr] at hz
          exact absurd hz (haux a).ne'
      · rintro ⟨j, ⟨hj, hr⟩, rfl⟩
        refine ⟨⟨hr, fun r hr => (hgrange _).2 fun c hc => hj (c, r.2) ?_⟩, ?_⟩
        · have e := hposg (c, r.2)
          rw [show ((g c, r.2) : Fin n' × Bool) = r from Prod.ext hc rfl, ] at e
          exact Sum.inl_injective ((congrArg Prod.fst e).symm.trans hr)
        · rw [hsum _ fun r hr => (Finset.mem_filter.1 hr).2]
    have hfree : ({i | ∀ r, (pos r).1 ≠ i} : Finset (Fin k ⊕ Fin 3)) =
        (A.filter fun i => ¬ ∃ r, (pos r).1 = .inl i).map Function.Embedding.inl := by
      ext i
      simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.inl_apply, not_exists]
      constructor
      · intro hi
        rcases i with i | a
        · exact ⟨i, ⟨fun q hq => hi (g q.1, q.2) (by rw [hposg, hq]), hi⟩, rfl⟩
        · exfalso
          obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
          · exact hi (ca, false) ((hposlab _).trans hca.2.2.1)
          · exact hi (ca, true) ((hposlab _).trans hca.1)
          · exact hi (cb, true) ((hposlab _).trans hcb.1)
      · rintro ⟨j, ⟨-, hr⟩, rfl⟩
        exact hr
    have hkw : keptWeights (F.val.map fun i => ∑ r with (pos r).1 = i, ω r) =
        (F.filter fun i => (∑ r with (pos r).1 = i, ω r).2 = 0).val.map
          fun i => (∑ r with (pos r).1 = i, ω r).1 := by
      rw [keptWeights, Multiset.filter_map, Multiset.map_map]
      rfl
    have hcirc : ∀ i : Fin k,
        (∑ r with (pos r).1 = Sum.inl i, ω r).1 = circleHitWeight x i := by
      intro i
      rw [hsum _ fun r hr => (Finset.mem_filter.1 hr).2]
      simp only [circleHitWeight]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [hposc]
    have hzero : ∀ i ∈ A.filter fun i => ¬ ∃ r, (pos r).1 = Sum.inl i,
        circleHitWeight x i = 0 := by
      intro i hi
      refine Finset.sum_eq_zero fun m _ => if_neg fun e => (Finset.mem_filter.1 hi).2
        ⟨(cr m, true), by rw [hposc, e]⟩
    rw [hkw, hkept, Finset.map_val, Multiset.map_map, hcard, hfree, Finset.card_map]
    have hsplit : loopHitWeights (fun q : Fin n × Bool => pt q.1 q.2) x =
        A.val.map (circleHitWeight x) := by
      rw [loopHitWeights, hA]
      congr 2
      ext i
      simp
    rw [hsplit, ← Multiset.filter_add_not (fun i => ∃ r, (pos r).1 = Sum.inl i) A.val,
      Multiset.map_add, add_comm]
    refine congrArg₂ (· + ·) ?_ (Multiset.map_congr rfl fun i _ => (hcirc i).symm)
    rw [Multiset.eq_replicate]
    refine ⟨Multiset.card_map _ _, fun y hy => ?_⟩
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hy
    exact hzero i hi

end IsRayLoop

end Reidemeister
