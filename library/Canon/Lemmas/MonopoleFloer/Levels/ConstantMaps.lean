/-
Continuation maps of constant lines have inverses.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ConstantLines
import Canon.Lemmas.MonopoleFloer.Levels.NearHomotopies
import Canon.Lemmas.MonopoleFloer.Levels.RigidValue
import Canon.Lemmas.MonopoleFloer.Levels.StandardLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.EndTerms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.ThinSlab
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Inverses

/-!
# Constant lines

On a constant line the monopole equations are those of a cylinder.  If they change only on a thin
slab, where the one-form of the path acts, the continuation map is triangular, with signs on the
diagonal.  So it is invertible.  Other equations near this one-form have homotopic maps.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_inverse`: inverses up to homotopy.
-/

open MonopoleFloer Set Manifold Filter
open scoped Manifold ContDiff Topology
open FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot SpincBundle.Continuation

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V) {s : V} {L : TimeLine s s}
  {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- The chain map `F` is homotopic to an invertible map `T`. -/
private theorem inverse_of_homotopy {A : Type*} [Ring A] {d F T J H : A} (hd : d * d = 0)
    (hF : d * F = F * d) (hT : T - F = H * d + d * H) (hJ : J * T = 1) (hJ' : T * J = 1) :
    J * d = d * J ∧ J * F - 1 = -(J * H) * d + d * -(J * H) ∧
      F * J - 1 = -(H * J) * d + d * -(H * J) := by
  obtain rfl : F = T - (H * d + d * H) := by rw [← hT, sub_sub_cancel]
  have h1 : d * T = T * d := by
    have h2 : d * (T - (H * d + d * H)) = d * T - d * H * d - d * d * H := by noncomm_ring
    have h3 : (T - (H * d + d * H)) * d = T * d - d * H * d - H * (d * d) := by noncomm_ring
    rw [h2, h3, hd, zero_mul, mul_zero, sub_zero, sub_zero] at hF
    exact sub_left_injective hF
  have h2 : J * d = d * J := by
    rw [← mul_one (J * d), ← hJ', mul_assoc, ← mul_assoc d, h1, mul_assoc, ← mul_assoc, hJ, one_mul]
  refine ⟨h2, ?_, ?_⟩
  · rw [mul_sub, hJ, sub_sub_cancel_left, mul_add, ← mul_assoc J d, h2]
    noncomm_ring
  · rw [sub_mul, hJ', sub_sub_cancel_left, add_mul, mul_assoc H d, ← h2]
    noncomm_ring

/-- Perturbations of the slices of a constant line with a weight. -/
private theorem neck_term {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q} {hr d}
    (h : (P.ends (hq := hq) (hq' := hq) L hr d hr d).IsCylinder
      fun _ => OpenPartialHomeomorph.refl (ℝ × Y)) (i : Unit)
    {p : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hp : IsTame (P.datum s).isLocalFrameOn (P.datum s).field p) (w : ℝ → ℝ)
    (v : ℝ × Y → PairSpace) (x : ℝ × Y) : ((h.neck i).perturb hp).term w v x =
      ((P.comp L.contDiff).datum 0).pathEquiv
        (0, fun τ => w τ • p ((P.comp L.contDiff).slice v τ)) x := by
  have h1 := (P.comp L.contDiff).pathEquiv_datum (Q := P) rfl s 0
  rw [slice, ← h1]
  refine (if_pos (mem_univ x)).trans ((toPath_smul (P.datum s).isLocalFrameOn
    (P.datum s).contMDiff_field (P.datum s).field_ne_zero 0 _ x w).symm.trans ?_)
  simp only [Pi.zero_apply, smul_zero]
  rfl

/-- The perturbation of a constant line is near the one-form of the path if both act with weights
which add up to one. -/
private theorem isNearTerm_of_weight (hL : ∀ τ, L.toFun τ = s)
    (hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q) {ρ : ℝ}
    (hn : ∀ x, IsSmoothField x → P.IsNearForm s ρ x (q x)) {w : ℝ → ℝ} (hw0 : ∀ τ, 0 ≤ w τ)
    (hw1 : ∀ τ, w τ ≤ 1) (hw : ∀ τ, 1 / 2 < |τ| → w τ = 1)
    {T : (ℝ × Y → PairSpace) → ℝ × Y → PairSpace} (hT : ∀ v, (P.line L).theory.IsField v →
      T v = ((P.comp L.contDiff).datum 0).pathEquiv (0, fun τ =>
        w τ • q ((P.comp L.contDiff).slice v τ) + (1 - w τ) • (P.form s, 0))) :
    P.IsNearTerm L q q ρ 1 T := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have h1 {τ : ℝ} (hτ : 1 / 2 < |τ|) : (fun x => w τ • q x + (1 - w τ) • (P.form s, 0)) = q := by
    rw [hw τ hτ, sub_self]
    exact funext fun x => by rw [one_smul, zero_smul, add_zero]
  refine ⟨fun τ x => w τ • q x + (1 - w τ) • (P.form s, 0), hT, fun τ x hx => ?_, fun _ => -(1 / 2),
    fun a ha => ⟨hq, fun τ hτ => ⟨hL τ, h1 ?_⟩⟩, fun b hb => ⟨hq, fun τ hτ => ⟨hL τ, h1 ?_⟩⟩,
      fun a b hab h => ⟨s, q, hq, fun τ hτ => ⟨hL τ, h1 ?_⟩⟩⟩
  · have h2 : IsSmoothField (q x - (P.form s, 0)) :=
      ⟨(isSmoothField_apply hq.smooth hx).1.sub (P.isSmoothField_form s).1,
        (isSmoothField_apply hq.smooth hx).2.sub (P.isSmoothField_form s).2⟩
    have h3 : w τ • q x + (1 - w τ) • (P.form s, 0) - (P.form s, 0) =
        w τ • (q x - (P.form s, 0)) := by module
    rw [hL]
    refine (congrArg (fieldNorm (P.frame s) 0) h3).trans_le ?_
    rw [fieldNorm_smul (P.isLocalFrameOn s) 0 h2, abs_of_nonneg (hw0 τ)]
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (hw1 τ)).trans (hn x hx)
  · have h2 := ha 0
    have h3 : τ ≤ a := hτ
    exact lt_abs.2 (.inr (by linarith))
  · have h2 := hb 0
    have h3 : b ≤ τ := hτ
    exact lt_abs.2 (.inl (by linarith))
  · rcases h 0 with h2 | h2
    · exact lt_abs.2 (.inl (by linarith [hτ.1]))
    · exact lt_abs.2 (.inr (by linarith [hτ.2]))

/-- The values do not rise if the degrees agree and the height does not rise. -/
private theorem isNext_of_isHeight {D : SliceDatum} {f : D.CriticalClass → ℝ} (hf : D.IsHeight f)
    {η : ℝ} {a b : D.CriticalClass} (h : D.IsNext D 0 η a b) (hab : f b ≤ f a) :
    D.IsNext D 0 0 a b := by
  obtain ⟨x, y, k, rfl, rfl, hx, hy, -⟩ := h
  refine ⟨x, y, k, rfl, rfl, hx, hy, ?_⟩
  have h1 := hf x.isRepresentedBy y.isRepresentedBy
  have h2 := hx.sub_eq_flow hy x.2.smooth y.2.smooth
  rw [← h2, add_zero, sub_self, Int.cast_zero, mul_zero, add_zero] at h1
  simp only [SliceDatum.value]
  linarith

variable {P} {t : V}
  {R : ∀ D D' : SliceDatum, ℤ → ℝ → D.CriticalClass → D'.CriticalClass → Prop}
  (hR : P.IsControl t R)

include hR

/-- **Equations on a slab.**  A constant line has regular equations near the one-form of the path
whose continuation map is invertible.  The perturbation of the ends acts with a weight which is one
far out and zero for a short time. -/
private theorem exists_bijective_map {ε : ℝ} (hε : 0 < ε) : ∃ ρ > 0, ∀ {s}, ‖s - t‖ ≤ ρ →
    ∀ {L : TimeLine s s} (hL : ∀ τ, L.toFun τ = s) {q}
      {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q} (hr d),
      (∀ x, IsSmoothField x → P.IsNearForm s ρ x (q x)) →
        let W := P.ends (hq := hq) (hq' := hq) L hr d hr d
        let h := P.isCylinder_ends (hq := hq) hL hr d
        ∃ (Q : (P.line L).Family Unit) (hQ : h.IsOn Q) (w : ℝ → ℝ), ContDiff ℝ ∞ w ∧
          (∃ δ > 0, ∀ τ, |τ| < δ → w τ = 0) ∧ (∀ τ, 1 / 2 < |τ| → w τ = 1) ∧
          (∀ v x, Q.term () v x = Q.form () x + ∑ i, (h.neck i).term w v x) ∧
          (∀ x, (Q.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x} 0) ∧
          P.IsNearTerm L q q ε 2 (Q.term ()) ∧ Function.Bijective (map W hQ.isCylindrical) ∧
          ∀ a b, map W hQ.isCylindrical (.single a 1) b ≠ 0 →
            R (P.counted hr d).toSliceDatum (P.counted hr d).toSliceDatum 0 0 a b := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨ρ₀, hρ₀, h₀⟩ := hR.of_solution 2 one_pos
  obtain ⟨ρ₁, hρ₁, h₁⟩ := P.exists_forall_isNext t 2 one_pos
  set ρ := min (min ρ₀ ρ₁) ε
  have hρ : 0 < ρ := by positivity
  have hρ0 : ρ ≤ ρ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ1 : ρ ≤ ρ₁ := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨ρ₂, hρ₂, h₂⟩ := exists_isNearTerm_add (Λ := Unit) P t (half_pos hρ)
  refine ⟨min (ρ / 2) ρ₂, by positivity, fun {s} hs L hL q hq hr d hn => ?_⟩
  intro W h
  obtain ⟨B₁, hB₁⟩ := hq.linear_bound
  obtain ⟨B₂, hB₂⟩ := (P.isTame s).linear_bound
  obtain ⟨f, hf⟩ := (P.counted hr d).toSliceDatum.exists_isHeight
  have hN (_ : Unit) : (P.counted hr d).IsRegular := hr
  obtain ⟨δ, h3, hδ, hδ0⟩ := ((h.eventually_triangular hN (by simp)
    (fun _ => hf) (B := |B₁| + |B₂| + 1) (by positivity)).and
      ((eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds one_half_pos)).and
        self_mem_nhdsWithin)).exists
  have hδ0 : 0 < δ := hδ0
  let χ : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, half_pos hδ0, half_lt_self hδ0⟩
  have hχ : ContDiff ℝ ∞ fun τ => 1 - χ τ := contDiff_const.sub χ.contDiff
  have hχ0 (τ : ℝ) (hτ : |τ| < δ / 2) : 1 - χ τ = 0 := by
    rw [χ.one_of_mem_closedBall, sub_self]
    exact mem_closedBall_zero_iff.2 hτ.le
  have hχ1 (τ : ℝ) (hτ : δ < |τ|) : 1 - χ τ = 1 := by
    rw [χ.zero_of_le_dist, sub_zero]
    exact hτ.le.trans_eq (dist_zero_right τ).symm
  have hφ := P.isForm_form L χ.contDiff χ.hasCompactSupport
  set φ := ((P.comp L.contDiff).datum 0).pathEquiv (0, fun τ => (χ τ • P.form (L.toFun τ), 0))
  have hφs : φ = ((P.comp L.contDiff).datum 0).pathEquiv (0, fun τ => χ τ • (P.form s, 0)) :=
    congrArg (fun z => ((P.comp L.contDiff).datum 0).pathEquiv (0, z)) (funext fun τ =>
      Prod.ext (congrArg (χ τ • P.form ·) (hL τ)) (smul_zero (χ τ)).symm)
  have hP := (h.isOn_family (Λ := Unit) hχ hχ1).addForm (b := fun _ => 1) contDiff_const hφ
  obtain ⟨ζ, hζ, hζs, hζδ, hζg, hζr⟩ := hP.exists_isForm hN (half_pos hδ0) (half_le_self hδ0.le)
    (fun _ τ hτ => hχ0 τ (abs_lt.2 hτ)) (ε := min ρ₂ 1) (by positivity)
  have hQ := hP.addForm (b := fun _ => 1) contDiff_const hζ
  have hQ' (v x) : (((h.family Unit hχ).addForm (b := fun _ => 1) contDiff_const hφ).addForm
      (b := fun _ => 1) contDiff_const hζ).term () v x = ((h.family Unit hχ).addForm
        (b := fun _ => 1) contDiff_const hφ).term () v x + ζ x := by
    rw [SpincBundle.Family.addForm_term, one_smul]
  set Q := ((h.family Unit hχ).addForm (b := fun _ => 1) contDiff_const hφ).addForm
    (b := fun _ => 1) contDiff_const hζ
  have hg (i : Unit) : (h.neck i).HasGrowth (fun v x => Q.term () v x - (h.neck i).term 1 v x)
      (Icc (-δ) δ) (|B₁| + |B₂| + 1) := by
    have h4 (τ : ℝ) (hτ : τ ∉ Icc (-δ) δ) : δ < |τ| := not_le.1 fun h4 => hτ (abs_le.1 h4)
    have h5 : (h.neck i).HasGrowth (fun _ => φ) (Icc (-δ) δ) (1 * B₂) := by
      refine (SpincBundle.Neck.hasGrowth_term (N := h.neck i) rfl (P.isTame s) hB₂ (w := χ)
        (fun τ => (abs_of_nonneg χ.nonneg).trans_le χ.le_one) fun τ hτ =>
          χ.zero_of_le_dist ((h4 τ hτ).le.trans_eq (dist_zero_right τ).symm)).congr fun v x => ?_
      exact (congrFun hφs x).trans (P.neck_term h i (P.isTame s) χ v x).symm
    refine ((h.hasGrowth_family (i := i) hφ hχ (J := Icc (-δ) δ) (fun τ => ?_)
      (fun τ hτ => hχ1 τ (h4 τ hτ)) (b := fun _ => 1) contDiff_const h5 hB₁).add (hζg i)).congr
        (fun v x => ?_) |>.mono ?_
    · rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg χ.nonneg]
      exact χ.le_one
    · rw [hQ']
      exact add_sub_right_comm _ _ _
    · rw [abs_one, one_mul, one_mul]
      linarith [le_abs_self B₁, le_abs_self B₂, min_le_right ρ₂ 1]
  have hQt (v x) : Q.term () v x = Q.form () x + ∑ i, (h.neck i).term (fun τ => 1 - χ τ) v x :=
    congrArg _ (Finset.sum_congr rfl fun i _ => one_smul ℝ _)
  have hQn : P.IsNearTerm L q q ρ 2 (Q.term ()) := by
    have h4 : P.IsNearTerm L q q (min (ρ / 2) ρ₂) 1
        (((h.family Unit hχ).addForm (b := fun _ => 1) contDiff_const hφ).term ()) := by
      refine P.isNearTerm_of_weight hL hq hn (w := fun τ => 1 - χ τ)
        (fun τ => sub_nonneg.2 χ.le_one) (fun τ => sub_le_self _ χ.nonneg)
        (fun τ hτ => hχ1 τ (hδ.trans_lt hτ)) fun v hv => funext fun x => ?_
      have h5 := (h.family_term_eq_sum hχ () v x).trans ((Fintype.sum_unique _).trans
        (P.neck_term h () hq (fun τ => 1 - χ τ) v x))
      rw [SpincBundle.Family.addForm_term, one_smul]
      refine (congrArg₂ (· + ·) h5 (congrFun hφs x)).trans ((toPath_add _ _ _ 0 0 _ _ x).symm.trans
        ?_)
      simp only [sub_sub_cancel, add_zero]
      rfl
    rw [show Q.term () = _ from funext₂ hQ']
    refine (h₂ (fun τ => ?_) h4 hζ (a := -(1 / 2)) ?_ fun x =>
      (hζδ x).trans (min_le_left _ _)).mono ?_ le_rfl
    · rw [hL]
      exact hs.trans (min_le_right _ _)
    · refine hζs.trans (iUnion_subset fun i => ?_)
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨show _ ≤ x.1 by linarith [hx.1.1], show x.1 ≤ _ by linarith [hx.1.2]⟩, mem_univ _⟩
    · linarith [min_le_left (ρ / 2) ρ₂]
  obtain ⟨h4, h5⟩ := h3 hQ hχ hχ1 hQt hg hζr W.signs
  have he {a b : (P.counted hr d).CriticalClass} {z} (ha : z (.inl ()) = a) (hb : z (.inr ()) = b) :
      W.signs.number hQ.isCylindrical univ z = W.entries hQ.isCylindrical univ a b :=
    congrArg _ (funext (Sum.rec (fun _ => ha) fun _ => hb))
  have h6 (a b : (P.counted hr d).CriticalClass) (hab : W.entries hQ.isCylindrical univ a b ≠ 0) :
      a = b ∨ f b < f a :=
    (h4 (fun _ => a) (fun _ => b) ((he rfl rfl).trans_ne hab)).imp (congrFun · ()) (by simp)
  have : Finite (P.counted hr d).CriticalClass := hr.finite_criticalClass
  refine ⟨Q, hQ, _, hχ, ⟨δ / 2, half_pos hδ0, hχ0⟩, fun τ hτ => hχ1 τ (hδ.trans_lt hτ), hQt, hζr,
    hQn.mono (min_le_right _ _) le_rfl, bijective_mapOfMatrix h6 fun a =>
      (h5 fun _ => a).imp (he rfl rfl).symm.trans (he rfl rfl).symm.trans, fun a b hab => ?_⟩
  have h7 : W.entries hQ.isCylindrical univ a b ≠ 0 := by
    rwa [SpincBundle.Continuation.map, mapOfMatrix_single_apply, one_mul] at hab
  obtain ⟨z, hz⟩ := not_forall.1 fun h8 => h7 (finsum_eq_zero_of_forall_eq_zero h8)
  have h8 := of_not_not fun h8 => hz (if_neg h8)
  have h9 {ρ' : ℝ} (h : ρ ≤ ρ') (τ : ℝ) : ‖L.toFun τ - t‖ ≤ ρ' ∧ ‖deriv L.toFun τ‖ ≤ ρ' := by
    rw [funext hL, deriv_const, norm_zero]
    exact ⟨hs.trans ((min_le_left _ _).trans ((half_le_self hρ.le).trans h)), hρ.le.trans h⟩
  have h10 := neg_zero (G := ℤ) ▸ h8.hasDimension
  exact hR.of_isNext (h₀ L (h9 hρ0) hr d hr d rfl hQ.isCylindrical (hQn.mono hρ0 le_rfl) (by simp)
    z.out.2.2.1 z.out.2.1 (j := 0) h10) (isNext_of_isHeight hf (h₁ L (h9 hρ1) hr d hr d rfl
      hQ.isCylindrical (hQn.mono hρ1 le_rfl) z.out.2.2.1 z.out.2.1 (j := 0) h10)
        ((h6 a b h7).elim (fun h => h ▸ le_rfl) le_of_lt))

/-- **Constant lines** have continuation maps with inverses up to homotopy. -/
theorem exists_inverse (n : ℕ) {η : ℝ} (hη : 0 < η) : ∃ ρ > 0, ∀ {s}, ‖s - t‖ ≤ ρ →
    ∀ L : TimeLine s s, (∀ τ, L.toFun τ = s) →
      ∀ {q} {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q} hr d {Q}
        (h : P.IsStandard (hq := hq) (hq' := hq) L hr d hr d ρ n Q),
        let N := P.counted hr d
        ∃ J H H' : Module.End ℤ (N.CriticalClass →₀ ℤ),
          J ∘ₗ N.differential = N.differential ∘ₗ J ∧
          J ∘ₗ map _ h.isOver.isCylindrical - .id = H ∘ₗ N.differential + N.differential ∘ₗ H ∧
          map _ h.isOver.isCylindrical ∘ₗ J - .id = H' ∘ₗ N.differential + N.differential ∘ₗ H' ∧
          (∀ a b, J (.single a 1) b ≠ 0 → R N.toSliceDatum N.toSliceDatum 0 η a b) ∧
          (∀ a b, H (.single a 1) b ≠ 0 → R N.toSliceDatum N.toSliceDatum 1 η a b) ∧
          ∀ a b, H' (.single a 1) b ≠ 0 → R N.toSliceDatum N.toSliceDatum 1 η a b := by
  obtain ⟨ρ₁, hρ₁, h₁⟩ := exists_map_sub_eq hR (n + 2) hη
  obtain ⟨ρ₂, hρ₂, h₂⟩ := exists_bijective_map hR hρ₁
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun {s} hs L hL q hq hr d Q hQ => ?_⟩
  have hn (x) (hx : IsSmoothField x) : P.IsNearForm s ρ₂ x (q x) := by
    obtain ⟨p, -, hp, c, hc, -⟩ := hQ.isNearTerm
    obtain ⟨a, ha⟩ := (Set.finite_range c).bddBelow
    have h3 := (hc (a - 1) fun i => (sub_one_lt a).trans_le (ha ⟨i, rfl⟩)).2 _ self_mem_Iic
    have h4 := hp (a - 1) x hx
    rw [h3.1, h3.2] at h4
    exact h4.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  obtain ⟨Q₀, hQ₀, w, hw, ⟨δ, hδ, hw0⟩, hw1, hQw, hr₀, hn₀, hb, hJ⟩ :=
    h₂ (hs.trans (min_le_right _ _)) hL hr d hn
  set N := P.counted hr d
  set W := P.ends (hq := hq) (hq' := hq) L hr d hr d
  obtain ⟨G, hG, hG0, hG1, hGt, hGw⟩ := (P.isCylinder_ends hL hr d).exists_segment_of_isOver
    hQ.isOver hQ.metric_eq_one hQ.exists_eq_endTerm hw (R := 1 / 2) hw1 (hQ₀.metric_eq_one ()) hQw
  have hδ1 : 0 < min δ 1 / 3 := by positivity
  have hLt (τ : ℝ) : ‖L.toFun τ - t‖ ≤ ρ₁ ∧ ‖deriv L.toFun τ‖ ≤ ρ₁ := by
    rw [funext hL, deriv_const, norm_zero]
    exact ⟨hs.trans (min_le_left _ _), hρ₁.le⟩
  have hGn (l) (hl : l ∈ Icc (0 : ℝ) 1) : P.IsNearTerm L q q ρ₁ (n + 2) (G.term l) := by
    rw [show G.term l = _ from funext₂ (hGt l)]
    exact (hQ.isNearTerm.mono (min_le_left _ _) le_rfl).combine hn₀ hl
  have hGs (i : G.Index) :
      Disjoint (Icc (-(min δ 1 / 3)) (min δ 1 / 3) ×ˢ univ) (G.neckTerm i).support := by
    obtain ⟨j, hj⟩ := hG.exists_isPerturbation i
    refine disjoint_left.2 fun x hx hx' => notMem_tsupport_iff_eventuallyEq.2 ?_
      (hj.mem_support_iff.1 hx').2
    have h3 : x.1 ∈ Ioo (-(min δ 1 / 2)) (min δ 1 / 2) :=
      ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
    filter_upwards [isOpen_Ioo.mem_nhds h3] with τ hτ
    have h4 := abs_lt.2 hτ
    exact hGw i τ (by linarith [min_le_right δ 1]) (hw0 τ (by linarith [min_le_left δ 1]))
  obtain ⟨H₀, hH₀, hH₀'⟩ := h₁ L hLt hr d hr d hG.hasNecks
    (fun l hl => ⟨hG.metric_eq_one l, hGn l hl⟩) (neg_lt_self hδ1) (by linarith [min_le_right δ 1])
    hGs hQ.isOver.isCylindrical hQ₀.isCylindrical hG0 hG1 (fun x z hz D hD hF hi =>
      hQ.isRegularOver.isRegularTo x z ⟨hz.1, hz.2, subset_closure (mem_univ _)⟩ D hD hF
        (hi.trans two_pos.le)) hr₀
  have hF : N.differential ∘ₗ map W hQ.isOver.isCylindrical =
      map W hQ.isOver.isCylindrical ∘ₗ N.differential := W.differential_comp_map (by simp)
    (hQ.isRegularOver.of_withLimits one_le_two hQ.isRegularOver.hasRegularEnds fun x => ⟨x, rfl⟩)
  have : Finite N.CriticalClass := hr.finite_criticalClass
  have ht {i j : ℤ} {ε ε' : ℝ} {a b c : N.CriticalClass}
      (h : R N.toSliceDatum N.toSliceDatum i ε a b)
      (h' : R N.toSliceDatum N.toSliceDatum j ε' b c) :
      R N.toSliceDatum N.toSliceDatum (i + j) (ε + ε') a c :=
    hR.trans (hq := hq) (hq' := hq) (hq'' := hq) h h'
  obtain ⟨J, hJΘ, hΘJ, hJ'⟩ := exists_inverse_of_bijective hb
    (r := fun a b => R N.toSliceDatum N.toSliceDatum 0 0 a b) (hR.refl hq le_rfl)
      (fun hab hbc => by simpa using ht hab hbc) hJ
  obtain ⟨h3, h4, h5⟩ := inverse_of_homotopy (A := Module.End ℤ (N.CriticalClass →₀ ℤ))
    N.differential_comp_self hF hH₀ hJΘ hΘJ
  refine ⟨J, _, _, h3, h4, h5, fun a b h => hR.mono hη.le (hJ' a b h), fun a b h => ?_,
    fun a b h => ?_⟩
  · obtain ⟨c, h6, h7⟩ := exists_ne_zero_of_comp (S := J) (T := H₀) (neg_ne_zero.1 h)
    simpa using ht (hH₀' a c h6) (hJ' c b h7)
  · obtain ⟨c, h6, h7⟩ := exists_ne_zero_of_comp (S := H₀) (T := J) (neg_ne_zero.1 h)
    simpa using ht (hJ' a c h6) (hH₀' c b h7)

end FurtherProofs.MonopoleKnot.DataPath
