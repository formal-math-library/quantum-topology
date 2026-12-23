/-
The complexes of data with small hills unfold the “to” complex.
-/
import Canon.Lemmas.MonopoleFloer.Degrees.Exists
import Canon.Lemmas.MonopoleFloer.Degrees.Irreducible
import Canon.Lemmas.MonopoleFloer.Degrees.StableClasses
import Canon.Lemmas.MonopoleFloer.Push.Entries
import Canon.Lemmas.MonopoleFloer.Push.LiftFamilies
import Canon.Lemmas.MonopoleFloer.Push.LiftRates

/-!
# Unfolding the “to” complex

The complexes of data with small hills have, in low degrees, the entries which come from the counts
of the datum without hills: each class has one generator there, and the unstable ones have two.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isUnfolding`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- TABLE -/
theorem exists_isUnfolding (hf : HasFlatConnection D.isLocalFrameOn D.field)
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) (d : D.OrientationData)
    {p : D.Slice} (σ : {σ // IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ}) :
    ∃ deg : D.BlownUpClass → ℤ, MonopoleFloer.IsDegree D.isLocalFrameOn D.field D.perturbation deg ∧
      (∀ a, (a ∈ irreducibleClasses _ _ _ → deg a = D.degree a) ∧
        (a ∈ stableClasses _ _ _ → D.degree a ≤ deg a)) ∧
      ∃ N₀, ∀ N ≥ N₀, ∃ R, ∀ k, D.IsHillFor R k → ∀ P : D.Push p σ k,
        ∃ d' : ∀ n, (P.datum n).OrientationData, ∀ᶠ n in atTop, ∀ A, P.IsRange R (n := n) A →
          ∃ (Q : Set D.BlownUpClass) (i j : D.BlownUpClass → A),
            IsUnfolding N (irreducibleClasses _ _ _) (stableClasses _ _ _) (unstableClasses _ _ _) Q
              deg (integralRigid d) (integralRigidReducible d) (integralCut d σ)
              (integralCutReducible d σ) (fun x : A => (P.datum n).degree x)
              (fun x y => integralRigid (d' n) x y) (fun x y => integralCut (d' n) (P.cut n) x y)
              i j := by
  classical
  obtain ⟨deg, hdeg, hlift⟩ := exists_isDegree_lifts hf ha
  obtain ⟨hOS, hOU, hSU⟩ := disjoint_classes D
  obtain ⟨hn, hm⟩ := isGradedCount hdeg d σ
  set O := irreducibleClasses D.isLocalFrameOn D.field D.perturbation
  set S := stableClasses D.isLocalFrameOn D.field D.perturbation
  set U := unstableClasses D.isLocalFrameOn D.field D.perturbation
  have hkind {a : D.BlownUpClass} (h : a ∉ U) : a ∈ O ∪ S := by
    obtain ⟨⟨c, hc⟩, hca⟩ := Quot.exists_rep a
    rcases hc.1.2.1.eq_or_lt with h0 | h0
    · exact ((ha.1 c hc).rate_ne_zero D.contMDiff_field D.field_ne_zero D.isTame
        h0.symm).lt_or_gt.elim (fun h1 => absurd ⟨c, ⟨hc, hca⟩, h0.symm, h1⟩ h)
          fun h1 => .inr ⟨c, ⟨hc, hca⟩, h0.symm, h1⟩
    · exact .inl ⟨c, ⟨hc, hca⟩, h0⟩
  have hU {a : D.BlownUpClass} (h : a ∈ O ∪ S) : a ∉ U :=
    h.elim (hOU.notMem_of_mem_left ·) (hSU.notMem_of_mem_left ·)
  -- bounds for the degrees
  obtain ⟨M, hM⟩ : ∃ M, ∀ a, a ∉ U → M ≤ deg a := by
    obtain ⟨M, hM⟩ := ((hdeg.finite 0).image deg).bddBelow
    exact ⟨min M 0, fun a h => (le_total (deg a) 0).elim
      (fun h1 => (min_le_left _ _).trans (hM (mem_image_of_mem deg ⟨h, h1⟩)))
      (min_le_right _ _).trans⟩
  obtain ⟨N₁, hN₁⟩ : ∃ N₁, ∀ a ∈ U, deg a < N₁ := by
    obtain ⟨M, hM⟩ := ((hdeg.finite_unstable 0).image deg).bddAbove
    exact ⟨max M 0 + 1, fun a h => Int.lt_add_one_of_le ((le_total 0 (deg a)).elim
      (fun h1 => (hM (mem_image_of_mem deg ⟨h, h1⟩)).trans (le_max_left _ _))
      fun h1 => h1.trans (le_max_right _ _))⟩
  obtain ⟨T₀, hT₀, hT₀'⟩ : ∃ T₀ : Set D.BlownUpClass, T₀.Finite ∧ (Nonempty D.BlownUpClass →
      T₀.Nonempty) := by
    rcases isEmpty_or_nonempty D.BlownUpClass with h | ⟨⟨a⟩⟩
    · exact ⟨∅, finite_empty, fun ⟨a⟩ => isEmptyElim a⟩
    · exact ⟨{a}, finite_singleton a, fun _ => singleton_nonempty a⟩
  obtain ⟨N₂, hN₂⟩ := (hT₀.image deg).bddAbove
  refine ⟨deg, hdeg, degree_le_of_isFirstLift hf ha fun P x a hk => (hlift P x a hk).1,
    max N₁ N₂, fun N hN => ?_⟩
  have hT := ((hdeg.finite N).union (hdeg.finite_unstable (M - 1))).union hT₀
  set T := {a | a ∉ U ∧ deg a ≤ N} ∪ {a | a ∈ U ∧ M - 1 ≤ deg a} ∪ T₀
  obtain ⟨R₁, hE⟩ := exists_entries hf ha d σ hT
  -- bounds for the rates
  let ρ (a : D.BlownUpClass) := rate D.isLocalFrameOn D.field D.perturbation (Quot.out a).1
  have hρ {a : D.BlownUpClass} {c : BlownUp D.Slice} (h : a.IsRepresentedBy _ _ _ c) :
      rate D.isLocalFrameOn D.field D.perturbation c = ρ a :=
    (CriticalClass.IsRepresentedBy.rate_eq D.contMDiff_field D.field_ne_zero D.isTame
      ⟨(Quot.out a).2, Quot.out_eq a⟩ h).2
  obtain ⟨B, hB⟩ := (hT.image fun a => |ρ a|).bddAbove
  set R := max R₁ (max 0 B + 1)
  have hR0 : 0 ≤ R := (by positivity : (0 : ℝ) ≤ max 0 B + 1).trans (le_max_right _ _)
  have hTR {a : D.BlownUpClass} (h : a ∈ T) : |ρ a| < R :=
    ((hB (mem_image_of_mem _ h)).trans (le_max_right _ _)).trans_lt
      ((lt_add_one _).trans_le (le_max_right _ _))
  refine ⟨R, fun k hk P => ?_⟩
  obtain ⟨C, K, hC, hK, hk'⟩ := hk.exists_isHillProfile
  obtain ⟨Q, i, j, hQ, hQm, hall⟩ := P.exists_isLiftFamily ha (hk.mono hR0)
  obtain ⟨d', hd'⟩ := hE k (hk.mono (le_max_left _ _)) P Q i j hQ
  refine ⟨d', ?_⟩
  have hTQ : T ⊆ Q := fun a h => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (hTR h)
    exact (hQm a).2 ⟨_, ⟨(Quot.out a).2, Quot.out_eq a⟩, fun _ => ⟨by
      rw [hk'.apply_half]; exact (neg_le_neg hK).trans_lt h1, by
      rw [hk'.apply_quarter, neg_neg]; exact h2.trans_le hC⟩⟩
  have hUρ {a : D.BlownUpClass} (h : a ∈ U) : ρ a < R := by
    obtain ⟨c, hc, -, h1⟩ := h
    exact (hρ hc).symm.trans_lt (h1.trans_le hR0)
  have hdi : ∀ᶠ n in atTop, ∀ a ∈ Q, (P.datum n).degree (i n a) = deg a :=
    hQ.finite.eventually_all.2 fun a h => (hlift P _ a (hk.mono hR0)).1 (hQ.isFirstLift h)
  have hdj : ∀ᶠ n in atTop, ∀ a ∈ Q ∩ U, (P.datum n).degree (j n a) = deg a - 1 :=
    (hQ.finite.inter_of_left _).eventually_all.2 fun a h =>
      (hlift P _ a (hk.mono hR0)).2 (hQ.isSecondLift h)
  have hri : ∀ᶠ n in atTop, ∀ a ∈ Q, ρ a < R → ∃ c, (i n a).IsRepresentedBy _ _ _ c ∧
      P.radius n / 2 ≤ c.radius ∧ rate D.isLocalFrameOn D.field D.perturbation c ≤ R :=
    hQ.finite.eventually_all.2 fun a h => eventually_imp_distrib_left.2 fun h1 =>
      (hQ.isFirstLift h).eventually_exists_isRepresentedBy (by
        split_ifs
        · exact Ioo_subset_Ioi_self
        · exact Ioi_subset_Ioi (by norm_num)) fun c hc => (hρ hc).trans_lt h1
  have hrj : ∀ᶠ n in atTop, ∀ a ∈ Q ∩ U, ∃ c, (j n a).IsRepresentedBy _ _ _ c ∧
      P.radius n / 2 ≤ c.radius ∧ rate D.isLocalFrameOn D.field D.perturbation c ≤ R :=
    (hQ.finite.inter_of_left _).eventually_all.2 fun a h =>
      (hQ.isSecondLift h).2.eventually_exists_isRepresentedBy Ioo_subset_Ioi_self
        fun c hc => (hρ hc).trans_lt (hUρ h.2)
  filter_upwards [hall, hd', hQ.eventually_injOn, hdi, hdj, hri, hrj] with n h1 h2 h3 h4 h5 h6 h7
    A hA
  set X := {x ∈ O ∪ S | deg x ≤ N} ∪ (Q ∩ U) with hX
  have hXT {a : D.BlownUpClass} (h : a ∈ {x ∈ O ∪ S | deg x ≤ N}) : a ∈ T :=
    .inl (.inl ⟨hU h.1, h.2⟩)
  have hXQ {a : D.BlownUpClass} (h : a ∈ X) : a ∈ Q := h.elim (fun h => hTQ (hXT h)) (·.1)
  have hXi {a : D.BlownUpClass} (h : a ∈ X) : i n a ∈ A :=
    (hA _).1 (h6 a (hXQ h) (h.elim (fun h => (le_abs_self _).trans_lt (hTR (hXT h)))
      fun h => hUρ h.2))
  have hfun (f : D.BlownUpClass → (P.datum n).BlownUpClass) (s : Set D.BlownUpClass)
      (hs : ∀ a ∈ s, f a ∈ A) : ∃ g : D.BlownUpClass → A, ∀ a ∈ s, (g a : _) = f a := by
    rcases isEmpty_or_nonempty D.BlownUpClass with h | h
    · exact ⟨isEmptyElim, fun a => isEmptyElim a⟩
    obtain ⟨b, hb⟩ := hT₀' h
    have hbX : b ∈ X := by
      by_cases hbU : b ∈ U
      · exact .inr ⟨hTQ (.inr hb), hbU⟩
      · exact .inl ⟨hkind hbU, (hN₂ (mem_image_of_mem deg hb)).trans ((le_max_right _ _).trans hN)⟩
    exact ⟨fun a => if h : a ∈ s then ⟨f a, hs a h⟩ else ⟨i n b, hXi hbX⟩, fun a ha =>
      congrArg Subtype.val (dif_pos ha)⟩
  obtain ⟨i', hi'⟩ := hfun (i n) X fun a => hXi
  obtain ⟨j', hj'⟩ := hfun (j n) (Q ∩ U) fun a h => (hA _).1 (h7 a h)
  have hirr {x : (P.datum n).BlownUpClass} (h : x ∈ A) : x ∈ irreducibleClasses _ _ _ :=
    let ⟨c, hc, hr⟩ := (hA x).2 h
    ⟨c, hc, (half_pos (P.isPush.pos n)).trans_le hr⟩
  -- far below a stable class there are no trajectories from it
  have hfar {a c : D.BlownUpClass} (h : a ∈ X) (haS : a ∈ S) (hc : c ∈ Q ∩ U) (hcT : c ∉ T) :
      (integralRigid (d' n) (i n a) (j n c) = 0 ∧ integralRigidReducible d a c = 0) ∧
        integralCut (d' n) (P.cut n) (i n a) (j n c) = 0 ∧ integralCutReducible d σ a c = 0 := by
    have h8 := hM a (hU (.inr haS))
    have h9 : deg c < M - 1 := not_le.1 fun h => hcT (.inl (.inr ⟨hc.2, h⟩))
    obtain ⟨h10, h11⟩ := degree_eq_of_ne_zero (D := P.datum n) hf
      (P.isAdmissiblePerturbation n) (d' n) (hirr (hXi h)) (hirr ((hA _).1 (h7 c hc)))
    rw [h4 a (hXQ h), h5 c hc] at h10 h11
    refine ⟨⟨not_not.1 fun h => ?_, not_not.1 fun h => ?_⟩, not_not.1 fun h => ?_,
      not_not.1 fun h => ?_⟩
    · have := h10 h
      omega
    · have := hn.unstable a c haS hc.2 h
      omega
    · have := h11 (P.cut n) h
      omega
    · have := hm.unstable a c haS hc.2 h
      omega
  have hleft {x y : D.BlownUpClass} (hx : x ∈ X) (hy : y ∈ {x ∈ O ∪ S | deg x ≤ N}) :=
    (h2 x (hXQ hx) y (hTQ (hXT hy)) fun h => ⟨hx.elim hXT fun h' =>
      absurd h'.2 (hSU.notMem_of_mem_left h), hXT hy⟩).1 (hU hy.1)
  have hright {x c : D.BlownUpClass} (hx : x ∈ X) (hc : c ∈ Q ∩ U) :
      integralRigid (d' n) (i n x) (j n c) =
        (if x ∈ S then integralRigidReducible d x c else if x = c then 1 else 0) ∧
      integralCut (d' n) (P.cut n) (i n x) (j n c) =
        if x ∈ S then integralCutReducible d σ x c else 0 := by
    by_cases h : x ∈ S ∧ c ∉ T
    · obtain ⟨⟨h8, h9⟩, h10, h11⟩ := hfar hx h.1 hc h.2
      rw [if_pos h.1, if_pos h.1, h8, h9, h10, h11]
      exact ⟨rfl, rfl⟩
    · exact (h2 x (hXQ hx) c hc.1 fun h' => ⟨hx.elim hXT fun h'' =>
        absurd h''.2 (hSU.notMem_of_mem_left h'), not_not.1 fun h'' => h ⟨h', h''⟩⟩).2 hc.2
  refine ⟨Q ∩ U, i', j', ?_⟩
  exact
  { subset := inter_subset_right
    finite := hQ.finite.inter_of_left _
    mem_of_le := fun x c hx hc h => ⟨hTQ (.inl (.inr ⟨hc, by
      have := hM x (hU hx)
      show M - 1 ≤ deg c
      omega⟩)), hc⟩
    lt_of_mem := fun c hc => (hN₁ c hc.2).trans_le ((le_max_left _ _).trans hN)
    injOn_left := fun x hx y hy h => h3.1 (hXQ hx) (hXQ hy) (by
      rw [← hi' x hx, ← hi' y hy, h])
    injOn_right := fun x hx y hy h => h3.2.1 hx hy (by rw [← hj' x hx, ← hj' y hy, h])
    ne := fun x c hx hc h => h3.2.2 x (hXQ hx) c hc (by rw [← hi' x hx, ← hj' c hc, h])
    exists_eq := fun z hz => by
      rcases h1 z ((hA z).2 z.2) with ⟨a, ha, haz⟩ | ⟨c, hc, hcz⟩
      · have h8 : a ∈ X := by
          by_cases h : a ∈ U
          · exact .inr ⟨ha, h⟩
          · exact .inl ⟨hkind h, by rw [← h4 a ha, haz]; exact hz⟩
        exact .inl ⟨a, h8, Subtype.ext ((hi' a h8).trans haz)⟩
      · exact .inr ⟨c, hc, Subtype.ext ((hj' c hc).trans hcz)⟩
    degree_left := fun x hx => by rw [hi' x hx, h4 x (hXQ hx)]
    degree_right := fun c hc => by rw [hj' c hc, h5 c hc]
    differential_left := fun x y hx hy => by
      rw [hi' x hx, hi' y (.inl hy)]
      exact (hleft hx hy).1
    differential_right := fun x c hx hc => by
      rw [hi' x hx, hj' c hc]
      exact (hright hx hc).1
    action_left := fun x y hx hy => by
      rw [hi' x hx, hi' y (.inl hy)]
      exact (hleft hx hy).2
    action_right := fun x c hx hc => by
      rw [hi' x hx, hj' c hc]
      exact (hright hx hc).2 }

end FurtherProofs.MonopoleKnot.SliceDatum
