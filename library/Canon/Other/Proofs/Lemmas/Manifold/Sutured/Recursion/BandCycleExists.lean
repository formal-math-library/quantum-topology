import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Curve
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Band
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.BandCrossings
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.BandCycle
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.SimpleCycle
import Canon.Other.Proofs.Lemmas.Topology.CircleLift

/-!
# A cycle of bands

A band class in the three-sphere that does not vanish gives integers on independent bands which
balance on each filled suture: there the crossings of either sign count oppositely. So some of the
bands form a cycle through distinct filled sutures.

## Main results

* `Canon.Sutured.Frame.exists_bandCycle`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff Real

namespace Canon.Sutured

open SphereThree

variable {O : Set SphereThree} {P : Piece SphereThree}

/-- The exponential of a sum of multiples of angles. -/
private theorem exp_sum_zsmul {ι : Type*} (s : Finset ι) (m : ι → ℤ) (θ : ι → ℝ) :
    Circle.exp (∑ i ∈ s, (m i : ℝ) * θ i) = ∏ i ∈ s, Circle.exp (θ i) ^ m i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Circle.exp_add, ih, ← zsmul_eq_mul,
      Circle.exp_zsmul]

/-- Lifts on the filled sutures one by one give a lift on all of them. -/
private theorem hasLiftOn_filled {g : SphereThree → Circle}
    (h : ∀ x ∈ P.filled, HasLiftOn g (connectedComponentIn P.sutures x)) :
    HasLiftOn g P.filled := by
  classical
  have hex : ∀ C : Set SphereThree, ∃ θ : SphereThree → ℝ,
      HasLiftOn g C → ContinuousOn θ C ∧ ∀ x ∈ C, Circle.exp (θ x) = g x := fun C => by
    by_cases hC : HasLiftOn g C
    · obtain ⟨θ, hθ⟩ := hC
      exact ⟨θ, fun _ => hθ⟩
    · exact ⟨0, fun h => absurd h hC⟩
  choose L hL using hex
  refine ⟨fun x => L (connectedComponentIn P.sutures x) x, fun x hx => ?_, fun x hx =>
    (hL _ (h x hx)).2 x (mem_connectedComponentIn (P.filled_subset hx))⟩
  obtain ⟨U, hU, hxU, hUC⟩ := P.isCurve_sutures.exists_nhds_subset_component (P.filled_subset hx)
  have hnear : ∀ᶠ y in 𝓝[P.filled] x, y ∈ connectedComponentIn P.sutures x := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU), self_mem_nhdsWithin] with y hy hyF
    exact hUC ⟨P.filled_subset hyF, hy⟩
  refine (((hL _ (h x hx)).1 x
    (mem_connectedComponentIn (P.filled_subset hx))).mono_of_mem_nhdsWithin
    hnear).congr_of_eventuallyEq ?_ rfl
  filter_upwards [hnear] with y hy
  simp only [← connectedComponentIn_eq hy]

/-- A band class that does not vanish is carried by bands among which some form a cycle. -/
theorem Frame.exists_bandCycle (F : Frame O P) {g : SphereThree → Circle}
    (hfilled : HasLiftOn g P.filled) (hne : ¬ HasLiftOn g P.side)
    {B : Finset (Set SphereThree)} {ψ : Set SphereThree → SphereThree → ℂ}
    (hB : ↑B ⊆ F.bands) (hψ : ∀ D ∈ B, ∃ Q : Piece SphereThree, Q.height = P.height ∧
      Q.sign = P.sign ∧ Q.IsSheet (ψ D) ∧ Q.sheet (ψ D) = D)
    (hm : ∃ m : Set SphereThree → ℤ,
      HasLiftOn (fun x => g x * ∏ D ∈ B, sheetClass (ψ D) x ^ m D) P.side)
    (hind : ∀ m : Set SphereThree → ℤ,
      HasLiftOn (fun x => ∏ D ∈ B, sheetClass (ψ D) x ^ m D) P.side → ∀ D ∈ B, m D = 0) :
    ∃ (k : ℕ) (D : Fin (k + 1) → Set SphereThree) (a b : Fin (k + 1) → SphereThree)
      (n : Fin (k + 1) → ℤ), IsBandCycle F ψ D a b n := by
  classical
  obtain ⟨m, hm⟩ := hm
  choose Q hQh hQs hQ hQD using hψ
  choose A A' hAne hAcross hApos hAneg using fun D (hD : D ∈ B) =>
    F.exists_band_crossings (hB hD) (hQh D hD) (hQs D hD) (hQ D hD) (hQD D hD)
  have hAf : ∀ D (hD : D ∈ B), A D hD ∈ P.filled ∧ A' D hD ∈ P.filled := fun D hD => by
    have h := (hB hD).2
    rw [hAcross D hD] at h
    exact ⟨h (mem_insert _ _), h (mem_insert_of_mem _ rfl)⟩
  have hcs : ∀ D (hD : D ∈ B), ContinuousOn (sheetClass (ψ D)) P.side := fun D hD => by
    have h := (hQ D hD).continuousOn_sheetClass
    rwa [show (Q D hD).side = P.side by simp only [Piece.side, hQh]] at h
  -- the turns of a product of powers along a suture
  have hturn : ∀ x ∈ P.sutures, ∀ m : Set SphereThree → ℤ,
      HasLiftOn (fun y => ∏ D ∈ B, sheetClass (ψ D) y ^ m D) (connectedComponentIn P.sutures x) ↔
        ∑ D ∈ B.attach, (m D.1 : ℝ) * ((connectedComponentIn P.sutures x).indicator 1 (A D.1 D.2) -
          (connectedComponentIn P.sutures x).indicator 1 (A' D.1 D.2)) = 0 := by
    intro x hx m
    obtain ⟨c⟩ := P.nonempty_homeomorph_circle_of_mem_sutures hx
    obtain ⟨σ, hσ, hw⟩ := P.exists_suture_winding c
    set p : ℝ → SphereThree := fun u => (c.symm (Circle.exp u) : SphereThree)
    have hpside : ∀ u, p u ∈ P.side := fun u =>
      (connectedComponentIn_subset _ _ (c.symm (Circle.exp u)).2).1.ge
    choose θ hθ hθe using fun D : {D // D ∈ B} => exists_circleExp_lift
      ((hcs D.1 D.2).comp_continuous (continuous_subtype_val.comp
        (c.symm.continuous.comp Circle.exp.continuous)) hpside) (0 : ℝ)
    set Θ : ℝ → ℝ := fun u => ∑ D ∈ B.attach, (m D.1 : ℝ) * (2 * π * θ D u)
    have hΘ : Continuous Θ := continuous_finsetSum _ fun D _ =>
      continuous_const.mul (continuous_const.mul (hθ D))
    have hΘe : ∀ u, Circle.exp (Θ u) = ∏ D ∈ B, sheetClass (ψ D) (p u) ^ m D := fun u => by
      rw [exp_sum_zsmul, ← Finset.prod_attach B]
      exact Finset.prod_congr rfl fun D _ => by rw [hθe D u]; rfl
    rw [hasLiftOn_iff_periodic c hΘ hΘe]
    have hstep : ∀ u, Θ (u + 2 * π) - Θ u = σ * (2 * π) * ∑ D ∈ B.attach, (m D.1 : ℝ) *
        ((connectedComponentIn P.sutures x).indicator 1 (A D.1 D.2) -
          (connectedComponentIn P.sutures x).indicator 1 (A' D.1 D.2)) := by
      intro u
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [← mul_sub, hw D.1 (Q D.1 D.2) (ψ D.1) _ _ (fun u => 2 * π * θ D u) (hQh D.1 D.2)
        (hQ D.1 D.2) (hQD D.1 D.2) (hAne D.1 D.2) (hAcross D.1 D.2) (hApos D.1 D.2)
        (hAneg D.1 D.2) (continuous_const.mul (hθ D)) (hθe D) u]
      ring
    have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    refine ⟨fun h => ?_, fun h u => sub_eq_zero.1 (by rw [hstep, h, mul_zero])⟩
    have := hstep 0
    rw [h 0, sub_self, eq_comm, mul_eq_zero] at this
    exact this.resolve_left (mul_ne_zero hσ0 Real.two_pi_pos.ne')
  -- the graph of the bands and the sutures
  let V := ↥{C : Set SphereThree | ∃ x ∈ P.sutures, C = connectedComponentIn P.sutures x}
  have : Finite V := P.finite_sutures_components.to_subtype
  let head : {D // D ∈ B} → V := fun D => ⟨connectedComponentIn P.sutures (A D.1 D.2), _,
    P.filled_subset (hAf D.1 D.2).1, rfl⟩
  let tail : {D // D ∈ B} → V := fun D => ⟨connectedComponentIn P.sutures (A' D.1 D.2), _,
    P.filled_subset (hAf D.1 D.2).2, rfl⟩
  let c : {D // D ∈ B} → ℤ := fun D => m D.1
  have hmem : ∀ {y : SphereThree}, y ∈ P.sutures → ∀ {C : Set SphereThree} {x : SphereThree},
      C = connectedComponentIn P.sutures x → (y ∈ C ↔ connectedComponentIn P.sutures y = C) := by
    rintro y hy C x rfl
    exact ⟨fun h => (connectedComponentIn_eq h).symm, fun h => h ▸ mem_connectedComponentIn hy⟩
  have hbal : ∀ v, ∑ e with head e = v, c e = ∑ e with tail e = v, c e := by
    rintro ⟨C, x, hx, rfl⟩
    have hind' : ∀ (y : SphereThree), y ∈ P.sutures →
        ((connectedComponentIn P.sutures x).indicator (1 : SphereThree → ℝ) y =
          if connectedComponentIn P.sutures y = connectedComponentIn P.sutures x then 1 else 0) :=
      fun y hy => by simp only [indicator_apply, Pi.one_apply, hmem hy rfl]
    by_cases hxF : x ∈ P.filled
    · have hlift : HasLiftOn (fun y => ∏ D ∈ B, sheetClass (ψ D) y ^ m D)
          (connectedComponentIn P.sutures x) := by
        refine (((hfilled.mono (P.filled_components x hxF)).zpow (-1)).mul
          (hm.mono fun y hy => (connectedComponentIn_subset _ _ hy).1.ge)).congr fun y _ => ?_
        simp
      have h := (hturn x hx m).1 hlift
      simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at h
      have hsum : ∀ (pt : {D // D ∈ B} → SphereThree) (q : {D // D ∈ B} → V),
          (∀ D, pt D ∈ P.sutures) → (∀ D, (q D).1 = connectedComponentIn P.sutures (pt D)) →
          ((∑ e with q e = ⟨connectedComponentIn P.sutures x, x, hx, rfl⟩, c e : ℤ) : ℝ) =
            ∑ D ∈ B.attach,
              (m D.1 : ℝ) * (connectedComponentIn P.sutures x).indicator 1 (pt D) := by
        intro pt q hpt hq
        rw [Int.cast_sum, Finset.sum_filter, Finset.univ_eq_attach]
        refine Finset.sum_congr rfl fun D _ => ?_
        rw [hind' _ (hpt D), ← hq D]
        by_cases hDx : (q D).1 = connectedComponentIn P.sutures x
        · rw [if_pos (Subtype.ext hDx), if_pos hDx, mul_one]
        · rw [if_neg fun h => hDx (congrArg Subtype.val h), if_neg hDx, mul_zero]
      rw [← @Int.cast_inj ℝ, hsum (fun D => A D.1 D.2) head
          (fun D => P.filled_subset (hAf D.1 D.2).1) fun D => rfl,
        hsum (fun D => A' D.1 D.2) tail (fun D => P.filled_subset (hAf D.1 D.2).2) fun D => rfl]
      exact h
    · have hno : ∀ (y : SphereThree), y ∈ P.filled →
          connectedComponentIn P.sutures y ≠ connectedComponentIn P.sutures x := fun y hy h =>
        hxF (P.filled_components y hy (h ▸ mem_connectedComponentIn hx))
      rw [Finset.sum_eq_zero, Finset.sum_eq_zero] <;> intro D hD
      exacts [absurd (congrArg Subtype.val (Finset.mem_filter.1 hD).2) (hno _ (hAf D.1 D.2).2),
        absurd (congrArg Subtype.val (Finset.mem_filter.1 hD).2) (hno _ (hAf D.1 D.2).1)]
  have hc : c ≠ 0 := fun h => hne (hm.congr fun x _ => by
    show g x * _ = g x
    rw [Finset.prod_eq_one fun D hD => by rw [show m D = 0 from congrFun h ⟨D, hD⟩, zpow_zero],
      mul_one])
  obtain ⟨k, e, he0, hinj, hnext⟩ := exists_simple_cycle hbal hc
  have hei : Injective e := fun i j h => hinj (by simp only [h])
  let n : Fin (k + 1) → ℤ := fun i => if 0 < c (e i) then 1 else -1
  let a : Fin (k + 1) → SphereThree := fun i =>
    if 0 < c (e i) then A' (e i).1 (e i).2 else A (e i).1 (e i).2
  let b : Fin (k + 1) → SphereThree := fun i =>
    if 0 < c (e i) then A (e i).1 (e i).2 else A' (e i).1 (e i).2
  have haf : ∀ i, a i ∈ P.filled ∧ b i ∈ P.filled := fun i => by
    simp only [a, b]
    split_ifs
    exacts [⟨(hAf _ _).2, (hAf _ _).1⟩, hAf _ _]
  have hleave : ∀ i, (leaveAt head tail c (e i) : V).1 = connectedComponentIn P.sutures (a i) := by
    intro i
    simp only [leaveAt, a]
    split_ifs <;> rfl
  have hreach : ∀ i, (reachAt head tail c (e i) : V).1 = connectedComponentIn P.sutures (b i) := by
    intro i
    simp only [reachAt, b]
    split_ifs <;> rfl
  have hcorner : ∀ i, connectedComponentIn P.sutures (b i) =
      connectedComponentIn P.sutures (a (i + 1)) := fun i => by
    rw [← hreach, ← hleave, hnext i]
  let m' : Set SphereThree → ℤ := fun D => if h : ∃ i, (e i).1 = D then n h.choose else 0
  have hm'e : ∀ i, m' (e i).1 = n i := fun i => by
    have h : ∃ j, (e j).1 = (e i).1 := ⟨i, rfl⟩
    simp only [m', dif_pos h]
    rw [hei (Subtype.ext h.choose_spec)]
  have hprod : ∀ y, ∏ D ∈ B, sheetClass (ψ D) y ^ m' D =
      ∏ i, sheetClass (ψ (e i).1) y ^ n i := fun y => by
    rw [← Finset.prod_subset (s₁ := Finset.univ.image fun i => (e i).1)
      (fun D hD => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hD
        exact (e i).2)
      (fun D _ hD => by
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hD
        simp only [m', dif_neg hD, zpow_zero]),
      Finset.prod_image fun i _ j _ h => hei (Subtype.ext h)]
    exact Finset.prod_congr rfl fun i _ => by rw [hm'e]
  refine ⟨k, fun i => (e i).1, a, b, n,
    { mem_bands := fun i => hB (e i).2
      injective := fun i j h => hei (Subtype.ext h)
      isSheet := fun i => ⟨Q _ (e i).2, hQh _ _, hQs _ _, hQ _ _, hQD _ _⟩
      crossings := fun i => ?_
      corner := fun i => ?_
      distinct := fun i j h => hinj (Subtype.ext ?_)
      unit := fun i => by simp only [n]; split_ifs <;> simp
      cancel := hasLiftOn_filled fun x hx => ?_
      not_lift := fun h => ?_ }⟩
  · simp only [a, b]
    split_ifs
    exacts [⟨(hAcross _ _).trans (pair_comm _ _), (hAne _ _).symm⟩, ⟨hAcross _ _, hAne _ _⟩]
  · rw [Piece.connectedComponentIn_filled (haf (i + 1)).1, ← hcorner i]
    exact mem_connectedComponentIn (P.filled_subset (haf i).2)
  · simp only [Piece.connectedComponentIn_filled (haf _).1] at h
    rw [hleave, hleave, h]
  · refine ((hturn x (P.filled_subset hx) m').2 ?_).congr fun y _ => hprod y
    set χ : SphereThree → ℝ := (connectedComponentIn P.sutures x).indicator 1
    rw [← Finset.sum_subset (s₁ := Finset.univ.image e) (fun D _ => Finset.mem_attach _ _)
      (fun D _ hD => by
        have h : ¬ ∃ i, (e i).1 = D.1 := fun ⟨i, hi⟩ =>
          hD (Finset.mem_image.2 ⟨i, Finset.mem_univ i, Subtype.ext hi⟩)
        simp only [m', dif_neg h, Int.cast_zero, zero_mul]),
      Finset.sum_image fun i _ j _ h => hei h]
    have hterm : ∀ i, (m' (e i).1 : ℝ) * (χ (A (e i).1 (e i).2) - χ (A' (e i).1 (e i).2)) =
        χ (b i) - χ (a i) := fun i => by
      rw [hm'e]
      simp only [n, a, b]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, sub_eq_zero,
      ← Equiv.sum_comp (Equiv.addRight (1 : Fin (k + 1))) fun i => χ (a i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hb := P.filled_subset (haf i).2
    have ha := P.filled_subset (haf (i + 1)).1
    simp only [χ, indicator_apply, Pi.one_apply, Equiv.coe_addRight, hmem hb rfl, hmem ha rfl,
      hcorner i]
  · have h1 := hind m' (h.congr fun y _ => (hprod y).symm) _ (e 0).2
    rw [hm'e] at h1
    simp only [n] at h1
    split_ifs at h1
    omega

end Canon.Sutured

end
