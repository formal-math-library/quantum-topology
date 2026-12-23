/-
An innermost side of disjoint annuli in the solid torus.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Parallel.Cover
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-!
# An innermost side of annuli in the solid torus

Finitely many disjoint thickened annuli in the solid torus, with cores that are not null-homotopic,
lift to finitely many strips up to translation. A half of a strip that contains the fewest strips
contains none; its image is a side of its annulus that misses the other annuli, whose loops wind a
multiple of the winding of the annulus and are null-homotopic when they do not wind.
The translates of the open half leave a retract, so the rest of the solid torus is a side whose
loops are null-homotopic when they do not wind.

Route: covering spaces in place of the loop theorem.

## Main definitions

* `Manifold3.SeifertIsotopy.IsBandSide`: a side of an annulus.
* `Manifold3.SeifertIsotopy.IsAnnulusSide`: such a side, with the other side.

## Main results

* `Manifold3.SeifertIsotopy.exists_isAnnulusSide`
-/

noncomputable section

open Set Function Topology Metric Real
open scoped unitInterval

namespace Manifold3.SeifertIsotopy

open Port IsBandLift

/-- A compact connected side `W` of the thickened annulus `c` in the solid torus, on the positive
side of the annulus and open off it, in which every loop that does not wind is null-homotopic. -/
structure IsBandSide (c : C((Circle × I) × ℝ, SolidTorus)) (W : Set SolidTorus) : Prop where
  isOpenEmbedding : IsOpenEmbedding c
  isCompact : IsCompact W
  isPreconnected : IsPreconnected W
  mem_iff : ∀ a t, c (a, t) ∈ W ↔ 0 ≤ t
  isOpen_diff : IsOpen (W \ range fun a => c (a, 0))
  nullhomotopic : ∀ γ : C(Circle, W),
    (∃ θ : C(Circle, ℝ), ∀ z, (γ z : SolidTorus).1 = Circle.exp (θ z)) → γ.Nullhomotopic

/-- A side of an annulus in which every loop winds a multiple of the winding `w` of the core; the
rest of the solid torus is the other side. -/
structure IsAnnulusSide (c : C((Circle × I) × ℝ, SolidTorus)) (W : Set SolidTorus) (w : ℤ) : Prop
    extends IsBandSide c W where
  ne_zero : w ≠ 0
  exists_core : ∃ θ : C(Circle, ℝ), ∀ z, (c ((z, 0), 0)).1 = Circle.exp (θ z) * z ^ w
  winding : ∀ γ : C(Circle, W), ∃ (θ : C(Circle, ℝ)) (k : ℤ),
    ∀ z, (γ z : SolidTorus).1 = Circle.exp (θ z) * z ^ (w * k)
  opposite : IsBandSide (c.comp ⟨fun x => (x.1, -x.2), by fun_prop⟩)
    (W \ range fun a => c (a, 0))ᶜ

/-- A continuous periodic function of period `2π` is a function on the circle. -/
theorem exists_of_periodic {f : ℝ → ℝ} (hf : Continuous f) (hp : Periodic f (2 * π)) :
    ∃ θ : C(Circle, ℝ), ∀ u, θ (Circle.exp u) = f u := by
  have h : ∀ u, f (Complex.arg (Circle.exp u : ℂ)) = f u := fun u => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp u))
    rw [hm]
    exact hp.int_mul m u
  refine ⟨⟨fun z => f (Complex.arg (z : ℂ)), ?_⟩, h⟩
  rw [(Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.isQuotientMap
    Circle.exp.continuous Circle.exp_surjective).continuous_iff]
  exact hf.congr fun u => (h u).symm

/-- A lift of the opposite thickened annulus. -/
theorem IsBandLift.neg {c : C((Circle × I) × ℝ, SolidTorus)} {L : C((ℝ × I) × ℝ, Cover)} {w : ℤ}
    (h : IsBandLift c L w) :
    IsBandLift (c.comp ⟨fun x => (x.1, -x.2), by fun_prop⟩)
      (L.comp ⟨fun x => (x.1, -x.2), by fun_prop⟩) w where
  isOpenEmbedding_band := h.isOpenEmbedding_band.comp
    ((Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding
  isOpenEmbedding := h.isOpenEmbedding.comp
    ((Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding
  ne_zero := h.ne_zero
  lifts u r t := h.lifts u r (-t)
  period u r t := h.period u r (-t)

variable {ι : Type*} [Finite ι] [Nonempty ι]

/-- **An innermost side** among disjoint annuli with cores that are not null-homotopic: a side of
one of them, up to the sign of its thickening, that misses the others. -/
theorem exists_isAnnulusSide (c : ι → C((Circle × I) × ℝ, SolidTorus))
    (hc : ∀ i, IsOpenEmbedding (c i))
    (hn : ∀ i, ¬ (⟨fun z => c i ((z, 0), 0), by fun_prop⟩ : C(Circle, SolidTorus)).Nullhomotopic)
    (hdisj : ∀ i j, i ≠ j → ∀ a b, c i (a, 0) ≠ c j (b, 0)) :
    ∃ (i : ι) (d : C((Circle × I) × ℝ, SolidTorus)) (W : Set SolidTorus) (w : ℤ),
      (∀ a, d (a, 0) = c i (a, 0)) ∧ IsAnnulusSide d W w ∧
        ∀ j, j ≠ i → ∀ a, c j (a, 0) ∉ W := by
  classical
  choose L₀ w hL₀ using fun i => exists_isBandLift (hc i) (hn i)
  choose g₀ hg₀ hg₀half hg₀per using fun i => (hL₀ i).exists_half
  let neg : C((ℝ × I) × ℝ, (ℝ × I) × ℝ) := ⟨fun x => (x.1, -x.2), by fun_prop⟩
  let negC : C((Circle × I) × ℝ, (Circle × I) × ℝ) := ⟨fun x => (x.1, -x.2), by fun_prop⟩
  let band : ι × Bool → C((Circle × I) × ℝ, SolidTorus) := fun s =>
    if s.2 then (c s.1).comp negC else c s.1
  let L : ι × Bool → C((ℝ × I) × ℝ, Cover) := fun s =>
    if s.2 then (L₀ s.1).comp neg else L₀ s.1
  let g : ι × Bool → C(Cover, ℝ) := fun s =>
    if s.2 then ⟨fun x => 1 - g₀ s.1 x, by fun_prop⟩ else g₀ s.1
  have hL : ∀ s, IsBandLift (band s) (L s) (w s.1) := by
    rintro ⟨i, _ | _⟩
    exacts [hL₀ i, (hL₀ i).neg]
  have hband : ∀ s a, band s (a, 0) = c s.1 (a, 0) := by
    rintro ⟨i, _ | _⟩ a <;> simp [band, negC]
  have hg : ∀ s a t, g s (L s (a, t)) = ramp t := by
    rintro ⟨i, _ | _⟩ a t
    · exact hg₀ i a t
    · show 1 - g₀ i (L₀ i (a, -t)) = _
      rw [hg₀, ramp_neg]
      ring
  have hhalf : ∀ s x, g s x = 1 / 2 ↔ ∃ a, x = L s (a, 0) := by
    rintro ⟨i, _ | _⟩ x
    · exact hg₀half i x
    · show 1 - g₀ i x = 1 / 2 ↔ ∃ a, x = L₀ i (a, -0)
      rw [neg_zero]
      refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (hg₀half i x) <;> linarith
  have hper : ∀ s x, g s (shift (w s.1) x) = g s x := by
    rintro ⟨i, _ | _⟩ x
    · exact hg₀per i x
    · show 1 - g₀ i _ = 1 - g₀ i x
      rw [hg₀per]
  -- the translated strips and their halves
  let T : ι × Bool → ℤ → Set Cover := fun s k => {x | g s (shift (-k) x) = 1 / 2}
  let O : ι × Bool → ℤ → Set Cover := fun s k => {x | 1 / 2 < g s (shift (-k) x)}
  have hTmem : ∀ s k x, x ∈ T s k ↔ ∃ a, x = shift k (L s (a, 0)) := fun s k x => by
    refine (hhalf s _).trans (exists_congr fun a => ⟨fun h => ?_, fun h => ?_⟩)
    · rw [← h, shift_shift, add_neg_cancel, shift_zero]
    · rw [h, shift_shift, neg_add_cancel, shift_zero]
  have hTconn : ∀ s k, IsPreconnected (T s k) := fun s k => by
    rw [show T s k = range fun a => shift k (L s (a, 0)) from Set.ext fun x =>
      (hTmem s k x).trans (exists_congr fun a => eq_comm)]
    exact isPreconnected_range (by fun_prop)
  have hTper : ∀ s (k : ℤ), T s (k + w s.1) = T s k := fun s k => Set.ext fun x => by
    show g s (shift (-(k + w s.1)) x) = _ ↔ g s (shift (-k) x) = _
    rw [← hper s (shift (-(k + w s.1)) x), shift_shift,
      show w s.1 + -(k + w s.1) = -k by ring]
  have hTper' : ∀ s (k m : ℤ), T s (k + m * w s.1) = T s k := fun s k m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih => rw [add_mul, one_mul, ← add_assoc, hTper, ih]
    | pred n ih =>
      rw [← ih, ← hTper s (k + (-(n : ℤ) - 1) * w s.1)]
      congr 1
      ring
  have hTeq : ∀ s k s' k', (T s k ∩ T s' k').Nonempty → T s k = T s' k' := by
    rintro s k s' k' ⟨x, hx, hx'⟩
    obtain ⟨⟨u, r⟩, hu⟩ := (hTmem _ _ _).1 hx
    obtain ⟨⟨u', r'⟩, hu'⟩ := (hTmem _ _ _).1 hx'
    have he : c s.1 ((Circle.exp u, r), 0) = c s'.1 ((Circle.exp u', r'), 0) := by
      rw [← hband, ← hband, ← (hL s).lifts, ← (hL s').lifts]
      have h := congrArg coverMap (hu.symm.trans hu')
      rwa [coverMap_shift, coverMap_shift] at h
    have hi : s.1 = s'.1 := by_contra fun hi => hdisj _ _ hi _ _ he
    rw [← hi] at he
    obtain ⟨hexp, rfl⟩ := Prod.mk.inj (congrArg Prod.fst ((hc s.1).injective he))
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 hexp.symm
    rw [(hL s').period_zsmul, shift_shift] at hu'
    -- both sides lift the same map
    have hj : ∀ a : ℝ × I, ∃ j : ℤ,
        shift k (L s (a, 0)) = shift j (shift (k' + m * w s'.1) (L s' (a, 0))) := fun a => by
      refine coverMap_eq_iff.1 ?_
      rw [coverMap_shift, coverMap_shift, (hL s).lifts a.1 a.2, (hL s').lifts a.1 a.2, hband,
        hband, hi]
    choose j hj using hj
    have hjc : Continuous j := Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 <| by
      refine Continuous.congr (f := fun a => ((shift k (L s (a, 0))).1 -
        (shift (k' + m * w s'.1) (L s' (a, 0))).1) / (2 * π)) (by fun_prop) fun a => ?_
      show _ = ((j a : ℤ) : ℝ)
      rw [hj a, shift_apply]
      field_simp
      ring
    have hj0 : ∀ a, j a = 0 := fun a => by
      rw [PreconnectedSpace.constant inferInstance hjc (y := (u, r))]
      have h := congrArg Prod.fst ((hj (u, r)).symm.trans (hu.symm.trans hu'))
      simp only [shift_apply] at h
      have : (j (u, r) : ℝ) * (2 * π) = 0 := by linarith
      exact_mod_cast (mul_eq_zero.1 this).resolve_right (by positivity)
    rw [← hTper' s' k' m]
    ext y
    rw [hTmem, hTmem]
    refine exists_congr fun a => ?_
    rw [hj a, hj0, shift_zero]
  have hTself : ∀ s (j : ℤ), T s j = T s 0 → w s.1 ∣ j := fun s j h => by
    obtain ⟨⟨u, r⟩, ha⟩ := (hTmem s j (L s ((0, 0), 0))).1 (h ▸ (hTmem s 0 _).2
      ⟨(0, 0), (shift_zero _).symm⟩)
    have h' := congrArg coverMap ha
    rw [coverMap_shift, (hL s).lifts, (hL s).lifts] at h'
    obtain ⟨hexp, rfl⟩ := Prod.mk.inj (congrArg Prod.fst ((hL s).isOpenEmbedding_band.injective h'))
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hexp.symm
    rw [hm, (hL s).period_zsmul, shift_shift, shift_apply] at ha
    have : ((j + m * w s.1 : ℤ) : ℝ) * (2 * π) = 0 := by linarith [congrArg Prod.fst ha]
    have hj : j + m * w s.1 = 0 := by
      exact_mod_cast (mul_eq_zero.1 this).resolve_right (by positivity)
    exact ⟨-m, by linarith⟩
  have hsides : ∀ s k (S : Set Cover), IsPreconnected S → Disjoint S (T s k) →
      S ⊆ O s k ∨ S ⊆ {x | g s (shift (-k) x) < 1 / 2} := fun s k S hS hd => by
    have hcont : Continuous fun x => g s (shift (-k) x) := by fun_prop
    refine hS.subset_or_subset (isOpen_lt continuous_const hcont)
      (isOpen_lt hcont continuous_const) ?_ fun x hx => ?_
    · exact disjoint_left.2 fun x h1 h2 => lt_asymm (show 1 / 2 < g s (shift (-k) x) from h1) h2
    · rcases lt_trichotomy (1 / 2) (g s (shift (-k) x)) with h | h | h
      exacts [Or.inl h, absurd h.symm (disjoint_left.1 hd hx), Or.inr h]
  have hHconn : ∀ s k, IsPreconnected {x | 1 / 2 ≤ g s (shift (-k) x)} := fun s k => by
    obtain ⟨ρ, hρ, hρid, -⟩ := (hL s).exists_retraction (hhalf s)
    have := contractibleSpace_cover
    rw [show {x | 1 / 2 ≤ g s (shift (-k) x)} = range fun x => shift k (ρ x) from Set.ext fun x => by
      refine ⟨fun hx => ⟨shift (-k) x, by
        simp only [hρid _ hx, shift_shift, add_neg_cancel, shift_zero]⟩, ?_⟩
      rintro ⟨y, rfl⟩
      show 1 / 2 ≤ g s _
      rw [shift_shift, neg_add_cancel, shift_zero]
      exact hρ y]
    exact isPreconnected_range (by fun_prop)
  -- a half with the fewest strips has none
  let 𝒮 : Set (Set Cover) := range fun p : (ι × Bool) × ℤ => T p.1 p.2
  have hfin : 𝒮.Finite := by
    refine (finite_range fun p : (s : ι × Bool) × Fin (w s.1).natAbs =>
      T p.1 ((p.2 : ℕ) : ℤ)).subset ?_
    rintro _ ⟨⟨s, k⟩, rfl⟩
    have hw := (hL s).ne_zero
    refine ⟨⟨s, ⟨(k % w s.1).toNat, ?_⟩⟩, ?_⟩
    · have h1 := Int.emod_lt_abs k hw
      have h2 := Int.emod_nonneg k hw
      rw [← Int.natCast_natAbs] at h1
      omega
    · show T s (((k % w s.1).toNat : ℕ) : ℤ) = T s k
      rw [Int.toNat_of_nonneg (Int.emod_nonneg k hw), ← hTper' s (k % w s.1) (k / w s.1),
        mul_comm, Int.emod_add_mul_ediv]
  let cnt : (ι × Bool) × ℤ → ℕ := fun p => {S ∈ 𝒮 | S ⊆ O p.1 p.2}.ncard
  have hne : (range cnt).Nonempty := range_nonempty _
  obtain ⟨⟨s, k₀⟩, hmin⟩ := Nat.sInf_mem hne
  have hno₀ : ∀ s' k', ¬ T s' k' ⊆ O s k₀ := by
    intro s' k' hsub
    have hd : Disjoint (T s k₀) (T s' k') := disjoint_left.2 fun x hx hx' => by
      have h1 : 1 / 2 < g s (shift (-k₀) x) := hsub hx'
      have h2 : g s (shift (-k₀) x) = 1 / 2 := hx
      linarith
    obtain ⟨s'', hT'', hS''⟩ : ∃ s'', T s'' k' = T s' k' ∧
        T s k₀ ⊆ {x | g s'' (shift (-k') x) < 1 / 2} := by
      rcases hsides s' k' _ (hTconn s k₀) hd with h | h
      · obtain ⟨i, b⟩ := s'
        refine ⟨(i, !b), Set.ext fun x => ?_, fun x hx => ?_⟩
        · cases b <;> simp only [T, g, mem_ofPred_eq, Bool.not_true, Bool.not_false, if_true,
            Bool.false_eq_true, if_false, ContinuousMap.coe_mk] <;> constructor <;> intro <;>
            linarith
        · have := h hx
          cases b <;> simp only [O, g, mem_ofPred_eq, Bool.not_true, Bool.not_false, if_true,
            Bool.false_eq_true, if_false, ContinuousMap.coe_mk] at this ⊢ <;> linarith
      · exact ⟨s', rfl, h⟩
    have hsub'' : {x | 1 / 2 ≤ g s'' (shift (-k') x)} ⊆ O s k₀ := by
      have hd' : Disjoint {x | 1 / 2 ≤ g s'' (shift (-k') x)} (T s k₀) :=
        disjoint_left.2 fun x h1 h2 =>
          not_le.2 (show g s'' (shift (-k') x) < 1 / 2 from hS'' h2) h1
      refine (hsides s k₀ _ (hHconn s'' k') hd').resolve_right fun h => ?_
      obtain ⟨x, hx⟩ : (T s'' k').Nonempty := ⟨_, (hTmem _ _ _).2 ⟨(0, 0), rfl⟩⟩
      have h1 : g s (shift (-k₀) x) < 1 / 2 := h (le_of_eq (Eq.symm hx))
      have h2 : 1 / 2 < g s (shift (-k₀) x) := hsub (hT'' ▸ hx)
      linarith
    have hlt : cnt (s'', k') < cnt (s, k₀) := by
      refine ncard_lt_ncard ⟨fun S hS => ⟨hS.1, fun x hx => hsub''
        (le_of_lt (show 1 / 2 < g s'' (shift (-k') x) from hS.2 hx))⟩, fun h => ?_⟩
        (hfin.subset fun S hS => hS.1)
      obtain ⟨x, hx⟩ : (T s'' k').Nonempty := ⟨_, (hTmem _ _ _).2 ⟨(0, 0), rfl⟩⟩
      have h1 : 1 / 2 < g s'' (shift (-k') x) :=
        (h ⟨⟨(s'', k'), rfl⟩, fun y hy => hsub (hT'' ▸ hy)⟩).2 hx
      have h2 : g s'' (shift (-k') x) = 1 / 2 := hx
      linarith
    exact absurd (hmin ▸ Nat.sInf_le ⟨_, rfl⟩ : cnt (s, k₀) ≤ cnt (s'', k')) (not_le.2 hlt)
  set P : Set Cover := {x | 1 / 2 ≤ g s x} with hP
  have hno : ∀ s' k', T s' k' = T s 0 ∨ T s' k' ⊆ {x | g s x < 1 / 2} := fun s' k' => by
    by_cases hd : Disjoint (T s' k') (T s 0)
    · refine Or.inr (((hsides s 0 _ (hTconn s' k') hd).resolve_left fun h => ?_).trans
        fun x hx => by simpa [shift_zero] using hx)
      refine hno₀ s' (k' + k₀) fun x hx => ?_
      have h1 : shift (-k₀) x ∈ T s' k' := by
        show g s' (shift (-k') (shift (-k₀) x)) = 1 / 2
        rw [shift_shift, ← neg_add]
        exact hx
      show 1 / 2 < g s (shift (-k₀) x)
      simpa [O, shift_zero] using h h1
    · obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 hd
      exact Or.inl (hTeq _ _ _ _ ⟨x, hx, hx'⟩)
  -- translates of the half are disjoint
  have hPdvd : ∀ x ∈ P, ∀ j : ℤ, shift j x ∈ P → w s.1 ∣ j := fun x hx j hxj => by
    by_contra hdvd
    have hj : T s j ⊆ {y | g s y < 1 / 2} :=
      (hno s j).resolve_left fun h => hdvd (hTself s j h)
    have hj' : T s (-j) ⊆ {y | g s y < 1 / 2} :=
      (hno s (-j)).resolve_left fun h => hdvd (Int.dvd_neg.1 (hTself s _ h))
    have hPd : Disjoint P (T s j) := disjoint_left.2 fun y h1 h2 => by
      have h3 : g s y < 1 / 2 := hj h2
      have h4 : 1 / 2 ≤ g s y := h1
      linarith
    have hPc : IsPreconnected P := by
      have h := hHconn s 0
      simp only [neg_zero, shift_zero] at h
      exact h
    set y := L s ((0, 0), 0)
    have hy : g s y = 1 / 2 := (hhalf s y).2 ⟨_, rfl⟩
    have hPside : P ⊆ {z | g s (shift (-j) z) < 1 / 2} := by
      refine (hsides s j P hPc hPd).resolve_left fun h => ?_
      have h1 : 1 / 2 < g s (shift (-j) y) := h hy.ge
      have h2 : g s (shift (-j) y) < 1 / 2 := hj' ((hTmem _ _ _).2 ⟨_, rfl⟩)
      linarith
    have h1 : g s (shift (-j) (shift j x)) < 1 / 2 := hPside hxj
    rw [shift_shift, neg_add_cancel, shift_zero] at h1
    have h4 : 1 / 2 ≤ g s x := hx
    linarith
  have hPw : ∀ x ∈ P, ∀ m : ℤ, shift (m * w s.1) x ∈ P := fun x hx m => by
    have hm : ∀ x, g s (shift (m * w s.1) x) = g s x := fun x => by
      induction m using Int.induction_on generalizing x with
      | zero => simp [shift_zero]
      | succ n ih => rw [add_mul, one_mul, ← shift_shift, ih, hper]
      | pred n ih => rw [sub_mul, one_mul, sub_eq_add_neg, ← shift_shift, ih, ← hper s,
          shift_shift, add_neg_cancel, shift_zero]
    show 1 / 2 ≤ g s _
    rw [hm]
    exact hx
  set W := coverMap '' P with hWdef
  obtain ⟨ρ, hρ, hρid, -⟩ := (hL s).exists_retraction (hhalf s)
  have hPcl : IsClosed P := isClosed_le continuous_const (g s).continuous
  have := contractibleSpace_cover
  have hPr : P = range ρ := Subset.antisymm (fun x hx => ⟨x, hρid x hx⟩)
    (range_subset_iff.2 hρ)
  -- the lift of a loop stays in one translate
  have hloop : ∀ γ : C(Circle, W), ∀ (θ : C(Circle, ℝ)) (m : ℤ),
      (∀ z, (γ z : SolidTorus).1 = Circle.exp (θ z) * z ^ m) →
      w s.1 ∣ m ∧ ∃ j : ℤ, ∀ u : ℝ,
        shift j (θ (Circle.exp u) + m * u, (γ (Circle.exp u) : SolidTorus).2) ∈ P := by
    intro γ θ m hθ
    set Γ : ℝ → Cover := fun u => (θ (Circle.exp u) + m * u, (γ (Circle.exp u) : SolidTorus).2)
    have hΓ : ∀ u, coverMap (Γ u) = γ (Circle.exp u) := fun u => Prod.ext (by
      show Circle.exp _ = _
      rw [hθ, Circle.exp_add, ← Circle.exp_zsmul, zsmul_eq_mul]) rfl
    have hmem : ∀ u, ∃ j : ℤ, shift j (Γ u) ∈ P := fun u => by
      obtain ⟨x, hx, hxu⟩ := (γ (Circle.exp u)).2
      obtain ⟨j, rfl⟩ := coverMap_eq_iff.1 (hxu.trans (hΓ u).symm)
      exact ⟨j, hx⟩
    choose j hj using hmem
    have hres : ∀ u i, shift i (Γ u) ∈ P ↔ w s.1 ∣ i - j u := fun u i => by
      refine ⟨fun h => hPdvd _ (hj u) _ (by rwa [shift_shift, sub_add_cancel]),
        fun ⟨n, hn⟩ => ?_⟩
      rw [show i = n * w s.1 + j u by linarith, ← shift_shift]
      exact hPw _ (hj u) n
    have hconst : IsLocallyConstant fun u => ((j u : ℤ) : ZMod (w s.1).natAbs) := by
      have : NeZero (w s.1).natAbs := ⟨Int.natAbs_ne_zero.2 (hL s).ne_zero⟩
      refine IsLocallyConstant.iff_isOpen_fiber.2 fun a => ?_
      have hcl : ∀ b : ZMod (w s.1).natAbs,
          IsClosed {u | ((j u : ℤ) : ZMod (w s.1).natAbs) = b} := fun b => by
        obtain ⟨i, rfl⟩ := ZMod.intCast_surjective b
        have hΓc : Continuous fun u => shift i (Γ u) := by fun_prop
        convert hPcl.preimage hΓc using 1
        ext u
        rw [mem_preimage, hres, mem_ofPred_eq, ZMod.intCast_eq_intCast_iff_dvd_sub,
          Int.natAbs_dvd]
      have hU : IsClosed (⋃ b ∈ ({a}ᶜ : Set (ZMod (w s.1).natAbs)),
          {u | ((j u : ℤ) : ZMod (w s.1).natAbs) = b}) :=
        (Set.toFinite _).isClosed_biUnion fun b _ => hcl b
      convert hU.isOpen_compl using 1
      ext u
      simp only [mem_compl_iff, mem_iUnion, mem_singleton_iff, mem_ofPred_eq, not_exists]
      exact ⟨fun h b hb hb' => hb (hb'.symm.trans h), fun h => by_contra fun hne => h _ hne rfl⟩
    have heq : ∀ u, w s.1 ∣ j 0 - j u := fun u => Int.natAbs_dvd.1
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (hconst.apply_eq_of_preconnectedSpace u 0))
    refine ⟨?_, j 0, fun u => (hres u _).2 (heq u)⟩
    have h1 := hj 0
    have h2 := (hres (2 * π) _).2 (heq (2 * π))
    rw [show Γ (2 * π) = shift m (Γ 0) from Prod.ext (by
      simp only [Γ, shift_apply, Circle.exp_two_pi, Circle.exp_zero]; ring) (by
      simp only [Γ, shift_apply, Circle.exp_two_pi, Circle.exp_zero]), shift_shift,
      add_comm, ← shift_shift] at h2
    exact hPdvd _ h1 _ h2
  have hop : W \ range (fun a => band s (a, 0)) = coverMap '' {x | 1 / 2 < g s x} := by
    ext p
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hxa⟩
      have hx' : 1 / 2 ≤ g s x := hx
      have hxlt : 1 / 2 < g s x := lt_of_le_of_ne hx' fun h => hxa (by
        obtain ⟨⟨u, r⟩, rfl⟩ := (hhalf s x).1 h.symm
        exact ⟨(Circle.exp u, r), ((hL s).lifts u r 0).symm⟩)
      exact ⟨x, hxlt, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, le_of_lt (show 1 / 2 < g s x from hx), rfl⟩, ?_⟩
      rintro ⟨⟨z, r⟩, hz⟩
      obtain ⟨j, u, -, rfl⟩ := (hL s).coverMap_eq_band_iff.1 hz.symm
      have hxT : shift j (L s ((u, r), 0)) ∈ T s j := (hTmem _ _ _).2 ⟨_, rfl⟩
      have h1 : 1 / 2 < g s (shift j (L s ((u, r), 0))) := hx
      rcases hno s j with h | h
      · rw [h] at hxT
        simp only [T, neg_zero, shift_zero, mem_ofPred_eq] at hxT
        linarith
      · have h2 : g s (shift j (L s ((u, r), 0))) < 1 / 2 := h hxT
        linarith
  have hcpt : IsCompact W := by
    have hwin : W = coverMap '' (P ∩ Icc 0 |(w s.1 : ℝ) * (2 * π)| ×ˢ univ) := by
      refine Subset.antisymm ?_ (image_mono inter_subset_left)
      rintro _ ⟨x, hx, rfl⟩
      have hp : (0 : ℝ) < |(w s.1 : ℝ) * (2 * π)| :=
        abs_pos.2 (mul_ne_zero (by exact_mod_cast (hL s).ne_zero) (by positivity))
      obtain ⟨n, hn⟩ : ∃ n : ℤ,
          x.1 + ((n * w s.1 : ℤ) : ℝ) * (2 * π) ∈ Icc 0 |(w s.1 : ℝ) * (2 * π)| := by
        obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico hp x.1 0
        rw [zero_add] at hn
        rcases abs_choice ((w s.1 : ℝ) * (2 * π)) with he | he
        · exact ⟨n, Ico_subset_Icc_self (by
            convert hn using 1; rw [he, zsmul_eq_mul]; push_cast; ring)⟩
        · exact ⟨-n, Ico_subset_Icc_self (by
            convert hn using 1; rw [he, zsmul_eq_mul]; push_cast; ring)⟩
      exact ⟨shift (n * w s.1) x, ⟨hPw x hx n, hn, trivial⟩, coverMap_shift _ _⟩
    rw [hwin]
    exact ((isCompact_Icc.prod isCompact_univ).inter_left hPcl).image coverMap.continuous
  have hmem : ∀ a t, band s (a, t) ∈ W ↔ 0 ≤ t := fun a t => by
    obtain ⟨u, hu⟩ := Circle.exp_surjective a.1
    have hla : coverMap (L s ((u, a.2), t)) = band s (a, t) := by rw [(hL s).lifts, hu]
    constructor
    · rintro ⟨x, hx, hxa⟩
      obtain ⟨j, rfl⟩ := coverMap_eq_iff.1 (hxa.trans hla.symm)
      by_cases hdvd : w s.1 ∣ j
      · obtain ⟨n, rfl⟩ := hdvd
        rw [mul_comm, ← (hL s).period_zsmul] at hx
        exact half_le_ramp_iff.1 (le_of_le_of_eq (show 1 / 2 ≤ g s _ from hx) (hg s _ t))
      · exfalso
        have hj : T s j ⊆ {y | g s y < 1 / 2} :=
          (hno s j).resolve_left fun h => hdvd (hTself s j h)
        have hF : Continuous fun p : (ℝ × I) × ℝ => g s (shift j (L s p)) := by fun_prop
        have hlow : g s (shift j (L s ((u, a.2), 0))) < 1 / 2 := hj ((hTmem _ _ _).2 ⟨_, rfl⟩)
        obtain ⟨⟨b, t'⟩, hb⟩ := intermediate_value_univ ((u, a.2), 0) ((u, a.2), t) hF
          ⟨hlow.le, hx⟩
        obtain ⟨b', hb'⟩ := (hhalf s _).1 hb
        have h := congrArg coverMap hb'
        rw [coverMap_shift, (hL s).lifts b.1 b.2, (hL s).lifts b'.1 b'.2] at h
        obtain rfl : t' = 0 := (Prod.mk.inj ((hL s).isOpenEmbedding_band.injective h)).2
        have h1 : g s (shift j (L s (b, 0))) < 1 / 2 := hj ((hTmem _ _ _).2 ⟨b, rfl⟩)
        have h2 : g s (shift j (L s (b, 0))) = 1 / 2 := hb
        linarith
    · intro ht
      exact ⟨_, le_of_le_of_eq (half_le_ramp_iff.2 ht) (hg s (u, a.2) t).symm, hla⟩
  -- the retraction off the translated halves
  have hPm : ∀ (j m : ℤ) x, g s (shift (-(j + m * w s.1)) x) = g s (shift (-j) x) := fun j m x => by
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [← ih, ← hper s (shift (-(j + (n + 1 : ℤ) * w s.1)) x), shift_shift]; congr 2; ring
    | pred n ih =>
      rw [← ih, ← hper s (shift (-(j + -(n : ℤ) * w s.1)) x), shift_shift]; congr 2; ring
  obtain ⟨ρn, -, hρnid, hρnT⟩ := (hL s).neg.exists_retraction
      (g := ⟨fun x => 1 - g s x, by fun_prop⟩)
    (fun x => by
      show 1 - g s x = 1 / 2 ↔ ∃ a, x = L s (a, -0)
      rw [neg_zero]
      refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (hhalf s x) <;> linarith)
  let r : ℤ → C(Cover, Cover) := fun j => ⟨fun x => shift j (ρn (shift (-j) x)), by fun_prop⟩
  have hr : ∀ j x, g s (shift (-j) x) ≤ 1 / 2 → r j x = x := fun j x hx => by
    show shift j (ρn (shift (-j) x)) = x
    rw [hρnid _ (show 1 / 2 ≤ 1 - g s (shift (-j) x) by linarith), shift_shift, add_neg_cancel,
      shift_zero]
  have hrT : ∀ j x, 1 / 2 ≤ g s (shift (-j) x) → r j x ∈ T s j := fun j x hx => by
    show g s (shift (-j) (shift j _)) = 1 / 2
    have h := hρnT (shift (-j) x) (show 1 - g s (shift (-j) x) ≤ 1 / 2 by linarith)
    rw [shift_shift, neg_add_cancel, shift_zero]
    linarith [show 1 - g s (ρn (shift (-j) x)) = 1 / 2 from h]
  have hTout : ∀ i j x, x ∈ T s j → g s (shift (-i) x) ≤ 1 / 2 := fun i j x hx => by
    have h1 : shift (-i) x ∈ T s (j - i) := by
      show g s (shift (-(j - i)) (shift (-i) x)) = 1 / 2
      rw [shift_shift, show -(j - i) + -i = -j by ring]
      exact hx
    rcases hno s (j - i) with h | h
    · rw [h] at h1
      simp only [T, neg_zero, shift_zero, mem_ofPred_eq] at h1
      exact h1.le
    · exact le_of_lt (show g s (shift (-i) x) < 1 / 2 from h h1)
  obtain ⟨R, hR, hRid⟩ : ∃ R : C(Cover, Cover), (∀ i x, g s (shift (-i) (R x)) ≤ 1 / 2) ∧
      ∀ x, (∀ i, g s (shift (-i) x) ≤ 1 / 2) → R x = x := by
    suffices key : ∀ k : ℕ, ∃ R : C(Cover, Cover),
        (∀ i : ℕ, i < k → ∀ x, g s (shift (-(i : ℤ)) (R x)) ≤ 1 / 2) ∧
          ∀ x, (∀ i, g s (shift (-i) x) ≤ 1 / 2) → R x = x by
      obtain ⟨R, hR, hRid⟩ := key (w s.1).natAbs
      refine ⟨R, fun i x => ?_, hRid⟩
      have h1 := Int.emod_nonneg i (hL s).ne_zero
      have h2 := Int.emod_lt_abs i (hL s).ne_zero
      rw [← Int.natCast_natAbs] at h2
      rw [show i = i % w s.1 + i / w s.1 * w s.1 by rw [mul_comm, Int.emod_add_mul_ediv], hPm]
      simpa only [Int.toNat_of_nonneg h1] using hR (i % w s.1).toNat (by omega) x
    intro k
    induction k with
    | zero => exact ⟨.id _, fun i hi => absurd hi i.not_lt_zero, fun x _ => rfl⟩
    | succ k ih =>
      obtain ⟨R, hR, hRid⟩ := ih
      refine ⟨(r k).comp R, fun i hi x => ?_, fun x hx => ?_⟩
      · by_cases hk : g s (shift (-(k : ℤ)) (R x)) ≤ 1 / 2
        · show g s (shift _ (r k (R x))) ≤ 1 / 2
          rw [hr _ _ hk]
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
          exacts [hR i h x, hk]
        · exact hTout _ _ _ (hrT _ _ (le_of_not_ge hk))
      · show r k (R x) = x
        rw [hRid x hx, hr _ _ (hx _)]
  have hout : ∀ x, coverMap x ∈ (W \ range fun a => band s (a, 0))ᶜ ↔
      ∀ i, g s (shift (-i) x) ≤ 1 / 2 := fun x => by
    rw [hop, mem_compl_iff]
    refine ⟨fun h i => not_lt.1 fun hlt => h ⟨_, hlt, coverMap_shift _ _⟩, ?_⟩
    rintro h ⟨y, hy, hyx⟩
    obtain ⟨i, rfl⟩ := coverMap_eq_iff.1 hyx
    have h1 := h (-i)
    rw [neg_neg] at h1
    exact not_le.2 (show 1 / 2 < g s (shift i x) from hy) h1
  refine ⟨s.1, band s, W, w s.1, hband s, ?_, ?_⟩
  · refine ⟨⟨(hL s).isOpenEmbedding_band, hcpt, ?_, hmem, ?_, fun γ hγ => ?_⟩, (hL s).ne_zero, ?_,
      fun γ => ?_, ?_⟩
    · rw [hWdef, hPr, ← range_comp]
      exact isPreconnected_range (coverMap.continuous.comp ρ.continuous)
    · rw [hop]
      exact isOpenMap_coverMap _ (isOpen_lt continuous_const (g s).continuous)
    · obtain ⟨θ, hθ⟩ := hγ
      obtain ⟨-, j, hj⟩ := hloop γ θ 0 fun z => by rw [zpow_zero, mul_one]; exact hθ z
      let δ : C(Circle, Cover) := ⟨fun z => shift j (θ z, (γ z : SolidTorus).2), by fun_prop⟩
      let Φ : C(Cover, W) := ⟨fun x => ⟨coverMap (ρ x), _, hρ x, rfl⟩, by fun_prop⟩
      convert ((id_nullhomotopic Cover).comp_left δ).comp_right Φ using 1
      ext1 z
      obtain ⟨u, rfl⟩ := Circle.exp_surjective z
      refine Subtype.ext ?_
      show (γ (Circle.exp u) : SolidTorus) =
        coverMap (ρ (shift j (θ (Circle.exp u), (γ (Circle.exp u) : SolidTorus).2)))
      have h := hj u
      rw [Int.cast_zero, zero_mul, add_zero] at h
      rw [hρid _ h, coverMap_shift]
      exact Prod.ext (hθ _) rfl
    · obtain ⟨θ, hθ⟩ := exists_of_periodic
        (f := fun u => (L s ((u, 0), 0)).1 - w s.1 * u) (by fun_prop) fun u => by
          simp only [(hL s).period, shift_apply]
          ring
      refine ⟨θ, fun z => ?_⟩
      obtain ⟨u, rfl⟩ := Circle.exp_surjective z
      rw [← (hL s).lifts, hθ, ← Circle.exp_zsmul, zsmul_eq_mul, ← Circle.exp_add]
      show Circle.exp _ = _
      congr 1
      ring
    · obtain ⟨θ, m, hθ⟩ := exists_eq_exp_mul_zpow
        (⟨fun z => (γ z : SolidTorus).1, by fun_prop⟩ : C(Circle, Circle))
      obtain ⟨⟨k, rfl⟩, -⟩ := hloop γ θ m hθ
      exact ⟨θ, k, hθ⟩
    · refine ⟨(hL s).neg.isOpenEmbedding_band, ?_, ?_, fun a t => ?_, ?_, fun γ hγ => ?_⟩
      · exact (hop ▸ isOpenMap_coverMap _
          (isOpen_lt continuous_const (g s).continuous)).isClosed_compl.isCompact
      · rw [show (W \ range fun a => band s (a, 0))ᶜ = range fun x => coverMap (R x) from
          Subset.antisymm (fun p hp => by
            obtain ⟨x, rfl⟩ := surjective_coverMap p
            exact ⟨x, congrArg coverMap (hRid x ((hout x).1 hp))⟩)
          (range_subset_iff.2 fun x => (hout _).2 fun i => hR i x)]
        exact isPreconnected_range (coverMap.continuous.comp R.continuous)
      · show band s (a, -t) ∈ (W \ range fun a => band s (a, 0))ᶜ ↔ 0 ≤ t
        simp only [mem_compl_iff, mem_sdiff, hmem, mem_range, not_and, not_not]
        refine ⟨fun h => ?_, fun ht h' => ⟨a, by rw [le_antisymm (neg_nonneg.1 h') ht, neg_zero]⟩⟩
        by_contra ht
        obtain ⟨b, hb⟩ := h (by linarith)
        linarith [congrArg Prod.snd ((hL s).isOpenEmbedding_band.injective hb)]
      · rw [show ((W \ range fun a => band s (a, 0))ᶜ \
            range fun a => (band s).comp ⟨fun x => (x.1, -x.2), by fun_prop⟩ (a, 0)) = Wᶜ from by
          ext p
          simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, neg_zero, mem_compl_iff,
            mem_sdiff,
            not_and, not_not]
          exact ⟨fun h hp => h.2 (h.1 hp), fun hp => ⟨fun h => absurd h hp, fun ⟨b, hb⟩ =>
            hp (hb ▸ (hmem b 0).2 le_rfl)⟩⟩]
        exact hcpt.isClosed.isOpen_compl
      · obtain ⟨θ, hθ⟩ := hγ
        have := contractibleSpace_cover
        let δ : C(Circle, Cover) := ⟨fun z => (θ z, (γ z : SolidTorus).2), by fun_prop⟩
        let Φ : C(Cover, ↥(W \ range fun a => band s (a, 0))ᶜ) :=
          ⟨fun x => ⟨coverMap (R x), (hout _).2 fun i => hR i x⟩, by fun_prop⟩
        have hδ : ∀ z, coverMap (δ z) = γ z := fun z => Prod.ext (hθ z).symm rfl
        convert ((id_nullhomotopic Cover).comp_left δ).comp_right Φ using 1
        ext1 z
        refine Subtype.ext ?_
        show (γ z : SolidTorus) = coverMap (R (δ z))
        rw [hRid _ ((hout _).1 (by rw [hδ]; exact (γ z).2)), hδ]
  · rintro i hi a ⟨x, hx, hxa⟩
    obtain ⟨j, u, -, rfl⟩ := (hL (i, false)).coverMap_eq_band_iff.1 hxa
    have hxT : shift j (L (i, false) ((u, a.2), 0)) ∈ T (i, false) j := (hTmem _ _ _).2 ⟨_, rfl⟩
    rcases hno (i, false) j with h | h
    · rw [h] at hxT
      obtain ⟨b, hb⟩ := (hTmem _ _ _).1 hxT
      refine hdisj i s.1 hi a (Circle.exp b.1, b.2) ?_
      rw [← hband s, ← (hL s).lifts b.1 b.2 0, ← coverMap_shift 0, ← hb, hxa]
    · have h1 : g s (shift j (L (i, false) ((u, a.2), 0))) < 1 / 2 := h hxT
      have h2 : 1 / 2 ≤ g s (shift j (L (i, false) ((u, a.2), 0))) := hx
      linarith

end Manifold3.SeifertIsotopy

end
