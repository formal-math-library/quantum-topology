/-
The choice of caps at the two saddles of a sporadic slab.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.Arithmetic
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.PushDegree
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.RunClass
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.RunGauge

/-!
# The choice of corners

In a gauge of the path classes the feet `L` of the low saddle and `H` of the high one conjugate
runs of full cycles, one of which a map to the circle sees with degree `±1`. So `L`, a run and `H`
make a run, whose turn is read from lifts of the pushes: it is as long as the turns of the pushed
side and shorter than a cycle. Moved `u` and `v` arcs along, one or none except in the last
configuration, the two feet then compose by themselves to a run of different arcs.

## Main results

* `Manifold3.SeifertIsotopy.IsPushed.exists_cornerChoice`
-/

open Set Function Filter Topology Port Bruschlinsky
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

/-- Even positions are reached by whole steps of an even shift, if the multiples of `k₀` are the
steps that keep the position modulo `2 k₀`. -/
private theorem exists_steps {n k₀ sh z : ℤ} (hn : n = 2 * k₀) (hk₀ : 0 < k₀) (hsh : Even sh)
    (horder : ∀ i : ℤ, n ∣ i * sh ↔ k₀ ∣ i) (hz : Even z) :
    ∃ (i : ℕ) (x : ℤ), n ∣ z - i * sh ∧ n ∣ 2 - x * sh := by
  obtain ⟨r, rfl⟩ := hsh
  obtain ⟨w, rfl⟩ := hz
  subst hn
  obtain ⟨a₁, ha₁⟩ : (Int.gcd r k₀ : ℤ) ∣ r := Int.gcd_dvd_left ..
  obtain ⟨a₂, ha₂⟩ : (Int.gcd r k₀ : ℤ) ∣ k₀ := Int.gcd_dvd_right ..
  obtain ⟨z, hz⟩ := (horder a₂).1 ⟨a₁, by linear_combination 2 * a₂ * ha₁ - 2 * a₁ * ha₂⟩
  have ha₂0 : a₂ ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at ha₂
    omega
  have hg1 : (Int.gcd r k₀ : ℤ) * z = 1 :=
    mul_left_cancel₀ ha₂0 (by linear_combination -hz - z * ha₂)
  have hcop : IsCoprime r k₀ := Int.isCoprime_iff_gcd_eq_one.2 (by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hg1 with h1 | h1 <;> omega)
  obtain ⟨x, y, hxy⟩ := hcop
  obtain ⟨i, hi⟩ : ∃ i : ℕ, w * x % k₀ = i :=
    ⟨(w * x % k₀).toNat, (Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))).symm⟩
  have hx : 2 * k₀ ∣ 2 - x * (r + r) := ⟨y, by linear_combination -2 * hxy⟩
  refine ⟨i, x, ?_, hx⟩
  have h1 := dvd_add (hx.mul_left w)
    ((horder (w * x - i)).2 (hi ▸ Int.dvd_self_sub_of_emod_eq rfl))
  rwa [show w * (2 - x * (r + r)) + (w * x - i) * (r + r) = w + w - i * (r + r) by ring] at h1

/-- A foot moved along the cycles conjugates the runs where it is. -/
private theorem conj_slid {G : Type*} [Group G] {A : ℤ → G} {sh n k' k : ℤ} {L : G}
    (hA : ∀ l, A (l + n) = A l) (hk' : n ∣ k' * sh)
    (hL : L * arcRun A sh (k + 1) k' * L⁻¹ = arcRun A sh k k') (u : ℤ) :
    ((arcRun A sh k u)⁻¹ * L * arcRun A sh (k + 1) u) * arcRun A sh (k + u * sh + 1) k' *
        ((arcRun A sh k u)⁻¹ * L * arcRun A sh (k + 1) u)⁻¹ = arcRun A sh (k + u * sh) k' := by
  have h1 := arcRun_mul_cycle hA hk' (l := k + 1) (l' := k + u * sh + 1) (i := u) ⟨0, by ring⟩
  have h2 := arcRun_mul_cycle hA hk' (l := k) (l' := k + u * sh) (i := u) ⟨0, by ring⟩
  simp only [mul_inv_rev, inv_inv, mul_assoc]
  rw [← mul_assoc (arcRun A sh (k + 1) u) (arcRun A sh (k + u * sh + 1) k'), h1]
  simp only [mul_assoc, mul_inv_cancel_left]
  rw [inv_mul_eq_iff_eq_mul, h2, ← hL]
  simp only [mul_assoc]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
  {h : M → ℝ} {γ : ℝ → M} {Θ : ℝ → M → M} {a : ℝ × ℝ → M} {U U' : Set M}
  {Φ Φ' : C(SolidTorus, M)} {ψ ψ' : C(ℝ × ℝ, Cover)} {δ δ' : ℝ} {t₀ t₀' τ e e' : ℤ}
  {c d T : ℝ} {η : I} {b : ℤ → C(I, Cover)} {α q q' m : ℕ}

/-- **The turn of two feet**: if `L`, a run and `H` make a run of `i + D` arcs, then `D` arcs
turn zero times. -/
private theorem IsPushed.turn_eq_zero {n : ℕ} {sh : ℤ}
    (hp' : IsPushed h γ Θ c d T Φ' b sh t₀' η) {S : Type} [TopologicalSpace S] {j : C(S, M)}
    {P : Finset S} {cc : ZMod n → C(I, S)} (hs : IsGraphSide j P cc U' Φ' b sh q' t₀')
    (hS' : IsStripSide a U' Φ' ψ' δ' q' t₀') (B : IsBandMap γ α a)
    (hS : IsStripSide a U Φ ψ δ q t₀) (hUU : Disjoint U U') (hcompl : U ∪ U' = (a '' strip)ᶜ)
    (hq : q ≠ 0) {G : Type*} [Group G]
    (V : ∀ {x y : LevelOff h γ T}, Path.Homotopic.Quotient x y → G)
    (hmul : ∀ {x y z : LevelOff h γ T} (p : Path.Homotopic.Quotient x y)
      (p' : Path.Homotopic.Quotient y z), V (p.trans p') = V p * V p')
    (hinj : ∀ {x y : LevelOff h γ T} (p p' : Path.Homotopic.Quotient x y), V p = V p' → p = p')
    (hoff : ∀ x ∈ openSolidTorus, Φ' x ∉ range γ)
    {k l : ℤ} {L : Path (hp'.base k) (hp'.base (k + 1))} {ZL : C(I, Cover)}
    (hZL : (∀ s, ZL s ∈ pushDomain h Φ' c d η) ∧ ZL 0 = b k 0 ∧ ZL 1 = b (k + 1) 0 ∧
      ∀ s, ((L s : {y : M // h y = T}) : M) = pushProj h Θ T Φ' η (ZL s))
    {H : Path (hp'.base l) (hp'.base (l + 1))} {ZH : C(I, Cover)}
    (hZH : (∀ s, ZH s ∈ pushDomain h Φ' c d η) ∧ ZH 0 = b l 0 ∧ ZH 1 = b (l + 1) 0 ∧
      ∀ s, ((H s : {y : M // h y = T}) : M) = pushProj h Θ T Φ' η (ZH s))
    {i : ℕ} {D a₀ j₁ : ℤ} (hi : l - (k + 1 + i * sh) = n * a₀) (hD : D * sh - 2 = n * j₁)
    (hrun : V (Path.Homotopic.Quotient.mk L) *
      arcRun (fun x => V (Path.Homotopic.Quotient.mk (hp'.arc x))) sh (k + 1) i *
        V (Path.Homotopic.Quotient.mk H) =
      arcRun (fun x => V (Path.Homotopic.Quotient.mk (hp'.arc x))) sh k (i + D)) :
    D * t₀' + (q' : ℤ) * j₁ = 0 := by
  set p := ((i : ℤ) + D).natAbs
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = i + D + p :=
    ⟨((i : ℤ) + D + p).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hshift : ∀ {x y z : ℤ}, y = x + z * n → b y 0 = shift (z * q') (b x 0) := fun hxy => by
    rw [hxy]
    exact hs.period_mul _ _ 0
  obtain ⟨Z₁, hZ₁, hZ₁0, hZ₁1, hZ₁p⟩ := hp'.exists_runLift (k + 1) i
  obtain ⟨Z₂, hZ₂, hZ₂0, hZ₂1, hZ₂p⟩ := hp'.exists_runLift (l + 1) p
  obtain ⟨Z₃, hZ₃, hZ₃0, hZ₃1, hZ₃p⟩ := hp'.exists_runLift k N
  have e₁ : k + 1 + (i : ℤ) * sh = l + -a₀ * n := by linear_combination -hi
  have e₃ : k + (N : ℤ) * sh = l + 1 + p * sh + (j₁ - a₀) * n := by
    rw [hN]
    linear_combination hD - hi
  have c₁ := hp'.base_eq_of_shift hoff (hshift e₁)
  have c₃ := hp'.base_eq_of_shift hoff (hshift e₃)
  let Y₁ := L.trans ((hp'.run (k + 1) i).cast rfl c₁)
  let Y₂ := Y₁.trans H
  let Y₃ := Y₂.trans (hp'.run (l + 1) p)
  obtain ⟨W₁, hW₁, hW₁0, hW₁1, hW₁p⟩ := exists_lift_trans ZL Z₁ (z := 0) hZL.1 hZ₁
    (by rw [shift_zero, hZL.2.2.1, hZ₁0]) L ((hp'.run (k + 1) i).cast rfl c₁)
    hZL.2.2.2 hZ₁p
  obtain ⟨W₂, hW₂, hW₂0, hW₂1, hW₂p⟩ := exists_lift_trans W₁ ZH
    (z := i * t₀' + -a₀ * q') hW₁ hZH.1
    (by rw [hW₁1, shift_zero, hZ₁1, hshift e₁, shift_shift, hZH.2.1]) Y₁ H hW₁p hZH.2.2.2
  obtain ⟨W₃, hW₃, hW₃0, hW₃1, hW₃p⟩ := exists_lift_trans W₂ Z₂
    (z := i * t₀' + -a₀ * q') hW₂ hZ₂ (by rw [hW₂1, hZH.2.2.1, hZ₂0]) Y₂
    (hp'.run (l + 1) p) hW₂p hZ₂p
  have hA := fun x => hp'.gauge_arc_add V hs x
  have hval : ∀ (x : ℤ) (N : ℕ) {y z : LevelOff h γ T} (e₁ : y = hp'.base x)
      (e₂ : z = hp'.base (x + N * sh)),
      V (Path.Homotopic.Quotient.mk ((hp'.run x N).cast e₁ e₂)) =
        arcRun (fun x => V (Path.Homotopic.Quotient.mk (hp'.arc x))) sh x N := fun x N _ _ e₁ e₂ =>
    (gauge_eq_of_apply_eq V (hp'.run x N) ((hp'.run x N).cast e₁ e₂) fun s => rfl).trans
      (hp'.gauge_run V hmul x N)
  have hhom : Y₃.Homotopic ((hp'.run k N).cast rfl c₃) := by
    refine Path.Homotopic.Quotient.eq.1 (hinj _ _ ?_)
    simp only [Y₃, Y₂, Y₁, Path.Homotopic.Quotient.mk_trans, hmul]
    rw [hval, hval, hp'.gauge_run V hmul, hrun, hN, arcRun_add _ (i + D)]
    rw [arcRun_congr hA (l := k + (i + D) * sh) (l' := l + 1)
      ⟨a₀ - j₁, by linear_combination hi - hD⟩]
  have hturn := hS'.eq_of_homotopic_push B hS hUU hcompl hp'.continuous hp'.flow hp'.level hp'.pos
    (by exact_mod_cast hq) (x := b k 0) (x' := b (l + 1 + p * sh) 0)
    (u₁ := 0) (z₁ := i * t₀' + -a₀ * q' + p * t₀') (u₂ := 0)
    (z₂ := N * t₀' + (j₁ - a₀) * q') W₃ Z₃ hW₃ hZ₃
    (by rw [hW₃0, hW₂0, hW₁0, hZL.2.1, shift_zero]) (by rw [hW₃1, hZ₂1, shift_shift])
    (by rw [hZ₃0, shift_zero]) (by rw [hZ₃1, hshift e₃, shift_shift]) Y₃ _ hW₃p hZ₃p hhom
  rw [sub_zero, sub_zero, hN] at hturn
  linear_combination -hturn

/-- **The corners meet for some choice of caps.** The band is pushed into `U'`, the discs are in
`U`; `V` is a gauge at `x₀`. Unless every cycle is one arc, the feet `L` at `k` and `H` at `l`,
moved by `u` and `v` arcs, compose to a run of `D` different arcs. -/
theorem IsPushed.exists_cornerChoice
    (hp' : IsPushed h γ Θ c d T Φ' b (τ + (2 * m : ℕ) * e') t₀' η)
    {S : Type} [TopologicalSpace S] {j : C(S, M)} {P : Finset S}
    {cc : ZMod (α * (2 * m)) → C(I, S)}
    (hs : IsGraphSide j P cc U' Φ' b (τ + (2 * m : ℕ) * e') q' t₀')
    (hS' : IsStripSide a U' Φ' ψ' δ' q' t₀') (B : IsBandMap γ α a)
    (hS : IsStripSide a U Φ ψ δ q t₀) (hUU : Disjoint U U') (hcompl : U ∪ U' = (a '' strip)ᶜ)
    (hcfg : (α = 4 ∧ q = 2 ∧ m = 1 ∧ (q' = 3 ∨ q' = 4)) ∨
      (α = 3 ∧ q = 2 ∧ m = 2 ∧ (q' = 3 ∨ q' = 5)) ∨ (α = 3 ∧ q = 3 ∧ m = 1 ∧ (q' = 2 ∨ q' = 3)))
    (hτ : Even τ) (hee : IsCoprime (e - e') α) (hqt : IsCoprime (q' : ℤ) t₀')
    (hdvd : ∀ i : ℤ, ((α * (2 * m) : ℕ) : ℤ) ∣ i * (τ + (2 * m : ℕ) * e) ↔ (q : ℤ) ∣ i)
    (hwind : ∀ i jc : ℤ, i ≠ 0 → i * (τ + (2 * m : ℕ) * e') = (α * (2 * m) : ℕ) * jc →
      (q' : ℤ) * jc + t₀' * i ≠ 0)
    {x₀ : LevelOff h γ T} (hfree : IsFreeGroup (FundamentalGroup (LevelOff h γ T) x₀))
    (V : ∀ {x y : LevelOff h γ T}, Path.Homotopic.Quotient x y →
      FundamentalGroup (LevelOff h γ T) x₀)
    (hmul : ∀ {x y z : LevelOff h γ T} (p : Path.Homotopic.Quotient x y)
      (p' : Path.Homotopic.Quotient y z), V (p.trans p') = V p * V p')
    (hinj : ∀ {x y : LevelOff h γ T} (p p' : Path.Homotopic.Quotient x y), V p = V p' → p = p')
    (hdeg : ∀ (u : C(LevelOff h γ T, Circle)) {x : LevelOff h γ T} (p : Path x x),
      loopDegree x₀ u (V (Path.Homotopic.Quotient.mk p)) =
        (loopDegree x u (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))⁻¹)
    {k l : ℤ} (hkl : Even (l - (k + 1))) (f : C(LevelOff h γ T, Circle))
    (hf : ∀ k' : ℕ, 0 < k' →
      (∀ i : ℕ, i < k' → ((α * (2 * m) : ℕ) : ℤ) ∣ i * (τ + (2 * m : ℕ) * e') → i = 0) →
      ∀ jc : ℤ, (k' : ℤ) * (τ + (2 * m : ℕ) * e') = (α * (2 * m) : ℕ) * jc →
      ∀ el : hp'.base k = hp'.base (k + k' * (τ + (2 * m : ℕ) * e')),
        IsUnit (Multiplicative.toAdd (loopDegree (hp'.base k) f (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((hp'.run k k').cast rfl el))))))
    (L : Path (hp'.base k) (hp'.base (k + 1))) (ZL : C(I, Cover))
    (hZL : (∀ s, ZL s ∈ pushDomain h Φ' c d η) ∧ ZL 0 = b k 0 ∧ ZL 1 = b (k + 1) 0 ∧
      ∀ s, ((L s : {y : M // h y = T}) : M) = pushProj h Θ T Φ' η (ZL s))
    (hL : ∀ (k' : ℕ) (jc : ℤ), (k' : ℤ) * (τ + (2 * m : ℕ) * e') = (α * (2 * m) : ℕ) * jc →
      (q' : ℤ) * jc + t₀' * k' ≠ 0 →
      ∀ (el : hp'.base k = hp'.base (k + k' * (τ + (2 * m : ℕ) * e')))
        (el' : hp'.base (k + 1) = hp'.base (k + 1 + k' * (τ + (2 * m : ℕ) * e'))),
        ((L.trans ((hp'.run (k + 1) k').cast rfl el')).trans L.symm).Homotopic
          ((hp'.run k k').cast rfl el))
    (H : Path (hp'.base l) (hp'.base (l + 1))) (ZH : C(I, Cover))
    (hZH : (∀ s, ZH s ∈ pushDomain h Φ' c d η) ∧ ZH 0 = b l 0 ∧ ZH 1 = b (l + 1) 0 ∧
      ∀ s, ((H s : {y : M // h y = T}) : M) = pushProj h Θ T Φ' η (ZH s))
    (hH : ∀ (k' : ℕ) (jc : ℤ), (k' : ℤ) * (τ + (2 * m : ℕ) * e') = (α * (2 * m) : ℕ) * jc →
      (q' : ℤ) * jc + t₀' * k' ≠ 0 →
      ∀ (el : hp'.base l = hp'.base (l + k' * (τ + (2 * m : ℕ) * e')))
        (el' : hp'.base (l + 1) = hp'.base (l + 1 + k' * (τ + (2 * m : ℕ) * e'))),
        ((H.trans ((hp'.run (l + 1) k').cast rfl el')).trans H.symm).Homotopic
          ((hp'.run l k').cast rfl el)) :
    let n : ℤ := ((α * (2 * m) : ℕ) : ℤ)
    let sh := τ + (2 * m : ℕ) * e'
    let R := arcRun (fun i => V (Path.Homotopic.Quotient.mk (hp'.arc i))) sh
    (α = 3 ∧ q = 3 ∧ m = 1 ∧ n ∣ sh) ∨
      ∃ D u v : ℤ, D.natAbs = q' ∧ q' < α * m ∧ Even sh ∧ n ∣ 2 - D * sh ∧
        (∀ x : ℕ, 0 < x → x < D.natAbs → ¬n ∣ x * sh) ∧
        ((u = 0 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
          (α = 3 ∧ m = 2 ∧ q' = 5 ∧ ((u = -1 ∧ v = 1) ∨ (u = 1 ∧ v = -1)))) ∧
        ((n ∣ l + v * sh - (k + 1 + u * sh) ∧
          ((R k u)⁻¹ * V (Path.Homotopic.Quotient.mk L) * R (k + 1) u) *
            ((R l v)⁻¹ * V (Path.Homotopic.Quotient.mk H) * R (l + 1) v) = R (k + u * sh) D) ∨
        (n ∣ k + u * sh - (l + 1 + v * sh) ∧
          ((R l v)⁻¹ * V (Path.Homotopic.Quotient.mk H) * R (l + 1) v) *
            ((R k u)⁻¹ * V (Path.Homotopic.Quotient.mk L) * R (k + 1) u) =
              R (l + v * sh) D)) := by
  intro n sh R
  set A : ℤ → FundamentalGroup (LevelOff h γ T) x₀ :=
    fun i => V (Path.Homotopic.Quotient.mk (hp'.arc i))
  rcases sporadic_shift (by tauto) hτ hee hdvd with hone | ⟨horder, heven⟩
  · exact Or.inl hone
  refine Or.inr ?_
  have hα : 0 < α * m := by
    rcases hcfg with ⟨rfl, -, rfl, -⟩ | ⟨rfl, -, rfl, -⟩ | ⟨rfl, -, rfl, -⟩ <;> norm_num
  have hn : n = 2 * ((α * m : ℕ) : ℤ) := by
    simp only [n]
    push_cast
    ring
  have hA : ∀ i, A (i + n) = A i := fun i => hp'.gauge_arc_add V hs i
  set k₀ : ℤ := ((α * m : ℕ) : ℤ) with hk₀
  obtain ⟨jc, hjc⟩ : n ∣ k₀ * sh := (horder k₀).2 dvd_rfl
  have hoff : ∀ x ∈ openSolidTorus, Φ' x ∉ range γ := fun x hx ⟨s, hsx⟩ => by
    refine hcompl.subset (Or.inr (hS'.image_eq.subset (mem_image_of_mem Φ' hx)))
      ⟨(-1, s / α), by simp [strip], ?_⟩
    rw [B.left_edge, mul_div_cancel₀ _ (by exact_mod_cast (by have := B.two_le; omega : α ≠ 0)),
      hsx]
  -- beginnings whole periods apart
  have hbase : ∀ {x y z : ℤ}, y = x + z * n → hp'.base x = hp'.base y := fun {x y z} hxy =>
    hp'.base_eq_of_shift hoff (show b y 0 = shift (z * q') (b x 0) by
      rw [hxy]
      exact hs.period_mul _ _ 0)
  -- the conjugations in the gauge
  have hsymm : ∀ {x y : LevelOff h γ T} (p : Path.Homotopic.Quotient x y), V p.symm = (V p)⁻¹ :=
    fun {x y} p => by
      refine eq_inv_of_mul_eq_one_left ?_
      have h1 := hmul (Path.Homotopic.Quotient.refl y) (Path.Homotopic.Quotient.refl y)
      rw [Path.Homotopic.Quotient.refl_trans] at h1
      rw [← hmul, Path.Homotopic.Quotient.symm_trans]
      exact mul_eq_left.1 h1.symm
  have hval : ∀ (x : ℤ) (N : ℕ) {y z : LevelOff h γ T} (e₁ : y = hp'.base x)
      (e₂ : z = hp'.base (x + N * sh)),
      V (Path.Homotopic.Quotient.mk ((hp'.run x N).cast e₁ e₂)) = R x N := fun x N _ _ e₁ e₂ =>
    (gauge_eq_of_apply_eq V (hp'.run x N) ((hp'.run x N).cast e₁ e₂) fun s => rfl).trans
      (hp'.gauge_run V hmul x N)
  have hconj : ∀ {x : ℤ} (G : Path (hp'.base x) (hp'.base (x + 1))),
      (∀ (k' : ℕ) (jc : ℤ), (k' : ℤ) * sh = n * jc → (q' : ℤ) * jc + t₀' * k' ≠ 0 →
        ∀ (el : hp'.base x = hp'.base (x + k' * sh))
          (el' : hp'.base (x + 1) = hp'.base (x + 1 + k' * sh)),
          ((G.trans ((hp'.run (x + 1) k').cast rfl el')).trans G.symm).Homotopic
            ((hp'.run x k').cast rfl el)) →
      V (Path.Homotopic.Quotient.mk G) * R (x + 1) k₀ * (V (Path.Homotopic.Quotient.mk G))⁻¹ =
        R x k₀ := fun {x} G hG => by
    have h1 := congrArg V (Path.Homotopic.Quotient.eq.2 (hG (α * m) jc hjc
      (hwind _ _ (by omega) hjc) (hbase (z := jc) (by rw [mul_comm jc, ← hjc]))
      (hbase (z := jc) (by rw [mul_comm jc, ← hjc]))))
    rwa [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, hmul, hmul, hsymm, hval, hval] at h1
  have hLR := hconj L hL
  have hHR := hconj H hH
  have hunit : IsUnit ((loopDegree x₀ f) (R k k₀)).toAdd := by
    have el : hp'.base k = hp'.base (k + ((α * m : ℕ) : ℤ) * sh) :=
      hbase (z := jc) (by rw [mul_comm jc, ← hjc])
    have h1 := hdeg f ((hp'.run k (α * m)).cast rfl el)
    rw [hval] at h1
    have h2 := hf (α * m) hα (fun i hi hdi => Nat.eq_zero_of_dvd_of_lt
      (Int.natCast_dvd_natCast.1 ((horder i).1 hdi)) hi) jc hjc el
    simp only [R, hk₀] at *
    rw [h1, toAdd_inv]
    exact h2.neg
  -- the feet and a run between make a run
  obtain ⟨i, x, hi, hx⟩ := exists_steps hn (by omega) heven horder hkl
  replace hi : n ∣ l - (k + 1 + i * sh) := by
    rwa [show l - (k + 1 + i * sh) = l - (k + 1) - i * sh by ring]
  have hj : n ∣ l + 1 - (k + (i + x) * sh) := by
    have := dvd_add hi hx
    rwa [show l - (k + 1 + i * sh) + (2 - x * sh) = l + 1 - (k + (i + x) * sh) by ring] at this
  obtain ⟨D, ⟨j₁, hj₁⟩, hrun⟩ := exists_feet_eq_run (A := A) hA ⟨jc, hjc⟩ (loopDegree x₀ f)
    hLR hHR hi hj hunit
  obtain ⟨a₀, ha₀⟩ := hi
  have hturn := hp'.turn_eq_zero hs hS' B hS hUU hcompl
    (by rcases hcfg with h | h | h <;> omega) V hmul hinj hoff hZL hZH ha₀ hj₁ hrun
  obtain ⟨hDq, hq'lt, hcases⟩ := sporadic_turn hcfg heven hqt (D := D) (j := j₁)
    (by linear_combination hj₁) hturn
  have hk' : (k₀ = 3 ∧ (D = 2 ∨ D = -2)) ∨ (k₀ = 4 ∧ (D = 3 ∨ D = -3)) ∨
      (k₀ = 6 ∧ (D = 5 ∨ D = -5)) := by
    rcases hcases with ⟨rfl, -, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl, -⟩
    · exact Or.inl ⟨by norm_num [hk₀], by omega⟩
    · exact Or.inr (Or.inl ⟨by norm_num [hk₀], by omega⟩)
    · exact Or.inr (Or.inr ⟨by norm_num [hk₀], by omega⟩)
  have hlast : k₀ = 6 → α = 3 ∧ m = 2 ∧ q' = 5 := fun h6 => by
    rcases hcases with ⟨hα', -, hm', -⟩ | ⟨hα', -, hm', -⟩ | ⟨hα', -, hm', hq', -⟩
    · rw [hk₀, hα', hm'] at h6
      norm_num at h6
    · rw [hk₀, hα', hm'] at h6
      norm_num at h6
    · exact ⟨hα', hm', hq'⟩
  obtain ⟨u, v, huv, hmeet⟩ := sporadic_choice i hk'
  refine ⟨D, u, v, hDq, hq'lt, heven, ⟨-j₁, by linear_combination -hj₁⟩, fun x hx hxD hdx => ?_,
    ?_, ?_⟩
  · have := Nat.le_of_dvd hx (Int.natCast_dvd_natCast.1 ((horder x).1 hdx))
    omega
  · rcases huv with h | h | h | ⟨h6, h⟩ | ⟨h6, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨(hlast h6).1, (hlast h6).2.1, (hlast h6).2.2, Or.inl h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨(hlast h6).1, (hlast h6).2.1, (hlast h6).2.2, Or.inr h⟩))
  -- the feet moved along
  have hLu := conj_slid hA ⟨jc, hjc⟩ hLR u
  have hi₂ : n ∣ l + v * sh - (k + u * sh + 1 + (i + v - u) * sh) := ⟨a₀, by linear_combination ha₀⟩
  have hslid := slid_feet_eq_run (A := A) hA ⟨a₀, ha₀⟩ hrun ⟨j₁, hj₁⟩ u v
  rw [show k + 1 + u * sh = k + u * sh + 1 by ring] at hslid ⊢
  obtain ⟨hleft, hright⟩ := feet_eq_run_of_dvd (A := A) hA ⟨jc, hjc⟩ hLu hslid hi₂
  rcases hmeet with hd | hd
  · refine Or.inl ⟨?_, hleft hd⟩
    have := dvd_add hi₂ ((horder _).2 hd)
    rwa [show l + v * sh - (k + u * sh + 1 + (i + v - u) * sh) + (i + v - u) * sh =
      l + v * sh - (k + u * sh + 1) by ring] at this
  · refine Or.inr ⟨?_, hright hd⟩
    have := dvd_sub (dvd_sub (⟨j₁, hj₁⟩ : n ∣ D * sh - 2) hi₂) ((horder _).2 hd)
    rwa [show D * sh - 2 - (l + v * sh - (k + u * sh + 1 + (i + v - u) * sh)) -
      (i + v - u + D) * sh = k + u * sh - (l + 1 + v * sh) by ring] at this

end Manifold3.SeifertIsotopy

end
