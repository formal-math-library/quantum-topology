/-
Limits of conjugate representations.
-/
import Canon.Lemmas.ExtendedBloch.TupleSymbol
import Canon.Lemmas.Hyperbolic.InfinityStabiliser
import Canon.Lemmas.RefinedNotions.DeformedVolume.MoebiusLimit

/-!
# Limits of conjugate representations

If equivariant maps of the points at infinity keep the cross-ratios of parabolic fixed points in the
limit, then conjugates of their representations tend to the inclusion of the group.

## Main results

* `RefinedNotions.exists_conj_tendsto`.
-/

noncomputable section

open Filter Topology Hyperbolic Hyperbolic.CompleteStructure Kleinian.Deformation
open PreBloch (crossRatio)
open scoped MatrixGroups OnePoint

namespace RefinedNotions

/-- A group with two parabolic fixed points has infinitely many. -/
theorem infinite_setOf_isParabolicFixedPoint
    {Γ : Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)} {p q : OnePoint ℂ}
    (hp : IsParabolicFixedPoint Γ p) (hq : IsParabolicFixedPoint Γ q) (hpq : p ≠ q) :
    {r | IsParabolicFixedPoint Γ r}.Infinite := by
  obtain ⟨A, hAΓ, hA, hAp⟩ := hp
  refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ => moebiusAtInfinity (A ^ j) q)
    (.of_lt_imp_ne fun i j hij e => hpq ?_) fun j =>
      CuspidalHalfSpace.isParabolicFixedPoint_moebiusAtInfinity
        (by rw [map_pow]; exact Γ.pow_mem hAΓ j) hq
  have h1 : moebiusAtInfinity (A ^ (j - i)) q = q := by
    refine (moebiusHomeomorph (A ^ i)).injective ?_
    rw [moebiusHomeomorph_apply, moebiusHomeomorph_apply, ← moebiusAtInfinity_mul, ← pow_add,
      Nat.add_sub_cancel' hij.le]
    exact e.symm
  have h2 := Matrix.GeneralLinearGroup.IsParabolic.pow (g := A.toGL) hA (Nat.sub_ne_zero_of_lt hij)
  have h3 : A.toGL ^ (j - i) • q = q := by rw [← map_pow]; exact h1
  have h4 := h2.smul_eq_self_iff.1 h3
  rw [Matrix.GeneralLinearGroup.IsParabolic.parabolicFixedPoint_pow (g := A.toGL) hA
    (Nat.sub_ne_zero_of_lt hij)] at h4
  exact ((Matrix.GeneralLinearGroup.IsParabolic.smul_eq_self_iff (g := A.toGL) hA).1 hAp).trans
    h4.symm

/-- The coordinate in which three points are `0`, `∞` and `1` is the cross-ratio. -/
theorem moebiusAtInfinity_eq_crossRatio {g : SL(2, ℂ)} {a b c d : OnePoint ℂ}
    (ha : moebiusAtInfinity g a = ((0 : ℂ) : OnePoint ℂ)) (hb : moebiusAtInfinity g b = ∞)
    (hc : moebiusAtInfinity g c = ((1 : ℂ) : OnePoint ℂ)) (h : crossRatio a b c d ≠ 0) :
    moebiusAtInfinity g d = (crossRatio a b c d : ℂ) := by
  rw [← crossRatio_moebiusAtInfinity g, ha, hb, hc] at h ⊢
  generalize moebiusAtInfinity g d = z at h ⊢
  induction z using OnePoint.rec <;>
    simp_all [PreBloch.crossRatio, PreBloch.det, PreBloch.coord]

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- **Conjugates of the representations tend to the inclusion** if the equivariant maps of the
points at infinity keep the cross-ratios of parabolic fixed points in the limit. -/
theorem exists_conj_tendsto (hΓ : S.IsOriented) {p q : OnePoint ℂ}
    (hp : IsParabolicFixedPoint S.Γ p) (hq : IsParabolicFixedPoint S.Γ q) (hpq : p ≠ q)
    {T : Type*} {l : Filter T} {φ : T → OnePoint ℂ → OnePoint ℂ}
    (hcross : ∀ c : Fin 4 → OnePoint ℂ, Function.Injective c →
      (∀ i, IsParabolicFixedPoint S.Γ (c i)) →
        Tendsto (fun t => crossRatio (φ t (c 0)) (φ t (c 1)) (φ t (c 2)) (φ t (c 3))) l
          (𝓝 (crossRatio (c 0) (c 1) (c 2) (c 3)))) :
    letI := infinityAction hΓ
    ∃ B : T → SL(2, ℂ), ∀ (γ : S.Γ) (A : T → SL(2, ℂ)),
      (∀ t w, φ t (γ • w) = moebiusAtInfinity (A t) (φ t w)) →
        ∀ x, Tendsto (fun t => moebius (B t * A t * (B t)⁻¹) x) l (𝓝 (γ.1 x)) := by
  let _ := infinityAction hΓ
  have hinf := infinite_setOf_isParabolicFixedPoint hp hq hpq
  -- the frame of three parabolic points
  let c : Fin 4 → OnePoint ℂ := fun i => hinf.natEmbedding _ i
  have hc : Function.Injective c := fun i j e =>
    Fin.ext ((hinf.natEmbedding _).injective (Subtype.ext e))
  have hcp : ∀ i, IsParabolicFixedPoint S.Γ (c i) := fun i => (hinf.natEmbedding _ i).2
  obtain ⟨g, g0, g2, g1⟩ := exists_moebiusAtInfinity_three
    (hc.ne (show (0 : Fin 4) ≠ 2 by decide)) (hc.ne (show (0 : Fin 4) ≠ 1 by decide))
    (hc.ne (show (2 : Fin 4) ≠ 1 by decide))
  have hex : ∀ t, ∃ G : SL(2, ℂ), Function.Injective (φ t ∘ c) →
      moebiusAtInfinity G (φ t (c 0)) = ((0 : ℂ) : OnePoint ℂ) ∧
        moebiusAtInfinity G (φ t (c 2)) = ((1 : ℂ) : OnePoint ℂ) ∧
          moebiusAtInfinity G (φ t (c 1)) = ∞ := fun t => by
    by_cases h : Function.Injective (φ t ∘ c)
    · exact (exists_moebiusAtInfinity_three (h.ne (show (0 : Fin 4) ≠ 2 by decide))
        (h.ne (show (0 : Fin 4) ≠ 1 by decide))
        (h.ne (show (2 : Fin 4) ≠ 1 by decide))).imp fun _ h _ => h
    · exact ⟨1, fun h' => (h h').elim⟩
  choose G hG using hex
  have hinj : ∀ᶠ t in l, Function.Injective (φ t ∘ c) := by
    have h1 := (PreBloch.injective_iff_crossRatio c).1 hc
    filter_upwards [(hcross c hc hcp).eventually_ne h1.1, (hcross c hc hcp).eventually_ne h1.2]
      with t h2 h3
    exact (PreBloch.injective_iff_crossRatio _).2 ⟨h2, h3⟩
  -- the coordinates of the other parabolic points
  have key : ∀ r, IsParabolicFixedPoint S.Γ r → r ∉ Set.range (fun i : Fin 3 => c i.castSucc) →
      ∃ (ρ : T → ℂ) (ρ₀ : ℂ), Tendsto ρ l (𝓝 ρ₀) ∧
        moebiusAtInfinity g r = (ρ₀ : OnePoint ℂ) ∧
          ∀ᶠ t in l, moebiusAtInfinity (G t) (φ t r) = (ρ t : OnePoint ℂ) := fun r hr hrc => by
    have hv : Function.Injective ![c 0, c 1, c 2, r] := by
      have h0 : c 0 ≠ r := fun e => hrc ⟨0, e⟩
      have h1 : c 1 ≠ r := fun e => hrc ⟨1, e⟩
      have h2 : c 2 ≠ r := fun e => hrc ⟨2, e⟩
      simp only [Matrix.vecCons, Fin.cons_injective_iff]
      simp [h0, h1, h2, hc.eq_iff, Function.injective_of_subsingleton]
    have hvp : ∀ i, IsParabolicFixedPoint S.Γ (![c 0, c 1, c 2, r] i) := fun i => by
      fin_cases i
      exacts [hcp 0, hcp 1, hcp 2, hr]
    have h1 := hcross _ hv hvp
    have h0 := ((PreBloch.injective_iff_crossRatio _).1 hv).1
    simp only [Matrix.cons_val] at h0 h1
    refine ⟨_, _, h1, moebiusAtInfinity_eq_crossRatio g0 g1 g2 h0, ?_⟩
    filter_upwards [hinj, h1.eventually_ne h0] with t ht h3
    obtain ⟨G0, G2, G1⟩ := hG t ht
    exact moebiusAtInfinity_eq_crossRatio G0 G1 G2 h3
  refine ⟨fun t => g⁻¹ * G t, fun γ A hA x => ?_⟩
  -- three parabolic points that have coordinates together with their images
  set F := Set.range fun i : Fin 3 => c i.castSucc
  have hF : (F ∪ (γ • ·) ⁻¹' F).Finite := (Set.finite_range _).union
    ((Set.finite_range _).preimage (MulAction.injective γ).injOn)
  let e := (hinf.sdiff hF).natEmbedding
  have hr : ∀ i, IsParabolicFixedPoint S.Γ (e i).1 ∧ (e i).1 ∉ F ∧ γ • (e i).1 ∉ F := fun i =>
    ⟨(e i).2.1, fun h => (e i).2.2 (Or.inl h), fun h => (e i).2.2 (Or.inr h)⟩
  have hγ : ∀ i, IsParabolicFixedPoint S.Γ (γ • (e i).1) := fun i =>
    CuspidalHalfSpace.isParabolicFixedPoint_moebiusAtInfinity (moebius_lift_mem hΓ γ) (hr i).1
  choose z z₀ hz hgz hGz using fun i => key _ (hr i).1 (hr i).2.1
  choose u u₀ hu hgu hGu using fun i => key _ (hγ i) (hr i).2.2
  have hlim := tendsto_moebius_of_three (l := l) (P := fun t => G t * A t * (G t)⁻¹)
    (G := g * (lift hΓ).toFun γ * g⁻¹) (z := fun i => z i) (u := fun i => u i)
    (z₀ := fun i : Fin 3 => z₀ i) (u₀ := fun i => u₀ i)
    (fun i => by
      filter_upwards [hGz i, hGu i] with t h1 h2
      rw [← h1, ← h2, hA, moebiusAtInfinity_mul, moebiusAtInfinity_mul,
        moebiusAtInfinity_inv_apply])
    (fun i => by
      rw [← hgz, ← hgu, moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply]
      rfl)
    (fun i => hz i) (fun i => hu i)
    (fun i j h => Fin.ext (e.injective (Subtype.ext ((moebiusHomeomorph g).injective
      ((hgz i).trans ((congrArg _ h).trans (hgz j).symm))))))
    (moebius g x)
  have h1 := ((moebius g⁻¹).continuous.tendsto _).comp hlim
  have hconj : ∀ B : SL(2, ℂ), moebius g⁻¹ (moebius B (moebius g x)) = moebius (g⁻¹ * B * g) x :=
    fun B => by rw [map_mul, map_mul]; rfl
  simp only [Function.comp_def, hconj] at h1
  rw [show g⁻¹ * (g * (lift hΓ).toFun γ * g⁻¹) * g = (lift hΓ).toFun γ by group,
    moebius_lift] at h1
  refine h1.congr fun t => ?_
  rw [show g⁻¹ * G t * A t * (g⁻¹ * G t)⁻¹ = g⁻¹ * (G t * A t * (G t)⁻¹) * g by group]

end RefinedNotions
