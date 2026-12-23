/-
The mixed Hodge–Riemann property from hard Lefschetz and a single class.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Induction.Connected
import Canon.Lemmas.QuantumGroup.Positivity.Lefschetz.Descent
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# The mixed Hodge–Riemann property spreads over the cone

* `HodgeRiemann.isMixedHR_of_point`: with hard Lefschetz relative to `C` for all tuples of classes
  of an open cone, semidefiniteness on primitive classes at one class gives the mixed Hodge–Riemann
  property relative to `C`.
-/

open Filter Topology

namespace HodgeRiemann

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- A quadratic form semidefinite on a subspace has its isotropic vectors there orthogonal to
the subspace. -/
theorem eq_zero_of_semidefinite {P : Submodule ℝ A} {B : A →ₗ[ℝ] A →ₗ[ℝ] ℝ}
    (hsymm : ∀ x y, B x y = B y x) (h : ∀ x ∈ P, 0 ≤ B x x) {x : A} (hx : x ∈ P)
    (h0 : B x x = 0) {p : A} (hp : p ∈ P) : B x p = 0 := by
  by_contra hne
  have key : ∀ t : ℝ, 0 ≤ 2 * t * B x p + t ^ 2 * B p p := fun t => by
    have h₁ := h (x + t • p) (P.add_mem hx (P.smul_mem t hp))
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hsymm p x, h0] at h₁
    linarith
  have hpp := h p hp
  have h₁ := key (-(B x p) / (B p p + 1))
  have h₂ : 2 * (-(B x p) / (B p p + 1)) * B x p + (-(B x p) / (B p p + 1)) ^ 2 * B p p =
      -(B x p) ^ 2 * (B p p + 2) / (B p p + 1) ^ 2 := by
    field_simp
    ring
  rw [h₂] at h₁
  have h₃ : 0 < (B x p) ^ 2 * (B p p + 2) / (B p p + 1) ^ 2 := by
    have := lt_of_le_of_ne (sq_nonneg (B x p)) (pow_ne_zero 2 hne).symm
    positivity
  rw [neg_mul, neg_div] at h₁
  linarith

/-- An open cone is convex. -/
theorem IsOpenCone.convex {L : LefschetzAlgebra A} {K : Set A} (hK : IsOpenCone L K) :
    Convex ℝ K := by
  intro x hx y hy a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_add] at hab
    subst hab
    simpa using hy
  rcases hb.eq_or_lt with rfl | hb
  · rw [add_zero] at hab
    subst hab
    simpa using hx
  exact hK.add_mem _ (hK.smul_mem a ha x hx) _ (hK.smul_mem b hb y hy)

/-- Modulo the kernel of a linear map, a subspace is given by a complementary part of it, and
the reduction is linear. -/
theorem exists_reduction (P : Submodule ℝ A) (f : A →ₗ[ℝ] A) :
    ∃ (U : Submodule ℝ A) (π : A →ₗ[ℝ] A), U ≤ P ∧ (∀ x ∈ P, π x ∈ U ∧ f (π x) = f x) ∧
      ∀ x ∈ U, f x = 0 → x = 0 := by
  obtain ⟨W, hW⟩ := (P ⊓ LinearMap.ker f).exists_isCompl
  refine ⟨P ⊓ W, W.projection _ hW.symm, inf_le_left, fun x hx => ?_, fun x hx h0 => ?_⟩
  · have h := Submodule.sub_projection_mem hW.symm x
    have h₁ : f (x - W.projection _ hW.symm x) = 0 := h.2
    rw [map_sub, sub_eq_zero] at h₁
    have h₂ := P.sub_mem hx h.1
    rw [sub_sub_cancel] at h₂
    exact ⟨⟨h₂, Submodule.projection_apply_mem hW.symm x⟩, h₁.symm⟩
  · have h := Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hx.1, LinearMap.mem_ker.2 h0⟩, hx.2⟩
    rwa [hW.inf_eq_bot, Submodule.mem_bot] at h

/-- The mixed Hodge–Riemann property relative to `C` follows from hard Lefschetz for all tuples
of the cone and semidefiniteness on the primitive classes of the constant tuples at one class. -/
theorem isMixedHR_of_point {L : LefschetzAlgebra A} {K : Set A} (hK : IsOpenCone L K) {m e : ℕ}
    {C : A} (hC : C ∈ L.gr m) (hme : m + e = L.dim)
    (hHL : ∀ i j : ℕ, 2 * i + j = e → ∀ l : Fin j → A, (∀ t, l t ∈ K) →
      ∀ x ∈ L.gr i, C * (∏ t, l t) * x = 0 → C * x = 0)
    {l₁ : A} (hl₁ : l₁ ∈ K)
    (hpt : ∀ i j : ℕ, 2 * i + j = e → ∀ x ∈ L.gr i, C * l₁ ^ j * l₁ * x = 0 →
      0 ≤ (-1) ^ i * L.deg (C * l₁ ^ j * x * x)) :
    IsMixedHR L K C e := by
  have := L.finite
  let b := (Module.finBasis ℝ A).equivFun
  let nA : NormedAddCommGroup A :=
    NormedAddCommGroup.induced A _ b b.injective
  let sA : NormedSpace ℝ A := NormedSpace.induced ℝ A _ b.toLinearMap
  have : FiniteDimensional ℝ A := L.finite
  have : ContinuousMul A :=
    ⟨isBoundedBilinearMap_apply.continuous.comp
      (((LinearMap.mul ℝ A).toContinuousBilinearMap.continuous.comp continuous_fst).prodMk
        continuous_snd)⟩
  have hdeg : Continuous L.deg := L.deg.continuous_of_finiteDimensional
  intro i j hij l hl x hxi
  refine ⟨hHL i j hij l hl x hxi, ?_⟩
  obtain ⟨U, π, hUle, hπ, hU⟩ := exists_reduction (L.gr i) (LinearMap.mulLeft ℝ C)
  simp only [LinearMap.mulLeft_apply] at hπ hU
  have hπc : Continuous π := π.continuous_of_finiteDimensional
  -- the space of parameters
  let Kt : Set (A × (Fin j → A)) := K ×ˢ {v | ∀ t, v t ∈ K}
  have hKt : Convex ℝ Kt :=
    hK.convex.prod fun v hv w hw a b ha hb hab t => hK.convex (hv t) (hw t) ha hb hab
  have : PreconnectedSpace Kt := Subtype.preconnectedSpace hKt.isPreconnected
  let φ : Kt → A := fun s => C * (∏ t, s.1.2 t) * s.1.1
  have hφ : Continuous φ := by fun_prop
  let P : Kt → Submodule ℝ A := fun s => U ⊓ LinearMap.ker (LinearMap.mulLeft ℝ (φ s))
  let B : Kt → A →ₗ[ℝ] A →ₗ[ℝ] ℝ := fun s => (-1 : ℝ) ^ i •
    ((LinearMap.mul ℝ A).compr₂ L.deg).comp (LinearMap.mulLeft ℝ (C * ∏ t, s.1.2 t))
  have hB : ∀ s x y, B s x y = (-1) ^ i * L.deg (C * (∏ t, s.1.2 t) * x * y) := fun _ _ _ => rfl
  have hBsymm : ∀ s x y, B s x y = B s y x := fun s x y => by rw [hB, hB, mul_right_comm]
  have hprod : ∀ s : Kt, C * ∏ t, s.1.2 t ∈ L.gr (m + j) := fun s =>
    L.mul_mem hC (L.prod_mem fun t => hK.subset (s.2.2 t))
  have hφmem : ∀ s : Kt, φ s ∈ L.gr (m + j + 1) := fun s => L.mul_mem (hprod s) (hK.subset s.2.1)
  have hkill : ∀ (s : Kt) (v : A), C * v = 0 → φ s * v = 0 := fun s v hv => by
    calc φ s * v = C * v * ((∏ t, s.1.2 t) * s.1.1) := by simp only [φ]; ring
      _ = 0 := by rw [hv, zero_mul]
  have hmem : ∀ (s : Kt), ∀ y ∈ L.gr i, φ s * y = 0 → π y ∈ P s := fun s y hy h => by
    refine ⟨(hπ y hy).1, ?_⟩
    have h₁ := hkill s (π y - y) (by rw [mul_sub, (hπ y hy).2, sub_self])
    rwa [mul_sub, h, sub_zero] at h₁
  -- hard Lefschetz two degrees below
  have hHL₂ : ∀ (s : Kt) n, i = n + 1 → ∀ z ∈ L.gr n, φ s * s.1.1 * z = 0 → C * z = 0 :=
    fun s n hn z hz h => by
      refine hHL n (j + 2) (by omega) (Fin.cons s.1.1 (Fin.cons s.1.1 s.1.2)) ?_ z hz ?_
      · exact Fin.cases s.2.1 (Fin.cases s.2.1 s.2.2)
      · rw [Fin.prod_cons, Fin.prod_cons, ← h]
        simp only [φ]
        ring
  -- the decomposition into primitive classes and multiples
  have hsplit : ∀ (s : Kt) n, i = n + 1 → ∀ y ∈ L.gr i,
      ∃ z ∈ L.gr n, φ s * s.1.1 * z = φ s * y := fun s n hn y hy => by
    let N : L.gr n →ₗ[ℝ] Module.Dual ℝ (L.gr n) :=
      ((LinearMap.mul ℝ A).compr₂ L.deg).compl₁₂
        ((LinearMap.mulLeft ℝ (φ s * s.1.1)).comp (L.gr n).subtype) (L.gr n).subtype
    let ψ : Module.Dual ℝ (L.gr n) :=
      L.deg.comp ((LinearMap.mulLeft ℝ (φ s * y)).comp (L.gr n).subtype)
    have hN : ∀ u v, N u v = L.deg (φ s * s.1.1 * (u : A) * v) := fun _ _ => rfl
    have hψ : ψ ∈ LinearMap.range N := mem_range_of_symm N
      (fun u v => by rw [hN, hN, mul_right_comm]) fun u hu => by
        have h₁ : φ s * s.1.1 * (u : A) = 0 := L.eq_zero_of_deg_mul_eq_zero
          (L.mul_mem (L.mul_mem (hφmem s) (hK.subset s.2.1)) u.2) (m := n) (by omega)
          fun v hv => LinearMap.congr_fun hu ⟨v, hv⟩
        calc L.deg (φ s * y * u) = L.deg (φ s * u * y) := by rw [mul_right_comm]
          _ = 0 := by rw [hkill s u (hHL₂ s n hn u u.2 h₁), zero_mul, map_zero]
    obtain ⟨z, hz⟩ := hψ
    refine ⟨z, z.2, sub_eq_zero.1 (L.eq_zero_of_deg_mul_eq_zero
      (n := m + j + 1 + i) (m := n) ?_ (by omega) fun v hv => ?_)⟩
    · refine sub_mem ?_ (L.mul_mem (hφmem s) hy)
      have h := L.mul_mem (L.mul_mem (hφmem s) (hK.subset s.2.1)) z.2
      rwa [show m + j + 1 + 1 + n = m + j + 1 + i by omega] at h
    · rw [sub_mul, map_sub, sub_eq_zero]
      exact LinearMap.congr_fun hz ⟨v, hv⟩
  -- semidefiniteness implies definiteness
  have hdef : ∀ s, (∀ y ∈ P s, 0 ≤ B s y y) → ∀ y ∈ P s, B s y y = 0 → y = 0 := by
    intro s hs y hy h0
    refine hU y hy.1 (hHL i j hij s.1.2 s.2.2 y (hUle hy.1) ?_)
    refine L.eq_zero_of_deg_mul_eq_zero
      (L.mul_mem (hprod s) (hUle hy.1)) (m := i) (by omega) fun w hw => ?_
    have horth : ∀ p ∈ L.gr i, φ s * p = 0 → L.deg (C * (∏ t, s.1.2 t) * y * p) = 0 :=
      fun p hp hp0 => by
        have h := eq_zero_of_semidefinite (hBsymm s) hs hy h0 (hmem s p hp hp0)
        rw [hB] at h
        have hc : C * (∏ t, s.1.2 t) * y * p = C * (∏ t, s.1.2 t) * y * π p := by
          calc C * (∏ t, s.1.2 t) * y * p = C * p * ((∏ t, s.1.2 t) * y) := by ring
            _ = C * π p * ((∏ t, s.1.2 t) * y) := by rw [(hπ p hp).2]
            _ = C * (∏ t, s.1.2 t) * y * π p := by ring
        rw [hc]
        exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (by norm_num))
    rcases Nat.eq_zero_or_pos i with hi | hi
    · exact horth w hw (L.eq_zero_of_dim_lt (L.mul_mem (hφmem s) hw) (by omega))
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
    obtain ⟨z, hz, hzw⟩ := hsplit s n rfl w hw
    have h₁ := horth (w - s.1.1 * z) (sub_mem hw
      (Nat.add_comm n 1 ▸ L.mul_mem (hK.subset s.2.1) hz))
      (by rw [mul_sub, ← mul_assoc, hzw, sub_self])
    have h₂ : C * (∏ t, s.1.2 t) * y * (s.1.1 * z) = 0 := by
      calc C * (∏ t, s.1.2 t) * y * (s.1.1 * z) = φ s * y * z := by simp only [φ]; ring
        _ = 0 := by rw [show φ s * y = 0 from hy.2, zero_mul]
    rwa [mul_sub, map_sub, h₂, map_zero, sub_zero] at h₁
  -- primitive classes vary continuously
  have hlim : ∀ s, ∀ y ∈ P s, ∀ u : ℕ → Kt, Tendsto u atTop (𝓝 s) →
      ∃ w : ℕ → A, (∀ n, w n ∈ P (u n)) ∧ Tendsto w atTop (𝓝 y) := by
    intro s y hy u hu
    rcases Nat.eq_zero_or_pos i with hi | hi
    · exact ⟨fun _ => y, fun n => ⟨hy.1, L.eq_zero_of_dim_lt
        (L.mul_mem (hφmem _) (hUle hy.1)) (by omega)⟩, tendsto_const_nhds⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
    choose z₀ hz₀ hz₀y using fun k => hsplit (u k) n rfl y (hUle hy.1)
    obtain ⟨V, ρ, hVle, hρ, hV⟩ := exists_reduction (L.gr n) (LinearMap.mulLeft ℝ C)
    simp only [LinearMap.mulLeft_apply] at hρ hV
    let z := fun k => ρ (z₀ k)
    have hz : ∀ k, z k ∈ V := fun k => (hρ _ (hz₀ k)).1
    have hzy : ∀ k, φ (u k) * (u k).1.1 * z k = φ (u k) * y := fun k => by
      rw [← hz₀y k, ← sub_eq_zero, ← mul_sub, mul_right_comm,
        hkill _ _ (by rw [mul_sub, (hρ _ (hz₀ k)).2, sub_self]), zero_mul]
    refine ⟨fun k => π (y - (u k).1.1 * z k), fun k => hmem _ _ (sub_mem (hUle hy.1)
      (Nat.add_comm n 1 ▸ L.mul_mem (hK.subset (u k).2.1) (hVle (hz k))))
        (by rw [mul_sub, ← mul_assoc, hzy, sub_self]), ?_⟩
    have hz0 : Tendsto z atTop (𝓝 0) := by
      refine tendsto_zero_of_injOn V (g := fun (t : Kt) v => φ t * t.1.1 * v) (by fun_prop)
        (fun _ _ _ => mul_smul_comm _ _ _)
        (fun v hv h => hV v hv (hHL₂ s n rfl v (hVle hv) h)) hu hz ?_
      simp only [hzy]
      have h₁ := ((hφ.tendsto s).comp hu).mul_const y
      rw [show φ s * y = 0 from hy.2] at h₁
      exact h₁
    have h₁ : Tendsto (fun k => (u k).1.1) atTop (𝓝 s.1.1) :=
      (continuous_fst.comp continuous_subtype_val).continuousAt.tendsto.comp hu
    have h₂ : π y = y := by
      have h₃ := hU _ (U.sub_mem (hπ y (hUle hy.1)).1 hy.1)
        (by rw [mul_sub, (hπ y (hUle hy.1)).2, sub_self])
      exact sub_eq_zero.1 h₃
    have h₄ : Tendsto (fun k => y - (u k).1.1 * z k) atTop (𝓝 y) := by
      simpa using tendsto_const_nhds.sub (h₁.mul hz0)
    simpa [h₂, Function.comp_def] using (hπc.tendsto y).comp h₄
  have hclosed : IsClosed {p : Kt × A | p.2 ∈ P p.1} := by
    have h : {p : Kt × A | p.2 ∈ P p.1} =
        Prod.snd ⁻¹' (U : Set A) ∩ {p | φ p.1 * p.2 = 0} := rfl
    rw [h]
    exact (U.closed_of_finiteDimensional.preimage continuous_snd).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hsemi := semidefinite_of_preconnected P (fun s y => B s y y)
    (by simp only [hB]; fun_prop)
    (fun s a y => by simp [smul_eq_mul, sq]; ring) hclosed hlim hdef
    (s₀ := ⟨(l₁, fun _ => l₁), hl₁, fun _ => hl₁⟩) (fun y hy => by
      rw [hB]
      have h : φ _ * y = 0 := hy.2
      simp only [φ, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h ⊢
      exact hpt i j hij y (hUle hy.1) h)
  intro l₀ hl₀ h0
  let s : Kt := ⟨(l₀, l), hl₀, hl⟩
  have hx : π x ∈ P s := hmem s x hxi h0
  have hq : C * (∏ t, l t) * x * x = C * (∏ t, l t) * π x * π x := by
    calc C * (∏ t, l t) * x * x = C * x * ((∏ t, l t) * x) := by ring
      _ = C * π x * ((∏ t, l t) * x) := by rw [(hπ x hxi).2]
      _ = C * x * ((∏ t, l t) * π x) := by ring
      _ = C * π x * ((∏ t, l t) * π x) := by rw [(hπ x hxi).2]
      _ = C * (∏ t, l t) * π x * π x := by ring
  have hBx : B s (π x) (π x) = (-1) ^ i * L.deg (C * (∏ t, l t) * x * x) := by rw [hB, hq]
  refine ⟨hBx ▸ hsemi s _ hx, fun h => ?_⟩
  rw [← (hπ x hxi).2, hdef s (hsemi s) _ hx (by rw [hBx, h, mul_zero]), mul_zero]

end HodgeRiemann
