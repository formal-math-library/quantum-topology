import Canon.Lemmas.Subfactor.JonesTowerOnSpace
import Canon.Lemmas.Subfactor.TowerOfTracialData
import Canon.Lemmas.Subfactor.JonesTowerConjugate
import Canon.Lemmas.VonNeumann.TracialGNSImage

/-!
# The Jones tower on the Hilbert space of its trace

An inclusion `N ≤ M` of factors of type II₁ of finite index on a Hilbert space `H` has a Jones
tower on `H` (`Subfactor.exists_isJonesTower_toStarSubalgebra_of_jonesIndex_ne_top`). Its
functional is a trace of every level, but it need not be normal on the von Neumann algebra that
the levels generate on `H`. Here the tower is moved to the Hilbert space of its trace:

* `Subfactor.IsAlgebraicJonesTower.tracialData`: the union of the levels of a tower of von
  Neumann algebras, with the functional of the tower, as tracial data;
* `Subfactor.exists_isJonesTower_cyclic_of_jonesIndex_ne_top`: `N ≤ M` has a Jones tower whose
  levels are von Neumann algebras on a Hilbert space `K` with a vector `Ω` that is cyclic for
  the levels and whose vector functional is the trace of the tower.

The levels on `K` are the images of the levels on `H` in the representation of the trace; they
are von Neumann algebras by `TracialData.exists_rep_eq_of_mem_subAlg`.
-/

open scoped InnerProductSpace ComplexOrder ComplexConjugate

universe u

namespace Subfactor

open VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The tracial data of a tower of von Neumann algebras on `H` whose functional is a trace of
every level: the union of the levels, with the functional of the tower. -/
noncomputable def IsAlgebraicJonesTower.tracialData {L : ℕ → VonNeumannAlgebra H}
    {e : ℕ → H →L[ℂ] H} {tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ}
    (h : IsAlgebraicJonesTower (fun k => (L k).toStarSubalgebra) e tr)
    (htr : ∀ k, (L k).IsTrace (fun x => tr x)) : TracialData H where
  alg := ⨆ k, (L k).toStarSubalgebra
  tr :=
    { toFun := fun a => tr (a : H →L[ℂ] H)
      map_add' := fun a b => map_add tr _ _
      map_smul' := fun c a => map_smul tr c _ }
  tr_one := h.tr_one
  tr_mul_comm := fun a b => by
    obtain ⟨i, hi⟩ := h.mem_iSup_iff.1 a.2
    obtain ⟨j, hj⟩ := h.mem_iSup_iff.1 b.2
    exact h.tr_mul_comm (max i j) _ (h.mono_le (le_max_left i j) hi) _
      (h.mono_le (le_max_right i j) hj)
  tr_star := fun a => by
    obtain ⟨k, hk⟩ := h.mem_iSup_iff.1 a.2
    obtain ⟨Ξ, hΞ, -⟩ := (htr k).exists_vecSum
    have h1 : tr (star (a : H →L[ℂ] H)) = vecSum Ξ (star (a : H →L[ℂ] H)) :=
      hΞ _ (star_mem hk)
    have h2 : tr (a : H →L[ℂ] H) = vecSum Ξ (a : H →L[ℂ] H) := hΞ _ hk
    show tr (star (a : H →L[ℂ] H)) = conj (tr (a : H →L[ℂ] H))
    rw [h1, h2, vecSum_star]
  tr_nonneg := fun a => by
    obtain ⟨k, hk⟩ := h.mem_iSup_iff.1 a.2
    obtain ⟨Ξ, hΞ, -⟩ := (htr k).exists_vecSum
    have h1 : tr (star (a : H →L[ℂ] H) * (a : H →L[ℂ] H)) =
        vecSum Ξ (star (a : H →L[ℂ] H) * (a : H →L[ℂ] H)) := hΞ _ (mul_mem (star_mem hk) hk)
    show 0 ≤ tr (star (a : H →L[ℂ] H) * (a : H →L[ℂ] H))
    rw [h1, vecSum_star_mul_self]
    exact Complex.zero_le_real.mpr (sq_nonneg _)
  tr_bound := fun a b => by
    obtain ⟨i, hi⟩ := h.mem_iSup_iff.1 a.2
    obtain ⟨j, hj⟩ := h.mem_iSup_iff.1 b.2
    have ha : (a : H →L[ℂ] H) ∈ L (max i j) := h.mono_le (le_max_left i j) hi
    have hb : (b : H →L[ℂ] H) ∈ L (max i j) := h.mono_le (le_max_right i j) hj
    obtain ⟨Ξ, hΞ, -⟩ := (htr (max i j)).exists_vecSum
    have key : ∀ c ∈ L (max i j), (tr (star c * c)).re = ‖ampApply Ξ c‖ ^ 2 := by
      intro c hc
      have h1 : tr (star c * c) = vecSum Ξ (star c * c) := hΞ _ (mul_mem (star_mem hc) hc)
      rw [h1, vecSum_star_mul_self, Complex.ofReal_re]
    show (tr (star ((a : H →L[ℂ] H) * (b : H →L[ℂ] H)) *
        ((a : H →L[ℂ] H) * (b : H →L[ℂ] H)))).re ≤
      ‖(a : H →L[ℂ] H)‖ ^ 2 * (tr (star (b : H →L[ℂ] H) * (b : H →L[ℂ] H))).re
    rw [key _ (mul_mem ha hb), key _ hb, ← mul_pow]
    have h2 : ampApply Ξ ((a : H →L[ℂ] H) * (b : H →L[ℂ] H)) =
        ampApply (ampApply Ξ (b : H →L[ℂ] H)) (a : H →L[ℂ] H) := by
      ext n
      rfl
    rw [h2]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_ampApply_le _ _) 2

/-- **The Jones tower on the Hilbert space of its trace.** An inclusion `N ≤ M` of factors of
type II₁ of finite index has a Jones tower whose levels are von Neumann algebras on a Hilbert
space `K`, with a vector `Ω` of `K` whose vector functional is the trace of the tower and for
which the vectors `x Ω`, `x` in the levels, are dense in `K`. The levels are factors of type
II₁. -/
theorem exists_isJonesTower_cyclic_of_jonesIndex_ne_top {N M : VonNeumannAlgebra H}
    (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M) (h : jonesIndex N M ≠ ⊤) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (L : ℕ → VonNeumannAlgebra K) (e : ℕ → K →L[ℂ] K) (tr : (K →L[ℂ] K) →ₗ[ℂ] ℂ) (Ω : K),
      IsJonesTower N M (fun k => (L k).toStarSubalgebra) e tr ∧
        (∀ x : K →L[ℂ] K, tr x = ⟪Ω, x Ω⟫_ℂ) ∧
        Dense {ξ : K | ∃ k, ∃ x ∈ L k, x Ω = ξ} ∧ ∀ k, (L k).IsIIOneFactor := by
  obtain ⟨L₀, e₀, tr₀, hT, hL0, hL1, hfac, htr⟩ :=
    exists_isJonesTower_toStarSubalgebra_of_jonesIndex_ne_top hN hM hNM h
  have ha := hT.isAlgebraic
  obtain ⟨D, hD⟩ : ∃ D : TracialData H, D = ha.tracialData htr := ⟨_, rfl⟩
  have hDalg : D.alg = ⨆ k, (L₀ k).toStarSubalgebra := by rw [hD]; rfl
  have hDtr : ∀ a : D.alg, D.tr a = tr₀ (a : H →L[ℂ] H) := fun a => by subst hD; rfl
  have hle : ∀ k, (L₀ k).toStarSubalgebra ≤ D.alg := fun k => by
    rw [hDalg]
    exact le_iSup (fun k => (L₀ k).toStarSubalgebra) k
  have hex : ∀ a : D.alg, ∃ k, (a : H →L[ℂ] H) ∈ L₀ k := fun a =>
    ha.mem_iSup_iff.1 (hDalg ▸ a.2)
  -- the levels inside the algebra of the tracial data
  obtain ⟨B, hB⟩ : ∃ B : ℕ → StarSubalgebra ℂ D.alg,
      B = fun k => (L₀ k).toStarSubalgebra.comap D.alg.subtype := ⟨_, rfl⟩
  have hmemB : ∀ k (a : D.alg), a ∈ B k ↔ (a : H →L[ℂ] H) ∈ L₀ k := fun k a => by
    rw [hB]; rfl
  -- the representation is injective
  have hinj : ∀ a : D.alg, D.rep a = 0 → a = 0 := by
    intro a h0
    obtain ⟨k, hk⟩ := hex a
    have h1 : D.vec a = 0 := by rw [← D.rep_Ω, h0, zero_apply]
    have h2 := (D.vec_eq_zero_iff a).mp h1
    rw [hDtr] at h2
    exact Subtype.ext (ha.eq_zero_of_tr_star_mul_self hk h2)
  have hinj' : ∀ a b : D.alg, D.rep a = D.rep b → a = b := by
    intro a b hab
    have h1 : D.rep (a - b) = 0 := by
      rw [show D.rep (a - b) = D.rep a - D.rep b from map_sub D.repHom a b, hab, sub_self]
    exact sub_eq_zero.mp (hinj _ h1)
  -- the images of the levels are von Neumann algebras
  have himage : ∀ k, ∀ y ∈ D.subAlg (B k), ∃ a : D.alg, (a : H →L[ℂ] H) ∈ L₀ k ∧ D.rep a = y := by
    intro k y hy
    rw [hB] at hy
    exact TracialData.exists_rep_eq_of_mem_subAlg (hle k) (htr k)
      (fun a _ => hDtr a) hy
  -- the Jones projections
  obtain ⟨e', he'⟩ : ∃ e' : ℕ → D.alg, ∀ k, (e' k : H →L[ℂ] H) = e₀ (k + 1) :=
    ⟨fun k => ⟨e₀ (k + 1), hle (k + 2) (ha.e_mem k)⟩, fun _ => rfl⟩
  obtain ⟨t, ht, htau⟩ := ha.exists_tau_pos
  have hmono : ∀ k, B k ≤ B (k + 1) := fun k a ha' =>
    (hmemB (k + 1) a).mpr (ha.mono k ((hmemB k a).mp ha'))
  have he_mem : ∀ k, e' k ∈ B (k + 2) := fun k =>
    (hmemB (k + 2) _).mpr (by rw [he' k]; exact ha.e_mem k)
  have he_proj : ∀ k, IsStarProjection (e' k) := by
    intro k
    have h1 := ha.e_isStarProjection k
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · show (e' k : H →L[ℂ] H) * (e' k : H →L[ℂ] H) = (e' k : H →L[ℂ] H)
      rw [he' k]
      exact h1.isIdempotentElem.eq
    · show star (e' k : H →L[ℂ] H) = (e' k : H →L[ℂ] H)
      rw [he' k]
      exact h1.isSelfAdjoint.star_eq
  have he_comm : ∀ k, ∀ x ∈ B k, e' k * x = x * e' k := by
    intro k x hx
    refine Subtype.ext ?_
    show (e' k : H →L[ℂ] H) * (x : H →L[ℂ] H) = (x : H →L[ℂ] H) * (e' k : H →L[ℂ] H)
    rw [he' k]
    exact ha.e_commute k ((hmemB k x).mp hx)
  have hexp : ∀ k, ∀ x ∈ B (k + 1), ∃ y ∈ B k,
      (∀ b ∈ B k, D.tr (y * b) = D.tr (x * b)) ∧ e' k * x * e' k = y * e' k := by
    intro k x hx
    obtain ⟨y, hy, hy1, hy2⟩ := ha.e_mul_mul_e k x ((hmemB (k + 1) x).mp hx)
    refine ⟨⟨y, hle k hy⟩, (hmemB k _).mpr hy, fun b hb => ?_, Subtype.ext ?_⟩
    · rw [hDtr, hDtr]
      exact hy1 b ((hmemB k b).mp hb)
    · show (e' k : H →L[ℂ] H) * (x : H →L[ℂ] H) * (e' k : H →L[ℂ] H) =
        y * (e' k : H →L[ℂ] H)
      rw [he' k]
      exact hy2
  have hmarkov : ∀ k, ∀ x ∈ B (k + 1), D.tr (x * e' k) = (t : ℂ) * D.tr x := by
    intro k x hx
    rw [hDtr, hDtr, ← htau]
    show tr₀ ((x : H →L[ℂ] H) * (e' k : H →L[ℂ] H)) = _
    rw [he' k]
    exact ha.markov k x ((hmemB (k + 1) x).mp hx)
  have hpull : ∀ k, ∀ z ∈ B (k + 2), ∃ y ∈ B (k + 1), z * e' k = y * e' k := by
    intro k z hz
    have hz' : (z : H →L[ℂ] H) ∈ (L₀ (k + 2)).toStarSubalgebra.toSubalgebra.toSubmodule :=
      (hmemB (k + 2) z).mp hz
    rw [← ha.span_eq k] at hz'
    have key : ∀ w ∈ Submodule.span ℂ {w : H →L[ℂ] H | ∃ x ∈ (L₀ (k + 1)).toStarSubalgebra,
        ∃ y ∈ (L₀ (k + 1)).toStarSubalgebra, w = x * e₀ (k + 1) * y},
        ∃ y ∈ L₀ (k + 1), w * e₀ (k + 1) = y * e₀ (k + 1) := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨x, hx, y, hy, rfl⟩ := hw
        obtain ⟨y', hy', -, hy2⟩ := ha.e_mul_mul_e k y hy
        exact ⟨x * y', mul_mem hx (ha.mono k hy'), by
          rw [mul_assoc x, mul_assoc x, hy2, mul_assoc]⟩
      | zero => exact ⟨0, zero_mem _, by rw [zero_mul]⟩
      | add w₁ w₂ _ _ h₁ h₂ =>
        obtain ⟨y₁, hy₁, e₁⟩ := h₁
        obtain ⟨y₂, hy₂, e₂⟩ := h₂
        exact ⟨y₁ + y₂, add_mem hy₁ hy₂, by rw [add_mul, add_mul, e₁, e₂]⟩
      | smul c w _ h₁ =>
        obtain ⟨y₁, hy₁, e₁⟩ := h₁
        exact ⟨c • y₁, (L₀ (k + 1)).smul_mem c hy₁, by rw [smul_mul_assoc, smul_mul_assoc, e₁]⟩
    obtain ⟨y, hy, hy2⟩ := key _ hz'
    refine ⟨⟨y, hle (k + 1) hy⟩, (hmemB (k + 1) _).mpr hy, Subtype.ext ?_⟩
    show (z : H →L[ℂ] H) * (e' k : H →L[ℂ] H) = y * (e' k : H →L[ℂ] H)
    rw [he' k]
    exact hy2
  have hfactor : ∀ k, (D.subAlg (B k)).IsFactorB := by
    intro k z hz hzc
    obtain ⟨a, haL, rfl⟩ := himage k z hz
    have hac : (a : H →L[ℂ] H) ∈ (L₀ k).commutant := by
      rw [mem_commutant_iff]
      intro g hg
      have h1 := mem_commutant_iff.mp hzc (D.rep ⟨g, hle k hg⟩)
        (TracialData.rep_mem_subAlg ((hmemB k _).mpr hg))
      rw [← D.rep_mul, ← D.rep_mul] at h1
      exact congrArg (fun w : D.alg => (w : H →L[ℂ] H)) (hinj' _ _ h1)
    obtain ⟨c, hc⟩ := (hfac k).1 _ haL hac
    refine ⟨c, ?_⟩
    have h2 : a = c • (1 : D.alg) := Subtype.ext hc
    rw [h2, D.rep_smul, D.rep_one]
  have hinf : ¬ FiniteDimensional ℂ (D.subAlg (B 0)).toStarSubalgebra := by
    refine TracialData.not_finiteDimensional_subAlg (B 0) (fun b hb h0 => ?_) (fun hfin => ?_)
    · rw [hDtr] at h0
      exact Subtype.ext (ha.eq_zero_of_tr_star_mul_self ((hmemB 0 b).mp hb) h0)
    · refine (hfac 0).2.1 ?_
      let incl : (L₀ 0).toStarSubalgebra →ₗ[ℂ] B 0 :=
        { toFun := fun a => ⟨⟨a.1, hle 0 a.2⟩, (hmemB 0 _).mpr a.2⟩
          map_add' := fun a b => rfl
          map_smul' := fun c a => rfl }
      refine FiniteDimensional.of_injective incl fun a b hab => Subtype.ext ?_
      exact congrArg (fun w : B 0 => ((w : D.alg) : H →L[ℂ] H)) hab
  have hTD := TracialData.isJonesTower_subAlg (D := D) ht hmono he_mem he_proj he_comm hexp
    hmarkov hpull hfactor hinf
  -- the levels are factors of type II₁
  have hII : ∀ k, (D.subAlg (B k)).IsIIOneFactor := by
    intro k
    refine ⟨hfactor k, fun hfin => hinf ?_, _, TracialData.isTrace_subAlg (B k)⟩
    have hle0 : (D.subAlg (B 0)).toStarSubalgebra ≤ (D.subAlg (B k)).toStarSubalgebra :=
      TracialData.subAlg_mono fun a ha' =>
        (hmemB k a).mpr (ha.mono_le (Nat.zero_le k) ((hmemB 0 a).mp ha'))
    exact FiniteDimensional.of_injective (StarSubalgebra.inclusion hle0).toAlgHom.toLinearMap
      (StarSubalgebra.inclusion_injective hle0)
  -- the isomorphism of `M` onto the level `1`
  subst hL0 hL1
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : (L₀ 1).toStarSubalgebra →⋆ₐ[ℂ] (D.subAlg (B 1)).toStarSubalgebra,
      ∀ a : (L₀ 1).toStarSubalgebra,
        (ρ a : D.Space →L[ℂ] D.Space) = D.rep ⟨a.1, hle 1 a.2⟩ :=
    ⟨StarAlgHom.codRestrict (D.repHom.comp (StarSubalgebra.inclusion (hle 1)))
      (D.subAlg (B 1)).toStarSubalgebra
      (fun a => TracialData.rep_mem_subAlg ((hmemB 1 _).mpr a.2)), fun _ => rfl⟩
  have hρ : Function.Bijective ρ := by
    refine ⟨fun a b hab => Subtype.ext ?_, fun y => ?_⟩
    · have h1 : D.rep ⟨a.1, hle 1 a.2⟩ = D.rep ⟨b.1, hle 1 b.2⟩ := by
        rw [← hρdef a, ← hρdef b, hab]
      exact congrArg (fun w : D.alg => (w : H →L[ℂ] H)) (hinj' _ _ h1)
    · obtain ⟨a, haL, hay⟩ := himage 1 y.1 y.2
      exact ⟨⟨a.1, haL⟩, Subtype.ext ((hρdef _).trans hay)⟩
  obtain ⟨θ, hθdef⟩ : ∃ θ : (D.subAlg (B 1)).toStarSubalgebra ≃⋆ₐ[ℂ] (L₀ 1).toStarSubalgebra,
      ∀ a, θ (ρ a) = a :=
    ⟨(StarAlgEquiv.ofBijective ρ hρ).symm,
      fun a => (StarAlgEquiv.ofBijective ρ hρ).symm_apply_apply a⟩
  have hθ : ∀ x : (D.subAlg (B 1)).toStarSubalgebra,
      ((θ x : (L₀ 1).toStarSubalgebra) : H →L[ℂ] H) ∈ L₀ 0 ↔
        (x : D.Space →L[ℂ] D.Space) ∈ D.subAlg (B 0) := by
    intro x
    obtain ⟨a, rfl⟩ := hρ.2 x
    rw [hθdef a, hρdef a]
    constructor
    · intro h0
      exact TracialData.rep_mem_subAlg ((hmemB 0 _).mpr h0)
    · intro h0
      obtain ⟨a', ha'L, ha'⟩ := himage 0 _ h0
      have h2 : a' = ⟨a.1, hle 1 a.2⟩ := hinj' _ _ ha'
      rw [h2] at ha'L
      exact ha'L
  have hfinal := hTD.of_starAlgEquiv hN hM hNM h θ hθ
  refine ⟨D.Space, inferInstance, inferInstance, inferInstance, fun k => D.subAlg (B k),
    D.jonesProj e', D.vecTr, D.Ω, hfinal, fun x => rfl, ?_, hII⟩
  -- the trace vector is cyclic for the levels
  refine D.denseRange_vec.mono ?_
  rintro _ ⟨a, rfl⟩
  obtain ⟨k, hk⟩ := hex a
  exact ⟨k, D.rep a, TracialData.rep_mem_subAlg ((hmemB k a).mpr hk), D.rep_Ω a⟩

end Subfactor
