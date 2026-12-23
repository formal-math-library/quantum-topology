import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Slab
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Turned
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.EdgeRegular

/-!
# Straightening a sheet in monotone slabs

Where the edge is monotone in a slab, a sheet turned by a multiple of the height of the piece keeps
its values on the edge and has at each point of the rim a tangent vector which raises the level
function at unit speed and crosses the edge with the sign of the slab. The admissible multiples
form a convex set, so one turn serves finitely many slabs, provided that the rim is transversal
to the level function where slabs of two signs meet, and none is needed where there are such
vectors already.

## Main definitions

* `Canon.Sutured.Piece.HasRimWitness`

## Main results

* `Canon.Sutured.exists_local_field_pos`
* `Canon.Sutured.Piece.IsSheet.exists_straightened_slabs`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- About a point where the differential of `G` is onto and a vector carried to `v` raises `σ g`
there is a field carried to `v` along which `σ g` rises. -/
theorem exists_local_field_pos {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {G : N → V} {g : N → ℝ} {σ : ℝ} {v : V} {O : Set N} (hO : IsOpen O)
    (hG : ContMDiffOn (𝓡 3) 𝓘(ℝ, V) ∞ G O) (hg : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ g O) {x : N}
    (hx : x ∈ O) (hreg : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) G x)) {w : TangentSpace (𝓡 3) x}
    (hGw : mvfderiv (𝓡 3) G x w = v) (hgw : 0 < σ * mvfderiv (𝓡 3) g x w) :
    ∃ (U : Set N) (Y : (y : N) → TangentSpace (𝓡 3) y), IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 3) N)) U ∧
      ∀ y ∈ U, mvfderiv (𝓡 3) G y (Y y) = v ∧ 0 < σ * mvfderiv (𝓡 3) g y (Y y) := by
  have hσ : σ ≠ 0 := fun h => by simp [h] at hgw
  have hGd : ∀ y ∈ O, MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) G y := fun y hy =>
    (hG.contMDiffAt (hO.mem_nhds hy)).mdifferentiableAt (by simp)
  have hgd : ∀ y ∈ O, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g y := fun y hy =>
    (hg.contMDiffAt (hO.mem_nhds hy)).mdifferentiableAt (by simp)
  by_cases hk : ∃ u, mvfderiv (𝓡 3) G x u = 0 ∧ mvfderiv (𝓡 3) g x u ≠ 0
  · obtain ⟨u, hu, hu'⟩ := hk
    have hsur : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V × ℝ) (fun y => (G y, g y)) x) := by
      rintro ⟨a, t⟩
      obtain ⟨p, hp⟩ := hreg a
      refine ⟨p + ((t - mvfderiv (𝓡 3) g x p) / mvfderiv (𝓡 3) g x u) • u,
        (mfderiv_pair_apply (hGd x hx) (hgd x hx) _).trans (Prod.ext ?_ ?_)⟩
      · change mvfderiv (𝓡 3) G x _ = a
        rw [map_add, map_smul, hu, smul_zero, add_zero]
        exact hp
      · change mvfderiv (𝓡 3) g x _ = t
        rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hu', add_sub_cancel]
    obtain ⟨U, Y, hU, hxU, hUO, hY, hYv⟩ :=
      exists_local_field_mfderiv_eq hO (hG.prodMk_space hg) hx hsur (v, σ)
    refine ⟨U, Y, hU, hxU, hUO, hY, fun y hy => ?_⟩
    have h := (mfderiv_pair_apply (hGd y (hUO hy)) (hgd y (hUO hy)) (Y y)).symm.trans (hYv y hy)
    refine ⟨congrArg Prod.fst h, ?_⟩
    exact lt_of_lt_of_eq (mul_self_pos.2 hσ) (congrArg (σ * ·) (congrArg Prod.snd h)).symm
  · push Not at hk
    obtain ⟨U, Y, hU, hxU, hUO, hY, hYv⟩ := exists_local_field_mfderiv_eq hO hG hx hreg v
    have hYx : mvfderiv (𝓡 3) g x (Y x) = mvfderiv (𝓡 3) g x w := by
      have h := hk (Y x - w) (by
        rw [map_sub, show mvfderiv (𝓡 3) G x (Y x) = v from hYv x hxU, hGw, sub_self])
      rwa [map_sub, sub_eq_zero] at h
    have hc : ContinuousOn (fun y => mvfderiv (𝓡 3) g y (Y y)) U :=
      continuousOn_mfderiv_apply hU (hg.mono hUO) hY
    refine ⟨U ∩ (fun y => σ * mvfderiv (𝓡 3) g y (Y y)) ⁻¹' Ioi 0, Y,
      (continuousOn_const.mul hc).isOpen_inter_preimage hU isOpen_Ioi,
      ⟨hxU, lt_of_lt_of_eq hgw (congrArg (σ * ·) hYx).symm⟩, inter_subset_left.trans hUO,
      hY.mono inter_subset_left, fun y hy => ⟨hYv y hy.1, hy.2⟩⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- The differential of the imaginary part is the imaginary part of the differential. -/
theorem mvfderiv_im_eq {φ : N → ℂ} {x : N} (hφ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) φ x)
    (v : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (fun y => (φ y).im) x v = (mvfderiv (𝓡 3) φ x v).im := by
  change (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (Complex.imCLM ∘ φ) x v) = _
  rw [mfderiv_comp x Complex.imCLM.differentiableAt.mdifferentiableAt hφ,
    ContinuousLinearMap.mfderiv_eq]
  rfl

namespace Piece

/-- At each rim point in the slab a vector tangent to the sheet raises `z` at unit speed and
crosses the edge with the sign `σ`. -/
def HasRimWitness (P : Piece N) (φ : N → ℂ) (z : N → ℝ) (σ a b : ℝ) : Prop :=
  ∀ x ∈ P.rim φ, z x ∈ Icc a b → ∃ w : TangentSpace (𝓡 3) x,
    mvfderiv (𝓡 3) z x w = 1 ∧ mvfderiv (𝓡 3) (fun y => (φ y).im) x w = 0 ∧
      0 < σ * mvfderiv (𝓡 3) P.height x w

namespace IsSheet

variable {P : Piece N} {φ : N → ℂ}

omit [IsManifold (𝓡 3) ∞ N] in
/-- On the rim a turn by `u k` times the height adds that multiple of the height to the
differential. -/
private theorem mvfderiv_im_turn (hφ : P.IsSheet φ) {k : N → ℝ}
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) (u : ℝ) {x : N} (hx : x ∈ P.rim φ)
    (v : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (fun y => (φ y * (Circle.exp (u * (k y * P.height y)) : ℂ)).im) x v =
      mvfderiv (𝓡 3) (fun y => (φ y).im) x v + u * k x * mvfderiv (𝓡 3) P.height x v := by
  have hkd := (hk x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hhd := (P.isCompactSide.contMDiff x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hθ : mvfderiv (𝓡 3) (fun y => u * (k y * P.height y)) x v =
      u * k x * mvfderiv (𝓡 3) P.height x v := by
    have hkh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => k y * P.height y) x := hkd.mul hhd
    rw [mvfderiv_fun_mul (f := fun _ : N => u) mdifferentiableAt_const hkh, mvfderiv_const,
      mvfderiv_fun_mul hkd hhd]
    simp [show P.height x = 0 from hx.1, mul_assoc]
  refine (mfderiv_im_mul_exp hφ.contMDiff
    (contMDiff_const.mul (hk.mul P.isCompactSide.contMDiff))
    (hφ.norm_eq_one x hx.1.ge) (θ := fun y => u * (k y * P.height y))
    (by simp [show φ x = 1 from hx.2, show P.height x = 0 from hx.1]) v).trans ?_
  rw [← hθ, mvfderiv_im_eq ((hφ.contMDiff x).mdifferentiableAt (by simp)), show φ x = 1 from hx.2]
  simp only [Complex.one_re, Complex.one_im, one_mul, zero_mul, sub_zero]
  rfl

omit [IsManifold (𝓡 3) ∞ N] in
/-- Turned by a multiple of the height, a sheet stays transversal to the edge and the sutures. -/
private theorem surjective_mfderiv_turn (hφ : P.IsSheet φ) {k : N → ℝ}
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) (u : ℝ) {x : N} (hxr : x ∈ P.rim φ) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y =>
        (P.height y, (φ y * (Circle.exp (u * (k y * P.height y)) : ℂ)).im)) x) ∧
      (P.sign x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y =>
        (P.height y, P.sign y, (φ y * (Circle.exp (u * (k y * P.height y)) : ℂ)).im)) x)) := by
  have hx : P.height x = 0 := hxr.1
  have hpd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ)
      (fun y => (φ y * (Circle.exp (u * (k y * P.height y)) : ℂ)).im) x := by
    have hF : ContDiff ℝ ∞ fun p : ℂ × ℝ => (p.1 * Complex.exp (p.2 * Complex.I)).im :=
      Complex.imCLM.contDiff.comp
        (contDiff_fst.mul ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp)
    exact (((hF.contMDiff.comp (hφ.contMDiff.prodMk_space
      ((contMDiff_const (c := u)).mul (hk.mul P.isCompactSide.contMDiff)))).congr fun y => by
        simp only [comp_apply, Circle.coe_exp, Pi.mul_apply]) x).mdifferentiableAt (by simp)
  have hhd := (P.isCompactSide.contMDiff x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hid := (hφ.contMDiff_im x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  refine ⟨?_, fun hs => ?_⟩
  · rintro ⟨p, q⟩
    obtain ⟨v, hv⟩ := hφ.transverse x hx hxr.2 (p, q - u * k x * p)
    have hv' := (mfderiv_pair_apply hhd hid v).symm.trans hv
    refine ⟨v, (mfderiv_pair_apply hhd hpd v).trans (Prod.ext (congrArg Prod.fst hv' :) ?_)⟩
    refine (mvfderiv_im_turn hφ hk u hxr v).trans ?_
    rw [show mvfderiv (𝓡 3) P.height x v = p from congrArg Prod.fst hv',
      show mvfderiv (𝓡 3) (fun y => (φ y).im) x v = q - u * k x * p from congrArg Prod.snd hv',
      sub_add_cancel]
  · rintro ⟨p, s, q⟩
    obtain ⟨v, hv⟩ := hφ.transverse_sutures x hx hs hxr.2 (p, s, q - u * k x * p)
    have hsd := (P.contMDiff_sign x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hv' := (mfderiv_pair_apply hhd (hsd.prodMk_space hid) v).symm.trans hv
    have hv'' := (mfderiv_pair_apply hsd hid v).symm.trans (congrArg Prod.snd hv')
    refine ⟨v, (mfderiv_pair_apply hhd (hsd.prodMk_space hpd) v).trans
      (Prod.ext (congrArg Prod.fst hv' :) ((mfderiv_pair_apply hsd hpd v).trans
        (Prod.ext (congrArg Prod.fst hv'' :) ?_)))⟩
    refine (mvfderiv_im_turn hφ hk u hxr v).trans ?_
    rw [show mvfderiv (𝓡 3) P.height x v = p from congrArg Prod.fst hv',
      show mvfderiv (𝓡 3) (fun y => (φ y).im) x v = q - u * k x * p from congrArg Prod.snd hv'',
      sub_add_cancel]

/-- A witness for a multiple `c` of the height goes on to the nearby points. -/
private theorem eventually_exists_witness (hφ : P.IsSheet φ) {z : N → ℝ}
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) {σ c : ℝ} {x : N} (hx : x ∈ P.rim φ)
    {w : TangentSpace (𝓡 3) x} (hwz : mvfderiv (𝓡 3) z x w = 1)
    (hwq : mvfderiv (𝓡 3) (fun y => (φ y).im) x w + c * mvfderiv (𝓡 3) P.height x w = 0)
    (hwh : 0 < σ * mvfderiv (𝓡 3) P.height x w) :
    ∀ᶠ y in 𝓝 x, ∃ w : TangentSpace (𝓡 3) y, mvfderiv (𝓡 3) z y w = 1 ∧
      0 < σ * mvfderiv (𝓡 3) P.height y w ∧
      mvfderiv (𝓡 3) (fun y => (φ y).im) y w + c * mvfderiv (𝓡 3) P.height y w = 0 := by
  have hh := P.isCompactSide.contMDiff
  have hq := hφ.contMDiff_im
  set q' : N → ℝ := fun y => (φ y).im + c * P.height y
  have hq' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q' := hq.add (contMDiff_const.mul hh)
  have hq'd : ∀ y (u : TangentSpace (𝓡 3) y), mvfderiv (𝓡 3) q' y u =
      mvfderiv (𝓡 3) (fun y => (φ y).im) y u + c * mvfderiv (𝓡 3) P.height y u := fun y u => by
    have h := ((hq y).mdifferentiableAt (by simp)).hasMFDerivAt.add
      (((hh y).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul c)
    exact DFunLike.congr_fun h.mfderiv u
  have hw0 : mvfderiv (𝓡 3) q' x w = 0 := (hq'd x w).trans hwq
  obtain ⟨u, hu⟩ := hφ.transverse x hx.1 hx.2 ((0 : ℝ), (1 : ℝ))
  have hu' := (mfderiv_pair_apply ((hh x).mdifferentiableAt (by simp))
    ((hq x).mdifferentiableAt (by simp)) u).symm.trans hu
  have hne : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) q' x ≠ 0 := fun h => by
    have h' : mvfderiv (𝓡 3) q' x u = 0 := DFunLike.congr_fun h u
    rw [hq'd, show mvfderiv (𝓡 3) P.height x u = 0 from congrArg Prod.fst hu',
      show mvfderiv (𝓡 3) (fun y => (φ y).im) x u = 1 from congrArg Prod.snd hu'] at h'
    norm_num at h'
  have hsur := surjective_mfderiv_pair ((hq' x).mdifferentiableAt (by simp))
    ((hz x).mdifferentiableAt (by simp)) hne (v := w) hw0
    (show mvfderiv (𝓡 3) z x w ≠ 0 by rw [hwz]; exact one_ne_zero)
  obtain ⟨U, Y, hU, hxU, -, -, hYv⟩ := exists_local_field_pos isOpen_univ
    (hq'.prodMk_space hz).contMDiffOn hh.contMDiffOn (mem_univ x) hsur
    (v := ((0 : ℝ), (1 : ℝ))) (w := w) (σ := σ)
    ((mfderiv_pair_apply ((hq' x).mdifferentiableAt (by simp))
      ((hz x).mdifferentiableAt (by simp)) w).trans (Prod.ext hw0 hwz)) hwh
  filter_upwards [hU.mem_nhds hxU] with y hy
  have h := (mfderiv_pair_apply ((hq' y).mdifferentiableAt (by simp))
    ((hz y).mdifferentiableAt (by simp)) (Y y)).symm.trans (hYv y hy).1
  exact ⟨Y y, congrArg Prod.snd h, (hYv y hy).2, (hq'd y (Y y)).symm.trans (congrArg Prod.fst h)⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- The multiples of the height that give a witness form a convex set. -/
private theorem convex_witnessMultiples {z : N → ℝ} {σ : ℝ} (x : N) :
    Convex ℝ {c : ℝ | ∃ w : TangentSpace (𝓡 3) x, mvfderiv (𝓡 3) z x w = 1 ∧
      0 < σ * mvfderiv (𝓡 3) P.height x w ∧
      mvfderiv (𝓡 3) (fun y => (φ y).im) x w + c * mvfderiv (𝓡 3) P.height x w = 0} := by
  rintro c₁ ⟨w₁, z₁, s₁, e₁⟩ c₂ ⟨w₂, z₂, s₂, e₂⟩ p r hp hr hpr
  set u₁ := σ * mvfderiv (𝓡 3) P.height x w₁
  set u₂ := σ * mvfderiv (𝓡 3) P.height x w₂
  have hS : 0 < p * u₂ + r * u₁ := by
    rcases hp.eq_or_lt with rfl | hp'
    · rw [zero_add] at hpr; subst hpr; simpa using s₁
    · exact add_pos_of_pos_of_nonneg (mul_pos hp' s₂) (mul_nonneg hr s₁.le)
  refine ⟨(p * u₂ / (p * u₂ + r * u₁)) • w₁ + (r * u₁ / (p * u₂ + r * u₁)) • w₂, ?_, ?_, ?_⟩
  · rw [map_add, map_smul, map_smul, z₁, z₂, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← add_div, div_self hS.ne']
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have : σ * (p * u₂ / (p * u₂ + r * u₁) * mvfderiv (𝓡 3) P.height x w₁ +
        r * u₁ / (p * u₂ + r * u₁) * mvfderiv (𝓡 3) P.height x w₂) =
        (p + r) * (u₁ * u₂) / (p * u₂ + r * u₁) := by
      simp only [u₁, u₂]; ring
    rw [this, hpr, one_mul]
    exact div_pos (mul_pos s₁ s₂) hS
  · rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul]
    rw [eq_neg_of_add_eq_zero_left e₁, eq_neg_of_add_eq_zero_left e₂]
    simp only [u₁, u₂]
    have hpr' : r = 1 - p := by linarith
    subst hpr'
    ring

/-- In finitely many monotone slabs one turn, none on `A` where there are witnesses already, gives
witnesses at the rim, provided that the rim is transversal to `z` where slabs of two signs
meet. -/
theorem exists_straightened_slabs [T2Space N] [SigmaCompactSpace N] (hφ : P.IsSheet φ) {z : N → ℝ}
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) {n : ℕ} {σ a b : Fin n → ℝ}
    (hslab : ∀ i, IsMonotoneSlab z P.height (σ i) (a i) (b i))
    (htwo : ∀ i j, ∀ x ∈ P.rim φ, z x ∈ Icc (a i) (b i) ∩ Icc (a j) (b j) → σ i = σ j ∨
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, (φ y).im, z y)) x))
    {A : Set N} (hA : IsClosed A)
    (hAw : ∀ i, ∀ x ∈ P.rim φ ∩ A, z x ∈ Icc (a i) (b i) → ∃ w : TangentSpace (𝓡 3) x,
      mvfderiv (𝓡 3) z x w = 1 ∧ mvfderiv (𝓡 3) (fun y => (φ y).im) x w = 0 ∧
        0 < σ i * mvfderiv (𝓡 3) P.height x w) :
    ∃ Φ : ℝ → N → ℂ, P.IsSheetPath Φ ∧ Φ 0 = φ ∧ (∀ u, EqOn (Φ u) φ (P.edge ∪ A)) ∧
      ∀ i, P.HasRimWitness (Φ 1) z (σ i) (a i) (b i) := by
  classical
  have hh := P.isCompactSide.contMDiff
  let t : N → Set ℝ := fun x => {c | (x ∈ A → c = 0) ∧ ∀ i, x ∈ P.rim φ → z x ∈ Icc (a i) (b i) →
    ∃ w : TangentSpace (𝓡 3) x, mvfderiv (𝓡 3) z x w = 1 ∧
      0 < σ i * mvfderiv (𝓡 3) P.height x w ∧
      mvfderiv (𝓡 3) (fun y => (φ y).im) x w + c * mvfderiv (𝓡 3) P.height x w = 0}
  have ht : ∀ x, Convex ℝ (t x) := fun x c₁ h₁ c₂ h₂ p r hp hr hpr =>
    ⟨fun hx => by simp [h₁.1 hx, h₂.1 hx],
      fun i hxr hxz => convex_witnessMultiples x (h₁.2 i hxr hxz) (h₂.2 i hxr hxz) hp hr hpr⟩
  obtain ⟨k, hk⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := (⊤ : ℕ∞)) (𝓡 3) ht
    fun x => by
    have hcl : ∀ i, IsClosed (P.rim φ ∩ z ⁻¹' Icc (a i) (b i)) := fun i =>
      ((isClosed_eq hh.continuous continuous_const).inter
        (isClosed_eq hφ.contMDiff.continuous continuous_const)).inter
        (isClosed_Icc.preimage hz.continuous)
    obtain ⟨c, hcA, hc⟩ : ∃ c : ℝ, (x ∈ A → c = 0) ∧ ∀ i, x ∈ P.rim φ → z x ∈ Icc (a i) (b i) →
        ∃ w : TangentSpace (𝓡 3) x, mvfderiv (𝓡 3) z x w = 1 ∧
          0 < σ i * mvfderiv (𝓡 3) P.height x w ∧
          mvfderiv (𝓡 3) (fun y => (φ y).im) x w + c * mvfderiv (𝓡 3) P.height x w = 0 := by
      by_cases hxA : x ∈ A
      · refine ⟨0, fun _ => rfl, fun i hxr hxz => ?_⟩
        obtain ⟨w, h₁, h₂, h₃⟩ := hAw i x ⟨hxr, hxA⟩ hxz
        exact ⟨w, h₁, h₃, by rw [h₂, zero_mul, add_zero]⟩
      by_cases hone : ∀ i j, x ∈ P.rim φ → z x ∈ Icc (a i) (b i) → z x ∈ Icc (a j) (b j) →
          σ i = σ j
      · by_cases hi : x ∈ P.rim φ ∧ ∃ i, z x ∈ Icc (a i) (b i)
        · obtain ⟨hxr, i₀, hi₀⟩ := hi
          obtain ⟨w, hwz, hwh⟩ := hslab i₀ x hxr.1 hi₀
          refine ⟨-mvfderiv (𝓡 3) (fun y => (φ y).im) x w / mvfderiv (𝓡 3) P.height x w,
            fun h => absurd h hxA, fun i _ hxz => ⟨w, hwz, hone i i₀ hxr hxz hi₀ ▸ hwh, ?_⟩⟩
          rw [div_mul_cancel₀ _ (fun h => by simp [h] at hwh), add_neg_cancel]
        · exact ⟨0, fun _ => rfl, fun i hxr hxz => absurd ⟨hxr, i, hxz⟩ hi⟩
      · push Not at hone
        obtain ⟨i₀, j₀, hxr, hi₀, hj₀, hne⟩ := hone
        have hsur := (htwo i₀ j₀ x hxr ⟨hi₀, hj₀⟩).resolve_left hne
        refine ⟨0, fun _ => rfl, fun i _ hxz => ?_⟩
        obtain ⟨v, -, hvh⟩ := hslab i x hxr.1 hxz
        obtain ⟨w, hw⟩ := hsur (σ i, (0 : ℝ), (1 : ℝ))
        have hqd := (hφ.contMDiff_im x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
        have hzd := (hz x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
        have hw' := (mfderiv_pair_apply ((hh x).mdifferentiableAt (by simp))
          (hqd.prodMk_space hzd) w).symm.trans hw
        have hw'' := (mfderiv_pair_apply hqd hzd w).symm.trans (congrArg Prod.snd hw')
        have hσ : σ i ≠ 0 := fun h => by simp [h] at hvh
        exact ⟨w, congrArg Prod.snd hw'',
          lt_of_lt_of_eq (mul_self_pos.2 hσ) (congrArg (σ i * ·) (congrArg Prod.fst hw')).symm,
          by rw [show mvfderiv (𝓡 3) (fun y => (φ y).im) x w = 0 from congrArg Prod.fst hw'',
            zero_mul, add_zero]⟩
    refine ⟨c, inter_mem ?_ (eventually_all.2 fun i => ?_)⟩
    · by_cases hxA : x ∈ A
      · exact Eventually.of_forall fun y _ => hcA hxA
      · filter_upwards [hA.isOpen_compl.mem_nhds hxA] with y hy h using absurd h hy
    · by_cases hxi : x ∈ P.rim φ ∧ z x ∈ Icc (a i) (b i)
      · obtain ⟨w, h₁, h₂, h₃⟩ := hc i hxi.1 hxi.2
        filter_upwards [eventually_exists_witness hφ hz hxi.1 h₁ h₃ h₂] with y hy _ _ using hy
      · filter_upwards [(hcl i).isOpen_compl.mem_nhds hxi] with y hy h h'
        exact absurd ⟨h, h'⟩ hy
  set D : ℝ × N → ℝ := fun p => p.1 * (k p.2 * P.height p.2)
  have hD : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ D :=
    contMDiff_fst.mul ((k.contMDiff.comp contMDiff_snd).mul (hh.comp contMDiff_snd))
  have hval : ∀ u, ∀ x ∈ P.edge, φ x * (Circle.exp (D (u, x)) : ℂ) = φ x :=
    fun u x (hx : P.height x = 0) => by simp [D, hx]
  have hturn : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, P.height x = 0 →
      φ x * (Circle.exp (D (u, x)) : ℂ) = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (P.height y, (φ y * (Circle.exp (D (u, y)) : ℂ)).im)) x) ∧
      (P.sign x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, P.sign y, (φ y * (Circle.exp (D (u, y)) : ℂ)).im)) x)) :=
    fun u _ x hx h1 =>
      surjective_mfderiv_turn hφ k.contMDiff u ⟨hx, (hval u x hx).symm.trans h1⟩
  obtain ⟨Φ, hΦ, hΦ0, hΦedge, ⟨U, hU, hEU, hΦ1⟩, hΦoff⟩ :=
    hφ.exists_turned hD (fun x => by simp [D]) hturn
    (fun u _ x hx => by
      rw [hval u x (P.filled_subset hx).1]
      exact hφ.ne_one_of_filled x hx)
    isOpen_univ (subset_univ _)
  refine ⟨Φ, hΦ, hΦ0, fun u => ?_, fun i x hx hxz => ?_⟩
  · rintro x (hx | hx)
    · rw [hΦedge u x hx, hval u x hx]
    · exact hΦoff u x (Or.inr fun v => by simp [D, (hk x).1 hx])
  · have hxr : x ∈ P.rim φ := ⟨hx.1, ((hΦedge 1 x hx.1).trans (hval 1 x hx.1)).symm.trans hx.2⟩
    obtain ⟨w, h₁, h₂, h₃⟩ := (hk x).2 i hxr hxz
    refine ⟨w, h₁, ?_, h₂⟩
    have hev : (fun y => (Φ 1 y).im) =ᶠ[𝓝 x]
        fun y => (φ y * (Circle.exp (1 * (k y * P.height y)) : ℂ)).im := by
      filter_upwards [hU.mem_nhds (hEU hx.1)] with y hy
      rw [hΦ1 y hy]
    simp only [mvfderiv, hev.mfderiv_eq]
    exact (mvfderiv_im_turn hφ k.contMDiff 1 hxr w).trans (by rw [one_mul]; exact h₃)

end IsSheet

end Piece

end Canon.Sutured

end
