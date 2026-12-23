/-
Two-forms on pairs extended over the new cores of a surgery.
-/
import Canon.Lemmas.Manifold.Propagator.AntisymmetricPrimitive
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.PairPush
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.PushExtension

/-!
# Extension of a form on pairs over the new cores

Let an antisymmetric closed two-form on pairs be, with the first point on an old solid torus, a
form `b` of the second point plus the angular form of the meridian wedge a one-form `β` of the
second point, and let `b` and `β` be smooth also where the second point is on a new core.  Then
the form carried over extends to the pairs with a point on a new core: there it is `b` plus minus
the angular form of the new core wedge `β`, and the exchange of this.

## Main results

* `Manifold3.ParallelGluing.exists_pairModel`: the model near a new core.
* `Manifold3.ParallelGluing.exists_pairExtension`: **the extension**.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.ParallelGluing

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)
/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M]
  [IsManifold (𝓡 3) ∞ M] {ι : Type*} {N : Type*} [TopologicalSpace N]
  [ChartedSpace E₃ N] [IsManifold (𝓡 3) ∞ N]
  {oM : Manifold.Orientation (𝓡 3) M} {κ : ι → ℝ × ℂ → M} {I : Set ι}
  {oN : Manifold.Orientation (𝓡 3) N} (G : ParallelGluing oM κ I oN)
  {α : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ} {W : Set (M × M)} {r : ℝ}

/-- The form has, with the first point on the old solid torus `c` and the second over `Z`, the
parts `b` and `β` read on the result of the surgery. -/
def HasTubeParts (α : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ) (W : Set (M × M))
    (r : ℝ) (c : ι) (Z : Set N) (b : (y : N) → TangentSpace (𝓡 3) y [⋀^Fin 2]→L[ℝ] ℝ)
    (β : (y : N) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ) : Prop :=
  ∀ (θ : ℝ) (z : ℂ), z ≠ 0 → ‖z‖ < r → κ c (θ, z) ∉ coresOn κ I → ∀ y ∉ coresOn κ I,
    G.map y ∈ Z → (κ c (θ, z), y) ∈ W → ∀ (u u' : ℝ × ℂ) (a a' : E₃),
      α (κ c (θ, z), y) ![(tubeDeriv (κ c) (θ, z) u, a), (tubeDeriv (κ c) (θ, z) u', a')] =
        b (G.map y) ![mfderiv (𝓡 3) (𝓡 3) G.map y a, mfderiv (𝓡 3) (𝓡 3) G.map y a'] +
          ((u.2 / z).im / (2 * π) * β (G.map y) ![mfderiv (𝓡 3) (𝓡 3) G.map y a'] -
            (u'.2 / z).im / (2 * π) * β (G.map y) ![mfderiv (𝓡 3) (𝓡 3) G.map y a])

variable {Z : Set N} {b : (y : N) → TangentSpace (𝓡 3) y [⋀^Fin 2]→L[ℝ] ℝ}
  {β : (y : N) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}

/-- **The model near a new core**: a form smooth there with the values of the form carried over,
and its values in the coordinates of the new solid torus. -/
theorem exists_pairModel {c : ι} (hc : c ∈ I) (t₀ : ℝ) (hr : 0 < r) (hZ : IsOpen Z)
    (hb : IsSmoothFormOn (𝓡 3) Z b) (hβ : IsSmoothFormOn (𝓡 3) Z β)
    (h : G.HasTubeParts α W r c Z b β) :
    ∃ (V : Set N) (μ : (q : N × N) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ), IsOpen V ∧
      G.tube c (t₀, 0) ∈ V ∧ IsSmoothFormOn I₂ (V ×ˢ Z) μ ∧
      (∀ x y, x ∉ coresOn κ I → y ∉ coresOn κ I → (x, y) ∈ W → (G.map x, G.map y) ∈ V ×ˢ Z →
        μ (G.map x, G.map y) = G.pushPairs α (G.map x, G.map y)) ∧
      ∀ p ∈ V, ∀ z ∈ Z, ∃ (t : ℝ) (w : ℂ), ‖w‖ < r ∧ G.tube c (t, w) = p ∧
        ∀ (v v' : ℝ × ℂ) (a a' : E₃),
          μ (p, z) ![(tubeDeriv (G.tube c) (t, w) v, a), (tubeDeriv (G.tube c) (t, w) v', a')] =
            b z ![a, a'] + (-v.1 / (2 * π) * β z ![a'] - -v'.1 / (2 * π) * β z ![a]) := by
  obtain ⟨V, ν, hV, htV, hν, -, hval⟩ := G.exists_coreAngleForm hc t₀ hr
  have hVZ : IsOpen (V ×ˢ Z) := hV.prod hZ
  set μ : (q : N × N) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ :=
    pullback I₂ (𝓡 3) Prod.snd b + crossWedge ν β with hμ
  have hμv : ∀ (p z : N) (x a x' a' : E₃), μ (p, z) ![(x, a), (x', a')] =
      b z ![a, a'] + (ν p ![x] * β z ![a'] - ν p ![x'] * β z ![a]) := by
    intro p z x a x' a'
    rw [hμ, Pi.add_apply, ContinuousAlternatingMap.add_apply, crossWedge_apply_pair, pullback_apply,
      mfderiv_snd]
    exact congrArg (fun r => r + _) (congrArg (b z) (funext fun i => by fin_cases i <;> rfl))
  refine ⟨V, μ, hV, htV, (hb.pullback hVZ (fun _ _ => contMDiffAt_snd) fun _ hq => hq.2).add
    (hν.crossWedge hV hZ hβ), fun x y hx hy hxy hq => ?_, fun p hp z hz => ?_⟩
  · obtain ⟨t, w, hw, he, hv⟩ := hval _ hq.1
    obtain ⟨θ, z, -, hzw, hz0, hnm, hmap, hvec⟩ :=
      G.exists_coordinates hc (mem_image_of_mem _ hx) he
    obtain rfl := G.injOn_map hnm hx hmap
    refine ext_pairs fun a b' a' b'' => ?_
    obtain ⟨v, u, hva, hu, hua⟩ := hvec a
    obtain ⟨v', u', hva', hu', hua'⟩ := hvec a'
    obtain ⟨d, rfl⟩ := (G.bijective_mfderiv_map hy).2 b'
    obtain ⟨d', rfl⟩ := (G.bijective_mfderiv_map hy).2 b''
    refine (hμv _ _ _ _ _ _).trans ?_
    have hp := G.pushPairs_pair (α := α) hx hy (tubeDeriv (κ c) (θ, z) u) d
      (tubeDeriv (κ c) (θ, z) u') d'
    rw [hua, hua'] at hp
    refine Eq.trans ?_ hp.symm
    rw [h θ z hz0 (hzw ▸ hw) hnm y hy hq.2 hxy u u' d d', hu, hu', ← hva, ← hva']
    refine congrArg₂ (fun r s : ℝ => _ + (r * _ - s * _)) ?_ ?_
    exacts [hv v, hv v']
  · obtain ⟨t, w, hw, he, hv⟩ := hval p hp
    exact ⟨t, w, hw, he, fun v v' a a' => by rw [hμv, hv, hv]⟩

/-- **Extension over the new cores.**  An antisymmetric closed form on pairs off the cores with
tube parts near every pair with first point on a new core extends to a smooth closed antisymmetric
form. -/
theorem exists_pairExtension (hW : IsOpen W) (hα : IsSmoothFormOn I₂ W α)
    (hdα : ∀ p ∈ W, extDeriv I₂ α p = 0)
    (hanti : ∀ p ∈ W, pullback I₂ I₂ Prod.swap α p = -α p)
    {Y : Set (N × N)} (hY : IsOpen Y) (hYswap : ∀ p ∈ Y, p.swap ∈ Y)
    (hold : ∀ x y, x ∉ coresOn κ I → y ∉ coresOn κ I → (G.map x, G.map y) ∈ Y → (x, y) ∈ W)
    (hr : 0 < r)
    (hmodel : ∀ c ∈ I, ∀ (t : ℝ) (z : N), (G.tube c (t, 0), z) ∈ Y →
      ∃ (Z : Set N) (b : (y : N) → TangentSpace (𝓡 3) y [⋀^Fin 2]→L[ℝ] ℝ)
        (β : (y : N) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ), IsOpen Z ∧ z ∈ Z ∧
        IsSmoothFormOn (𝓡 3) Z b ∧ IsSmoothFormOn (𝓡 3) Z β ∧ G.HasTubeParts α W r c Z b β) :
    ∃ η : (q : N × N) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ, IsSmoothFormOn I₂ Y η ∧
      (∀ q ∈ Y, extDeriv I₂ η q = 0) ∧ (∀ q ∈ Y, pullback I₂ I₂ Prod.swap η q = -η q) ∧
      ∀ q ∈ Y, q.1 ∈ G.oldImage → q.2 ∈ G.oldImage → η q = G.pushPairs α q := by
  set C := (coresOn κ I)ᶜ ×ˢ (coresOn κ I)ᶜ with hC
  set K := (G.oldImage ×ˢ G.oldImage)ᶜ with hK
  have hKc : IsClosed K := (G.isOpen_oldImage.prod G.isOpen_oldImage).isClosed_compl
  have hKd : Dense Kᶜ := by rw [hK, compl_compl]; exact G.dense_oldImage.prod G.dense_oldImage
  set W' := W ∩ (C ∩ Prod.map G.map G.map ⁻¹' Y)
  have hW' : IsOpen W' := hW.inter ((continuousOn_of_forall_continuousAt fun q hq =>
    (G.contMDiffAt_prodMap_map hq).continuousAt).isOpen_inter_preimage
      (G.isClosed_cores.isOpen_compl.prod G.isClosed_cores.isOpen_compl) hY)
  have hWc : W' ⊆ C := fun q hq => hq.2.1
  have hrep : ∀ q ∈ Y, q.1 ∈ G.oldImage → q.2 ∈ G.oldImage →
      ∃ p ∈ W', Prod.map G.map G.map p = q := by
    rintro ⟨_, _⟩ hq ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨(x, y), ⟨hold x y hx hy hq, ⟨hx, hy⟩, hq⟩, rfl⟩
  have hYK : ∀ q ∈ Y \ K, ∃ p ∈ W', Prod.map G.map G.map p = q := fun q hq =>
    hrep q hq.1 (not_not.1 hq.2).1 (not_not.1 hq.2).2
  have hpush : IsSmoothFormOn I₂ (Y \ K) (G.pushPairs α) := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := hYK q hq
    exact G.isSmoothFormOn_pushPairs hW' hWc (hα.mono inter_subset_left) _ (mem_image_of_mem _ hp)
  have hswap : ∀ q ∈ Y \ K, pullback I₂ I₂ Prod.swap (G.pushPairs α) q = -G.pushPairs α q := by
    intro q hq
    obtain ⟨⟨x, y⟩, hp, rfl⟩ := hYK q hq
    exact G.pushPairs_swap hp.2.1.1 hp.2.1.2 (hanti _ hp.1)
  have hfirst : ∀ q ∈ Y, q.1 ∉ G.oldImage → ∃ (U : Set (N × N))
      (μ : (q : N × N) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ), IsOpen U ∧ q ∈ U ∧
      IsSmoothFormOn I₂ U μ ∧ ∀ p ∈ (U ∩ Y) \ K, μ p = G.pushPairs α p := by
    intro q hq h1
    obtain ⟨c, hc, t, ht⟩ := G.exists_core_eq h1
    obtain ⟨Z, b, β, hZ, hzZ, hb, hβ, hparts⟩ := hmodel c hc t q.2 (ht.symm ▸ hq)
    obtain ⟨V, μ, hV, htV, hμ, hμe, -⟩ := G.exists_pairModel hc t hr hZ hb hβ hparts
    refine ⟨V ×ˢ Z, μ, hV.prod hZ, ⟨ht ▸ htV, hzZ⟩, hμ, fun p hp => ?_⟩
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hYK p ⟨hp.1.2, hp.2⟩
    exact hμe x y hxy.2.1.1 hxy.2.1.2 hxy.1 hp.1.1
  have hloc : ∀ q ∈ K ∩ Y, ∃ (U : Set (N × N))
      (μ : (q : N × N) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ), IsOpen U ∧ q ∈ U ∧
      IsSmoothFormOn I₂ U μ ∧ ∀ p ∈ (U ∩ Y) \ K, μ p = G.pushPairs α p := by
    intro q hq
    by_cases h1 : q.1 ∈ G.oldImage
    swap
    · exact hfirst q hq.2 h1
    have h2 : q.2 ∉ G.oldImage := fun h2 => hq.1 ⟨h1, h2⟩
    obtain ⟨U, μ, hU, hqU, hμ, hμe⟩ := hfirst q.swap (hYswap q hq.2) h2
    refine ⟨Prod.swap ⁻¹' U, (-1 : ℝ) • pullback I₂ I₂ Prod.swap μ, hU.preimage continuous_swap,
      hqU, (hμ.pullback (hU.preimage continuous_swap) (fun z _ => contMDiff_swap z)
        fun _ hz => hz).smul _, fun p hp => ?_⟩
    have hp' : p.swap ∈ (U ∩ Y) \ K :=
      ⟨⟨hp.1.1, hYswap p hp.1.2⟩, fun hk => hp.2 fun h => hk ⟨h.2, h.1⟩⟩
    rw [Pi.smul_apply, neg_one_smul]
    refine neg_eq_iff_eq_neg.2 ((?_ : _ = pullback I₂ I₂ Prod.swap (G.pushPairs α) p).trans
      (hswap p ⟨hp.1.2, hp.2⟩))
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply, pullback_apply, hμe _ hp']
  obtain ⟨η, hη, hdη, hηe⟩ := exists_extend_form (I := I₂) hY hKc hKd hpush
    (fun q hq => by
      obtain ⟨p, hp, rfl⟩ := hYK q hq
      exact G.extDeriv_pushPairs hW' hWc (hα.mono inter_subset_left) hp (hdα p hp.1))
    hloc
  refine ⟨η, hη, hdη, fun q hq => ?_, fun q hq h1 h2 => hηe q ⟨hq, not_not.2 ⟨h1, h2⟩⟩⟩
  refine (hη.pullback hY (fun z _ => contMDiff_swap z) hYswap).eqOn_of_dense
    (η' := (-η)) (by rw [← neg_one_smul ℝ η]; exact hη.smul _) hY hKd (fun p hp => ?_) hq
  have hp' : p.swap ∈ Y \ K := ⟨hYswap p hp.1, fun hk => hp.2 fun h => hk ⟨h.2, h.1⟩⟩
  refine (ContinuousAlternatingMap.ext fun v => ?_).trans ((hswap p hp).trans
    (congrArg Neg.neg (hηe p hp).symm))
  rw [pullback_apply, pullback_apply, hηe _ hp']

end Manifold3.ParallelGluing

end
