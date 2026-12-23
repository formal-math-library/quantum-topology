/-
The normal form of a propagator shaped along the solid tori of the leaves and nodes.
-/
import Canon.Lemmas.Manifold.Propagator.Faces
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.ChangedExtension
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.TubeShape

/-!
# The normal form of a shaped propagator

Let the changed components be paired as leaves `L a` and nodes `K a`.  Let a closed antisymmetric
two-form on pairs of distinct finite points be shaped along their solid tori, with the form `ψ a`
along `L a` and the form `φ a` along `K a`, and along pairs of them.  If `φ a` is the angular form
of the meridian on `K a`, `s a` times that of the core on `L a` and zero on the others, and `ψ a`
is the angular form of the meridian plus `k a a` times that of the core on `L a` and multiples of
that of the core on the others, with the numbers `k a b` and `s a δ`, then the two-form is in
normal form.

## Main definitions and results

* `Manifold.slice`: the slice of a two-form on pairs at a first point.
* `Manifold3.TubeNormalForm.of_shaped`: **the normal form**.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)
/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M]

/-- The slice of a two-form on pairs at the first point `x`. -/
def slice (η : (q : M × M) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ) (x : M) :
    (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 2]→L[ℝ] ℝ :=
  pullback (𝓡 3) I₂ (fun y : M => (x, y)) η

/-- The values of the slice. -/
theorem slice_apply (η : (q : M × M) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ) (x y : M)
    (a a' : E₃) : slice η x y ![a, a'] = η (x, y) ![(0, a), (0, a')] := by
  rw [slice, pullback_apply, mfderiv_prod_right]
  exact congrArg (η (x, y)) (funext fun i => by fin_cases i <;> rfl)

end Manifold

namespace Manifold3.TubeNormalForm

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)
/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E₃ M]
  [IsManifold (𝓡 3) ∞ M] {ι : Type*} [DecidableEq ι] {A : Type*} [Fintype A]
  {κ : ι → ℝ × ℂ → M} {e : E₃ → M} {n : ℕ} {Lk : Knot.Link (𝓡 3) M n}
  {η : (q : M × M) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ} {r : ℝ}
  {s : A → ℝ} {k : A → A → ℝ} {φ ψ : A → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [DecidableEq ι] in
/-- Solid tori which agree near a point have the same derivative there. -/
theorem tubeDeriv_eq_of_eqOn {T : Knot.Tube Lk} {j : Fin n} {c : ι}
    (hT : ∀ t w, ‖w‖ < r → T j (t, w) = κ c (t, w)) {t : ℝ} {w : ℂ} (hw : ‖w‖ < r) :
    tubeDeriv (κ c) (t, w) = T.deriv j (t, w) := by
  have he : κ c =ᶠ[𝓝 (t, w)] T j :=
    eventually_of_mem ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds hw)
      fun q hq => (hT q.1 q.2 hq).symm
  rw [tubeDeriv, Knot.Tube.deriv, he.mfderiv_eq, ← modelWithCornersSelf_prod,
    ← chartedSpaceSelf_prod]

/-- **The normal form of a shaped form.**  With `γ c` the form along `c` and `b c` the slice at
the base point of the core of `c`. -/
theorem of_shaped [DecidableEq A] {L K : A → ι} {I : Set ι} (hL : Injective L) (hK : Injective K)
    (hLK : ∀ a b, L a ≠ K b) (hI : ∀ c, c ∈ I ↔ (∃ a, L a = c) ∨ ∃ a, K a = c)
    (hr : 0 < r) (hs : ∀ a, s a * s a = 1) (hk : ∀ a b, k a b = k b a)
    (hη : IsSmoothFormOn I₂ (finitePairs e) η) (hdη : ∀ q ∈ finitePairs e, extDeriv I₂ η q = 0)
    (hanti : ∀ q ∈ finitePairs e, pullback I₂ I₂ Prod.swap η q = -η q)
    (T : Knot.Tube Lk) (j : ι → Fin n) (hT : ∀ c ∈ I, ∀ t w, ‖w‖ < r → T (j c) (t, w) = κ c (t, w))
    (hinf : ∀ c ∈ I, ∀ t, κ c (t, 0) ≠ e 0)
    (hφ : ∀ a, IsSmoothFormOn (𝓡 3) (finiteComplement κ I (e 0)) (φ a))
    (hψ : ∀ a, IsSmoothFormOn (𝓡 3) (finiteComplement κ I (e 0)) (ψ a))
    (hdφ : ∀ a, ∀ x ∈ finiteComplement κ I (e 0), extDeriv (𝓡 3) (φ a) x = 0)
    (hdψ : ∀ a, ∀ x ∈ finiteComplement κ I (e 0), extDeriv (𝓡 3) (ψ a) x = 0)
    (hφv : ∀ a, ∀ c ∈ I, HasTubeValues (κ c) r (φ a) (if c = K a then 1 else 0)
      (if c = L a then s a else 0))
    (hψL : ∀ a b, HasTubeValues (κ (L b)) r (ψ a) (if b = a then 1 else 0) (k a b))
    (hψK : ∀ a b, HasTubeValues (κ (K b)) r (ψ a) 0 (if b = a then s a else 0))
    (γ : ι → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (hγL : ∀ a, ∀ y ∈ farRegion κ I (e 0) r (L a), γ (L a) y = ψ a y)
    (hγK : ∀ a, ∀ y ∈ farRegion κ I (e 0) r (K a), γ (K a) y = φ a y)
    (hshape : ∀ c ∈ I, T.IsTubeShaped (j c) r (farRegion κ I (e 0) r c) η (γ c))
    (hpair : ∀ c ∈ I, ∀ d ∈ I, c ≠ d → ∃ x : ℝ, T.IsPairShaped (j c) (j d) r η x) :
    TubeNormalForm κ I (e 0) r η s k φ ψ (fun a c => if c = K a then 1 else 0)
      (fun a c => if c = L a then s a else 0) (fun a c => if c = L a then 1 else 0)
      (fun a c => if c = K a then s a else ∑ b, if c = L b then k a b else 0) γ
      fun c => slice η (T (j c) (0, 0)) := by
  classical
  have hsum : ∀ a b, (∑ b', if L b = L b' then k a b' else 0) = k a b := fun a b => by
    simp [hL.eq_iff]
  have hsum0 : ∀ a b, (∑ b', if K b = L b' then k a b' else 0) = 0 := fun a b => by
    simp [fun b' => Ne.symm (hLK b' b)]
  have hbase : ∀ c ∈ I, T (j c) (0, 0) = κ c (0, 0) := fun c hc => hT c hc 0 0 (by simpa using hr)
  have hfinite : ∀ c ∈ I, MapsTo (fun y : M => (T (j c) (0, 0), y)) (farRegion κ I (e 0) r c)
      (finitePairs e) := fun c hc y hy =>
    ⟨fun he => hy.2 ⟨(0, 0), by simp [hr.le], (hbase c hc).symm.trans he⟩,
      hbase c hc ▸ hinf c hc 0, fun he => hy.1 (Or.inr he)⟩
  have hsub : finiteComplement κ I (e 0) ×ˢ finiteComplement κ I (e 0) \ {q | q.1 = q.2} ⊆
      finitePairs e := fun q hq =>
    ⟨hq.2, fun he => hq.1.1 (Or.inr he), fun he => hq.1.2 (Or.inr he)⟩
  refine
    { pos := hr
      infinity := fun he => ?_
      symm := hk
      smooth := hη.mono hsub
      closed := fun q hq => hdη q (hsub hq)
      anti := fun q hq => hanti q (hsub hq)
      smooth_φ := hφ
      smooth_ψ := hψ
      closed_φ := hdφ
      closed_ψ := hdψ
      values_φ := hφv
      values_ψ := fun a c hc => ?_
      smooth_part := fun c hc x hx => ?_
      closed_part := fun c hc x hx => ?_
      part_eq_zero := fun c hc d hd hcd θ z hz hzr => ?_
      normal := fun c hc θ z hz hzr y hy u u' a a' => ?_
      cancel := fun c hc y hy v => ?_
      rest_core := fun c hc d hd hcd => ?_ }
  · obtain ⟨c, hc, t, ht⟩ := mem_coresOn.1 he
    exact hinf c hc t ht
  · rcases (hI c).1 hc with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · simpa [hsum, hLK, hL.eq_iff] using hψL a b
    · simpa [hsum0, hK.eq_iff, Ne.symm (hLK a b)] using hψK a b
  · have hs : ContMDiffAt (𝓡 3) I₂ ∞ (fun y : M => (T (j c) (0, 0), y)) x :=
      contMDiffAt_const.prodMk contMDiffAt_id
    exact contDiffWithinAt_formInChart_pullback
      (Eventually.of_forall fun y => (contMDiff_const.prodMk contMDiff_id) y)
      (hη _ (hfinite c hc hx))
  · have hg : ContMDiff (𝓡 3) I₂ ∞ (fun y : M => (T (j c) (0, 0), y)) :=
      contMDiff_const.prodMk contMDiff_id
    have hFo : IsOpen (finitePairs e) := isOpen_finitePairs e
    rw [slice, hη.extDeriv_pullback (hFo.preimage hg.continuous) (fun y _ => hg y)
      (mapsTo_preimage _ _) (hfinite c hc hx)]
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply, hdη _ (hfinite c hc hx)]
    rfl
  · obtain ⟨x, hx⟩ := hpair c hc d hd hcd
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [show v = ![v 0, v 1] from funext fun i => by fin_cases i <;> rfl]
    refine (slice_apply η _ _ _ _).trans ?_
    have hbij : Function.Surjective (T.deriv (j d) (θ, z)) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (T.deriv (j d) (θ, z)).toLinearMap) (by simp [Complex.finrank_real_complex])).1
        (T.mfderiv_injective (j d) (θ, z))
    obtain ⟨a, ha⟩ := hbij (v 0)
    obtain ⟨a', ha'⟩ := hbij (v 1)
    have h := hx (0, 0) (θ, z) (by simpa using hr) hzr (0, a) (0, a')
    rw [hT d hd θ z hzr, ha, ha', map_zero] at h
    simpa using h
  · have h := hshape c hc θ z hzr y hy (u, a) (u', a')
    rw [hT c hc θ z hzr, ← tubeDeriv_eq_of_eqOn (hT c hc) hzr] at h
    rw [h, slice_apply]
    ring
  · rcases (hI c).1 hc with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · refine Eq.trans ?_ (tubeRest_leaf_core (s := s) (k := k) (φ := φ) (ψ := ψ) (y := y) b ![v] (hs b))
      simp only [hγL b y hy, hL.eq_iff, hLK, if_false, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      refine congrArg₂ (fun m m' : A → ℝ => _ + tubeRest s k φ ψ m m' y ![v]) ?_ ?_ <;> funext a
      · simp only [eq_comm]
      · exact hk a b
    · refine Eq.trans ?_ (tubeRest_node_core (s := s) (k := k) (φ := φ) (ψ := ψ) (y := y) b ![v] (hs b))
      simp only [hγK b y hy, hK.eq_iff, Ne.symm (hLK _ b), if_false, Finset.sum_const_zero]
      refine congrArg₂ (fun m m' : A → ℝ => _ + tubeRest s k φ ψ m m' y ![v]) rfl ?_
      funext a
      simp only [eq_comm]
  · rcases (hI c).1 hc with ⟨a₀, rfl⟩ | ⟨a₀, rfl⟩ <;> rcases (hI d).1 hd with ⟨b₀, rfl⟩ | ⟨b₀, rfl⟩
    · have hne : a₀ ≠ b₀ := fun e => hcd (congrArg L e)
      simp [hL.eq_iff, hLK, hne]
    · simp [hL.eq_iff, hLK, fun x => Ne.symm (hLK x b₀)]
    · simp only [hK.eq_iff, hL.eq_iff, hLK, fun x => Ne.symm (hLK x a₀), if_false, mul_ite,
        ite_mul, mul_zero, zero_mul, mul_one, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      simp [mul_comm, mul_left_comm]
      linear_combination (s a₀ * k a₀ b₀) * hs b₀
    · have hne : a₀ ≠ b₀ := fun e => hcd (congrArg K e)
      simp [hK.eq_iff, fun x => Ne.symm (hLK x a₀), fun x => Ne.symm (hLK x b₀), hne]

end Manifold3.TubeNormalForm

end
