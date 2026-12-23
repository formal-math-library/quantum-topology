import Canon.CategoryTheory.Tricategory.ProgressiveDiagram
import Canon.Lemmas.Tricategory.GraphStratification
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.Topology

/-!
# Progressive stratifications are stratifications by local graphs

In a progressive stratification of the cube every stratum is near each of its points the graph of
a smooth function of its last coordinates, by the inverse function theorem. Conversely, a
stratification by local graphs is a progressive stratification in the sense of submanifold
equations.
-/

open Set Topology Filter Metric
open scoped ContDiff unitInterval

noncomputable section

namespace CategoryTheory

variable {n : ℕ}

namespace CubeStratification

variable (S : CubeStratification n)

/-- Every point lies in a stratum. -/
theorem exists_mem (p : Fin n → I) : ∃ i, p ∈ S.stratum i :=
  mem_iUnion.1 (S.iUnion_eq.symm ▸ mem_univ p)

/-- The dimension of the stratum through a point. -/
def dimAt (p : Fin n → I) : ℕ :=
  S.dim (S.exists_mem p).choose

variable {S} {i j : S.ι} {p q : Fin n → I}

/-- Only one stratum passes through a point. -/
theorem eq_of_mem (hi : p ∈ S.stratum i) (hj : p ∈ S.stratum j) : i = j :=
  by_contra fun h => Set.disjoint_left.1 (S.pairwise_disjoint h) hi hj

/-- The dimension at a point of a stratum is that of the stratum. -/
theorem dimAt_eq (h : p ∈ S.stratum i) : S.dimAt p = S.dim i :=
  congrArg S.dim (eq_of_mem (S.exists_mem p).choose_spec h)

/-- The union of the strata of one dimension is the level set of the dimension. -/
theorem mem_ofDim {j : ℕ} : p ∈ S.ofDim j ↔ S.dimAt p = j := by
  simp only [ofDim, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨i, rfl, hp⟩
    exact dimAt_eq hp
  · intro h
    exact ⟨_, h, (S.exists_mem p).choose_spec⟩

/-- A point in the closure of a stratum of its own dimension lies in that stratum. -/
theorem mem_of_mem_closure (h : p ∈ closure (S.stratum i)) (hd : S.dimAt p = S.dim i) :
    p ∈ S.stratum i := by
  obtain ⟨J, hJ, hlt⟩ := S.closure_eq i
  rw [hJ] at h
  obtain ⟨l, hl, hpl⟩ := mem_iUnion₂.1 h
  by_contra hne
  have := hlt l hl fun e => hne (e ▸ hpl)
  rw [dimAt_eq hpl] at hd
  omega

/-- The strata are the components of the level sets of the dimension. -/
theorem dimStratum_dimAt (h : p ∈ S.stratum i) : dimStratum S.dimAt p = S.stratum i := by
  have := S.finite
  refine Subset.antisymm (fun q hq => ?_) ((S.isConnected
    i).isPreconnected.subset_connectedComponentIn
    h fun r hr => (dimAt_eq hr).trans (dimAt_eq h).symm)
  set C := dimStratum S.dimAt p with hC
  have hCd : ∀ r ∈ C, S.dimAt r = S.dim i := fun r hr =>
    (IsGraphStratification.dim_eq_of_mem_dimStratum hr).trans (dimAt_eq h)
  set R : Set (Fin n → I) := ⋃ l ∈ {l | S.dim l = S.dim i ∧ l ≠ i}, closure (S.stratum l) with hR
  have hcover : C ⊆ closure (S.stratum i) ∪ R := fun r hr => by
    obtain ⟨l, hl⟩ := S.exists_mem r
    by_cases e : l = i
    · exact .inl (subset_closure (e ▸ hl))
    · exact .inr (mem_iUnion₂.2 ⟨l, ⟨(dimAt_eq hl).symm.trans (hCd r hr), e⟩, subset_closure hl⟩)
  have hne : ∀ r ∈ C, r ∈ R → r ∉ closure (S.stratum i) := fun r hr hrR hri => by
    obtain ⟨l, ⟨hl, hli⟩, hrl⟩ := mem_iUnion₂.1 hrR
    exact hli (eq_of_mem (mem_of_mem_closure hrl ((hCd r hr).trans hl.symm))
      (mem_of_mem_closure hri (hCd r hr)))
  refine mem_of_mem_closure ((hcover hq).resolve_right fun hqR => ?_) (hCd q hq)
  obtain ⟨r, hr, hri, hrR⟩ := isPreconnected_closed_iff.1
    (isPreconnected_connectedComponentIn (F := {r | S.dimAt r = S.dimAt p}) (x := p))
    (closure (S.stratum i)) R isClosed_closure
    ((Set.toFinite _).isClosed_biUnion fun _ _ => isClosed_closure) hcover
    ⟨p, IsGraphStratification.mem_dimStratum p, subset_closure h⟩ ⟨q, hq, hqR⟩
  exact hne r hr hrR hri

/-- Regularity is automatic for vertices and for open strata. -/
theorem isRegularAt_of_dim (i : S.ι) (h : S.dim i = 0 ∨ S.dim i = n) : S.IsRegularAt i := by
  intro p hp
  obtain ⟨U, g, hg⟩ := S.exists_equation i p hp
  refine ⟨U, g, hg, fun v hv hv' => ?_⟩
  rcases h with h | h
  · have hs : Function.Surjective (fderiv ℝ g fun k => (p k : ℝ)) := fun w =>
      let ⟨u, hu, _⟩ := hg.2.2.2.1 _ hg.2.1 w; ⟨u, hu⟩
    have hf : Module.finrank ℝ (Fin n → ℝ) = Module.finrank ℝ (Fin (n - S.dim i) → ℝ) := by
      simp [h]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf).2 hs
      (hv.trans (map_zero _).symm)
  · exact funext fun k => hv' k (by omega)

/-- A progressive stratification is a stratification by local graphs over the last coordinates. -/
theorem isGraphStratification (hb : S.HasProgressiveBoundary) (hr : ∀ i, S.IsRegularAt i) :
    IsGraphStratification S.dimAt := by
  refine IsGraphStratification.intro ?dim_le ?finite_strata ?frontier ?exists_graph ?boundary
  case dim_le =>
    intro p
    rw [dimAt]
    exact S.dim_le _
  case finite_strata =>
    have := S.finite
    refine (finite_range S.stratum).subset ?_
    rintro _ ⟨p, rfl⟩
    obtain ⟨i, hi⟩ := S.exists_mem p
    exact ⟨i, (dimStratum_dimAt hi).symm⟩
  case frontier =>
    intro p q
    obtain ⟨i, hi⟩ := S.exists_mem p
    obtain ⟨j, hj⟩ := S.exists_mem q
    rw [dimStratum_dimAt hi, dimStratum_dimAt hj, dimAt_eq hi, dimAt_eq hj]
    rintro ⟨z, hzi, hzj⟩
    obtain ⟨J, hJ, hlt⟩ := S.closure_eq j
    rw [hJ] at hzj ⊢
    obtain ⟨l, hl, hzl⟩ := mem_iUnion₂.1 hzj
    obtain rfl := eq_of_mem hzl hzi
    exact ⟨(eq_or_ne l j).elim (fun e => (congrArg S.dim e).le) fun e => (hlt l hl e).le,
      subset_biUnion_of_mem (u := S.stratum) hl⟩
  case boundary =>
    intro p k hk
    obtain ⟨i, hi⟩ := S.exists_mem p
    rw [dimAt_eq hi] at hk
    have key : ¬ (p k = 0 ∨ p k = 1) := fun h => by
      rcases h with h | h
      · exact (((hb i p hi).1 ⟨k, .inl h⟩).1 k hk).1 h
      · exact (((hb i p hi).1 ⟨k, .inr h⟩).1 k hk).2 h
    exact ⟨(p k).2.1.lt_of_ne fun e => key (.inl (Subtype.ext e.symm)),
      (p k).2.2.lt_of_ne fun e => key (.inr (Subtype.ext e))⟩
  case exists_graph =>
    intro p
    have := S.finite
    obtain ⟨i, hi⟩ := S.exists_mem p
    rw [dimAt_eq hi]
    obtain ⟨U, g, ⟨hUo, hpU, hg, -, hiff⟩, hker⟩ := hr i p hi
    set x₀ : Fin n → ℝ := fun k => (p k : ℝ)
    set F : (Fin n → ℝ) → Fin n → ℝ := fun x k => if h : k.val < (n - S.dim i) then g x ⟨k, h⟩ else
      x k
    set D : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] Fin n → ℝ := fun x =>
      ContinuousLinearMap.pi fun k => if h : k.val < (n - S.dim i) then
        (ContinuousLinearMap.proj ⟨k, h⟩).comp (fderiv ℝ g x) else ContinuousLinearMap.proj k
    have hFs : ContDiffOn ℝ ∞ F U := contDiffOn_pi.2 fun k => by
      by_cases h : k.val < (n - S.dim i)
      · simpa only [F, dif_pos h] using contDiffOn_pi.1 hg ⟨k, h⟩
      · simpa only [F, dif_neg h] using (contDiff_apply ℝ ℝ k).contDiffOn
    have hFD : ∀ x ∈ U, HasFDerivAt F (D x) x := fun x hx => by
      refine hasFDerivAt_pi'' fun k => ?_
      simp only [D, ContinuousLinearMap.proj_pi]
      by_cases h : k.val < (n - S.dim i)
      · simp only [F, dif_pos h]
        exact (hasFDerivAt_apply (𝕜 := ℝ) (⟨k, h⟩ : Fin (n - S.dim i)) (g x)).comp x
          (((hg.differentiableOn (by simp)) x hx).differentiableAt (hUo.mem_nhds hx)).hasFDerivAt
      · simp only [F, dif_neg h]
        exact hasFDerivAt_apply k x
    have hinj : Function.Injective (D x₀) := (injective_iff_map_eq_zero _).2 fun v hv => by
      refine hker v (funext fun k => ?_) fun k hk => ?_
      · have := congrFun hv ⟨k, k.2.trans_le (Nat.sub_le _ _)⟩
        simpa [D, k.2] using this
      · have := congrFun hv k
        have hk' : ¬ k.val < (n - S.dim i) := by omega
        simpa [D, hk'] using this
    obtain ⟨D', hD'⟩ : ∃ D' : (Fin n → ℝ) ≃L[ℝ] Fin n → ℝ, (D' : (Fin n → ℝ) →L[ℝ] _) = D x₀ :=
      ⟨(LinearEquiv.ofInjectiveEndo (D x₀).toLinearMap hinj).toContinuousLinearEquiv, rfl⟩
    have hFat : ContDiffAt ℝ ∞ F x₀ := hFs.contDiffAt (hUo.mem_nhds hpU)
    have hF₀ : HasFDerivAt F (D' : (Fin n → ℝ) →L[ℝ] _) x₀ := hD' ▸ hFD x₀ hpU
    set e := hFat.toOpenPartialHomeomorph F hF₀ (by simp)
    have he : (e : (Fin n → ℝ) → Fin n → ℝ) = F := rfl
    set G := e.symm
    set z : (Fin n → ℝ) → Fin n → ℝ := fun x k => if k.val < (n - S.dim i) then 0 else x k
    have hzs : ContDiff ℝ ∞ z := contDiff_pi.2 fun k => by
      by_cases h : k.val < (n - S.dim i)
      · simp only [z, if_pos h]; exact contDiff_const
      · simp only [z, if_neg h]; exact contDiff_apply ℝ ℝ k
    have hFz : F x₀ = z x₀ := funext fun k => by
      by_cases h : k.val < (n - S.dim i)
      · have := congrFun ((hiff p hpU).1 hi) ⟨k, h⟩
        simpa [F, z, h] using this
      · simp [F, z, h]
    have hx₀s : x₀ ∈ e.source := hFat.mem_toOpenPartialHomeomorph_source hF₀ (by simp)
    have hz₀t : z x₀ ∈ e.target :=
      hFz ▸ hFat.image_mem_toOpenPartialHomeomorph_target hF₀ (by simp)
    have hGz : G (z x₀) = x₀ := by rw [← hFz, ← he]; exact e.left_inv hx₀s
    have hinv : ∀ᶠ x in 𝓝 x₀, x ∈ U ∧ ∃ E : (Fin n → ℝ) ≃L[ℝ] Fin n → ℝ,
        (E : (Fin n → ℝ) →L[ℝ] _) = fderiv ℝ F x := by
      have hc : ContinuousAt (fderiv ℝ F) x₀ :=
        (hFs.continuousOn_fderiv_of_isOpen hUo (by simp)).continuousAt (hUo.mem_nhds hpU)
      exact (hUo.eventually_mem hpU).and (hc.eventually
        (show range ((↑) : ((Fin n → ℝ) ≃L[ℝ] Fin n → ℝ) → _) ∈ 𝓝 (fderiv ℝ F x₀) by
          rw [(hFD x₀ hpU).fderiv, ← hD']; exact ContinuousLinearEquiv.nhds D'))
    have hGat : ∀ᶠ y in 𝓝 (z x₀), y ∈ e.target ∧ G y ∈ U ∧ ContDiffAt ℝ ∞ G y := by
      have hc : ContinuousAt G (z x₀) := e.continuousAt_symm hz₀t
      filter_upwards [e.open_target.eventually_mem hz₀t,
        hc.eventually (hGz.symm ▸ hinv)] with y hy ⟨hyU, E, hE⟩
      refine ⟨hy, hyU, e.contDiffAt_symm (f₀' := E) hy ?_ (hFs.contDiffAt (hUo.mem_nhds hyU))⟩
      rw [hE, he]
      exact ((hFD _ hyU).differentiableAt).hasFDerivAt
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hGat
    set φ : ContDiffBump (z x₀) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
    set G' : (Fin n → ℝ) → Fin n → ℝ := fun y => φ y • G y
    have hG's : ContDiff ℝ ∞ G' := contDiff_iff_contDiffAt.2 fun y => by
      by_cases hy : y ∈ ball (z x₀) ε
      · exact φ.contDiff.contDiffAt.smul (hball y hy).2.2
      · refine (contDiffAt_const (c := (0 : Fin n → ℝ))).congr_of_eventuallyEq ?_
        have : y ∉ tsupport φ := fun h => hy
          ((closedBall_subset_ball (show ε / 2 < ε by linarith)) (φ.tsupport_eq ▸ h))
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 this] with y' hy'
        simp [G', hy']
    have hG'z : ∀ᶠ y in 𝓝 (z x₀), G' y = G y := by
      filter_upwards [φ.eventuallyEq_one] with y hy
      simp [G', hy]
    refine ⟨fun x => G' (z x), hG's.comp hzs, fun x y hxy => ?_, ?_⟩
    · refine congrArg G' (funext fun k => ?_)
      by_cases h : k.val < (n - S.dim i)
      · simp [z, h]
      · simpa [z, h] using hxy k (by omega)
    have hι : Continuous fun q : Fin n → I => fun k => (q k : ℝ) := by fun_prop
    have hzc : Tendsto (fun q : Fin n → I => z fun k => (q k : ℝ)) (𝓝 p) (𝓝 (z x₀)) :=
      (hzs.continuous.comp hι).tendsto p
    have hsame : ∀ᶠ q in 𝓝 p, S.dimAt q = S.dim i → q ∈ S.stratum i := by
      have : ∀ᶠ q in 𝓝 p, ∀ l ∈ {l | S.dim l = S.dim i ∧ l ≠ i}, q ∉ S.stratum l :=
        (Set.toFinite _).eventually_all.2 fun l hl => by
          have hp : p ∉ closure (S.stratum l) := fun h =>
            hl.2 (eq_of_mem (mem_of_mem_closure h ((dimAt_eq hi).trans hl.1.symm)) hi)
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hp] with q hq hql
          exact hq (subset_closure hql)
      filter_upwards [this] with q hq hd
      obtain ⟨l, hl⟩ := S.exists_mem q
      by_cases e : l = i
      · exact e ▸ hl
      · exact absurd hl (hq l ⟨(dimAt_eq hl).symm.trans hd, e⟩)
    filter_upwards [hι.continuousAt.eventually (hUo.eventually_mem hpU),
      hι.continuousAt.eventually (e.open_source.eventually_mem hx₀s),
      hzc.eventually hG'z, hzc.eventually hGat, hsame] with q hqU hqs hq' hqG hqi
    have hqt := hqG.1
    have hright : F (G (z fun k => (q k : ℝ))) = z fun k => (q k : ℝ) := by
      rw [← he]; exact e.right_inv hqt
    rw [hq']
    refine ⟨fun hd k _ => ?_, fun hk => ?_⟩
    · have hF : F (fun k => (q k : ℝ)) = z fun k => (q k : ℝ) := funext fun l => by
        by_cases h : l.val < (n - S.dim i)
        · have := congrFun ((hiff q hqU).1 (hqi hd)) ⟨l, h⟩
          simpa [F, z, h] using this
        · simp [F, z, h]
      rw [← hF, ← he]
      exact (congrFun (e.left_inv hqs) k).symm
    · have hq : (fun k => (q k : ℝ)) = G (z fun k => (q k : ℝ)) := funext fun k => by
        by_cases h : k.val < (n - S.dim i)
        · exact hk k h
        · have := congrFun hright k
          simpa [F, z, h] using this.symm
      refine dimAt_eq ((hiff q hqU).2 (funext fun l => ?_))
      have hl : l.val < (n - S.dim i) := l.2
      have := congrFun hright ⟨l, hl.trans_le (Nat.sub_le _ _)⟩
      rw [hq]
      simpa [F, z, hl] using this

end CubeStratification

namespace IsGraphStratification

variable {d : (Fin n → I) → ℕ} (H : IsGraphStratification d)
include H

/-- Near a point, the points of its dimension lie in its stratum. -/
theorem eventually_mem_dimStratum (p : Fin n → I) :
    ∀ᶠ q in 𝓝 p, d q = d p → q ∈ dimStratum d p := by
  obtain ⟨f, hf, hdep, he⟩ := H.exists_graph p
  set m := n - d p
  set G : (Fin n → ℝ) → Fin n → I := fun x k =>
    projIcc 0 1 zero_le_one (if k.val < m then f x k else x k)
  have hG : Continuous G := continuous_pi fun k => (continuous_projIcc (h := zero_le_one (α :=
    ℝ))).comp (by
    by_cases h : k.val < m
    · simp only [if_pos h]; exact (continuous_apply k).comp hf.continuous
    · simp only [if_neg h]; exact continuous_apply k)
  have hfix : ∀ q : Fin n → I, (∀ k : Fin n, k.val < m → (q k : ℝ) = f (fun l => (q l : ℝ)) k) →
      G (fun k => (q k : ℝ)) = q := fun q hq => funext fun k => by
    by_cases h : k.val < m
    · simp only [G, if_pos h, ← hq k h, projIcc_val]
    · simp only [G, if_neg h, projIcc_val]
  set x₀ : Fin n → ℝ := fun k => (p k : ℝ)
  have hp : ∀ k : Fin n, k.val < m → (p k : ℝ) = f x₀ k := he.self_of_nhds.1 rfl
  have h1 : ∀ᶠ x in 𝓝 x₀, ∀ k : Fin n, k.val < m → f x k ∈ Ioo (0 : ℝ) 1 :=
    eventually_all.2 fun k => by
      by_cases h : k.val < m
      · exact (((continuous_apply k).comp hf.continuous).tendsto' x₀ _ (hp k h).symm).eventually
          (isOpen_Ioo.eventually_mem (H.boundary p k h)) |>.mono fun x hx _ => hx
      · exact Eventually.of_forall fun _ h' => absurd h' h
  have h2 : ∀ᶠ x in 𝓝 x₀, (d (G x) = d p ↔
      ∀ k : Fin n, k.val < m → (G x k : ℝ) = f (fun l => (G x l : ℝ)) k) :=
    (hG.tendsto' x₀ p (hfix p hp)).eventually he
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  set B := ball x₀ ε ∩ univ.pi fun _ : Fin n => Icc (0 : ℝ) 1
  have hB : IsPreconnected B :=
    ((convex_ball x₀ ε).inter (convex_pi fun _ _ => convex_Icc 0 1)).isPreconnected
  have hval : ∀ x ∈ B, d (G x) = d p := fun x hx => by
    refine (hball x hx.1).2.2 fun k hk => ?_
    have hlast : ∀ l : Fin n, m ≤ l.val → (G x l : ℝ) = x l := fun l hl => by
      simp only [G, if_neg (not_lt.2 hl)]
      rw [projIcc_of_mem _ (hx.2 l trivial)]
    rw [hdep _ x hlast]
    simp only [G, if_pos hk]
    rw [projIcc_of_mem _ (Ioo_subset_Icc_self ((hball x hx.1).1 k hk))]
  have hι : Continuous fun q : Fin n → I => fun k => (q k : ℝ) := by fun_prop
  filter_upwards [he, hι.continuousAt.eventually (ball_mem_nhds x₀ hε)] with q hq hqB hd
  have hxB : ∀ r : Fin n → I, (fun k => (r k : ℝ)) ∈ ball x₀ ε → (fun k => (r k : ℝ)) ∈ B :=
    fun r hr => ⟨hr, fun k _ => (r k).2⟩
  exact (hB.image G hG.continuousOn).subset_connectedComponentIn (F := {r | d r = d p})
    ⟨x₀, hxB p (mem_ball_self hε), hfix p hp⟩ (image_subset_iff.2 hval)
    ⟨_, hxB q hqB, hfix q (hq.1 hd)⟩

/-- A stratum is cut out near each of its points by the equations of a graph over the last
coordinates, whose differential is injective on the vectors along the first ones. -/
theorem exists_regular_equation (p : Fin n → I) :
    ∃ U g, IsSubmanifoldEquation (dimStratum d p) (d p) p U g ∧
      ∀ v : Fin n → ℝ, fderiv ℝ g (fun k => (p k : ℝ)) v = 0 →
        (∀ k : Fin n, n - d p ≤ (k : ℕ) → v k = 0) → v = 0 := by
  obtain ⟨f, hf, hdep, he⟩ := H.exists_graph p
  set m := n - d p
  set ι : Fin m → Fin n := fun k => ⟨k, k.2.trans_le (Nat.sub_le _ _)⟩
  set g : (Fin n → ℝ) → Fin m → ℝ := fun x k => x (ι k) - f x (ι k)
  have hfv : ∀ x v : Fin n → ℝ, (∀ k : Fin n, m ≤ k.val → v k = 0) → fderiv ℝ f x v = 0 :=
    fun x v hv => by
    have e : (fun t : ℝ => f (x + t • v)) = fun _ => f x :=
      funext fun t => hdep _ _ fun k hk => by simp [hv k hk]
    have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    exact (((hf.differentiable (by simp)) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl
      (by simp)).unique ((hasDerivAt_const 0 (f x)).congr_of_eventuallyEq
        (Eventually.of_forall (congrFun e)))
  have hgD : ∀ x v, (∀ k : Fin n, m ≤ k.val → v k = 0) →
      fderiv ℝ g x v = fun k => v (ι k) := fun x v hv => by
    have hd : HasFDerivAt g (ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (ι k) -
        (ContinuousLinearMap.proj (ι k)).comp (fderiv ℝ f x)) x :=
      hasFDerivAt_pi'' fun k => (hasFDerivAt_apply (ι k) x).sub
        (show HasFDerivAt ((fun y => y (ι k)) ∘ f) _ x from
          (hasFDerivAt_apply (ι k) (f x)).comp x ((hf.differentiable (by simp)) x).hasFDerivAt)
    rw [hd.fderiv]
    funext k
    simp [hfv x v hv]
  have hevent : ∀ᶠ q in 𝓝 p, (q ∈ dimStratum d p ↔
      ∀ k : Fin n, k.val < m → (q k : ℝ) = f (fun l => (q l : ℝ)) k) := by
    filter_upwards [he, H.eventually_mem_dimStratum p] with q hq hq'
    exact ⟨fun h => hq.1 (dim_eq_of_mem_dimStratum h), fun h => hq' (hq.2 h)⟩
  have hemb : IsEmbedding fun q : Fin n → I => fun k => (q k : ℝ) :=
    IsEmbedding.piMap fun _ => IsEmbedding.subtypeVal
  rw [hemb.isInducing.nhds_eq_comap, eventually_comap] at hevent
  obtain ⟨U, hU, hUo, hpU⟩ := _root_.eventually_nhds_iff.1 hevent
  refine ⟨U, g, ⟨hUo, hpU, (contDiff_pi.2 fun k => (contDiff_apply ℝ ℝ (ι k)).sub
    ((contDiff_apply ℝ ℝ (ι k)).comp hf)).contDiffOn, fun x _ w => ?_, fun q hq => ?_⟩,
    fun v hv hv' => ?_⟩
  · refine ⟨fun k => if h : k.val < m then w ⟨k, h⟩ else 0, ?_, fun k hk => ?_⟩
    · rw [hgD x _ fun k hk => dif_neg (not_lt.2 hk)]
      funext k
      simp [ι, k.2]
    · refine dif_neg fun h => ?_
      have := H.boundary p k h
      rcases hk with hk | hk <;> simp [hk] at this
  · rw [hU _ hq q rfl]
    refine ⟨fun h => funext fun k => sub_eq_zero.2 (h (ι k) k.2), fun h k hk => ?_⟩
    exact sub_eq_zero.1 (congrFun h ⟨k, hk⟩)
  · funext k
    by_cases h : k.val < m
    · rw [hgD _ v hv'] at hv
      exact congrFun hv ⟨k, h⟩
    · exact hv' k (not_lt.1 h)

end IsGraphStratification

namespace CubeStratification

/-- The stratification of the cube whose strata are the components of the level sets of `d`, each
of the dimension which is its value. -/
def ofDimFun (d : (Fin n → I) → ℕ) (H : IsGraphStratification d) : CubeStratification n :=
  haveI : Finite {s : ℕ × Set (Fin n → I) // ∃ p, (d p, dimStratum d p) = s} := by
    refine (((finite_Iic n).prod H.finite_strata).subset ?_).to_subtype
    rintro _ ⟨p, rfl⟩
    exact ⟨H.dim_le p, p, rfl⟩
  { ι := {s : ℕ × Set (Fin n → I) // ∃ p, (d p, dimStratum d p) = s}
    stratum := fun s => s.1.2
    dim := fun s => s.1.1
    dim_le := by
      rintro ⟨_, p, rfl⟩
      exact H.dim_le p
    isConnected := by
      rintro ⟨_, p, rfl⟩
      exact ⟨⟨p, IsGraphStratification.mem_dimStratum p⟩, isPreconnected_connectedComponentIn⟩
    pairwise_disjoint := by
      rintro ⟨_, p, rfl⟩ ⟨_, q, rfl⟩ hne
      refine Set.disjoint_left.2 fun r (hp : r ∈ dimStratum d p) (hq : r ∈ dimStratum d q) =>
        hne (Subtype.ext (Prod.ext ?_ ?_))
      · exact (IsGraphStratification.dim_eq_of_mem_dimStratum hp).symm.trans
          (IsGraphStratification.dim_eq_of_mem_dimStratum hq)
      · exact (IsGraphStratification.dimStratum_eq_of_mem hp).symm.trans
          (IsGraphStratification.dimStratum_eq_of_mem hq)
    iUnion_eq := eq_univ_of_forall fun p =>
      mem_iUnion.2 ⟨⟨_, p, rfl⟩, IsGraphStratification.mem_dimStratum p⟩
    closure_eq := by
      rintro ⟨_, p, rfl⟩
      refine ⟨{t | t.1.2 ⊆ closure (dimStratum d p)}, Subset.antisymm (fun q hq => ?_)
        (iUnion₂_subset fun t ht => ht), ?_⟩
      · exact mem_iUnion₂.2 ⟨⟨_, q, rfl⟩,
          (H.frontier q p ⟨q, IsGraphStratification.mem_dimStratum q, hq⟩).2,
          IsGraphStratification.mem_dimStratum q⟩
      · rintro ⟨_, q, rfl⟩ (ht : dimStratum d q ⊆ _) hne
        have hq := IsGraphStratification.mem_dimStratum (dim := d) q
        refine H.dim_lt_of_ne ⟨q, hq, ht hq⟩ fun e => hne (Subtype.ext (Prod.ext ?_ e))
        exact IsGraphStratification.dim_eq_of_mem_dimStratum (e ▸ hq)
    exists_equation := by
      rintro ⟨_, p, rfl⟩ q (hq : q ∈ dimStratum d p)
      obtain ⟨U, g, hg, -⟩ := H.exists_regular_equation q
      show ∃ U g, IsSubmanifoldEquation (dimStratum d p) (d p) q U g
      rw [← IsGraphStratification.dimStratum_eq_of_mem hq,
        ← IsGraphStratification.dim_eq_of_mem_dimStratum hq]
      exact ⟨U, g, hg⟩ }

variable {d : (Fin n → I) → ℕ} (H : IsGraphStratification d)

/-- The dimension of `ofDimFun d` at a point is the value of `d`. -/
theorem dimAt_ofDimFun (p : Fin n → I) : (ofDimFun d H).dimAt p = d p :=
  dimAt_eq (S := ofDimFun d H) (i := ⟨_, p, rfl⟩)
    (IsGraphStratification.mem_dimStratum p)

/-- A stratification by local graphs is progressive. -/
theorem isProgressive_ofDimFun : (ofDimFun d H).IsProgressive := by
  constructor
  · rintro ⟨_, p, rfl⟩ q (hq : q ∈ dimStratum d p)
    show _ ↔ (∀ k : Fin n, (k : ℕ) < n - d p → _) ∧ ∃ k : Fin n, n - d p ≤ (k : ℕ) ∧ _
    rw [← IsGraphStratification.dim_eq_of_mem_dimStratum hq]
    have hint : ∀ k : Fin n, (k : ℕ) < n - d q → q k ≠ 0 ∧ q k ≠ 1 := fun k hk => by
      have := H.boundary q k hk
      exact ⟨fun e => by simp [e] at this, fun e => by simp [e] at this⟩
    refine ⟨fun ⟨k, hk⟩ => ⟨hint, k, not_lt.1 fun h => ?_, hk⟩, fun ⟨_, k, _, hk⟩ => ⟨k, hk⟩⟩
    exact hk.elim (hint k h).1 (hint k h).2
  · rintro ⟨_, p, rfl⟩ q (hq : q ∈ dimStratum d p)
    show ∃ U g, IsSubmanifoldEquation (dimStratum d p) (d p) q U g ∧
      ∀ v : Fin n → ℝ, fderiv ℝ g (fun k => (q k : ℝ)) v = 0 →
        (∀ k : Fin n, n - d p ≤ (k : ℕ) → v k = 0) → v = 0
    rw [← IsGraphStratification.dimStratum_eq_of_mem hq,
      ← IsGraphStratification.dim_eq_of_mem_dimStratum hq]
    exact H.exists_regular_equation q

end CubeStratification

end CategoryTheory
