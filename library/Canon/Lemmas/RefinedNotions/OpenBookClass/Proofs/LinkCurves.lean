/-
Circles on the surface of the tubes of a link with tunnels.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.LowerCircles
import Canon.Lemmas.FloerAnalysis.SURG.SlopeLoop
import Canon.Lemmas.Manifold.ImmersionComposite
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.LinkCuts

/-!
# Circles on the surface of a link with tunnels

On the surface of the tubes of a link of two components with tunnels lie a meridian and a parallel
of each torus and the middle circles of the tunnels.

## Main results

* `RefinedNotions.IsLinkFrame.exists_circles`: the circles on an embedded surface.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology Real

namespace RefinedNotions

open FloerAnalysis.Link Manifold3 Manifold3.TunnelFilling
open FloerAnalysis.Surgery (sidePoint slopeLoop slopePoint slopeLoop_exp isSmoothEmbedding_slopeLoop
  isConnected_boundaryTorus_diff_range_slopeLoop)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Canon.ClosedOrientedManifold 3} {n t : ℕ} {L : Knot.Link (𝓡 3) M.carrier n}

/-- The meridian of the torus of a component at `a`, and the parallel at the angle `θ`. -/
def torusCircle (T : Knot.Tube L) (a θ : Fin n → ℝ) (i : Fin n) : Bool → Circle → M.carrier
  | false => slopeLoop (T.componentTube i) 1 0 0 1 fun _ => a i
  | true => slopeLoop (T.componentTube i) 0 1 (-1) 1 fun _ => -θ i

variable {T : Knot.Tube L} {φ : Fin t → E3 → M.carrier} {a θ : Fin n → ℝ}

theorem torusCircle_false (i : Fin n) (u : Circle) :
    torusCircle T a θ i false u = T i (a i, (u : ℂ)) := by
  have h : Circle.exp (Complex.arg (u : ℂ)) = u := Circle.exp_arg u
  simp [torusCircle, slopeLoop, h]
  rfl

theorem torusCircle_true (i : Fin n) (u : Circle) :
    torusCircle T a θ i true u = T i (Complex.arg (u : ℂ) - θ i, (Circle.exp (θ i) : ℂ)) := by
  simp [torusCircle, slopeLoop, sub_eq_add_neg]
  rfl

theorem torusCircle_true_exp (i : Fin n) (s : ℝ) :
    torusCircle T a θ i true (Circle.exp s) = T i (s - θ i, (Circle.exp (θ i) : ℂ)) := by
  rw [torusCircle, slopeLoop_exp (by norm_num)]
  simp [slopePoint, sub_eq_add_neg]
  rfl

theorem isSmoothEmbedding_torusCircle (i : Fin n) (s : Bool) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (torusCircle T a θ i s) := by
  cases s
  · exact isSmoothEmbedding_slopeLoop (by norm_num) contMDiff_const
  · exact isSmoothEmbedding_slopeLoop (by norm_num) contMDiff_const

theorem torusCircle_mem_boundaryTorus (i : Fin n) (s : Bool) (u : Circle) :
    torusCircle T a θ i s u ∈ T.boundaryTorus i := by
  cases s
  · exact torusCircle_false (T := T) i u ▸ T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe _⟩
  · exact torusCircle_true (T := T) i u ▸ T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe _⟩

theorem isConnected_boundaryTorus_sdiff_torusCircle (i : Fin n) (s : Bool) :
    IsConnected (T.boundaryTorus i \ range (torusCircle T a θ i s)) := by
  cases s
  · exact isConnected_boundaryTorus_diff_range_slopeLoop (T := T.componentTube i) (by norm_num)
      continuous_const
  · exact isConnected_boundaryTorus_diff_range_slopeLoop (T := T.componentTube i) (by norm_num)
      continuous_const

/-- The circles of the tori are off the tunnels. -/
theorem IsLinkFrame.disjoint_torusCircle (h : IsLinkFrame T φ a θ) (i : Fin n) (s : Bool)
    (l : Fin t) : Disjoint (range (torusCircle T a θ i s)) (range (φ l)) := by
  cases s
  · refine (h.meridian i l).mono_left ?_
    rintro _ ⟨u, rfl⟩
    exact ⟨u, (torusCircle_false i u).symm⟩
  · refine (h.parallel i l).mono_left ?_
    rintro _ ⟨u, rfl⟩
    exact ⟨_, (torusCircle_true i u).symm⟩

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {i : F → M.carrier}

/-- A circle in the image of a smoothly embedded surface is one of the surface. -/
theorem exists_circle_of_range_subset
    (hi : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ i) {f : Circle → M.carrier}
    (hf : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ f) (h : range f ⊆ range i) :
    ∃ b : Circle → F, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ b ∧ ∀ u, i (b u) = f u := by
  choose b hb using fun u => h (mem_range_self u)
  have e : i ∘ b = f := funext hb
  have hbs : ContMDiff (𝓡 1) (𝓡 2) ∞ b := (ContMDiff.iff_comp_isImmersion hi.isImmersion).2
    ⟨hi.isEmbedding.continuous_iff.2 (e ▸ hf.isEmbedding.continuous), e ▸ hf.contMDiff⟩
  refine ⟨b, Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hbs
    (fun u v huv => hf.isEmbedding.injective (by rw [← hb, huv, hb])) fun u => ?_, hb⟩
  have h3 := hf.isImmersion.injective_mfderiv (by simp) u
  rw [← e, mfderiv_comp u (hi.contMDiff.mdifferentiable (by simp) _)
    (hbs.mdifferentiable (by simp) _)] at h3
  exact Injective.of_comp h3

section Pair

/-- A symmetric relation between the members of a family with a first member. -/
private theorem pairwise_cons {α : Type*} {r : α → α → Prop} (hr : ∀ x y, r x y → r y x) {g : ℕ}
    {x : α} {c : Fin g → α} (h : ∀ k, r x (c k)) (hc : Pairwise fun k l => r (c k) (c l)) :
    Pairwise fun k l =>
      r ((Fin.cons x c : Fin (g + 1) → α) k) ((Fin.cons x c : Fin (g + 1) → α) l) := by
  intro k l hkl
  induction k using Fin.cases with
  | zero =>
    induction l using Fin.cases with
    | zero => exact absurd rfl hkl
    | succ l => exact h l
  | succ k =>
    induction l using Fin.cases with
    | zero => exact hr _ _ (h k)
    | succ l => exact hc fun h' => hkl (congrArg Fin.succ h')

variable {g : ℕ} {L : Knot.Link (𝓡 3) M.carrier 2} {T : Knot.Tube L}
  {φ : Fin (g + 1) → E3 → M.carrier} {a θ : Fin 2 → ℝ}

/-- **The circles of a link of two components**: on each torus a meridian or a parallel, and the
middle circles of all tunnels but one. -/
theorem IsLinkFrame.exists_circles (h : IsLinkFrame T φ a θ)
    (hi : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ i) (hr : range i = frontier (linkBody T φ)) :
    ∃ (j : Fin (g + 1)) (b : Fin 2 → Bool → Circle → F) (c : Fin g → Circle → F),
      (∀ k s, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (b k s)) ∧
      (∀ k, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (c k)) ∧
      (∀ k s u, i (b k s u) = torusCircle T a θ k s u) ∧
      (∀ k u, i (c k u) = φ (j.succAbove k) (sidePoint 0 u)) ∧
      ∀ (s : Fin 2 → Bool) (d : Fin (g + 2) → Circle → F),
        d = Fin.cons (b 0 (s 0)) (Fin.cons (b 1 (s 1)) c) →
        (Pairwise fun k l => Disjoint (range (d k)) (range (d l))) ∧
        IsConnected (⋃ k, range (d k))ᶜ := by
  obtain ⟨e, he⟩ := exists_endTorus h.isTunnelCharts
  obtain ⟨j, hj⟩ := h.exists_ne he (i := 0) (k := 1) (by simp)
  have hdis := h.disjoint_torusCircle
  have hsub : ∀ k s, range (torusCircle T a θ k s) ⊆ range i := fun k s => by
    rw [hr, frontier_linkBody h.isTunnelCharts]
    refine fun x hx => Or.inl ⟨mem_iUnion.2 ⟨k, ?_⟩, fun hx' => ?_⟩
    · obtain ⟨u, rfl⟩ := hx
      exact torusCircle_mem_boundaryTorus k s u
    · obtain ⟨l, q, -, hq⟩ := mem_iUnion.1 hx'
      exact disjoint_left.1 (hdis k s l) hx ⟨q, hq⟩
  choose b hb hbi using fun k s =>
    exists_circle_of_range_subset hi (isSmoothEmbedding_torusCircle k s) (hsub k s)
  choose c hc hci using fun l => exists_circle_of_range_subset hi
    (isSmoothEmbedding_lowerCircle (a := a) h.isTunnelCharts (Sum.inr (j.succAbove l)))
    (hr ▸ lowerCircle_subset h.isTunnelCharts h.meridian _)
  have hcd : Pairwise fun k l => Disjoint (range (c k)) (range (c l)) := fun k l hkl => by
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    refine disjoint_left.1 (disjoint_lowerCircle h.isTunnelCharts h.meridian
      (Sum.inr_injective.ne (j.succAbove_right_injective.ne hkl))) ⟨u, rfl⟩ ⟨v, ?_⟩
    rw [← hci, ← hci, hv]
  have hbc : ∀ k s l, Disjoint (range (b k s)) (range (c l)) := fun k s l => by
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    refine disjoint_left.1 (hdis k s (j.succAbove l)) ⟨u, rfl⟩ ⟨sidePoint 0 v, ?_⟩
    exact (hci l v).symm.trans ((congrArg i hv).trans (hbi k s u))
  have hbb : ∀ s s', Disjoint (range (b 0 s)) (range (b 1 s')) := fun s s' => by
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    have h1 := torusCircle_mem_boundaryTorus (T := T) (a := a) (θ := θ) 0 s u
    rw [← hbi, ← hv, hbi] at h1
    exact disjoint_left.1 (T.disjoint_boundaryTorus (by simp)) h1
      (torusCircle_mem_boundaryTorus 1 s' v)
  refine ⟨j, b, c, hb, hc, hbi, hci, fun s d hd => ?_⟩
  subst hd
  refine ⟨fun k l hkl => ?_, ?_⟩
  · exact pairwise_cons (r := fun x y => Disjoint (range x) (range y)) (fun _ _ h => h.symm)
      (fun k => Fin.cases (hbb _ _) (fun k => hbc _ _ k) k)
      (pairwise_cons (r := fun x y => Disjoint (range x) (range y)) (fun _ _ h => h.symm)
        (hbc _ _) hcd) hkl
  · have hun : (⋃ k, range ((Fin.cons (b 0 (s 0)) (Fin.cons (b 1 (s 1)) c) :
        Fin (g + 2) → Circle → F) k)) = (⋃ k, range (b k (s k))) ∪ ⋃ k, range (c k) := by
      ext x
      simp only [mem_iUnion, mem_union, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
      simp [or_assoc]
    have h1 := isConnected_frontier_sdiff (T := T) (Γ := fun k => range (torusCircle T a θ k (s k)))
      h.isTunnelCharts he (fun k => range_subset_iff.2 (torusCircle_mem_boundaryTorus k _))
      (fun k l => hdis k _ l) (fun k => isConnected_boundaryTorus_sdiff_torusCircle k _) hj
    have h2 : frontier (linkBody T φ) \ ((⋃ k, range (torusCircle T a θ k (s k))) ∪
        ⋃ l : {l // l ≠ j}, range fun u : Circle => φ l (sidePoint 0 u)) =
        i '' ((⋃ k, range (b k (s k))) ∪ ⋃ k, range (c k))ᶜ := by
      rw [image_compl_eq_range_sdiff_image hi.isEmbedding.injective, hr, image_union, image_iUnion,
        image_iUnion]
      simp only [← range_comp]
      rw [show (fun k => range (i ∘ b k (s k))) = fun k => range (torusCircle T a θ k (s k)) from
        funext fun k => congrArg range (funext (hbi k (s k)))]
      congr 2
      refine subset_antisymm (iUnion_subset fun l => ?_) (iUnion_subset fun k => ?_)
      · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq l.2
        exact subset_iUnion_of_subset k
          (range_subset_iff.2 fun u => ⟨u, (hci k u).trans (by rw [hk]; rfl)⟩)
      · exact subset_iUnion_of_subset ⟨_, Fin.succAbove_ne j k⟩
          (range_subset_iff.2 fun u => ⟨u, (hci k u).symm⟩)
    rw [h2] at h1
    rw [hun]
    exact ⟨image_nonempty.1 h1.nonempty,
      hi.isEmbedding.toIsInducing.isPreconnected_image.1 h1.isPreconnected⟩

end Pair

end RefinedNotions

end
