/-
Uniqueness of collars over compact manifolds with boundary.
-/
import Canon.Lemmas.Bordism.Unoriented.TwoFaces
import Canon.Lemmas.Manifold.CollarConj
import Canon.Lemmas.Manifold.CollarGermRel

/-!
# Uniqueness of collars with corners

Two collars `c, c' : [0, ∞) × N → X` of the same face of a manifold with corners, `N` compact,
possibly with boundary, differ near the face by a diffeomorphism of the collar domain which fixes
whatever part of it the two collars already share (`Manifold.exists_collar_transition`).  If they
share the short segments over the boundary of `N`, that is, if they agree on the adjacent faces,
some diffeomorphism of `X` carries one to the other near the face and fixes the boundary of `X`
pointwise (`Manifold.exists_diffeomorph_comp_collar_eq_of_boundary`).

## Main results

* `Manifold.exists_collar_transition`: the transition between the collars.
* `Manifold.exists_diffeomorph_comp_collar_eq_of_boundary`: uniqueness of collars with corners.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [CompactSpace N]
  [T2Space N] {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  {c c' : EuclideanHalfSpace 1 × N → X}

/-- Two collars of the same face over a compact manifold, possibly with boundary, which agree on
the points `(s, y)` with `s < ε₀` and `y ∈ B`, differ near the face by a diffeomorphism of the
collar domain which is the identity far out and fixes every point over `B`. -/
theorem exists_collar_transition
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hcinj : Injective c)
    (hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c') (hc'inj : Injective c')
    (h0 : ∀ x, c (halfLineMk 0, x) = c' (halfLineMk 0, x)) {B : Set N} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hB : ∀ p : EuclideanHalfSpace 1 × N, p.2 ∈ B → halfLineCoord p.1 < ε₀ → c p = c' p) :
    ∃ (Γ : (EuclideanHalfSpace 1 × N) ≃ₘ^∞⟮(𝓡∂ 1).prod J, (𝓡∂ 1).prod J⟯
        (EuclideanHalfSpace 1 × N)) (ε R : ℝ), 0 < ε ∧
      (∀ p : EuclideanHalfSpace 1 × N, halfLineCoord p.1 < ε → c' (Γ p) = c p) ∧
      (∀ p : EuclideanHalfSpace 1 × N, R ≤ halfLineCoord p.1 → Γ p = p) ∧
      ∀ p : EuclideanHalfSpace 1 × N, p.2 ∈ B → Γ p = p := by
  classical
  -- the germ `c'⁻¹ ∘ c` and its inverse
  have hUo : IsOpen (c ⁻¹' range c') := hc'.isOpen_range.preimage hc.contMDiff.continuous
  have hVo : IsOpen (c' ⁻¹' range c) := hc.isOpen_range.preimage hc'.contMDiff.continuous
  set g : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N :=
    fun p => if hp : ∃ q, c' q = c p then hp.choose else p with hg
  set h : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N :=
    fun q => if hq : ∃ p, c p = c' q then hq.choose else q with hh
  have hgspec : ∀ p ∈ c ⁻¹' range c', c' (g p) = c p := by
    intro p hp
    have hp' : ∃ q, c' q = c p := hp
    simp only [hg, dif_pos hp']
    exact hp'.choose_spec
  have hhspec : ∀ q ∈ c' ⁻¹' range c, c (h q) = c' q := by
    intro q hq
    have hq' : ∃ p, c p = c' q := hq
    simp only [hh, dif_pos hq']
    exact hq'.choose_spec
  have hgV : ∀ p ∈ c ⁻¹' range c', g p ∈ c' ⁻¹' range c := fun p hp =>
    ⟨p, (hgspec p hp).symm⟩
  have hhU : ∀ q ∈ c' ⁻¹' range c, h q ∈ c ⁻¹' range c' := fun q hq =>
    ⟨q, (hhspec q hq).symm⟩
  have hhg : ∀ p ∈ c ⁻¹' range c', h (g p) = p := fun p hp =>
    hcinj ((hhspec _ (hgV p hp)).trans (hgspec p hp))
  have hgh : ∀ q ∈ c' ⁻¹' range c, g (h q) = q := fun q hq =>
    hc'inj ((hgspec _ (hhU q hq)).trans (hhspec q hq))
  have hU0 : ∀ x : N, ((halfLineMk 0, x) : EuclideanHalfSpace 1 × N) ∈ c ⁻¹' range c' :=
    fun x => ⟨(halfLineMk 0, x), (h0 x).symm⟩
  have hV0 : ∀ x : N, ((halfLineMk 0, x) : EuclideanHalfSpace 1 × N) ∈ c' ⁻¹' range c :=
    fun x => ⟨(halfLineMk 0, x), h0 x⟩
  have hg0 : ∀ x : N, g (halfLineMk 0, x) = (halfLineMk 0, x) := fun x =>
    hc'inj ((hgspec _ (hU0 x)).trans (h0 x))
  have hgB : ∀ p : EuclideanHalfSpace 1 × N, p.2 ∈ B → halfLineCoord p.1 < ε₀ → g p = p :=
    fun p hp hs => hc'inj ((hgspec p ⟨p, (hB p hp hs).symm⟩).trans (hB p hp hs))
  have hgloc : ∀ p ∈ c ⁻¹' range c',
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ g p := by
    intro p hp
    refine isLocalDiffeomorphAt_of_comp_left hc'inj (hc' (g p)) ?_
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq (hc p) ?_
    filter_upwards [hUo.mem_nhds hp] with p' hp'
    exact (hgspec p' hp').symm
  have hhloc : ∀ q ∈ c' ⁻¹' range c,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ h q := by
    intro q hq
    refine isLocalDiffeomorphAt_of_comp_left hcinj (hc (h q)) ?_
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq (hc' q) ?_
    filter_upwards [hVo.mem_nhds hq] with q' hq'
    exact (hhspec q' hq').symm
  obtain ⟨Γ, ε, R, hε, hΓnear, hΓfar, hΓB⟩ :=
    exists_diffeomorph_eq_germ_rel hUo hVo hU0 hV0 hhg hgh hgloc hhloc hg0 hε₀ hgB
  obtain ⟨ε₁, hε₁, hU₁⟩ := exists_forall_halfLineCoord_lt_mem hUo hU0
  refine ⟨Γ, min ε ε₁, R, lt_min hε hε₁, fun p hp => ?_, hΓfar, hΓB⟩
  rw [hΓnear p (lt_of_lt_of_le hp (min_le_left _ _))]
  exact hgspec p (hU₁ p (lt_of_lt_of_le hp (min_le_right _ _)))

/-- **Uniqueness of collars with corners.**  Two collars of the same face over a compact manifold
`N`, possibly with boundary, which agree on the short segments over the boundary of `N`, are
carried to one another near the face by a diffeomorphism of `X` which is the identity outside the
image of the second collar and fixes the boundary of `X` pointwise. -/
theorem exists_diffeomorph_comp_collar_eq_of_boundary [T2Space X]
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hcinj : Injective c)
    (hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c') (hc'inj : Injective c')
    (h0 : ∀ x, c (halfLineMk 0, x) = c' (halfLineMk 0, x)) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hB : ∀ p : EuclideanHalfSpace 1 × N, p.2 ∈ J.boundary N → halfLineCoord p.1 < ε₀ →
      c p = c' p) :
    ∃ (Φ : X ≃ₘ^∞⟮I, I⟯ X) (ε : ℝ), 0 < ε ∧
      (∀ p : EuclideanHalfSpace 1 × N, halfLineCoord p.1 < ε → Φ (c p) = c' p) ∧
      (∀ w, w ∉ range c' → Φ w = w) ∧ ∀ w ∈ I.boundary X, Φ w = w := by
  set B : Set N := J.boundary N with hBdef
  obtain ⟨Γ, ε, R, hε, hnear, hfar, hfix⟩ :=
    exists_collar_transition hc hcinj hc' hc'inj h0 hε₀ hB
  have hfix0 : ∀ x, Γ (halfLineMk 0, x) = (halfLineMk 0, x) := fun x =>
    hc'inj ((hnear _ (by
      rw [halfLineCoord_mk_of_nonneg le_rfl]
      exact hε)).trans (h0 x))
  have hs : ∀ q, Γ q = q → Γ.symm q = q := fun q hq => by
    conv_lhs => rw [← hq]
    exact Γ.symm_apply_apply q
  refine ⟨collarConjDiffeomorph hc' hc'inj Γ.symm.contMDiff Γ.contMDiff (R := R)
    (fun q hq => hs q (hfar q hq)) hfar Γ.symm_apply_apply Γ.apply_symm_apply, ε, hε,
    fun p hp => ?_, fun w hw => collarConj_of_notMem_range hw _, fun w hw => ?_⟩
  · rw [collarConjDiffeomorph_apply, ← hnear p hp, collarConj_apply hc'inj, Γ.symm_apply_apply]
  · rw [collarConjDiffeomorph_apply]
    by_cases hr : w ∈ range c'
    · obtain ⟨q, rfl⟩ := hr
      refine collarConj_apply_of_eq hc'inj (hs q ?_)
      have hb : q ∈ c' ⁻¹' I.boundary X := hw
      rw [hc'.preimage_boundary (by simp), mem_boundary_halfLine_prod_iff] at hb
      rcases hb with h | h
      · have : q = (halfLineMk 0, q.2) :=
          Prod.ext (halfLine_ext (h.trans (halfLineCoord_mk_of_nonneg le_rfl).symm)) rfl
        rw [this]
        exact hfix0 _
      · exact hfix q h
    · exact collarConj_of_notMem_range hr _

end Manifold
