/-
Arcs of the plane which meet a closed set, locally a line or a cross, in transverse crossings.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.Resolve
import Canon.Lemmas.MarkedSurface.StateSum.TransverseParts
import Canon.Lemmas.MarkedSurface.PlanarParity
import Canon.Lemmas.Surface.GenusReduction
import Canon.Lemmas.Jordan.ArcChain

/-!
# Transverse arcs in the plane

Let `A` be a closed subset of the plane which at each of its points in the connected open set
`U` is a line or two crossing lines in a planar chart.  Two different points of `U` off `A` are
the end points of an arc in `U` which meets `A` only in transverse crossings: at each common
point, in one chart the arc is the real axis and `A` the imaginary one
(`MarkedSurface.exists_isArc_transverse`).

Call such an arc from the fixed point `a` transverse, and a point of `U` off `A` reachable when
it is `a` or the end point of a transverse arc.  A transverse arc can be cut at its first point
on a closed set and prolonged inside that set.  So a round disc off `A` which contains a
reachable point consists of reachable points; at a line point of `A` a reachable point on one
side of a small chart disc gives reachable points on both sides, the arc being prolonged
straight across the line from its first point on a chart disc; the points of the two half axes
of a cross point are line points.  Hence the points of `U` near which every point off `A` is
reachable, and those near which no point is, form two disjoint open sets which cover `U`.

## Main definitions and statements

* `Jordan.IsArc.exists_first_mem_union`: an arc cut at its first point on a closed set.
* `MarkedSurface.IsTransverseArc`, `MarkedSurface.transverseReach`: transverse arcs from a
  point and the set of their end points.
* `MarkedSurface.IsTransverseArc.exists_first_mem`: cutting and prolonging a transverse arc.
* `MarkedSurface.exists_isArc_transverse`: the theorem.
-/

open Set Metric Topology

namespace Jordan

variable {X : Type*} [TopologicalSpace X]

/-- Walking along an arc from its first end point `x`, which is not in the closed set `F`, there
is a first point `p` in `F` if the arc meets `F`: the arc is the union of an arc `A₁` from `x` to
`p`, which meets `F` in `p` only, and of a closed set `A₂` which meets `A₁` in `p` only; and `p`
is not an interior point of `F`. -/
theorem IsArc.exists_first_mem_union [T2Space X] {A F : Set X} {x y : X} (h : IsArc A x y)
    (hF : IsClosed F) (hx : x ∉ F) (hne : (A ∩ F).Nonempty) :
    ∃ p ∈ F, ∃ A₁ A₂ : Set X, IsArc A₁ x p ∧ A₁ ∩ F = {p} ∧ A₁ ∪ A₂ = A ∧ IsClosed A₂ ∧
      A₁ ∩ A₂ = {p} ∧ p ∉ interior F := by
  obtain ⟨γ, hγ, hinj, rfl, rfl, rfl⟩ := h
  have hS : IsClosed (Icc (0 : ℝ) 1 ∩ γ ⁻¹' F) := hγ.preimage_isClosed_of_isClosed isClosed_Icc hF
  have hSne : (Icc (0 : ℝ) 1 ∩ γ ⁻¹' F).Nonempty := by
    obtain ⟨_, ⟨t, ht, rfl⟩, htF⟩ := hne
    exact ⟨t, ht, htF⟩
  have hbdd : BddBelow (Icc (0 : ℝ) 1 ∩ γ ⁻¹' F) := ⟨0, fun t ht => ht.1.1⟩
  have hmem := hS.csInf_mem hSne hbdd
  have hlb : ∀ t ∈ Icc (0 : ℝ) 1 ∩ γ ⁻¹' F, sInf (Icc (0 : ℝ) 1 ∩ γ ⁻¹' F) ≤ t :=
    fun t ht => csInf_le hbdd ht
  generalize sInf (Icc (0 : ℝ) 1 ∩ γ ⁻¹' F) = t₀ at hmem hlb
  have h0 : 0 < t₀ := lt_of_le_of_ne hmem.1.1 fun h => hx (by rw [h]; exact hmem.2)
  have hsub₁ : Icc 0 t₀ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hmem.1.2
  have hsub₂ : Icc t₀ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hmem.1.1 le_rfl
  refine ⟨γ t₀, hmem.2, γ '' Icc 0 t₀, γ '' Icc t₀ 1,
    IsArc.of_Icc h0 (hγ.mono hsub₁) (hinj.mono hsub₁), ?_, ?_, ?_, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, htF⟩
      have h1 : t₀ ≤ t := hlb t ⟨hsub₁ ht, htF⟩
      rw [mem_singleton_iff, le_antisymm ht.2 h1]
    · rintro rfl
      exact ⟨mem_image_of_mem γ (right_mem_Icc.2 h0.le), hmem.2⟩
  · rw [← image_union, Icc_union_Icc_eq_Icc hmem.1.1 hmem.1.2]
  · exact (isCompact_Icc.image_of_continuousOn (hγ.mono hsub₂)).isClosed
  · ext z
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, ⟨t, ht, hst⟩⟩
      have h1 : t = s := hinj (hsub₂ ht) (hsub₁ hs) hst
      have h2 : s = t₀ := le_antisymm hs.2 (h1 ▸ ht.1)
      rw [h2]
      rfl
    · rintro rfl
      exact ⟨mem_image_of_mem γ (right_mem_Icc.2 h0.le),
        mem_image_of_mem γ (left_mem_Icc.2 hmem.1.2)⟩
  · intro hint
    -- the points of the arc shortly before `p` would lie in `F`
    have hc : ContinuousWithinAt γ (Icc 0 1) t₀ := hγ t₀ hmem.1
    have h1 : γ ⁻¹' interior F ∈ 𝓝[Icc 0 1] t₀ := hc (isOpen_interior.mem_nhds hint)
    obtain ⟨u, hu, htu, huF⟩ := mem_nhdsWithin.1 h1
    obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.1 hu t₀ htu
    have hs : max 0 (t₀ - ε / 2) ∈ Icc (0 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (by linarith [hmem.1.2])⟩
    have hs' : max 0 (t₀ - ε / 2) < t₀ := max_lt h0 (by linarith)
    have hsu : max 0 (t₀ - ε / 2) ∈ u := hεu (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h2 := le_max_right 0 (t₀ - ε / 2)
      constructor <;> linarith)
    have hsF : γ (max 0 (t₀ - ε / 2)) ∈ F := interior_subset (huF ⟨hsu, hs⟩)
    exact absurd (hlb _ ⟨hs, hsF⟩) (not_le.2 hs')

end Jordan

namespace MarkedSurface

/-- In a preconnected set `P` no point of which is interior to `A`, let every point have a
neighbourhood `W` such that `W \ A` lies in `R` or `W` misses `R`.  Then `P \ A` lies in `R` or
`P` misses `R`. -/
theorem subset_or_disjoint_of_forall_nhds {X : Type*} [TopologicalSpace X] {P A R : Set X}
    (hP : IsPreconnected P) (hint : ∀ z ∈ P, z ∉ interior A)
    (h : ∀ z ∈ P, ∃ W ∈ 𝓝 z, W \ A ⊆ R ∨ Disjoint W R) : P \ A ⊆ R ∨ Disjoint P R := by
  have hO₁ : IsOpen {z | ∃ W ∈ 𝓝 z, W \ A ⊆ R} := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨W, hW, hWR⟩
    filter_upwards [interior_mem_nhds.2 hW] with y hy
    exact ⟨W, mem_interior_iff_mem_nhds.1 hy, hWR⟩
  have hO₂ : IsOpen {z | ∃ W ∈ 𝓝 z, Disjoint W R} := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨W, hW, hWR⟩
    filter_upwards [interior_mem_nhds.2 hW] with y hy
    exact ⟨W, mem_interior_iff_mem_nhds.1 hy, hWR⟩
  have hcov : P ⊆ {z | ∃ W ∈ 𝓝 z, W \ A ⊆ R} ∪ {z | ∃ W ∈ 𝓝 z, Disjoint W R} := fun z hz => by
    obtain ⟨W, hW, h1 | h1⟩ := h z hz
    · exact Or.inl ⟨W, hW, h1⟩
    · exact Or.inr ⟨W, hW, h1⟩
  by_cases h₂ : (P ∩ {z | ∃ W ∈ 𝓝 z, Disjoint W R}).Nonempty
  · right
    by_contra hnd
    obtain ⟨z, hzP, hzR⟩ := not_disjoint_iff.1 hnd
    have h₁ : (P ∩ {z | ∃ W ∈ 𝓝 z, W \ A ⊆ R}).Nonempty := by
      refine ⟨z, hzP, (hcov hzP).resolve_right ?_⟩
      rintro ⟨W, hW, hWR⟩
      exact disjoint_left.1 hWR (mem_of_mem_nhds hW) hzR
    obtain ⟨y, hyP, ⟨W₁, hW₁, h1⟩, ⟨W₂, hW₂, h2⟩⟩ := hP _ _ hO₁ hO₂ hcov h₁ h₂
    refine hint y hyP (mem_interior_iff_mem_nhds.2
      (Filter.mem_of_superset (Filter.inter_mem hW₁ hW₂) fun x hx => ?_))
    by_contra hxA
    exact disjoint_left.1 h2 hx.2 (h1 ⟨hx.1, hxA⟩)
  · left
    rintro z ⟨hzP, hzA⟩
    rcases hcov hzP with ⟨W, hW, hWR⟩ | hz2
    · exact hWR ⟨mem_of_mem_nhds hW, hzA⟩
    · exact absurd ⟨z, hzP, hz2⟩ h₂

/-- The set `Γ` is a *transverse arc* from `a` to `w` in `U` with respect to `A`: an arc in `U`
which at each of its points on `A` crosses `A` in a planar chart. -/
def IsTransverseArc (U A Γ : Set ℂ) (a w : ℂ) : Prop :=
  Jordan.IsArc Γ a w ∧ Γ ⊆ U ∧ ∀ z ∈ Γ ∩ A, CrossesAt Γ A z

/-- The points of `U` off `A` which are reached from `a` by a transverse arc in `U`, together
with `a` itself if it lies in `U` off `A`. -/
def transverseReach (U A : Set ℂ) (a : ℂ) : Set ℂ :=
  {w | w ∈ U ∧ w ∉ A ∧ (w = a ∨ ∃ Γ, IsTransverseArc U A Γ a w)}

variable {U A : Set ℂ} {a : ℂ}

/-- A transverse arc meets a closed set `A` in finitely many points. -/
theorem IsTransverseArc.finite_inter {Γ : Set ℂ} {w : ℂ} (h : IsTransverseArc U A Γ a w)
    (hA : IsClosed A) : (Γ ∩ A).Finite := by
  have hc : IsCompact (Γ ∩ A) := h.1.isCompact.inter_right hA
  have h' : ∀ z ∈ Γ ∩ A, ∃ e : OpenPartialHomeomorph ℂ ℂ, z ∈ e.source ∧ e z = 0 ∧
      e '' (Γ ∩ e.source) = {w | w.im = 0} ∩ e.target ∧
      e '' (A ∩ e.source) = {w | w.re = 0} ∩ e.target := h.2.2
  have : Nonempty (OpenPartialHomeomorph ℂ ℂ) := ⟨OpenPartialHomeomorph.refl ℂ⟩
  choose! e hes he0 hΓ hAe using h'
  obtain ⟨t, ht, hcover⟩ := hc.elim_nhds_subcover (fun z => (e z).source)
    fun z hz => (e z).open_source.mem_nhds (hes z hz)
  refine t.finite_toSet.subset fun y hy => ?_
  obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.1 (hcover hy)
  have hz := ht z hzt
  have h1 : (e z) y ∈ {w : ℂ | w.im = 0} ∩ (e z).target :=
    hΓ z hz ▸ mem_image_of_mem _ ⟨hy.1, hyz⟩
  have h2 : (e z) y ∈ {w : ℂ | w.re = 0} ∩ (e z).target :=
    hAe z hz ▸ mem_image_of_mem _ ⟨hy.2, hyz⟩
  have h3 : (e z) y = 0 := Complex.ext h2.1 h1.1
  have h4 : y = z := (e z).injOn hyz (hes z hz) (h3.trans (he0 z hz).symm)
  rw [h4]
  exact hzt

/-- **Cutting and prolonging a transverse arc.**  A transverse arc from `a`, which is not in the
closed set `C`, to a point of `C` has a first point `p` on `C`, and `p` is not an interior point
of `C`.  If `p` is not on `A`, the arc up to `p` is a transverse arc, and so is its union with
any arc from `p` inside `C` and `U` which crosses `A` at each of its points on `A`. -/
theorem IsTransverseArc.exists_first_mem {Γ : Set ℂ} {z : ℂ} (h : IsTransverseArc U A Γ a z)
    {C : Set ℂ} (hC : IsClosed C) (haC : a ∉ C) (hzC : z ∈ C) :
    ∃ p ∈ C, p ∈ Γ ∧ p ∉ interior C ∧ (p ∉ A → (∃ Γ₁, IsTransverseArc U A Γ₁ a p) ∧
      ∀ (σ : Set ℂ) (w : ℂ), Jordan.IsArc σ p w → σ ⊆ C → σ ⊆ U →
        (∀ q ∈ σ ∩ A, CrossesAt σ A q) → ∃ Γ', IsTransverseArc U A Γ' a w) := by
  obtain ⟨harc, hΓU, hcross⟩ := h
  obtain ⟨p, hpC, A₁, A₂, hA₁, hA₁C, hun, hA₂, hA₁₂, hpint⟩ :=
    harc.exists_first_mem_union hC haC ⟨z, harc.right_mem, hzC⟩
  have hA₁Γ : A₁ ⊆ Γ := hun ▸ subset_union_left
  have hpA₁ : p ∈ A₁ := hA₁.right_mem
  refine ⟨p, hpC, hA₁Γ hpA₁, hpint, fun hpA => ?_⟩
  -- a point of `A₁` on `A` is not `p`, so it is not in `A₂`
  have hq : ∀ q ∈ A₁ ∩ A, q ∉ A₂ := fun q hq hq2 => by
    have h1 : q ∈ A₁ ∩ A₂ := ⟨hq.1, hq2⟩
    rw [hA₁₂] at h1
    exact hpA (mem_singleton_iff.1 h1 ▸ hq.2)
  constructor
  · refine ⟨A₁, hA₁, hA₁Γ.trans hΓU, fun q hq' => ?_⟩
    refine (hcross q ⟨hA₁Γ hq'.1, hq'.2⟩).of_inter_eq hA₂.isOpen_compl (hq q hq') ?_ rfl
    rw [← hun]
    ext y
    simp only [mem_inter_iff, mem_union, mem_compl_iff]
    tauto
  · intro σ w hσ hσC hσU hσA
    have hint : A₁ ∩ σ = {p} := by
      refine Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.2 ⟨hpA₁, hσ.left_mem⟩)
      rw [← hA₁C]
      exact ⟨hy.1, hσC hy.2⟩
    refine ⟨A₁ ∪ σ, hA₁.union hσ hint, union_subset (hA₁Γ.trans hΓU) hσU, ?_⟩
    rintro q ⟨hq1 | hq1, hqA⟩
    · have hqσ : q ∉ σ := fun hqσ => by
        have h1 : q ∈ A₁ ∩ σ := ⟨hq1, hqσ⟩
        rw [hint] at h1
        exact hpA (mem_singleton_iff.1 h1 ▸ hqA)
      refine (hcross q ⟨hA₁Γ hq1, hqA⟩).of_inter_eq (hA₂.union hσ.isClosed).isOpen_compl
        (fun h => h.elim (hq q ⟨hq1, hqA⟩) hqσ) ?_ rfl
      rw [← hun]
      ext y
      simp only [mem_inter_iff, mem_union, mem_compl_iff]
      tauto
    · have hqA₁ : q ∉ A₁ := fun h => by
        have h1 : q ∈ A₁ ∩ σ := ⟨h, hq1⟩
        rw [hint] at h1
        exact hpA (mem_singleton_iff.1 h1 ▸ hqA)
      refine (hσA q ⟨hq1, hqA⟩).of_inter_eq hA₁.isClosed.isOpen_compl hqA₁ ?_ rfl
      ext y
      simp only [mem_inter_iff, mem_union, mem_compl_iff]
      tauto

/-- A point of `U` off `A` has a neighbourhood which consists of reachable points or contains
none: a closed round disc in `U` off `A`. -/
theorem exists_nhds_transverseReach_of_notMem (hU : IsOpen U) (hA : IsClosed A) {z : ℂ}
    (hz : z ∈ U \ A) :
    ∃ W ∈ 𝓝 z, W ⊆ transverseReach U A a ∨ Disjoint W (transverseReach U A a) := by
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 (hU.sdiff hA) z hz
  have hD : closedBall z (ε / 2) ⊆ U \ A := (closedBall_subset_ball (half_lt_self hε)).trans hεs
  refine ⟨closedBall z (ε / 2), closedBall_mem_nhds z (half_pos hε), ?_⟩
  by_cases hne : (closedBall z (ε / 2) ∩ transverseReach U A a).Nonempty
  swap
  · exact Or.inr (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hne))
  left
  obtain ⟨y, hyD, hyR⟩ := hne
  intro w hw
  refine ⟨(hD hw).1, (hD hw).2, ?_⟩
  by_cases hwa : w = a
  · exact Or.inl hwa
  right
  by_cases haD : a ∈ closedBall z (ε / 2)
  · have hseg : segment ℝ a w ⊆ closedBall z (ε / 2) :=
      (convex_closedBall z _).segment_subset haD hw
    exact ⟨segment ℝ a w, Jordan.isArc_segment (Ne.symm hwa), fun x hx => (hD (hseg hx)).1,
      fun q hq => absurd hq.2 (hD (hseg hq.1)).2⟩
  · have hya : y ≠ a := fun h => haD (h ▸ hyD)
    obtain ⟨Γ, hΓ⟩ := hyR.2.2.resolve_left hya
    obtain ⟨p, hpD, -, -, hp⟩ := hΓ.exists_first_mem isClosed_closedBall haD hyD
    obtain ⟨h1, h2⟩ := hp (hD hpD).2
    by_cases hwp : w = p
    · rw [hwp]
      exact h1
    · have hseg : segment ℝ p w ⊆ closedBall z (ε / 2) :=
        (convex_closedBall z _).segment_subset hpD hw
      exact h2 (segment ℝ p w) w (Jordan.isArc_segment (Ne.symm hwp)) hseg
        (fun x hx => (hD (hseg hx)).1) fun q hq => absurd hq.2 (hD (hseg hq.1)).2

/-- A preconnected subset of `U` off `A` which contains a reachable point consists of reachable
points. -/
theorem subset_transverseReach_of_isPreconnected (hU : IsOpen U) (hA : IsClosed A) {P : Set ℂ}
    (hP : IsPreconnected P) (hPU : P ⊆ U \ A) (hne : (P ∩ transverseReach U A a).Nonempty) :
    P ⊆ transverseReach U A a := by
  have h := subset_or_disjoint_of_forall_nhds (A := A) (R := transverseReach U A a) hP
    (fun z hz hzi => (hPU hz).2 (interior_subset hzi)) fun z hz => by
      obtain ⟨W, hW, h1 | h1⟩ := exists_nhds_transverseReach_of_notMem (a := a) hU hA (hPU hz)
      · exact ⟨W, hW, Or.inl (sdiff_subset.trans h1)⟩
      · exact ⟨W, hW, Or.inr h1⟩
  rcases h with h | h
  · exact fun z hz => h ⟨hz, (hPU hz).2⟩
  · obtain ⟨z, hzP, hzR⟩ := hne
    exact absurd hzR (disjoint_left.1 h hzP)

/-- **Crossing a line.**  Let `f` be a chart of the plane in which `A` is the real axis, whose
image contains the closed disc of radius `r`, this disc lying over `U` and not over `a`.  If
some point over the open disc of radius `r` is reachable, there are reachable points over the
open upper half and over the open lower half of that disc: a transverse arc to the point is cut
at its first point over a smaller closed disc, whose boundary circle the arc does not meet on
`A`, and is prolonged by the vertical segment to the mirror image of that point. -/
theorem exists_mem_transverseReach_of_line_chart (hA : IsClosed A)
    (f : OpenPartialHomeomorph ℂ ℂ) {r : ℝ} (hft : closedBall (0 : ℂ) r ⊆ f.target)
    (hfU : f.symm '' closedBall (0 : ℂ) r ⊆ U) (ha : a ∉ f.symm '' closedBall (0 : ℂ) r)
    (hfA : ∀ x ∈ f.source, x ∈ A ↔ (f x).im = 0) {y : ℂ} (hyR : y ∈ transverseReach U A a)
    (hys : y ∈ f.source) (hyr : ‖f y‖ < r) :
    (∃ y₁ ∈ transverseReach U A a, y₁ ∈ f.source ∧ ‖f y₁‖ < r ∧ 0 < (f y₁).im) ∧
      ∃ y₂ ∈ transverseReach U A a, y₂ ∈ f.source ∧ ‖f y₂‖ < r ∧ (f y₂).im < 0 := by
  have hya : y ≠ a := fun h =>
    ha (h ▸ ⟨f y, mem_closedBall_zero_iff.2 hyr.le, f.left_inv hys⟩)
  obtain ⟨Γ, hΓ⟩ := hyR.2.2.resolve_left hya
  have hfin := hΓ.finite_inter hA
  -- a radius `ρ` such that the arc misses the two points of `A` over the circle of radius `ρ`
  have hB : ∀ s : ℝ, |s| = 1 →
      {ρ : ℝ | ρ ∈ Ioo ‖f y‖ r ∧ f.symm ((s * ρ : ℝ) : ℂ) ∈ Γ}.Finite := by
    intro s hs
    have hmem : ∀ ρ ∈ Ioo ‖f y‖ r, ((s * ρ : ℝ) : ℂ) ∈ f.target := fun ρ hρ => hft (by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul, hs, one_mul,
        abs_of_pos ((norm_nonneg _).trans_lt hρ.1)]
      exact hρ.2.le)
    refine Set.Finite.of_finite_image (f := fun ρ : ℝ => f.symm ((s * ρ : ℝ) : ℂ))
      (hfin.subset ?_) ?_
    · rintro _ ⟨ρ, ⟨hρ, hρΓ⟩, rfl⟩
      exact ⟨hρΓ, (hfA _ (f.map_target (hmem ρ hρ))).2 (by
        rw [f.right_inv (hmem ρ hρ)]
        exact Complex.ofReal_im _)⟩
    · rintro ρ ⟨hρ, -⟩ ρ' ⟨hρ', -⟩ h
      have h1 : s * ρ = s * ρ' :=
        Complex.ofReal_injective (f.symm.injOn (hmem ρ hρ) (hmem ρ' hρ') h)
      have hs0 : s ≠ 0 := fun h0 => by
        rw [h0, abs_zero] at hs
        exact zero_ne_one hs
      exact mul_left_cancel₀ hs0 h1
  obtain ⟨ρ, hρ, hρB⟩ := ((Set.Ioo_infinite hyr).sdiff
    ((hB 1 abs_one).union (hB (-1) (by rw [abs_neg, abs_one])))).nonempty
  have hρ0 : 0 < ρ := (norm_nonneg _).trans_lt hρ.1
  have hρ1 : f.symm ((1 * ρ : ℝ) : ℂ) ∉ Γ := fun h => hρB (Or.inl ⟨hρ, h⟩)
  have hρ2 : f.symm ((-1 * ρ : ℝ) : ℂ) ∉ Γ := fun h => hρB (Or.inr ⟨hρ, h⟩)
  -- the first point of the arc over the closed disc of radius `ρ`
  have hDr : closedBall (0 : ℂ) ρ ⊆ closedBall (0 : ℂ) r := closedBall_subset_closedBall hρ.2.le
  have hDt : closedBall (0 : ℂ) ρ ⊆ f.target := hDr.trans hft
  have hDc : IsClosed (f.symm '' closedBall (0 : ℂ) ρ) :=
    ((isCompact_closedBall 0 ρ).image_of_continuousOn (f.continuousOn_symm.mono hDt)).isClosed
  have haD : a ∉ f.symm '' closedBall (0 : ℂ) ρ := fun h => ha (image_mono hDr h)
  have hyD : y ∈ f.symm '' closedBall (0 : ℂ) ρ :=
    ⟨f y, mem_closedBall_zero_iff.2 hρ.1.le, f.left_inv hys⟩
  obtain ⟨p, ⟨v, hv, rfl⟩, hpΓ, hpint, hp⟩ := hΓ.exists_first_mem hDc haD hyD
  have hvt : v ∈ f.target := hDt hv
  have hfv : f (f.symm v) = v := f.right_inv hvt
  have hvs : f.symm v ∈ f.source := f.map_target hvt
  have hvρ : ‖v‖ = ρ := by
    refine le_antisymm (mem_closedBall_zero_iff.1 hv) (not_lt.1 fun hlt => hpint ?_)
    have hopen : IsOpen (f.symm '' ball (0 : ℂ) ρ) :=
      f.symm.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hDt)
    exact interior_maximal (image_mono ball_subset_closedBall) hopen
      ⟨v, mem_ball_zero_iff.2 hlt, rfl⟩
  have hvim : v.im ≠ 0 := by
    intro h0
    have hv' : v = ((v.re : ℝ) : ℂ) := Complex.ext rfl (by rw [h0, Complex.ofReal_im])
    have hre : |v.re| = ρ := by
      rw [← hvρ, hv', Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
    rcases (abs_eq hρ0.le).1 hre with h | h
    · exact hρ1 (by rw [one_mul, ← h, ← hv']; exact hpΓ)
    · exact hρ2 (by rw [neg_one_mul, ← h, ← hv']; exact hpΓ)
  have hpA : f.symm v ∉ A := fun h => hvim (by
    have h1 := (hfA _ hvs).1 h
    rwa [hfv] at h1)
  obtain ⟨⟨Γ₁, hΓ₁⟩, hext⟩ := hp hpA
  have hpR : f.symm v ∈ transverseReach U A a :=
    ⟨hfU (image_mono hDr ⟨v, hv, rfl⟩), hpA, Or.inr ⟨Γ₁, hΓ₁⟩⟩
  -- the vertical segment from `v` to its mirror image
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ,
      ∀ s, g s = (v.re : ℂ) + (((1 - 2 * s) * v.im : ℝ) : ℂ) * Complex.I :=
    ⟨_, fun _ => rfl⟩
  have hgre : ∀ s, (g s).re = v.re := fun s => by simp [hg]
  have hgim : ∀ s, (g s).im = (1 - 2 * s) * v.im := fun s => by simp [hg]
  have hgc : Continuous g := by
    have h1 : g = fun s : ℝ => (v.re : ℂ) + (((1 - 2 * s) * v.im : ℝ) : ℂ) * Complex.I :=
      funext hg
    rw [h1]
    fun_prop
  have hgD : ∀ s ∈ Icc (0 : ℝ) 1, g s ∈ closedBall (0 : ℂ) ρ := fun s hs => by
    rw [mem_closedBall_zero_iff, ← hvρ]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, hgre,
      hgim]
    have h1 : (1 - 2 * s) * (1 - 2 * s) ≤ 1 := by nlinarith [hs.1, hs.2]
    nlinarith [mul_self_nonneg v.im]
  have hg0 : g 0 = v := Complex.ext (hgre 0) (by rw [hgim]; ring)
  have hσ : Jordan.IsArc ((fun s => f.symm (g s)) '' Icc 0 1) (f.symm v) (f.symm (g 1)) := by
    refine ⟨fun s => f.symm (g s), f.continuousOn_symm.comp hgc.continuousOn
      fun s hs => hDt (hgD s hs), ?_, rfl, congrArg f.symm hg0, rfl⟩
    intro s hs s' hs' h
    have h1 : g s = g s' := f.symm.injOn (hDt (hgD s hs)) (hDt (hgD s' hs')) h
    have h2 := congrArg Complex.im h1
    rw [hgim, hgim] at h2
    have h3 := mul_right_cancel₀ hvim h2
    linarith
  have hσD : (fun s => f.symm (g s)) '' Icc 0 1 ⊆ f.symm '' closedBall (0 : ℂ) ρ := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨g s, hgD s hs, rfl⟩
  have hσA : ∀ q ∈ (fun s => f.symm (g s)) '' Icc 0 1 ∩ A,
      CrossesAt ((fun s => f.symm (g s)) '' Icc 0 1) A q := by
    rintro _ ⟨⟨s₀, hs₀, rfl⟩, hqA⟩
    have hgt : g s₀ ∈ f.target := hDt (hgD s₀ hs₀)
    have hqs : f.symm (g s₀) ∈ f.source := f.map_target hgt
    have him : (g s₀).im = 0 := by
      have h1 := (hfA _ hqs).1 hqA
      rwa [f.right_inv hgt] at h1
    have hgs₀ : g s₀ = (v.re : ℂ) := Complex.ext (by rw [hgre, Complex.ofReal_re])
      (by rw [him, Complex.ofReal_im])
    have hV : IsOpen (f.source ∩ f ⁻¹' ball (v.re : ℂ) |v.im|) :=
      f.isOpen_inter_preimage isOpen_ball
    have hqV : f.symm (g s₀) ∈ f.source ∩ f ⁻¹' ball (v.re : ℂ) |v.im| := by
      refine ⟨hqs, ?_⟩
      rw [mem_preimage, f.right_inv hgt, hgs₀]
      exact mem_ball_self (abs_pos.2 hvim)
    obtain ⟨e, hqe, he0, h1, h2⟩ := exists_chart_of_forall_of_isOpen f hqs hV hqV
      ((Homeomorph.addRight (-(v.re : ℂ))).trans
        (Homeomorph.mulLeft₀ (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero)))
      (K₁ := (fun s => f.symm (g s)) '' Icc 0 1) (K₂ := A) (A₁ := {w | w.im = 0})
      (A₂ := {w | w.re = 0})
      (fun x hx hxV => by
        change x ∈ (fun s => f.symm (g s)) '' Icc 0 1 ↔ (-Complex.I * (f x + -(v.re : ℂ))).im = 0
        have him' : (-Complex.I * (f x + -(v.re : ℂ))).im = -(f x).re + v.re := by
          simp
          ring
        rw [him']
        constructor
        · rintro ⟨s, hs, rfl⟩
          rw [f.right_inv (hDt (hgD s hs)), hgre]
          ring
        · intro hre
          have hre' : (f x).re = v.re := by linarith
          have hlt : |(f x).im| < |v.im| := by
            have h3 : ‖f x - (v.re : ℂ)‖ < |v.im| := by
              have h4 := hxV.2
              rwa [mem_preimage, mem_ball, dist_eq_norm] at h4
            have h5 : f x - (v.re : ℂ) = (((f x).im : ℝ) : ℂ) * Complex.I :=
              Complex.ext (by simp [hre']) (by simp)
            rwa [h5, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
              at h3
          have hq1 : |(f x).im / v.im| < 1 := by
            rw [abs_div, div_lt_one (abs_pos.2 hvim)]
            exact hlt
          have hq2 := abs_lt.1 hq1
          refine ⟨(1 - (f x).im / v.im) / 2, ⟨by linarith [hq2.2], by linarith [hq2.1]⟩, ?_⟩
          have h6 : g ((1 - (f x).im / v.im) / 2) = f x := by
            refine Complex.ext (by rw [hgre, hre']) ?_
            rw [hgim]
            field_simp
            ring
          show f.symm (g ((1 - (f x).im / v.im) / 2)) = x
          rw [h6, f.left_inv hx])
      (fun x hx _ => by
        change x ∈ A ↔ (-Complex.I * (f x + -(v.re : ℂ))).re = 0
        have hre' : (-Complex.I * (f x + -(v.re : ℂ))).re = (f x).im := by simp
        rw [hre']
        exact hfA x hx)
    refine ⟨e, hqe, he0.trans ?_, h1, h2⟩
    change -Complex.I * (f (f.symm (g s₀)) + -(v.re : ℂ)) = 0
    rw [f.right_inv hgt, hgs₀, add_neg_cancel, mul_zero]
  obtain ⟨Γ', hΓ'⟩ := hext _ (f.symm (g 1)) hσ hσD (hσD.trans ((image_mono hDr).trans hfU)) hσA
  -- the mirror image is reachable
  have hg1D : g 1 ∈ closedBall (0 : ℂ) ρ := hgD 1 (right_mem_Icc.2 zero_le_one)
  have hg1t : g 1 ∈ f.target := hDt hg1D
  have hg1im : (g 1).im = -v.im := by
    rw [hgim]
    ring
  have hwA : f.symm (g 1) ∉ A := fun h => hvim (by
    have h1 := (hfA _ (f.map_target hg1t)).1 h
    rw [f.right_inv hg1t, hg1im] at h1
    linarith)
  have hwR : f.symm (g 1) ∈ transverseReach U A a :=
    ⟨hfU (image_mono hDr ⟨g 1, hg1D, rfl⟩), hwA, Or.inr ⟨Γ', hΓ'⟩⟩
  have hn1 : ‖f (f.symm v)‖ < r := by
    rw [hfv, hvρ]
    exact hρ.2
  have hn2 : ‖f (f.symm (g 1))‖ < r := by
    rw [f.right_inv hg1t]
    exact (mem_closedBall_zero_iff.1 hg1D).trans_lt hρ.2
  rcases lt_or_gt_of_ne hvim with hneg | hpos
  · exact ⟨⟨f.symm (g 1), hwR, f.map_target hg1t, hn2, by
      rw [f.right_inv hg1t, hg1im]
      linarith⟩, ⟨f.symm v, hpR, hvs, hn1, by rwa [hfv]⟩⟩
  · exact ⟨⟨f.symm v, hpR, hvs, hn1, by rwa [hfv]⟩, ⟨f.symm (g 1), hwR, f.map_target hg1t, hn2,
      by
        rw [f.right_inv hg1t, hg1im]
        linarith⟩⟩

/-- A point of `U` at which `A` is a line in a planar chart has a neighbourhood whose points off
`A` are all reachable, or which contains no reachable point: a small disc of the chart, whose
two halves off `A` are connected and are reachable together. -/
theorem exists_nhds_transverseReach_of_line (hU : IsOpen U) (hA : IsClosed A) (ha : a ∉ A)
    {x : ℂ} (hxU : x ∈ U) (hx : PlanarAt A x {w | w.im = 0}) :
    ∃ W ∈ 𝓝 x, W \ A ⊆ transverseReach U A a ∨ Disjoint W (transverseReach U A a) := by
  obtain ⟨f, hxf, hx0, hAf⟩ := hx
  rw [image_inter_source_eq_iff] at hAf
  have hfA : ∀ y ∈ f.source, y ∈ A ↔ (f y).im = 0 := hAf
  have hxA : x ∈ A := (hfA x hxf).2 (by rw [hx0, Complex.zero_im])
  have hxa : x ≠ a := fun h => ha (h ▸ hxA)
  -- a closed chart disc over `U` and not over `a`
  have hN : U ∩ {a}ᶜ ∈ 𝓝 x :=
    Filter.inter_mem (hU.mem_nhds hxU) (isOpen_compl_singleton.mem_nhds hxa)
  have hO : IsOpen (f '' (f.source ∩ interior (U ∩ {a}ᶜ))) :=
    f.isOpen_image_of_subset_source (f.open_source.inter isOpen_interior) inter_subset_left
  have h0 : (0 : ℂ) ∈ f '' (f.source ∩ interior (U ∩ {a}ᶜ)) :=
    ⟨x, ⟨hxf, mem_interior_iff_mem_nhds.2 hN⟩, hx0⟩
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 hO 0 h0
  obtain ⟨r, hr, hrε⟩ : ∃ r : ℝ, 0 < r ∧ r < ε := ⟨ε / 2, half_pos hε, half_lt_self hε⟩
  have hball : ∀ z ∈ closedBall (0 : ℂ) r, z ∈ f.target ∧ f.symm z ∈ U ∧ f.symm z ≠ a :=
    fun z hz => by
      obtain ⟨y, ⟨hys, hyN⟩, rfl⟩ := hεs (closedBall_subset_ball hrε hz)
      rw [f.left_inv hys]
      exact ⟨f.map_source hys, (interior_subset hyN).1, (interior_subset hyN).2⟩
  have hft : closedBall (0 : ℂ) r ⊆ f.target := fun z hz => (hball z hz).1
  have hfU : f.symm '' closedBall (0 : ℂ) r ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hball z hz).2.1
  have haD : a ∉ f.symm '' closedBall (0 : ℂ) r := by
    rintro ⟨z, hz, h⟩
    exact (hball z hz).2.2 h
  have hx' : f.symm 0 = x := hx0 ▸ f.left_inv hxf
  have hWo : IsOpen (f.symm '' ball (0 : ℂ) r) :=
    f.symm.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hft)
  refine ⟨f.symm '' ball (0 : ℂ) r, hWo.mem_nhds ⟨0, mem_ball_self hr, hx'⟩, ?_⟩
  by_cases hne : (f.symm '' ball (0 : ℂ) r ∩ transverseReach U A a).Nonempty
  swap
  · exact Or.inr (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hne))
  left
  obtain ⟨_, ⟨z, hz, rfl⟩, hyR⟩ := hne
  have hzt : z ∈ f.target := hft (ball_subset_closedBall hz)
  obtain ⟨⟨y₁, hy₁R, hy₁s, hy₁r, hy₁⟩, ⟨y₂, hy₂R, hy₂s, hy₂r, hy₂⟩⟩ :=
    exists_mem_transverseReach_of_line_chart hA f hft hfU haD hfA hyR (f.map_target hzt)
      (by rw [f.right_inv hzt]; exact mem_ball_zero_iff.1 hz)
  -- the two open half discs of the chart are connected and lie in `U` off `A`
  have hhalf : ∀ H : Set ℂ, Convex ℝ H → H ⊆ ball (0 : ℂ) r → (∀ w ∈ H, w.im ≠ 0) →
      ∀ y' ∈ transverseReach U A a, y' ∈ f.source → f y' ∈ H →
        f.symm '' H ⊆ transverseReach U A a := by
    intro H hH hHb hHim y' hy'R hy's hy'H
    have hHt : H ⊆ f.target := hHb.trans (ball_subset_closedBall.trans hft)
    refine subset_transverseReach_of_isPreconnected hU hA
      (hH.isPreconnected.image _ (f.continuousOn_symm.mono hHt)) ?_
      ⟨y', ⟨f y', hy'H, f.left_inv hy's⟩, hy'R⟩
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨hfU ⟨w, ball_subset_closedBall (hHb hw), rfl⟩, fun hwA => hHim w hw ?_⟩
    have h1 := (hfA _ (f.map_target (hHt hw))).1 hwA
    rwa [f.right_inv (hHt hw)] at h1
  have hup := hhalf (ball (0 : ℂ) r ∩ {w | 0 < w.im})
    ((convex_ball 0 r).inter (convex_halfSpace_im_gt 0)) inter_subset_left
    (fun w hw => (ne_of_gt hw.2)) y₁ hy₁R hy₁s ⟨mem_ball_zero_iff.2 hy₁r, hy₁⟩
  have hdown := hhalf (ball (0 : ℂ) r ∩ {w | w.im < 0})
    ((convex_ball 0 r).inter (convex_halfSpace_im_lt 0)) inter_subset_left
    (fun w hw => (ne_of_lt hw.2)) y₂ hy₂R hy₂s ⟨mem_ball_zero_iff.2 hy₂r, hy₂⟩
  rintro _ ⟨⟨w, hw, rfl⟩, hwA⟩
  have hwt : w ∈ f.target := hft (ball_subset_closedBall hw)
  have hwim : w.im ≠ 0 := fun h => hwA ((hfA _ (f.map_target hwt)).2 (by rwa [f.right_inv hwt]))
  rcases lt_or_gt_of_ne hwim with h | h
  · exact hdown ⟨w, ⟨hw, h⟩, rfl⟩
  · exact hup ⟨w, ⟨hw, h⟩, rfl⟩

/-- A point of `U` which is not on `A`, or at which `A` is a line in a planar chart, is not an
interior point of `A` and has a neighbourhood whose points off `A` are all reachable, or which
contains no reachable point. -/
theorem exists_nhds_transverseReach_of_notMem_or_line (hU : IsOpen U) (hA : IsClosed A)
    (ha : a ∉ A) {x : ℂ} (hxU : x ∈ U) (hx : x ∉ A ∨ PlanarAt A x {w | w.im = 0}) :
    x ∉ interior A ∧
      ∃ W ∈ 𝓝 x, W \ A ⊆ transverseReach U A a ∨ Disjoint W (transverseReach U A a) := by
  rcases hx with hx | hx
  · refine ⟨fun h => hx (interior_subset h), ?_⟩
    obtain ⟨W, hW, h1 | h1⟩ := exists_nhds_transverseReach_of_notMem (a := a) hU hA ⟨hxU, hx⟩
    · exact ⟨W, hW, Or.inl (sdiff_subset.trans h1)⟩
    · exact ⟨W, hW, Or.inr h1⟩
  · exact ⟨hx.notMem_interior fun w hw => Or.inr hw,
      exists_nhds_transverseReach_of_line hU hA ha hxU hx⟩

/-- A point of `U` at which `A` is a cross in a planar chart has a neighbourhood whose points
off `A` are all reachable, or which contains no reachable point: a small disc of the chart,
whose other points are off `A` or line points of `A` and form a connected set. -/
theorem exists_nhds_transverseReach_of_cross (hU : IsOpen U) (hA : IsClosed A) (ha : a ∉ A)
    {x : ℂ} (hxU : x ∈ U) (hx : PlanarAt A x cross) :
    ∃ W ∈ 𝓝 x, W \ A ⊆ transverseReach U A a ∨ Disjoint W (transverseReach U A a) := by
  obtain ⟨f, hxf, hx0, hAf⟩ := hx
  have hAf' := (image_inter_source_eq_iff f).1 hAf
  have hxA : x ∈ A := (hAf' x hxf).2 (by rw [hx0]; exact Or.inl Complex.zero_re)
  have hO : IsOpen (f '' (f.source ∩ U)) :=
    f.isOpen_image_of_subset_source (f.open_source.inter hU) inter_subset_left
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 hO 0 ⟨x, ⟨hxf, hxU⟩, hx0⟩
  have hball : ∀ z ∈ ball (0 : ℂ) r, z ∈ f.target ∧ f.symm z ∈ U := fun z hz => by
    obtain ⟨y, ⟨hys, hyU⟩, rfl⟩ := hrs hz
    rw [f.left_inv hys]
    exact ⟨f.map_source hys, hyU⟩
  have hx' : f.symm 0 = x := hx0 ▸ f.left_inv hxf
  have hWo : IsOpen (f.symm '' ball (0 : ℂ) r) :=
    f.symm.isOpen_image_of_subset_source isOpen_ball fun z hz => (hball z hz).1
  -- the punctured chart disc
  have hP : IsPreconnected (f.symm '' (ball (0 : ℂ) r \ {0})) :=
    (PunctureExtension.isPreconnected_ball_diff_center
      (by rw [Complex.rank_real_complex]; norm_num) 0 r).image _
      (f.continuousOn_symm.mono fun z hz => (hball z hz.1).1)
  have hloc : ∀ y ∈ f.symm '' (ball (0 : ℂ) r \ {0}), y ∉ interior A ∧
      ∃ W ∈ 𝓝 y, W \ A ⊆ transverseReach U A a ∨ Disjoint W (transverseReach U A a) := by
    rintro _ ⟨z, ⟨hz, hz0⟩, rfl⟩
    have hzt := (hball z hz).1
    refine exists_nhds_transverseReach_of_notMem_or_line hU hA ha (hball z hz).2 ?_
    by_cases hyA : f.symm z ∈ A
    · exact Or.inr (planarAt_line_of_cross f hAf (f.map_target hzt) hyA
        (by rw [f.right_inv hzt]; exact hz0))
    · exact Or.inl hyA
  have h := subset_or_disjoint_of_forall_nhds (A := A) (R := transverseReach U A a) hP
    (fun y hy => (hloc y hy).1) fun y hy => (hloc y hy).2
  refine ⟨f.symm '' ball (0 : ℂ) r, hWo.mem_nhds ⟨0, mem_ball_self hr, hx'⟩, ?_⟩
  rcases h with h | h
  · left
    rintro _ ⟨⟨z, hz, rfl⟩, hzA⟩
    refine h ⟨⟨z, ⟨hz, fun h0 => hzA ?_⟩, rfl⟩, hzA⟩
    rw [mem_singleton_iff.1 h0, hx']
    exact hxA
  · right
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hR
    by_cases h0 : z = 0
    · rw [h0, hx'] at hR
      exact hR.2.1 hxA
    · exact disjoint_left.1 h ⟨z, ⟨hz, h0⟩, rfl⟩ hR

/-- **Transverse arcs.**  Let `A` be a closed subset of the plane which at each of its points in
the connected open set `U` is locally a line or two crossing lines.  Two different points of `U`
off `A` are the end points of an arc in `U` which meets `A` only in transverse crossings: at
each common point, in one chart the arc is the real axis and `A` the imaginary one. -/
theorem exists_isArc_transverse (hU : IsOpen U) (hUc : IsConnected U) (hA : IsClosed A)
    (hloc : ∀ z ∈ A ∩ U, PlanarAt A z {w | w.im = 0} ∨ PlanarAt A z cross) {a b : ℂ}
    (ha : a ∈ U \ A) (hb : b ∈ U \ A) (hab : a ≠ b) :
    ∃ Γ : Set ℂ, Jordan.IsArc Γ a b ∧ Γ ⊆ U ∧
      ∀ z ∈ Γ ∩ A, ∃ e : OpenPartialHomeomorph ℂ ℂ, z ∈ e.source ∧ e z = 0 ∧
        e '' (Γ ∩ e.source) = {w | w.im = 0} ∩ e.target ∧
        e '' (A ∩ e.source) = {w | w.re = 0} ∩ e.target := by
  have hpt : ∀ z ∈ U, z ∉ interior A ∧
      ∃ W ∈ 𝓝 z, W \ A ⊆ transverseReach U A a ∨ Disjoint W (transverseReach U A a) := by
    intro z hz
    by_cases hzA : z ∈ A
    · rcases hloc z ⟨hzA, hz⟩ with h | h
      · exact exists_nhds_transverseReach_of_notMem_or_line hU hA ha.2 hz (Or.inr h)
      · exact ⟨h.notMem_interior subset_rfl,
          exists_nhds_transverseReach_of_cross hU hA ha.2 hz h⟩
    · exact exists_nhds_transverseReach_of_notMem_or_line hU hA ha.2 hz (Or.inl hzA)
  have h := subset_or_disjoint_of_forall_nhds (A := A) (R := transverseReach U A a)
    hUc.isPreconnected (fun z hz => (hpt z hz).1) fun z hz => (hpt z hz).2
  have haR : a ∈ transverseReach U A a := ⟨ha.1, ha.2, Or.inl rfl⟩
  have hbR : b ∈ transverseReach U A a := by
    rcases h with h | h
    · exact h hb
    · exact absurd haR (disjoint_left.1 h ha.1)
  obtain ⟨Γ, hΓ, hΓU, hΓA⟩ := hbR.2.2.resolve_left (Ne.symm hab)
  exact ⟨Γ, hΓ, hΓU, hΓA⟩

end MarkedSurface
