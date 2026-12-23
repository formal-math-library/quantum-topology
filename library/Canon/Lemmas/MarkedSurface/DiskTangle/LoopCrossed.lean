/-
A loop that bounds a disc without marked points, crossed by the rest of the diagram.
-/
import Canon.Lemmas.Jordan.CutHomeomorph
import Canon.Lemmas.MarkedSurface.DiskTangle.Crosscut
import Canon.Lemmas.MarkedSurface.DiskTangle.Resolve
import Canon.Lemmas.MarkedSurface.DiskTangle.Room
import Canon.Lemmas.MarkedSurface.StateSum.TransverseParts
import Canon.Lemmas.MarkedSurface.TriangleSector
import Canon.Lemmas.MarkedSurface.Numbering.Hom
import Canon.Lemmas.Topology.InvarianceOfDomainPlane

/-!
# A loop crossed by the rest of the diagram: the triangle

A state sum takes the value `-2` on a loop that bounds a disc without marked points which the
rest of the diagram does not meet.  To remove the proviso, the loop is swept across the disc
onto the boundary of a small triangle at a point of the loop off the rest of the diagram.  This
file provides the triangle; the sweep is in `Canon.Lemmas.MarkedSurface.DiskTangle.CrossedLoop`.

## Main results

* `MarkedSurface.IsDisk.exists_chart_upper`: in a chart in which the boundary circle of a disc
  with open interior is the real axis, the disc is one of the two closed half-planes.
* `MarkedSurface.IsDisk.exists_triangle`: a small triangle of the disc at a point where the
  boundary circle is a line, with one side on the circle.
* `MarkedSurface.IsCurveDiagram.union_of_planarAt`: a curve diagram together with a disjoint
  compact set that is locally a line is a curve diagram.
-/

open Set Topology Metric

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M : Set S}

/-! ### The disc is one side of its boundary circle -/

/-- A rescaling of the plane by `2 / r`, followed by the complex conjugation if `σ = -1`. -/
private theorem exists_homeomorph_scale {r σ : ℝ} (hr : 0 < r) (hσ : σ = 1 ∨ σ = -1) :
    ∃ ψ : ℂ ≃ₜ ℂ, ∀ z, (ψ z).im = 2 / r * (σ * z.im) ∧ ‖ψ z‖ = 2 / r * ‖z‖ := by
  have h2 : ((2 / r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (div_pos two_pos hr).ne'
  have hn : ‖((2 / r : ℝ) : ℂ)‖ = 2 / r := by
    rw [Complex.norm_real, Real.norm_of_nonneg (div_pos two_pos hr).le]
  rcases hσ with rfl | rfl
  · refine ⟨Homeomorph.mulLeft₀ _ h2, fun z => ⟨?_, ?_⟩⟩
    · simp
    · rw [Homeomorph.coe_mulLeft₀, norm_mul, hn]
  · refine ⟨Complex.conjCLE.toHomeomorph.trans (Homeomorph.mulLeft₀ _ h2), fun z => ⟨?_, ?_⟩⟩
    · simp
    · simp only [Homeomorph.trans_apply, Homeomorph.coe_mulLeft₀, norm_mul, hn]
      simp

/-- **A disc is one side of its boundary circle.**  Let `B` be a closed disc with open interior
and let its boundary circle `C` be a line in a planar chart at `c`.  Then there is a planar chart
at `c`, inside any given neighbourhood `U` of `c` and onto a set that contains the closed unit
disc, in which `C` is the real axis and `B` is the closed upper half-plane. -/
theorem IsDisk.exists_chart_upper {B C : Set S} (hB : IsDisk B C) (hBo : IsOpen (B \ C)) {c : S}
    (hc : c ∈ C) (h : PlanarAt C c {z | z.im = 0}) {U : Set S} (hU : IsOpen U) (hcU : c ∈ U) :
    ∃ e : OpenPartialHomeomorph S ℂ, c ∈ e.source ∧ e c = 0 ∧ e.source ⊆ U ∧
      closedBall (0 : ℂ) 1 ⊆ e.target ∧ (∀ x ∈ e.source, (x ∈ C ↔ (e x).im = 0)) ∧
      ∀ x ∈ e.source, (x ∈ B ↔ 0 ≤ (e x).im) := by
  obtain ⟨e₀, hce, hc0, hC⟩ := h
  rw [image_inter_source_eq_iff] at hC
  have hC' : ∀ x ∈ e₀.source, (x ∈ C ↔ (e₀ x).im = 0) := hC
  have hBc : IsClosed B := IsDisk.isClosed_disc hB
  have hCB : C ⊆ B := hB.boundary_subset
  -- a ball in the target whose points come from `U`
  have hW : IsOpen (e₀.target ∩ e₀.symm ⁻¹' U) := e₀.symm.isOpen_inter_preimage hU
  have h0W : (0 : ℂ) ∈ e₀.target ∩ e₀.symm ⁻¹' U := by
    refine ⟨hc0 ▸ e₀.map_source hce, ?_⟩
    rw [mem_preimage, ← hc0, e₀.left_inv hce]
    exact hcU
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hW 0 h0W
  have hcont : ContinuousOn e₀.symm (ball 0 r) := e₀.continuousOn_symm.mono fun z hz => (hrW hz).1
  have hsrc : ∀ z ∈ ball (0 : ℂ) r, e₀.symm z ∈ e₀.source := fun z hz => e₀.map_target (hrW hz).1
  have hright : ∀ z ∈ ball (0 : ℂ) r, e₀ (e₀.symm z) = z := fun z hz => e₀.right_inv (hrW hz).1
  -- each open half of the ball lies in the disc or off the disc
  have hside : ∀ s : ℝ, (∀ z ∈ ball (0 : ℂ) r, 0 < s * z.im → e₀.symm z ∈ B) ∨
      ∀ z ∈ ball (0 : ℂ) r, 0 < s * z.im → e₀.symm z ∉ B := by
    intro s
    have hconv : Convex ℝ (ball (0 : ℂ) r ∩ {z | 0 < s * z.im}) := by
      refine (convex_ball 0 r).inter ?_
      have hlin : IsLinearMap ℝ fun z : ℂ => s * z.im :=
        ⟨fun x y => by simp [mul_add], fun a x => by simp; ring⟩
      exact convex_halfSpace_gt hlin 0
    have hu : IsOpen (ball (0 : ℂ) r ∩ e₀.symm ⁻¹' (B \ C)) :=
      hcont.isOpen_inter_preimage isOpen_ball hBo
    have hv : IsOpen (ball (0 : ℂ) r ∩ e₀.symm ⁻¹' Bᶜ) :=
      hcont.isOpen_inter_preimage isOpen_ball hBc.isOpen_compl
    have hdisj : Disjoint (ball (0 : ℂ) r ∩ e₀.symm ⁻¹' (B \ C))
        (ball (0 : ℂ) r ∩ e₀.symm ⁻¹' Bᶜ) := by
      rw [Set.disjoint_left]
      rintro z ⟨-, hz1⟩ ⟨-, hz2⟩
      exact hz2 hz1.1
    have hcover : ball (0 : ℂ) r ∩ {z | 0 < s * z.im} ⊆
        ball (0 : ℂ) r ∩ e₀.symm ⁻¹' (B \ C) ∪ ball (0 : ℂ) r ∩ e₀.symm ⁻¹' Bᶜ := by
      rintro z ⟨hz, hsz⟩
      by_cases hzB : e₀.symm z ∈ B
      · refine Or.inl ⟨hz, hzB, fun hzC => ?_⟩
        have h0 := (hC' _ (hsrc z hz)).1 hzC
        rw [hright z hz] at h0
        have hsz' : 0 < s * z.im := hsz
        rw [h0, mul_zero] at hsz'
        exact lt_irrefl _ hsz'
      · exact Or.inr ⟨hz, hzB⟩
    rcases hconv.isPreconnected.subset_or_subset hu hv hdisj hcover with h1 | h1
    · exact Or.inl fun z hz hsz => (h1 ⟨hz, hsz⟩).2.1
    · exact Or.inr fun z hz hsz => (h1 ⟨hz, hsz⟩).2
  -- the chart, when the disc is the side of sign `σ`
  have hW' : IsOpen (e₀.source ∩ e₀ ⁻¹' ball 0 r) := e₀.isOpen_inter_preimage isOpen_ball
  have hcW' : c ∈ e₀.source ∩ e₀ ⁻¹' ball 0 r :=
    ⟨hce, by rw [mem_preimage, hc0]; exact mem_ball_self hr⟩
  have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      (∀ z ∈ ball (0 : ℂ) r, 0 < σ * z.im → e₀.symm z ∈ B) →
      (∀ z ∈ ball (0 : ℂ) r, 0 < -σ * z.im → e₀.symm z ∉ B) →
      ∃ e : OpenPartialHomeomorph S ℂ, c ∈ e.source ∧ e c = 0 ∧ e.source ⊆ U ∧
        closedBall (0 : ℂ) 1 ⊆ e.target ∧ (∀ x ∈ e.source, (x ∈ C ↔ (e x).im = 0)) ∧
        ∀ x ∈ e.source, (x ∈ B ↔ 0 ≤ (e x).im) := by
    intro σ hσ hin hout
    obtain ⟨ψ, hψ⟩ := exists_homeomorph_scale hr hσ
    have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have h2r : 0 < 2 / r := div_pos two_pos hr
    refine ⟨(e₀.restrOpen _ hW').transHomeomorph ψ, ⟨hce, hcW'⟩, ?_, ?_, ?_, ?_, ?_⟩
    · have h0 : ‖ψ (e₀ c)‖ = 0 := by rw [(hψ _).2, hc0, norm_zero, mul_zero]
      exact norm_eq_zero.1 h0
    · rintro x ⟨hx, -, hxr⟩
      have h1 := (hrW hxr).2
      rwa [mem_preimage, e₀.left_inv hx] at h1
    · intro w hw
      have hz : ψ.symm w ∈ ball (0 : ℂ) r := by
        have h1 := (hψ (ψ.symm w)).2
        rw [ψ.apply_symm_apply] at h1
        have h2 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
        rw [mem_ball_zero_iff]
        have h3 : 2 / r * ‖ψ.symm w‖ ≤ 1 := h1 ▸ h2
        have h4 : ‖ψ.symm w‖ ≤ r / 2 := by
          rw [div_mul_eq_mul_div, div_le_one hr] at h3
          linarith
        linarith
      have h5 : e₀ (e₀.symm (ψ.symm w)) ∈ ball (0 : ℂ) r := by
        rw [hright _ hz]
        exact hz
      exact ⟨(hrW hz).1, hsrc _ hz, h5⟩
    · rintro x ⟨hx, -, -⟩
      change x ∈ C ↔ (ψ (e₀ x)).im = 0
      rw [(hψ _).1, hC' x hx]
      constructor
      · intro h0
        rw [h0, mul_zero, mul_zero]
      · intro h0
        rcases mul_eq_zero.1 h0 with h1 | h1
        · exact absurd h1 h2r.ne'
        · exact (mul_eq_zero.1 h1).resolve_left hσ0
    · rintro x ⟨hx, -, hxr⟩
      change x ∈ B ↔ 0 ≤ (ψ (e₀ x)).im
      rw [(hψ _).1]
      have hxr' : e₀ x ∈ ball (0 : ℂ) r := hxr
      have hx' : e₀.symm (e₀ x) = x := e₀.left_inv hx
      rcases lt_trichotomy (σ * (e₀ x).im) 0 with hneg | hzero | hpos
      · have h1 : x ∉ B := by
          have h3 := hout _ hxr' (by linarith)
          rwa [hx'] at h3
        have h2 : ¬ 0 ≤ 2 / r * (σ * (e₀ x).im) := not_le.2 (mul_neg_of_pos_of_neg h2r hneg)
        exact ⟨fun hxB => absurd hxB h1, fun h => absurd h h2⟩
      · have h1 : x ∈ C := (hC' x hx).2 ((mul_eq_zero.1 hzero).resolve_left hσ0)
        rw [hzero, mul_zero]
        exact ⟨fun _ => le_rfl, fun _ => hCB h1⟩
      · have h1 : x ∈ B := by
          have h3 := hin _ hxr' hpos
          rwa [hx'] at h3
        exact ⟨fun _ => (mul_pos h2r hpos).le, fun _ => h1⟩
  rcases hside 1 with hup | hup <;> rcases hside (-1) with hdn | hdn
  · -- both sides in the disc: a neighbourhood of `c` lies in the disc
    exfalso
    have hall : ∀ z ∈ ball (0 : ℂ) r, e₀.symm z ∈ B := by
      intro z hz
      rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
      · exact hdn z hz (by linarith)
      · exact hCB ((hC' _ (hsrc z hz)).2 (by rw [hright z hz]; exact hzero))
      · exact hup z hz (by linarith)
    obtain ⟨f, hf, hfB, hfC⟩ := hB
    obtain ⟨z₀, hz₀, rfl⟩ := hfC ▸ hc
    have hz₀' : ‖(z₀ : ℂ)‖ = 1 := hz₀
    -- the inverse of the parametrisation of the disc, read in the chart
    let ψ : S → ℂ := fun x => (Function.invFun f x : closedBall (0 : ℂ) 1)
    have hψc : ContinuousOn ψ B := by
      have h1 : ContinuousOn (Function.invFun f) B := by
        rw [hf.isInducing.continuousOn_iff]
        refine continuousOn_id.congr fun x hx => ?_
        rw [← hfB] at hx
        exact Function.invFun_eq hx
      exact continuous_subtype_val.comp_continuousOn h1
    have hψi : InjOn ψ B := by
      intro x hx y hy hxy
      rw [← hfB] at hx hy
      rw [← Function.invFun_eq hx, ← Function.invFun_eq hy, Subtype.ext hxy]
    have hg : ContinuousOn (fun z => ψ (e₀.symm z)) (ball 0 r) := hψc.comp hcont hall
    have hgi : InjOn (fun z => ψ (e₀.symm z)) (ball 0 r) := by
      intro z hz w hw hzw
      have h1 := hψi (hall z hz) (hall w hw) hzw
      rw [← hright z hz, ← hright w hw, h1]
    have hopen := Complex.isOpen_image_of_continuousOn_of_injOn isOpen_ball hg hgi
    have hsub : (fun z => ψ (e₀.symm z)) '' ball 0 r ⊆ interior (closedBall 0 1) := by
      refine interior_maximal ?_ hopen
      rintro _ ⟨z, -, rfl⟩
      exact (Function.invFun f (e₀.symm z)).2
    have h1 : (z₀ : ℂ) ∈ interior (closedBall (0 : ℂ) 1) := by
      have h5 : e₀.symm 0 = f z₀ := by rw [← hc0, e₀.left_inv hce]
      refine hsub ⟨0, mem_ball_self hr, ?_⟩
      change ((Function.invFun f (e₀.symm 0) : closedBall (0 : ℂ) 1) : ℂ) = z₀
      rw [h5, Function.leftInverse_invFun hf.injective z₀]
    rw [interior_closedBall (0 : ℂ) one_ne_zero, mem_ball_zero_iff, hz₀'] at h1
    exact lt_irrefl _ h1
  · exact key 1 (Or.inl rfl) hup (by simpa using hdn)
  · exact key (-1) (Or.inr rfl) hdn (by simpa using hup)
  · -- both sides off the disc: but `c` is a limit of points of the open disc
    exfalso
    obtain ⟨x, hxW, hxB, hxC⟩ := mem_closure_iff.1 (isDisk_subset_closure_diff hB hc) _ hW' hcW'
    have hxr : e₀ x ∈ ball (0 : ℂ) r := hxW.2
    have hx' : e₀.symm (e₀ x) = x := e₀.left_inv hxW.1
    have hne : (e₀ x).im ≠ 0 := fun h0 => hxC ((hC' x hxW.1).2 h0)
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · exact hdn _ hxr (by linarith) (by rw [hx']; exact hxB)
    · exact hup _ hxr (by linarith) (by rw [hx']; exact hxB)

/-! ### Arcs with the same end points -/

/-- Let two arcs from `p` to `q` have no other common point.  An arc from `p` to `q` in their
union is one of the two. -/
theorem _root_.Jordan.IsArc.eq_or_eq_of_subset_union {X : Type*} [TopologicalSpace X]
    [T2Space X] {A₁ A₂ A : Set X} {p q : X} (h₁ : Jordan.IsArc A₁ p q)
    (h₂ : Jordan.IsArc A₂ p q) (hint : A₁ ∩ A₂ = {p, q}) (h : Jordan.IsArc A p q)
    (hsub : A ⊆ A₁ ∪ A₂) : A = A₁ ∨ A = A₂ := by
  have hcover : A \ {p, q} ⊆ A₂ᶜ ∪ A₁ᶜ := by
    rintro x ⟨-, hx⟩
    by_cases hx₂ : x ∈ A₂
    · exact Or.inr fun hx₁ => hx (hint ▸ ⟨hx₁, hx₂⟩)
    · exact Or.inl hx₂
  have hdisj : A \ {p, q} ∩ (A₂ᶜ ∩ A₁ᶜ) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro x ⟨⟨hx, -⟩, hx₂, hx₁⟩
    exact (hsub hx).elim hx₁ hx₂
  have hends : ∀ x ∈ ({p, q} : Set X), x ∈ A₁ ∧ x ∈ A₂ := by
    rintro x (rfl | rfl)
    · exact ⟨h₁.left_mem, h₂.left_mem⟩
    · exact ⟨h₁.right_mem, h₂.right_mem⟩
  rcases isPreconnected_iff_subset_of_disjoint.1 h.isPreconnected_diff_endpoints A₂ᶜ A₁ᶜ
    h₂.isClosed.isOpen_compl h₁.isClosed.isOpen_compl hcover hdisj with hc | hc
  · refine Or.inl (h.eq_of_subset h₁ fun x hx => ?_)
    by_cases hxe : x ∈ ({p, q} : Set X)
    · exact (hends x hxe).1
    · exact (hsub hx).resolve_right (hc ⟨hx, hxe⟩)
  · refine Or.inr (h.eq_of_subset h₂ fun x hx => ?_)
    by_cases hxe : x ∈ ({p, q} : Set X)
    · exact (hends x hxe).2
    · exact (hsub hx).resolve_left (hc ⟨hx, hxe⟩)

/-! ### The triangle -/

/-- The closed triangle with corners `0`, `1`, `i` lies in the closed unit disc. -/
theorem sector_subset_closedBall : sector ⊆ closedBall (0 : ℂ) 1 := by
  rintro z ⟨h1, h2, h3⟩
  rw [mem_closedBall_zero_iff]
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ = z.re + z.im := by rw [abs_of_nonneg h1, abs_of_nonneg h2]
    _ ≤ 1 := h3

/-- The boundary of the triangle with corners `0`, `1`, `i` is a line in a planar chart at each
of its points: a homeomorphism of the plane carries the unit circle onto it. -/
theorem planarAt_sectorBoundary {w : ℂ} (hw : w ∈ sectorBoundary) :
    PlanarAt sectorBoundary w {z | z.im = 0} := by
  have h1 : Convex ℝ (closedBall (0 : ℂ) 1) := convex_closedBall 0 1
  have h2 : (interior (closedBall (0 : ℂ) 1)).Nonempty := by
    rw [interior_closedBall _ one_ne_zero]
    exact ⟨0, mem_ball_self one_pos⟩
  have h3 : Bornology.IsVonNBounded ℝ (closedBall (0 : ℂ) 1) :=
    NormedSpace.isVonNBounded_closedBall ℝ ℂ 1
  have h5 : (interior openSector).Nonempty := by
    rw [isOpen_openSector.interior_eq]
    exact ⟨(⟨1 / 4, 1 / 4⟩ : ℂ), by norm_num [openSector]⟩
  have h6 : Bornology.IsVonNBounded ℝ openSector :=
    NormedSpace.isVonNBounded_of_isBounded _
      ((isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset
        (openSector_subset_sector.trans sector_subset_closedBall))
  obtain ⟨g, -, -, hg⟩ := exists_homeomorph_image_eq h1 h2 h3 convex_openSector h5 h6
  rw [frontier_closedBall _ one_ne_zero, ← inside_sectorBoundary,
    isJordanCurve_sectorBoundary.frontier_inside] at hg
  obtain ⟨p, hp, rfl⟩ := hg ▸ hw
  obtain ⟨e₁, hpe, hp0, he₁⟩ := exists_chart_unit_circle (mem_sphere_zero_iff_norm.1 hp)
  rw [image_inter_source_eq_iff] at he₁
  refine ⟨g.symm.transOpenPartialHomeomorph e₁, ?_, ?_, ?_⟩
  · simpa using hpe
  · simpa using hp0
  · rw [image_inter_source_eq_iff]
    intro x hx
    have hx' : g.symm x ∈ e₁.source := hx
    change x ∈ sectorBoundary ↔ e₁ (g.symm x) ∈ {z : ℂ | z.im = 0}
    rw [← he₁ _ hx', ← hg]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [g.symm_apply_apply]
      exact mem_sphere_zero_iff_norm.1 hy
    · intro hx1
      exact ⟨g.symm x, mem_sphere_zero_iff_norm.2 hx1, g.apply_symm_apply x⟩

/-- **A triangle in a disc on its boundary circle.**  Let `B` be a closed disc with open interior
and let its boundary circle `C` be a line in a planar chart at `c`.  Inside any neighbourhood `U`
of `c` there is a closed disc `E` in `B` bounded by an arc `γ` of `C` and an arc `β` with the
same end points which meets `C` only in these; and the boundary circle of `E` is a line in a
planar chart at each of its points. -/
theorem IsDisk.exists_triangle {B C : Set S} (hB : IsDisk B C) (hBo : IsOpen (B \ C)) {c : S}
    (hc : c ∈ C) (h : PlanarAt C c {z | z.im = 0}) {U : Set S} (hU : IsOpen U) (hcU : c ∈ U) :
    ∃ (E γ β : Set S) (a b : S), IsDisk E (γ ∪ β) ∧ E ⊆ B ∧ E ⊆ U ∧ Jordan.IsArc γ a b ∧
      Jordan.IsArc β a b ∧ γ ⊆ C ∧ β ∩ C = {a, b} ∧
      ∀ x ∈ γ ∪ β, PlanarAt (γ ∪ β) x {z | z.im = 0} := by
  obtain ⟨e, -, -, heU, het, heC, heB⟩ := hB.exists_chart_upper hBo hc h hU hcU
  have hbdry : sectorBoundary ⊆ sector := fun z hz => by
    rw [sectorBoundary_eq] at hz
    exact hz.1
  have hsec : sector ⊆ e.target := sector_subset_closedBall.trans het
  have hcont : ContinuousOn e.symm sector := e.continuousOn_symm.mono hsec
  have hinj : InjOn e.symm sector := e.symm.injOn.mono hsec
  have hsrc : ∀ z ∈ sector, e.symm z ∈ e.source := fun z hz => e.map_target (hsec hz)
  have hright : ∀ z ∈ sector, e (e.symm z) = z := fun z hz => e.right_inv (hsec hz)
  have hγs : segment ℝ (0 : ℂ) 1 ⊆ sector := fun z hz => hbdry (Or.inl (Or.inl hz))
  have hβs : segment ℝ (1 : ℂ) Complex.I ∪ segment ℝ (0 : ℂ) Complex.I ⊆ sector := by
    rintro z (hz | hz)
    · exact hbdry (Or.inl (Or.inr hz))
    · exact hbdry (Or.inr hz)
  have h0I : (0 : ℂ) ≠ Complex.I := Complex.I_ne_zero.symm
  have hI1 : Complex.I ≠ (1 : ℂ) := fun h => by simpa using congrArg Complex.im h
  have hβarc : Jordan.IsArc (segment ℝ (1 : ℂ) Complex.I ∪ segment ℝ (0 : ℂ) Complex.I) 0 1 := by
    have h1 := (Jordan.isArc_segment h0I).union (Jordan.isArc_segment hI1) (by
      rw [segment_symm ℝ Complex.I 1, segment_zero_I_eq, segment_one_I_eq]
      ext z
      simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, Complex.ext_iff, Complex.I_re,
        Complex.I_im]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
        exact ⟨h1, by linarith⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩)
    rwa [segment_symm ℝ Complex.I 1, union_comm] at h1
  have hbdry_eq : e.symm '' sectorBoundary = e.symm '' segment ℝ (0 : ℂ) 1 ∪
      e.symm '' (segment ℝ (1 : ℂ) Complex.I ∪ segment ℝ (0 : ℂ) Complex.I) := by
    rw [← image_union, sectorBoundary, union_assoc]
  refine ⟨e.symm '' sector, e.symm '' segment ℝ (0 : ℂ) 1,
    e.symm '' (segment ℝ (1 : ℂ) Complex.I ∪ segment ℝ (0 : ℂ) Complex.I), e.symm 0, e.symm 1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hbdry_eq]
    have hD : IsDisk sector sectorBoundary :=
      cell_sectorBoundary ▸ isDisk_cell isJordanCurve_sectorBoundary
    exact hD.image_of_injOn hcont hinj
  · rintro _ ⟨z, hz, rfl⟩
    rw [heB _ (hsrc z hz), hright z hz]
    exact hz.2.1
  · rintro _ ⟨z, hz, rfl⟩
    exact heU (hsrc z hz)
  · exact (Jordan.isArc_segment zero_ne_one).image (hcont.mono hγs) (hinj.mono hγs)
  · exact hβarc.image (hcont.mono hβs) (hinj.mono hβs)
  · rintro _ ⟨z, hz, rfl⟩
    rw [heC _ (hsrc z (hγs hz)), hright z (hγs hz)]
    rw [segment_zero_one_eq] at hz
    exact hz.1
  · ext x
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hxC⟩
      rw [heC _ (hsrc z (hβs hz)), hright z (hβs hz)] at hxC
      rcases hz with hz | hz
      · rw [segment_one_I_eq] at hz
        refine Or.inr (congrArg e.symm (Complex.ext ?_ ?_))
        · simp only [Complex.one_re]
          linarith [hz.1]
        · simpa using hxC
      · rw [segment_zero_I_eq] at hz
        exact Or.inl (congrArg e.symm (Complex.ext (by simpa using hz.1) (by simpa using hxC)))
    · rintro (rfl | rfl)
      · have h0 : (0 : ℂ) ∈ segment ℝ (1 : ℂ) Complex.I ∪ segment ℝ (0 : ℂ) Complex.I :=
          Or.inr (left_mem_segment ℝ 0 Complex.I)
        refine ⟨mem_image_of_mem _ h0, ?_⟩
        rw [heC _ (hsrc 0 (hβs h0)), hright 0 (hβs h0)]
        simp
      · have h1 : (1 : ℂ) ∈ segment ℝ (1 : ℂ) Complex.I ∪ segment ℝ (0 : ℂ) Complex.I :=
          Or.inl (left_mem_segment ℝ 1 Complex.I)
        refine ⟨mem_image_of_mem _ h1, ?_⟩
        rw [heC _ (hsrc 1 (hβs h1)), hright 1 (hβs h1)]
        simp
  · rw [← hbdry_eq]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨e₂, hw2, hw0, he₂⟩ := planarAt_sectorBoundary hw
    rw [image_inter_source_eq_iff] at he₂
    have hws := hbdry hw
    refine ⟨e.trans e₂, ⟨hsrc w hws, ?_⟩, ?_, ?_⟩
    · change e (e.symm w) ∈ e₂.source
      rw [hright w hws]
      exact hw2
    · change e₂ (e (e.symm w)) = 0
      rw [hright w hws, hw0]
    · rw [image_inter_source_eq_iff]
      rintro y ⟨hy, hy2⟩
      have hy' : y ∈ e.source := hy
      have hy2' : e y ∈ e₂.source := hy2
      change y ∈ e.symm '' sectorBoundary ↔ e₂ (e y) ∈ {z : ℂ | z.im = 0}
      rw [← he₂ _ hy2']
      constructor
      · rintro ⟨v, hv, rfl⟩
        rw [hright v (hbdry hv)]
        exact hv
      · intro hv
        exact ⟨e y, hv, e.left_inv hy'⟩

/-! ### Adding a loop to a diagram -/

/-- A curve diagram together with a compact set off the diagram and off the marked points which
is a line in a planar chart at each of its points, such as the boundary circle of a small
triangle, is a curve diagram. -/
theorem IsCurveDiagram.union_of_planarAt {K J : Set S} (hK : IsCurveDiagram M K)
    (hJ : IsCompact J) (hdisj : Disjoint K J) (hJM : J ∩ M = ∅)
    (hflat : ∀ x ∈ J, PlanarAt J x {z | z.im = 0}) : IsCurveDiagram M (K ∪ J) := by
  have hKc : IsClosed K := hK.isCompact.isClosed
  have hJc : IsClosed J := hJ.isClosed
  have hKU : K ∩ Jᶜ = (K ∪ J) ∩ Jᶜ := by
    ext x
    simp only [mem_inter_iff, mem_union, mem_compl_iff]
    tauto
  have hJU : J ∩ Kᶜ = (K ∪ J) ∩ Kᶜ := by
    ext x
    simp only [mem_inter_iff, mem_union, mem_compl_iff]
    tauto
  refine ⟨hK.isCompact.union hJ, fun p hp hpM => ?_, fun p hp hpM => ?_, ?_⟩
  · rcases hp with hp | hp
    · have hpJ : p ∈ Jᶜ := fun h => Set.disjoint_left.1 hdisj hp h
      exact (hK.unmarked p hp hpM).imp (fun h => h.of_inter_eq hJc.isOpen_compl hpJ hKU)
        fun h => h.of_inter_eq hJc.isOpen_compl hpJ hKU
    · have hpK : p ∈ Kᶜ := fun h => Set.disjoint_left.1 hdisj h hp
      exact Or.inl ((hflat p hp).of_inter_eq hKc.isOpen_compl hpK hJU)
  · have hpK : p ∈ K := hp.resolve_right fun h => (eq_empty_iff_forall_notMem.1 hJM) p ⟨h, hpM⟩
    have hpJ : p ∈ Jᶜ := fun h => Set.disjoint_left.1 hdisj hpK h
    obtain ⟨dirs, hne, hnorm, hch⟩ := hK.marked p hpK hpM
    exact ⟨dirs, hne, hnorm, hch.imp (fun h => h.of_inter_eq hJc.isOpen_compl hpJ hKU)
      fun h => ⟨h.1, h.2.of_inter_eq hJc.isOpen_compl hpJ hKU⟩⟩
  · refine hK.finite_marked.subset ?_
    rintro p ⟨hp | hp, hpM⟩
    · exact ⟨hp, hpM⟩
    · exact ((eq_empty_iff_forall_notMem.1 hJM) p ⟨hp, hpM⟩).elim

end MarkedSurface
