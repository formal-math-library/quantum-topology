/-
Coordinate discs that normalise a generic cover.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Basic
import Canon.Lemmas.StableMappingClass.Moduli.Covers.GenericExistence
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Function
import Canon.Lemmas.StableMappingClass.Moduli.Covers.ChartOrder
import Canon.Lemmas.StableMappingClass.Moduli.Covers.SharpSeries
import Canon.Lemmas.StableMappingClass.Moduli.Necks.Plumbing
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.Coordinates
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Ramification

/-!
# Discs that normalise a generic cover

Where the increment of a holomorphic function has order `k` some coordinate `e` makes it `e ^ k`.
Scaled down, these coordinates at the critical points, branches and marks of a generic cover are
discs normalising it.

## Main results

* `StableMappingClass.Moduli.exists_coordinate_pow`.
* `StableMappingClass.Moduli.IsGenericCover.exists_normalises`.
* `StableMappingClass.Moduli.IsGenericCover.exists_order_eq_two`: a critical point exists.
* `StableMappingClass.Moduli.exists_coverDiscs`: every stable curve has such a cover and discs.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- Where the increment of a holomorphic function has order `k` a coordinate makes it a power. -/
theorem exists_coordinate_pow {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] {f : X → ℂ} {x : X} {O : Set X} (hO : IsOpen O) (hx : x ∈ O)
    (hf : ∀ y ∈ O, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) {k : ℕ} (hk : k ≠ 0)
    (hord : RiemannSurface.order (fun y => f y - f x) x = ((k : ℤ) : WithTop ℤ)) :
    ∃ e : OpenPartialHomeomorph X ℂ, e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X ∧ x ∈ e.source ∧
      e.source ⊆ O ∧ e x = 0 ∧ ∀ y ∈ e.source, f y = f x + e y ^ k := by
  set φ := chartAt ℂ x
  set z₀ := φ x
  set F : ℂ → ℂ := f ∘ φ.symm
  have hxφ : x ∈ φ.source := mem_chart_source ℂ x
  have ha : AnalyticAt ℂ F z₀ :=
    analyticAt_chart hxφ (eventually_of_mem (hO.mem_nhds hx) hf)
  rw [order_sub_eq_analyticOrderAt hxφ ha] at hord
  have hk' : analyticOrderAt (fun w => F w - F z₀) z₀ = (k : ℕ∞) := by
    change (analyticOrderAt (fun w => F w - F z₀) z₀).map Nat.cast = _ at hord
    generalize analyticOrderAt (fun w => F w - F z₀) z₀ = m at hord ⊢
    cases m with
    | top => simp at hord
    | coe m =>
      simp only [ENat.map_natCast] at hord
      exact_mod_cast hord
  obtain ⟨G, hG, hG0, hGF⟩ := (ha.sub analyticAt_const).analyticOrderAt_eq_natCast.1 hk'
  obtain ⟨U, hU, hzU, hUd⟩ : ∃ U, IsOpen U ∧ z₀ ∈ U ∧ DifferentiableOn ℂ G U := by
    obtain ⟨U, hsub, hU, hzU⟩ := _root_.eventually_nhds_iff.1 hG.eventually_analyticAt
    exact ⟨U, hU, hzU, fun z hz => (hsub z hz).differentiableAt.differentiableWithinAt⟩
  obtain ⟨δ, hδ, -, h, hh, hroot⟩ := Necks.exists_root hk hU hzU hUd hG0
  set v : ℂ → ℂ := fun z => (z - z₀) * h z
  have hv : AnalyticAt ℂ v z₀ :=
    (analyticAt_id.sub analyticAt_const).mul (hh.analyticAt (ball_mem_nhds z₀ hδ))
  have hd : deriv v z₀ ≠ 0 := by
    have h' : HasDerivAt v (h z₀) z₀ := by
      have h1 := ((hasDerivAt_id z₀).sub_const z₀).mul
        ((hh.differentiableAt (ball_mem_nhds z₀ hδ)).hasDerivAt)
      simp only [id_eq, sub_self, one_mul, zero_mul, add_zero] at h1
      exact h1
    rw [h'.deriv]
    exact (hroot z₀ (mem_ball_self hδ)).2
  set ψ := (hv.hasStrictDerivAt.hasStrictFDerivAt_equiv hd).toOpenPartialHomeomorph v
  have hψ : z₀ ∈ ψ.source :=
    (hv.hasStrictDerivAt.hasStrictFDerivAt_equiv hd).mem_toOpenPartialHomeomorph_source
  obtain ⟨W, hWsub, hW, hzW⟩ := _root_.eventually_nhds_iff.1 hGF
  set S : Set X := (φ.source ∩ φ ⁻¹' (ψ.source ∩ ball z₀ δ ∩ W)) ∩ O
  have hS : IsOpen S :=
    (φ.isOpen_inter_preimage ((ψ.open_source.inter isOpen_ball).inter hW)).inter hO
  have hxS : x ∈ S := ⟨⟨hxφ, ⟨hψ, mem_ball_self hδ⟩, hzW⟩, hx⟩
  have hu : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (v ∘ φ) S := fun y hy => by
    have hdy : DifferentiableAt ℂ v (φ y) :=
      (differentiableAt_id.sub_const _).mul (hh.differentiableAt (isOpen_ball.mem_nhds hy.1.2.1.2))
    exact ((mdifferentiableAt_iff_differentiableAt.2 hdy).comp y
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ x) hy.1.1)).mdifferentiableWithinAt
  have hinj : InjOn (v ∘ φ) S := fun y hy y' hy' he =>
    φ.injOn hy.1.1 hy'.1.1 (ψ.injOn hy.1.2.1.1 hy'.1.2.1.1 he)
  obtain ⟨e, he, hsrc, -, hev⟩ := Necks.exists_chart_of_injOn hS hu hinj ⟨x, hxS⟩
  refine ⟨e, he, hsrc.symm ▸ hxS, hsrc.le.trans inter_subset_right, by simp [hev, v, z₀],
    fun y hy => ?_⟩
  rw [hsrc] at hy
  have h1 := hWsub (φ y) hy.1.2.2
  simp only [F, comp_apply, φ.left_inv hy.1.1, z₀, φ.left_inv hxφ, smul_eq_mul,
    Pi.sub_apply] at h1
  rw [hev, comp_apply, mul_pow, (hroot _ hy.1.2.1.2).1]
  linear_combination h1

variable {g n : ℕ} {C : StableNodalCurve g n} {f : C.carrier → ℂ} {P : Finset C.carrier}

/-- **Discs that normalise a generic cover.** -/
theorem IsGenericCover.exists_normalises (hf : IsGenericCover (toNodalCurve C) f P)
    (hcrit : ∃ x ∉ P, RiemannSurface.order (fun y => f y - f x) x = ((2 : ℤ) : WithTop ℤ)) :
    ∃ (F : CoverDiscs C) (r : ℂ), F.Normalises f P r := by
  classical
  obtain ⟨hval, hfin⟩ := hf.order_eq_one_or_two
  set crit := {x | x ∉ P ∧ RiemannSurface.order (fun y => f y - f x) x = ((2 : ℤ) : WithTop ℤ)}
  set c := hfin.toFinset.card
  set en := hfin.toFinset.equivFin
  set pt : Cut c C.nodes ⊕ Fin n → C.carrier :=
    Sum.elim (Sum.elim (fun j => (en.symm j : C.carrier)) (toNodalCurve C).branch) C.mark
  set deg : Cut c C.nodes ⊕ Fin n → ℕ := Sum.elim (Sum.elim (fun _ => 2) fun _ => 1) fun _ => 1
  have hmarks : ∀ i, C.mark i ∈ (toNodalCurve C).specialSet := fun i => Or.inr (mem_range_self i)
  have hbr : ∀ p, (toNodalCurve C).branch p ∈ (toNodalCurve C).specialSet := fun p =>
    Or.inl (mem_range_self p)
  have hcr : ∀ j, (en.symm j : C.carrier) ∈ crit := fun j => hfin.mem_toFinset.1 (en.symm j).2
  have hpt : ∀ s, pt s ∉ P ∧ deg s ≠ 0 ∧
      RiemannSurface.order (fun y => f y - f (pt s)) (pt s) = ((deg s : ℤ) : WithTop ℤ) := by
    rintro ((j | p) | i)
    · exact ⟨(hcr j).1, two_ne_zero, (hcr j).2⟩
    · exact ⟨(hf.special _ (hbr p)).1, one_ne_zero, (hf.special _ (hbr p)).2⟩
    · exact ⟨(hf.special _ (hmarks i)).1, one_ne_zero, (hf.special _ (hmarks i)).2⟩
  have hns : ∀ j, ∀ a ∈ (toNodalCurve C).specialSet, (en.symm j : C.carrier) ≠ a := by
    intro j a ha e
    have := (hf.special a ha).2.symm.trans (e ▸ (hcr j).2)
    simp at this
  have hinj : Injective pt := by
    rintro ((j | p) | i) ((j' | p') | i') he <;> simp only [pt, Sum.elim_inl, Sum.elim_inr] at he
    · rw [en.symm.injective (Subtype.ext he)]
    · exact absurd he (hns j _ (hbr p'))
    · exact absurd he (hns j _ (hmarks i'))
    · exact absurd he.symm (hns j' _ (hbr p))
    · rw [(toNodalCurve C).injective_branch he]
    · exact absurd he.symm ((toNodalCurve C).mark_ne_branch i' p)
    · exact absurd he.symm (hns j' _ (hmarks i))
    · exact absurd he ((toNodalCurve C).mark_ne_branch i p')
    · rw [C.injective_mark he]
  obtain ⟨U, hU, hUd⟩ := (finite_range pt).t2_separation
  have hcoord : ∀ s, ∃ e : OpenPartialHomeomorph C.carrier ℂ,
      e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.carrier ∧ pt s ∈ e.source ∧
      e.source ⊆ U (pt s) ∩ (P : Set C.carrier)ᶜ ∧ e (pt s) = 0 ∧
      ∀ y ∈ e.source, f y = f (pt s) + e y ^ deg s := fun s =>
    exists_coordinate_pow ((hU _).2.inter P.finite_toSet.isClosed.isOpen_compl)
      ⟨(hU _).1, (hpt s).1⟩ (fun y hy => hf.mdifferentiableAt y hy.2) (hpt s).2.1 (hpt s).2.2
  choose e he hsrc hsub he0 hef using hcoord
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ s, z ∈ (e s).target := eventually_all.2 fun s =>
    (e s).open_target.mem_nhds (he0 s ▸ (e s).map_source (hsrc s))
  obtain ⟨R, hR, hball⟩ := eventually_nhds_iff_ball.1 hev
  set r : ℂ := ((R / 3 : ℝ) : ℂ)
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hscale : ∀ z : ℂ, ‖z‖ ≤ 2 → r * z ∈ ball (0 : ℂ) R := fun z hz => by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith
  set coord : Cut c C.nodes ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ := fun s =>
    (e s).transHomeomorph (affineHomeomorph 0 (inv_ne_zero hr))
  have haff : ∀ z, (affineHomeomorph 0 (inv_ne_zero hr)).symm z = r * z := fun z => by
    rw [Homeomorph.symm_apply_eq]
    change z = 0 + r⁻¹ * (r * z)
    rw [zero_add, inv_mul_cancel_left₀ hr]
  have hsymm : ∀ s z, (coord s).symm z = (e s).symm (r * z) := fun s z => by
    simp [coord, haff]
  have hz0 : ∀ s, (coord s).symm 0 = pt s := fun s => by
    rw [hsymm, mul_zero, ← he0 s, (e s).left_inv (hsrc s)]
  have hdisc : ∀ s z, ‖z‖ ≤ 2 → (coord s).symm z ∈ U (pt s) ∩ (P : Set C.carrier)ᶜ := fun s z hz =>
    hsymm s z ▸ hsub s ((e s).map_target (hball _ (hscale z hz) s))
  have hfun : ∀ s z, ‖z‖ ≤ 2 → f ((coord s).symm z) = f (pt s) + (r * z) ^ deg s := by
    intro s z hz
    have ht := hball _ (hscale z hz) s
    rw [hsymm, hef s _ ((e s).map_target ht), (e s).right_inv ht]
  refine ⟨
    { crit := c
      crit_pos := Finset.card_pos.2 (hfin.toFinset_nonempty.2 hcrit)
      coord := coord
      coord_mem := fun s => transHomeomorph_affine_mem_maximalAtlas (he s) 0 (inv_ne_zero hr)
      closedBall_subset := fun s z hz => by
        change z ∈ ((e s).transHomeomorph _).target
        simpa [haff] using hball _ (hscale z (mem_closedBall_zero_iff.1 hz)) s
      coord_branch := fun k b => hz0 (.inl (.inr (k, b)))
      coord_mark := fun i => hz0 (.inr i)
      pairwise_disjoint := fun s s' hs => disjoint_left.2 fun x ⟨z, hz, hx⟩ ⟨z', hz', hx'⟩ =>
        disjoint_left.1 (hUd (mem_range_self s) (mem_range_self s') fun h => hs (hinj h))
          (hx ▸ (hdisc s z (mem_closedBall_zero_iff.1 hz)).1)
          (hx' ▸ (hdisc s' z' (mem_closedBall_zero_iff.1 hz')).1) }, r, hr, hf.mdifferentiableAt,
    hf.order_pole, hf.node_eq, fun p hp s ⟨z, hz, h⟩ =>
      (hdisc s z (mem_closedBall_zero_iff.1 hz)).2 (h ▸ hp), fun j z hz => ?_, fun p z hz => ?_,
    fun i z hz => ?_, fun x hx hj => ?_⟩
  · change f ((coord _).symm z) = f ((coord _).symm 0) + _
    rw [hz0, hfun _ z hz, mul_pow]
    rfl
  · change f ((coord _).symm z) = f ((coord _).symm 0) + _
    rw [hz0, hfun _ z hz]
    exact congrArg _ (pow_one _)
  · change f ((coord _).symm z) = f ((coord _).symm 0) + _
    rw [hz0, hfun _ z hz]
    exact congrArg _ (pow_one _)
  · refine (hval x hx).resolve_right fun h2 => hj (en ⟨x, hfin.mem_toFinset.2 ⟨hx, h2⟩⟩) ?_
    change x = (coord _).symm 0
    rw [hz0]
    simp [pt]

/-- A component with two poles has a critical point. -/
theorem IsGenericCover.exists_order_eq_two (hf : IsGenericCover (toNodalCurve C) f P)
    {x₀ : C.carrier}
    (hpoles : 2 ≤ ((P : Set C.carrier) ∩ connectedComponent x₀).ncard) :
    ∃ x ∉ P, RiemannSurface.order (fun y => f y - f x) x = ((2 : ℤ) : WithTop ℤ) := by
  have h := hf.ncard_critical x₀
  obtain ⟨x, hx, -⟩ := Set.nonempty_of_ncard_ne_zero
    (s := {x | x ∉ P ∧ RiemannSurface.order (fun y => f y - f x) x = ((2 : ℤ) : WithTop ℤ)} ∩
      connectedComponent x₀) fun h0 => absurd (h.symm.trans (congrArg Nat.cast h0)) (by omega)
  exact ⟨x, hx⟩

/-- **Every stable curve has a normalised cover with many poles on each component.** -/
theorem exists_coverDiscs (C : StableNodalCurve g n) (k : ℕ) :
    ∃ (F : CoverDiscs C) (f : C.carrier → ℂ) (P : Finset C.carrier) (r : ℂ),
      F.Normalises f P r ∧ (∀ p ∈ P, f p = 0) ∧
        ∀ x, k ≤ ((P : Set C.carrier) ∩ connectedComponent x).ncard := by
  classical
  have := C.compactSpace
  have hfin : (toNodalCurve C).specialSet.Finite := (finite_range _).union (finite_range _)
  set A : Finset C.carrier := hfin.toFinset
  set N := 2 * Module.finrank ℂ (RiemannSurface.holomorphicOneForms (toNodalCurve C).carrier) + 1
    + A.card + 2 + k with hN
  obtain ⟨P, hPA, hP⟩ := exists_finset_ncard_component A N
  have hP' : ∀ x, N ≤ ((P : Set C.carrier) ∩ connectedComponent x).ncard := hP
  obtain ⟨f, hf, -⟩ := exists_isGenericCover_of_hasSharpSeries (toNodalCurve C) hasSharpSeries P A
    hPA (by simp [A]) fun x => by
      have := hP' x
      omega
  have hne : Nonempty C.carrier :=
    haveI := C.connected
    (inferInstance : Nonempty (Quot fun x y => ∃ l, C.node l = (x, y))).map Quot.out
  obtain ⟨x₀⟩ := hne
  obtain ⟨F, r, hF⟩ := hf.exists_normalises
    (hf.exists_order_eq_two (x₀ := x₀) (by have := hP' x₀; omega))
  exact ⟨F, f, P, r, hF, hf.apply_pole, fun x => le_of_add_le_right (hP' x)⟩

end StableMappingClass.Moduli
