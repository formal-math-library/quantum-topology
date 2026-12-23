/-
Tubular boundaries given by flows, their images and products of them with a space.
-/
import Canon.Manifold3.TubularBoundary
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Model tubular boundaries

## Main results

* `Manifold3.IsTubularBoundary.image`: images under homeomorphisms of the ambient space.
* `Manifold3.isTubularBoundary_of_flow`: a compact set `D` that flows over the times `[0, 2]`,
  through itself at time `1`, without crossing except in pairs at time `0`, and whose flow over
  `[0, 2)` is open, bounds a tubular neighbourhood of the set at time `0`.
* `Manifold3.IsTubularBoundary.univ_prod`, `Manifold3.IsTubularBoundary.prod_univ`: products with
  a space.
* `Manifold3.isTubularBoundary_circle_one`, `Manifold3.isTubularBoundary_slice`: a point of the
  circle and a slice of a product with the circle.
* `Manifold3.isTubularBoundary_standardTorus`: the torus `{‖z‖ = 1}` of the open solid torus, with
  the two tori of radii `3/4` and `5/4`.
-/

open Set Topology unitInterval

namespace Manifold3

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]

/-- Tubular boundaries are carried along by homeomorphisms of the ambient space. -/
theorem IsTubularBoundary.image (e : M ≃ₜ X) {S D : Set M} (hSD : IsTubularBoundary S D) :
    IsTubularBoundary (e '' S) (e '' D) := by
  obtain ⟨τ, h, hτ, hfix, hh, hcl, h1, hinj, hS, hfr, g, hg, hgcl, hginj, hg0, hgh, hgD⟩ := hSD
  let f : D ≃ₜ e '' D := e.image D
  have hf : ∀ x : D, (f x : X) = e x := fun x => rfl
  have hrange : range (fun q : ↥(e '' D) × unitInterval => e (h (f.symm q.1, q.2))) =
      e '' range h := by
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨_, mem_range_self _, rfl⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨(f p.1, p.2), by simp⟩
  have hgrange : range (fun q : ↥(e '' D) × unitInterval => e (g (f.symm q.1, q.2))) =
      e '' range g := by
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨_, mem_range_self _, rfl⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨(f p.1, p.2), by simp⟩
  refine ⟨fun y => f (τ (f.symm y)), fun q => e (h (f.symm q.1, q.2)), ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, fun q => e (g (f.symm q.1, q.2)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact f.continuous.comp (hτ.comp f.symm.continuous)
  · intro y hy
    have hy' := congrArg f.symm hy
    exact hfix (f.symm y) (by simpa using hy')
  · exact e.continuous.comp (hh.comp ((f.symm.continuous.comp continuous_fst).prodMk
      continuous_snd))
  · exact e.isClosedMap.comp (hcl.comp
      (f.symm.prodCongr (Homeomorph.refl unitInterval)).isClosedMap)
  · intro y
    show e (h (f.symm y, 1)) = y
    rw [h1, ← hf, f.apply_symm_apply]
  · intro x y s t
    show e (h (f.symm x, s)) = e (h (f.symm y, t)) ↔ _
    rw [e.injective.eq_iff, hinj, f.symm.injective.eq_iff, f.symm_apply_eq]
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, hS ▸ mem_range_self (f.symm x), rfl⟩
    · rintro ⟨s, hs, rfl⟩
      rw [← hS] at hs
      obtain ⟨x, rfl⟩ := hs
      exact ⟨f x, by simp⟩
  · rw [hrange, ← e.image_frontier, hfr]
  · exact e.continuous.comp (hg.comp ((f.symm.continuous.comp continuous_fst).prodMk
      continuous_snd))
  · exact e.isClosedMap.comp (hgcl.comp
      (f.symm.prodCongr (Homeomorph.refl unitInterval)).isClosedMap)
  · exact e.injective.comp (hginj.comp (f.symm.prodCongr (Homeomorph.refl unitInterval)).injective)
  · intro y
    show e (g (f.symm y, 0)) = y
    rw [hg0, ← hf, f.apply_symm_apply]
  · rw [hgrange, hrange, ← image_inter e.injective, hgh]
  · rw [hgrange, hrange, ← image_union, ← e.image_interior]
    exact image_mono hgD

/-- A compact set `D` with a flow `k` over the times `[0, 2]` that is the identity at time `1`,
that is injective but for the pairs `x`, `τ x` at time `0` and that is open over `[0, 2)` bounds
the tubular neighbourhood that it sweeps over `[0, 1]`. -/
theorem isTubularBoundary_of_flow [T2Space M] {S D : Set M} (hD : IsCompact D) (τ : D → D)
    (hτ : Continuous τ) (hfix : ∀ x, τ x ≠ x) (k : D × ℝ → M)
    (hk : ContinuousOn k (univ ×ˢ Icc 0 2)) (h1 : ∀ x, k (x, 1) = x)
    (hinj : ∀ x y, ∀ s ∈ Icc (0 : ℝ) 2, ∀ t ∈ Icc (0 : ℝ) 2,
      k (x, s) = k (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x)))
    (hS : range (fun x => k (x, 0)) = S) (hopen : IsOpen (k '' univ ×ˢ Ico 0 2)) :
    IsTubularBoundary S D := by
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD
  have hhc : Continuous fun q : D × I => k (q.1, q.2) :=
    hk.comp_continuous (by fun_prop) fun q => ⟨mem_univ _, q.2.2.1, by linarith [q.2.2.2]⟩
  have hgc : Continuous fun q : D × I => k (q.1, 1 + q.2) :=
    hk.comp_continuous (by fun_prop) fun q =>
      ⟨mem_univ _, by linarith [q.2.2.1], by linarith [q.2.2.2]⟩
  have hlev : ∀ t : I, (t : ℝ) ∈ Icc (0 : ℝ) 2 := fun t => ⟨t.2.1, by linarith [t.2.2]⟩
  have hlev' : ∀ t : I, 1 + (t : ℝ) ∈ Icc (0 : ℝ) 2 := fun t =>
    ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  refine ⟨τ, fun q => k (q.1, q.2), hτ, hfix, hhc, hhc.isClosedMap, fun x => h1 x,
    fun x y s t => ?_, hS, ?_, fun q => k (q.1, 1 + q.2), hgc, hgc.isClosedMap, ?_,
    fun x => by simpa using h1 x, ?_, ?_⟩
  · exact (hinj x y s (hlev s) t (hlev t)).trans
      (and_congr Subtype.ext_iff.symm (or_congr_right (and_congr_left fun _ => by simp)))
  · -- the frontier
    refine Subset.antisymm (fun y hy => ?_) fun x hx => ?_
    · obtain ⟨⟨x, t⟩, rfl⟩ := ((isCompact_range hhc).isClosed.frontier_subset hy)
      by_contra hne
      refine hy.2 (interior_maximal (t := (k '' univ ×ˢ Ico 0 2) ∩
        (k '' univ ×ˢ Icc (1 : ℝ) 2)ᶜ) ?_ (hopen.inter ?_) ?_)
      · rintro _ ⟨⟨⟨x', s⟩, ⟨-, hs0, hs2⟩, rfl⟩, hout⟩
        rcases le_or_gt s 1 with hs | hs
        · exact ⟨(x', ⟨s, hs0, hs⟩), rfl⟩
        · exact absurd ⟨(x', s), ⟨mem_univ _, hs.le, hs2.le⟩, rfl⟩ hout
      · refine ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn
          (hk.mono ?_)).isClosed.isOpen_compl
        exact prod_mono subset_rfl (Icc_subset_Icc_left zero_le_one)
      · refine ⟨⟨(x, (t : ℝ)), ⟨mem_univ _, t.2.1, by linarith [t.2.2]⟩, rfl⟩, ?_⟩
        rintro ⟨⟨x', s⟩, ⟨-, hs1, hs2⟩, hs⟩
        obtain ⟨hst, -⟩ := (hinj x' x s ⟨by linarith, hs2⟩ t (hlev t)).1 hs
        obtain rfl : t = 1 := Subtype.ext (show (t : ℝ) = 1 by linarith [t.2.2])
        exact hne (by show k (x, ((1 : I) : ℝ)) ∈ D; rw [Icc.coe_one, h1]; exact x.2)
    · refine ⟨subset_closure ⟨(⟨x, hx⟩, 1), by simpa using h1 ⟨x, hx⟩⟩, fun hint => ?_⟩
      have hc : ContinuousWithinAt (fun s => k (⟨x, hx⟩, s)) (Icc 0 2) 1 :=
        (hk.comp (Continuous.prodMk_right _).continuousOn fun s hs => ⟨mem_univ _, hs⟩) 1
          ⟨zero_le_one, one_le_two⟩
      have hmem : k (⟨x, hx⟩, 1) ∈ interior (range fun q : D × I => k (q.1, q.2)) := by
        rw [h1]; exact hint
      obtain ⟨U, hU, hU1, hUs⟩ := mem_nhdsWithin.1 (hc (isOpen_interior.mem_nhds hmem))
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU 1 hU1
      set s : ℝ := 1 + min (δ / 2) (1 / 2)
      have hs1 : 1 < s := by
        simp only [s]
        linarith [lt_min (half_pos hδ) (by norm_num : (0 : ℝ) < 1 / 2)]
      have hs2 : s ≤ 2 := by simp only [s]; linarith [min_le_right (δ / 2) (1 / 2 : ℝ)]
      obtain ⟨⟨x', t⟩, ht⟩ := interior_subset (hUs (a := s) ⟨hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        simp only [s]; linarith [min_le_left (δ / 2) (1 / 2 : ℝ)]), by linarith, hs2⟩)
      have := ((hinj x' ⟨x, hx⟩ t (hlev t) s ⟨by linarith, hs2⟩).1 ht).1
      linarith [t.2.2]
  · rintro ⟨x, s⟩ ⟨y, t⟩ h
    obtain ⟨hst, hxy⟩ := (hinj x y _ (hlev' s) _ (hlev' t)).1 h
    obtain rfl := hxy.resolve_right fun h2 => by linarith [h2.1, s.2.1]
    exact Prod.ext rfl (Subtype.ext (by linarith))
  · refine Subset.antisymm ?_ fun x hx =>
      ⟨⟨(⟨x, hx⟩, 0), by simpa using h1 ⟨x, hx⟩⟩, ⟨(⟨x, hx⟩, 1), by simpa using h1 ⟨x, hx⟩⟩⟩
    rintro _ ⟨⟨⟨x, s⟩, rfl⟩, ⟨⟨y, t⟩, ht⟩⟩
    obtain ⟨hst, -⟩ := (hinj y x _ (hlev t) _ (hlev' s)).1 ht
    have : (s : ℝ) = 0 := by linarith [s.2.1, t.2.2]
    show k (x, 1 + (s : ℝ)) ∈ D
    rw [this, add_zero, h1]
    exact x.2
  · refine fun x hx => interior_maximal ?_ hopen
      ⟨(⟨x, hx⟩, 1), ⟨mem_univ _, zero_le_one, one_lt_two⟩, h1 _⟩
    rintro _ ⟨⟨y, s⟩, ⟨-, hs0, hs2⟩, rfl⟩
    rcases le_or_gt s 1 with hs | hs
    · exact Or.inr ⟨(y, ⟨s, hs0, hs⟩), rfl⟩
    · exact Or.inl ⟨(y, ⟨s - 1, by linarith, by linarith⟩), by simp⟩

/-- The product of a space with a tubular boundary. -/
theorem IsTubularBoundary.univ_prod [T2Space M] {S D : Set M} (hD : IsCompact D)
    (h : IsTubularBoundary S D) :
    IsTubularBoundary ((univ : Set X) ×ˢ S) ((univ : Set X) ×ˢ D) := by
  obtain ⟨τ, k, hτ, hfix, hk, -, h1, hinj, hS, hfr, g, hg, -, hginj, hg0, hgh, hgD⟩ := h
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD
  let fib : ↥((univ : Set X) ×ˢ D) → D := fun p => ⟨p.1.2, p.2.2⟩
  have hfib : Continuous fib := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  let P : ↥((univ : Set X) ×ˢ D) × I ≃ₜ X × (D × I) :=
    { toFun := fun q => (q.1.1.1, fib q.1, q.2)
      invFun := fun q => (⟨(q.1, (q.2.1 : M)), mem_univ _, q.2.1.2⟩, q.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hcl : ∀ {F : D × I → M}, Continuous F →
      IsClosedMap fun q : ↥((univ : Set X) ×ˢ D) × I => (q.1.1.1, F (fib q.1, q.2)) :=
    fun {F} hF => ((isProperMap_id (X := X)).prodMap hF.isProperMap).isClosedMap.comp P.isClosedMap
  have hrange : ∀ F : D × I → M,
      range (fun q : ↥((univ : Set X) ×ˢ D) × I => (q.1.1.1, F (fib q.1, q.2))) =
        univ ×ˢ range F := fun F => by
    rw [show (fun q : ↥((univ : Set X) ×ˢ D) × I => (q.1.1.1, F (fib q.1, q.2))) =
      Prod.map id F ∘ P from rfl, P.surjective.range_comp, range_prodMap, range_id]
  refine ⟨fun p => ⟨(p.1.1, (τ (fib p) : M)), mem_univ _, (τ (fib p)).2⟩,
    fun q => (q.1.1.1, k (fib q.1, q.2)), by fun_prop, fun p hp => ?_, by fun_prop, hcl hk,
    fun p => Prod.ext rfl (h1 _), fun p p' s t => ?_, ?_, ?_,
    fun q => (q.1.1.1, g (fib q.1, q.2)), by fun_prop, hcl hg, ?_,
    fun p => Prod.ext rfl (hg0 _), ?_, ?_⟩
  · exact hfix (fib p) (Subtype.ext (congrArg (fun z => z.1.2) hp))
  · simp only [Prod.mk.injEq]
    rw [hinj]
    constructor
    · rintro ⟨hx, hst, h2⟩
      refine ⟨hst, h2.imp (fun e => Subtype.ext (Prod.ext hx (congrArg Subtype.val e :))) ?_⟩
      exact fun e => ⟨e.1, Subtype.ext (Prod.ext hx.symm (congrArg Subtype.val e.2 :))⟩
    · rintro ⟨hst, rfl | ⟨hs0, rfl⟩⟩
      · exact ⟨rfl, hst, Or.inl rfl⟩
      · exact ⟨rfl, hst, Or.inr ⟨hs0, rfl⟩⟩
  · ext ⟨x, m⟩
    simp only [mem_range, mem_prod, mem_univ, true_and, Prod.mk.injEq, ← hS]
    exact ⟨fun ⟨p, hx, hm⟩ => ⟨fib p, hm⟩,
      fun ⟨d, hd⟩ => ⟨⟨(x, (d : M)), mem_univ _, d.2⟩, rfl, hd⟩⟩
  · rw [hrange k, frontier_univ_prod_eq, hfr]
  · intro q q' e
    have e2 := hginj (congrArg Prod.snd e)
    exact P.injective (Prod.ext (congrArg Prod.fst e :) e2)
  · rw [hrange g, hrange k, ← prod_inter, hgh]
  · rw [hrange g, hrange k, ← prod_union, interior_prod_eq, interior_univ]
    exact prod_mono subset_rfl hgD

/-- The product of a tubular boundary with a space. -/
theorem IsTubularBoundary.prod_univ [T2Space M] {S D : Set M} (hD : IsCompact D)
    (h : IsTubularBoundary S D) :
    IsTubularBoundary (S ×ˢ (univ : Set X)) (D ×ˢ (univ : Set X)) := by
  have h2 := (h.univ_prod (X := X) hD).image (Homeomorph.prodComm X M)
  simpa [Homeomorph.coe_prodComm, image_swap_prod] using h2

/-- The levels `exp i` and `exp (-i)` bound a tubular neighbourhood of the point `1` of the
circle. -/
theorem isTubularBoundary_circle_one :
    IsTubularBoundary ({1} : Set Circle) {Circle.exp 1, Circle.exp (-1)} := by
  set D : Set Circle := {Circle.exp 1, Circle.exp (-1)}
  have : Finite D := (toFinite D).to_subtype
  classical
  let θ : D → ℝ := fun x => if (x : Circle) = Circle.exp 1 then 1 else -1
  have hπ := Real.pi_gt_three
  have hne : Circle.exp (-1) ≠ Circle.exp 1 := fun h => by
    have := Circle.exp_injOn_Icc (a := -1) (b := 1) (by linarith) ⟨le_rfl, by norm_num⟩
      ⟨by norm_num, le_rfl⟩ h
    norm_num at this
  have hθ : ∀ x : D, (θ x = 1 ∧ (x : Circle) = Circle.exp 1) ∨
      (θ x = -1 ∧ (x : Circle) = Circle.exp (-1)) := fun x => by
    rcases x.2 with h | h
    · exact Or.inl ⟨if_pos h, h⟩
    · exact Or.inr ⟨if_neg (by rw [h]; exact hne), h⟩
  have hinv : ∀ x : D, (x : Circle)⁻¹ ∈ D := fun x => by
    rcases hθ x with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h, ← Circle.exp_neg] <;> simp [D]
  refine isTubularBoundary_of_flow (toFinite D).isCompact
    (fun x => ⟨(x : Circle)⁻¹, hinv x⟩) continuous_of_discreteTopology ?_
    (fun p => Circle.exp (p.2 * θ p.1)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hx' : (x : Circle)⁻¹ = x := congrArg Subtype.val hx
    rcases hθ x with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h, ← Circle.exp_neg] at hx'
    · exact hne hx'
    · rw [neg_neg] at hx'; exact hne hx'.symm
  · have : Continuous θ := continuous_of_discreteTopology
    fun_prop
  · intro x
    rcases hθ x with ⟨hs, h⟩ | ⟨hs, h⟩ <;> simp [hs, h]
  · intro x y s hs t ht
    have hdist : ∀ a b : D, a = b ↔ θ a = θ b := fun a b => by
      refine ⟨fun e => e ▸ rfl, fun e => Subtype.ext ?_⟩
      rcases hθ a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;> rcases hθ b with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;>
        first | exact ha'.trans hb'.symm | (rw [ha, hb] at e; norm_num at e)
    have hτ : θ ⟨(x : Circle)⁻¹, hinv x⟩ = -θ x := by
      rcases hθ x with ⟨ha, ha'⟩ | ⟨ha, ha'⟩
      · rw [ha]; exact if_neg (show (x : Circle)⁻¹ ≠ _ by rw [ha', ← Circle.exp_neg]; exact hne)
      · rw [ha, neg_neg]
        exact if_pos (show (x : Circle)⁻¹ = _ by rw [ha', ← Circle.exp_neg, neg_neg])
    rw [hdist x y, hdist y ⟨(x : Circle)⁻¹, hinv x⟩, hτ]
    have key : Circle.exp (s * θ x) = Circle.exp (t * θ y) ↔ s * θ x = t * θ y := by
      refine ⟨Circle.exp_injOn_Icc (a := -2) (b := 2) (by linarith) ?_ ?_, fun e => by rw [e]⟩ <;>
        rcases hθ x with ⟨ha, -⟩ | ⟨ha, -⟩ <;> rcases hθ y with ⟨hb, -⟩ | ⟨hb, -⟩ <;>
          constructor <;> simp only [ha, hb] <;> linarith [hs.1, hs.2, ht.1, ht.2]
    rw [key]
    rcases hθ x with ⟨ha, -⟩ | ⟨ha, -⟩ <;> rcases hθ y with ⟨hb, -⟩ | ⟨hb, -⟩ <;>
      rw [ha, hb] <;> constructor <;> intro e
    all_goals first
      | (have h0 : s = 0 := by linarith [hs.1, ht.1]
         exact ⟨by linarith, Or.inr ⟨h0, by norm_num⟩⟩)
      | exact ⟨by linarith, Or.inl rfl⟩
      | (rcases e.2 with e2 | ⟨e2, e3⟩
         · linarith [e.1]
         · linarith [e.1, e3])
  · ext u
    simp only [mem_range, zero_mul, Circle.exp_zero, mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨⟨Circle.exp 1, by simp [D]⟩, h.symm⟩⟩
  · rw [show (fun p : D × ℝ => Circle.exp (p.2 * θ p.1)) '' univ ×ˢ Ico 0 2 =
      Circle.exp '' Ioo (-2) 2 from ?_]
    · exact isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo
    ext u
    constructor
    · rintro ⟨⟨x, t⟩, ⟨-, ht0, ht2⟩, rfl⟩
      refine ⟨t * θ x, ?_, rfl⟩
      rcases hθ x with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> constructor <;> linarith
    · rintro ⟨r, hr, rfl⟩
      rcases le_total 0 r with h | h
      · exact ⟨(⟨Circle.exp 1, by simp [D]⟩, r), ⟨mem_univ _, h, hr.2⟩, by simp [θ]⟩
      · refine ⟨(⟨Circle.exp (-1), by simp [D]⟩, -r),
          ⟨mem_univ _, by linarith, by linarith [hr.1]⟩, ?_⟩
        show Circle.exp (-r * if _ then _ else _) = _
        rw [if_neg hne, neg_mul_neg, mul_one]

/-- Two parallel slices bound a tubular neighbourhood of the slice `X × {1}`. -/
theorem isTubularBoundary_slice :
    IsTubularBoundary ((univ : Set X) ×ˢ ({1} : Set Circle))
      ((univ : Set X) ×ˢ {Circle.exp 1, Circle.exp (-1)}) :=
  isTubularBoundary_circle_one.univ_prod (toFinite _).isCompact

/-- The circles of radii `3/4` and `5/4` bound a tubular neighbourhood of the unit circle of the
plane. -/
theorem isTubularBoundary_unitCircle :
    IsTubularBoundary {z : ℂ | ‖z‖ = 1} {z : ℂ | ‖z‖ = 3 / 4 ∨ ‖z‖ = 5 / 4} := by
  set D : Set ℂ := {z | ‖z‖ = 3 / 4 ∨ ‖z‖ = 5 / 4}
  have hD : IsCompact D := (isCompact_closedBall (0 : ℂ) (5 / 4)).of_isClosed_subset
    ((isClosed_eq continuous_norm continuous_const).union
      (isClosed_eq continuous_norm continuous_const))
    fun z hz => mem_closedBall_zero_iff.2 (by rcases hz with h | h <;> rw [h]; norm_num)
  have hn : ∀ x : D, ‖(x : ℂ)‖ = 3 / 4 ∨ ‖(x : ℂ)‖ = 5 / 4 := fun x => x.2
  have hpos : ∀ x : D, (0 : ℝ) < ‖(x : ℂ)‖ := fun x => by
    rcases hn x with h | h <;> rw [h] <;> norm_num
  let r : D → ℝ → ℝ := fun x t => 1 + (‖(x : ℂ)‖ - 1) * t
  let k : D × ℝ → ℂ := fun p => ((r p.1 p.2 / ‖(p.1 : ℂ)‖ : ℝ) : ℂ) * p.1
  have hkc : Continuous k := by
    have h0 : ∀ p : D × ℝ, ‖(p.1 : ℂ)‖ ≠ 0 := fun p => (hpos p.1).ne'
    exact ((Complex.continuous_ofReal.comp
      ((by fun_prop : Continuous fun p : D × ℝ => r p.1 p.2).div (by fun_prop) h0))).mul
      (by fun_prop)
  have hr : ∀ x : D, ∀ t ∈ Icc (0 : ℝ) 2, 0 < r x t := fun x t ht => by
    rcases hn x with h | h <;> simp only [r, h] <;> linarith [ht.1, ht.2]
  have hnorm : ∀ x : D, ∀ t ∈ Icc (0 : ℝ) 2, ‖k (x, t)‖ = r x t := fun x t ht => by
    simp only [k, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (div_pos (hr x t ht) (hpos x)), div_mul_cancel₀ _ (hpos x).ne']
  let τ : D → D := fun x => ⟨(((2 - ‖(x : ℂ)‖) / ‖(x : ℂ)‖ : ℝ) : ℂ) * x, by
    have h2 : (0 : ℝ) < 2 - ‖(x : ℂ)‖ := by rcases hn x with h | h <;> rw [h] <;> norm_num
    show ‖_‖ = _ ∨ ‖_‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos h2 (hpos x)),
      div_mul_cancel₀ _ (hpos x).ne']
    rcases hn x with h | h <;> rw [h] <;> norm_num⟩
  have hτn : ∀ x : D, ‖(τ x : ℂ)‖ = 2 - ‖(x : ℂ)‖ := fun x => by
    have h2 : (0 : ℝ) < 2 - ‖(x : ℂ)‖ := by rcases hn x with h | h <;> rw [h] <;> norm_num
    show ‖_ * _‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos h2 (hpos x)),
      div_mul_cancel₀ _ (hpos x).ne']
  refine isTubularBoundary_of_flow hD τ ?_ (fun x hx => ?_) k hkc.continuousOn (fun x => ?_)
    ?_ ?_ ?_
  · refine Continuous.subtype_mk ((Complex.continuous_ofReal.comp
      ((by fun_prop : Continuous fun x : D => 2 - ‖(x : ℂ)‖).div (by fun_prop)
        fun x => (hpos x).ne')).mul continuous_subtype_val) _
  · have := hτn x
    rw [hx] at this
    rcases hn x with h | h <;> rw [h] at this <;> norm_num at this
  · show ((r x 1 / ‖(x : ℂ)‖ : ℝ) : ℂ) * x = x
    simp [r, div_self (hpos x).ne']
  · intro x y s hs t ht
    constructor
    · intro e
      have e1 : r x s = r y t := by rw [← hnorm x s hs, ← hnorm y t ht, e]
      have e2 : (x : ℂ) = ((‖(x : ℂ)‖ / ‖(y : ℂ)‖ : ℝ) : ℂ) * y := by
        have h1 : ((r x s / ‖(x : ℂ)‖ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (div_pos (hr x s hs) (hpos x)).ne'
        apply mul_left_cancel₀ h1
        refine e.trans ?_
        show ((r y t / ‖(y : ℂ)‖ : ℝ) : ℂ) * y = _
        rw [← mul_assoc, ← Complex.ofReal_mul, e1]
        congr 2
        field_simp [(hpos x).ne', (hpos y).ne']
      rcases hn x with hx | hx <;> rcases hn y with hy | hy <;> simp only [r, hx, hy] at e1 e2
      · exact ⟨by linarith, Or.inl (Subtype.ext (by norm_num at e2; exact e2))⟩
      · have h0 : s = 0 := by linarith [hs.1, ht.1]
        refine ⟨by linarith, Or.inr ⟨h0, Subtype.ext ?_⟩⟩
        show (y : ℂ) = _ * (x : ℂ)
        rw [hx, e2]; push_cast; ring
      · have h0 : s = 0 := by linarith [hs.1, ht.1]
        refine ⟨by linarith, Or.inr ⟨h0, Subtype.ext ?_⟩⟩
        show (y : ℂ) = _ * (x : ℂ)
        rw [hx, e2]; push_cast; ring
      · exact ⟨by linarith, Or.inl (Subtype.ext (by norm_num at e2; exact e2))⟩
    · rintro ⟨rfl, rfl | ⟨rfl, rfl⟩⟩
      · rfl
      · simp only [k, r, mul_zero, add_zero, hτn]
        have hv : (τ x : ℂ) = (((2 - ‖(x : ℂ)‖) / ‖(x : ℂ)‖ : ℝ) : ℂ) * x := rfl
        rw [hv]
        have hne : (2 : ℝ) - ‖(x : ℂ)‖ ≠ 0 := by rcases hn x with h | h <;> rw [h] <;> norm_num
        rw [← mul_assoc, ← Complex.ofReal_mul]
        congr 2
        field_simp
  · ext z
    constructor
    · rintro ⟨x, rfl⟩
      show ‖k (x, 0)‖ = 1
      simp [hnorm x 0 ⟨le_rfl, zero_le_two⟩, r]
    · intro hz
      have hz' : ‖z‖ = 1 := hz
      refine ⟨⟨((3 / 4 : ℝ) : ℂ) * z, Or.inl ?_⟩, ?_⟩
      · rw [norm_mul, Complex.norm_real, hz']; norm_num
      · simp only [k, r, mul_zero, add_zero, norm_mul, Complex.norm_real, hz', mul_one]
        norm_num
        ring
  · rw [show k '' univ ×ˢ Ico 0 2 = {z | ‖z‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2)} from ?_]
    · exact isOpen_Ioo.preimage continuous_norm
    ext z
    constructor
    · rintro ⟨⟨x, t⟩, ⟨-, ht0, ht2⟩, rfl⟩
      rw [mem_ofPred_eq, hnorm x t ⟨ht0, ht2.le⟩]
      rcases hn x with h | h <;> simp only [r, h] <;> constructor <;> linarith
    · rintro ⟨hz1, hz2⟩
      have hz0 : 0 < ‖z‖ := by linarith
      rcases le_total ‖z‖ 1 with h | h
      · have h0 : ‖((3 / 4 / ‖z‖ : ℝ) : ℂ) * z‖ = 3 / 4 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          field_simp
        refine ⟨(⟨((3 / 4 / ‖z‖ : ℝ) : ℂ) * z, Or.inl h0⟩, 4 * (1 - ‖z‖)),
          ⟨mem_univ _, by linarith, by linarith⟩, ?_⟩
        simp only [k, r, h0]
        rw [← mul_assoc, ← Complex.ofReal_mul]
        convert one_mul z
        norm_cast
        field_simp
        ring
      · have h0 : ‖((5 / 4 / ‖z‖ : ℝ) : ℂ) * z‖ = 5 / 4 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          field_simp
        refine ⟨(⟨((5 / 4 / ‖z‖ : ℝ) : ℂ) * z, Or.inr h0⟩, 4 * (‖z‖ - 1)),
          ⟨mem_univ _, by linarith, by linarith⟩, ?_⟩
        simp only [k, r, h0]
        rw [← mul_assoc, ← Complex.ofReal_mul]
        convert one_mul z
        norm_cast
        field_simp
        ring

/-- The two tori of radii `3/4` and `5/4` bound a tubular neighbourhood of the standard torus of
the open solid torus. -/
theorem isTubularBoundary_standardTorus :
    IsTubularBoundary {p : ℂ × Circle | ‖p.1‖ = 1}
      {p : ℂ × Circle | ‖p.1‖ = 3 / 4 ∨ ‖p.1‖ = 5 / 4} := by
  have h := isTubularBoundary_unitCircle.prod_univ (X := Circle)
    ((isCompact_closedBall (0 : ℂ) (5 / 4)).of_isClosed_subset
      ((isClosed_eq continuous_norm continuous_const).union
        (isClosed_eq continuous_norm continuous_const))
      fun z hz => mem_closedBall_zero_iff.2 (by rcases hz with h | h <;> rw [h]; norm_num))
  convert h using 1 <;> ext p <;> simp

end Manifold3
