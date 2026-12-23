import Canon.Other.Proofs.Lemmas.Manifold.Bicollar.Boundary
import Canon.Other.Proofs.Lemmas.Manifold.HalfSpace.T2
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Sum
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Delete
import Canon.Other.Proofs.Manifold.ThreeManifold.EmbeddedSurface
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Balls and products bounded by a component of a surface

A component of a two-sided surface that bounds a ball, or that is parallel to the boundary, bounds
a closed region on one side of it; it may be deleted with everything inside, keeping labels.
-/

noncomputable section

open Set Filter Topology Metric Path
open scoped unitInterval

namespace Canon

variable {M : Type*} [TopologicalSpace M] {x₀ : M} {V : Type*}
  {act : FundamentalGroup M x₀ → V → V} {S C : Set M}

/-- A clopen part of a two-sided surface has a full collar that meets the surface only in it. -/
theorem IsTwoSided.exists_collar (h : IsTwoSided S) (hCS : C ⊆ S)
    (hC : IsOpen (Subtype.val ⁻¹' C : Set S)) :
    ∃ c : C × ℝ → M, IsOpenEmbedding c ∧ (∀ u : C, c (u, 0) = u) ∧ range c ∩ S ⊆ C := by
  obtain ⟨b, hb, hb₀⟩ := h
  let φ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 :=
    Homeomorph.unitBall.trans (Homeomorph.setCongr (by simp [Real.ball_eq_Ioo]))
  have hφ : (φ 0 : ℝ) = 0 := by simp [φ, Homeomorph.setCongr]
  let i : C → S := fun u => ⟨u, hCS u.2⟩
  have hi : IsOpenEmbedding i :=
    ⟨(IsEmbedding.inclusion hCS), by
      convert hC
      ext s
      exact ⟨fun ⟨u, hu⟩ => by subst hu; exact u.2, fun hs => ⟨⟨s, hs⟩, rfl⟩⟩⟩
  refine ⟨fun z => b (i z.1, φ z.2), hb.comp (hi.prodMap φ.isOpenEmbedding), fun u => ?_, ?_⟩
  · show b (i u, φ (0 : ℝ)) = u
    rw [show φ (0 : ℝ) = ⟨0, by simp⟩ from Subtype.ext hφ]
    exact hb₀ (i u)
  · rintro _ ⟨⟨z, rfl⟩, hzS⟩
    have h := hb.injective (hb₀ ⟨_, hzS⟩)
    have h' : ((b (i z.1, φ z.2)) : M) = (i z.1 : M) := congrArg (fun w => (w.1 : M)) h
    show b (i z.1, φ z.2) ∈ C
    rw [show b (i z.1, φ z.2) = (i z.1 : M) from h']
    exact z.1.2

/-- A set with a full collar is locally bicollared. -/
theorem isLocallyBicollared_of_collar {c : C × ℝ → M} (hc : IsOpenEmbedding c)
    (hc₀ : ∀ u : C, c (u, 0) = u) : IsLocallyBicollared C := fun x => by
  refine ⟨univ, isOpen_univ, mem_univ x, fun w => c (w.1.1, (w.2 : ℝ)), ?_, fun u => hc₀ u.1⟩
  exact hc.comp ((isOpen_univ.isOpenEmbedding_subtypeVal).prodMap
    (isOpen_Ioo.isOpenEmbedding_subtypeVal))

/-- A set that contains an interior point of the manifold in its interior contains a Euclidean
neighbourhood of it; an injective continuous coordinate on that cannot attain a minimum there. -/
theorem false_of_coordinate_min {K : Set M} {x : M} (hx : x ∈ interior K)
    (hxM : x ∈ manifoldInterior 3 M) {O : Set M} (hO : IsOpen O) (hxO : x ∈ O)
    (ψ : M → EuclideanSpace ℝ (Fin 3)) (hψ : ContinuousOn ψ (K ∩ O)) (hψi : InjOn ψ (K ∩ O))
    (j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (hj : ∀ y ∈ K ∩ O, j (ψ x) ≤ j (ψ y)) (hj0 : j ≠ 0) :
    False := by
  obtain ⟨e, he⟩ := hxM
  set U := e.target ∩ e.symm ⁻¹' (interior K ∩ O)
  have hU : IsOpen U := e.isOpen_inter_preimage_symm (isOpen_interior.inter hO)
  have hmaps : MapsTo e.symm U (K ∩ O) := fun v hv => ⟨interior_subset hv.2.1, hv.2.2⟩
  have hopen := isOpen_image_of_continuousOn_injOn hU
    (hψ.comp (e.continuousOn_symm.mono inter_subset_left) hmaps)
    (hψi.comp (e.symm.injOn.mono inter_subset_left) hmaps)
  have hxU : ψ x ∈ (ψ ∘ e.symm) '' U :=
    ⟨e x, ⟨e.map_source he, by simp [e.left_inv he, hx, hxO]⟩, by simp [e.left_inv he]⟩
  obtain ⟨v, hv⟩ : ∃ v, j v < 0 := by
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hj0
    rcases lt_or_gt_of_ne hv with h | h
    · exact ⟨v, by simpa using h⟩
    · exact ⟨-v, by simpa using h⟩
  have hcurve : Tendsto (fun t : ℝ => ψ x + t • v) (𝓝[>] 0) (𝓝 (ψ x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by
      have : Continuous fun t : ℝ => ψ x + t • v := by fun_prop
      simpa using this.tendsto 0)
  obtain ⟨t, ht, ht'⟩ := (eventually_mem_nhdsWithin.and
    (hcurve.eventually (hopen.mem_nhds hxU))).exists
  obtain ⟨w, hw, hwe⟩ := ht'
  have := hj _ (hmaps hw)
  rw [show ψ (e.symm w) = ψ x + t • v from hwe, map_add, map_smul, smul_eq_mul] at this
  nlinarith [show (0 : ℝ) < t from ht, mul_neg_of_pos_of_neg (show (0 : ℝ) < t from ht) hv]

/-- The closed unit ball of space. -/
abbrev UnitBall : Type := closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- A component that bounds a ball is deleted with what lies in the ball: the labels extend. -/
theorem exists_labelling_of_ball (hM : IsTopologicalManifoldWithBoundary 3 M) (hS : IsClosed S)
    {c : C × ℝ → M} (hc : IsOpenEmbedding c) (hc₀ : ∀ u : C, c (u, 0) = u)
    (hcS : range c ∩ S ⊆ C) (hsphere : Nonempty (C ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {f : UnitBall → M} (hf : IsEmbedding f)
    (hfC : f '' {p | ‖(p : EuclideanSpace ℝ (Fin 3))‖ = 1} = C) (L : Labelling act Sᶜ) :
    IsClosed (range f) ∧ IsOpen (range f \ C) ∧ C ⊆ range f ∧
      range f \ C ⊆ manifoldInterior 3 M ∧
      ∃ L' : Labelling act (S \ range f)ᶜ, ∀ (x : M) (hx' : x ∈ (S \ range f)ᶜ) (hx : x ∈ Sᶜ),
        x ∉ range f → ∀ p, L'.toFun x hx' p = L.toFun x hx p := by
  have := hM.t2Space
  have hK : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hCK : C ⊆ range f := hfC ▸ image_subset_range f _
  classical
  let F : EuclideanSpace ℝ (Fin 3) → M := fun v =>
    if hv : v ∈ closedBall 0 1 then f ⟨v, hv⟩ else f ⟨0, by simp⟩
  have hFf : ∀ p : UnitBall, F p = f p := fun p => dif_pos p.2
  have hball : F '' ball 0 1 = range f \ C := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv' : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := ball_subset_closedBall hv
      rw [show F v = f ⟨v, hv'⟩ from dif_pos hv', ← hfC]
      refine ⟨mem_range_self _, fun ⟨p, hp, he⟩ => ?_⟩
      rw [hf.injective he] at hp
      exact absurd hp (by simpa using (mem_ball_zero_iff.1 hv).ne)
    · rintro ⟨⟨p, rfl⟩, hp⟩
      refine ⟨p, mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 p.2) fun h => ?_),
        hFf p⟩
      exact hp (hfC ▸ mem_image_of_mem f h)
  have hFc : ContinuousOn F (ball 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hf.continuous.comp (continuous_inclusion (ball_subset_closedBall (x :=
      (0 : EuclideanSpace ℝ (Fin 3)))))).congr fun v => ?_
    exact (hFf ⟨v, ball_subset_closedBall v.2⟩).symm
  have hFi : InjOn F (ball 0 1) := fun v hv w hw h => by
    have := hf.injective (((hFf ⟨v, ball_subset_closedBall hv⟩).symm.trans h).trans
      (hFf ⟨w, ball_subset_closedBall hw⟩))
    exact congrArg Subtype.val this
  have hW : IsOpen (range f \ C) :=
    hball ▸ (isOpen_image_and_subset_manifoldInterior hM isOpen_ball hFc hFi).1
  refine ⟨hK, hW, hCK,
    hball ▸ (isOpen_image_and_subset_manifoldInterior hM isOpen_ball hFc hFi).2, ?_⟩
  obtain ⟨e₂⟩ := hsphere
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hCman : IsTopologicalManifoldWithBoundary 2 C :=
    (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      (manifoldInterior_eq_univ_of_chartedSpace (n := 2)
        (M := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).of_homeomorph e₂.symm
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have : PathConnectedSpace C := by
    have := isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_sphere hrank (0 : EuclideanSpace ℝ (Fin 3)) zero_le_one)
    exact e₂.symm.surjective.pathConnectedSpace e₂.symm.continuous
  obtain ⟨u₀⟩ : Nonempty C := PathConnectedSpace.nonempty
  have hrim : ∀ a ∈ C, ∃ p : UnitBall, ‖(p : EuclideanSpace ℝ (Fin 3))‖ = 1 ∧ f p = a :=
    fun a ha => by
      rw [← hfC] at ha
      obtain ⟨p, hp, rfl⟩ := ha
      exact ⟨p, hp, rfl⟩
  obtain ⟨p₀, hp₀, hfp₀⟩ := hrim u₀ u₀.2
  have : ContractibleSpace UnitBall :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  refine exists_labelling_of_region hc hc₀ L hK hS hCK hW hcS ?_ ?_
    (isPreconnected_iff_preconnectedSpace.2 inferInstance) ?_ ?_
  · intro a ha
    obtain ⟨p, hp, rfl⟩ := hrim a ha
    rw [← hball]
    have hmem : (p : EuclideanSpace ℝ (Fin 3)) ∈ closure (ball 0 1) := by
      rw [closure_ball _ one_ne_zero]; exact p.2
    have hFC : ContinuousOn F (closedBall 0 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hf.continuous.congr fun v => (hFf v).symm
    rw [← hFf p]
    exact (hFC.mono closure_ball_subset_closedBall).image_closure
      (mem_image_of_mem F hmem)
  · intro hint
    have hb : u₀ ∉ manifoldBoundary 2 C := by
      rw [← image_manifoldBoundary e₂.symm, manifoldBoundary_eq_empty_iff.2
        (manifoldInterior_eq_univ_of_chartedSpace (n := 2)
          (M := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))]
      simp
    have hu₀ : (u₀ : M) ∈ manifoldInterior 3 M := not_not.1
      (mt ((isLocallyBicollared_of_collar hc hc₀).mem_manifoldBoundary_iff hCman u₀).1 hb)
    let g := hf.toHomeomorph
    let ψ : M → EuclideanSpace ℝ (Fin 3) :=
      fun y => if hy : y ∈ range f then (g.symm ⟨y, hy⟩ : UnitBall) else 0
    have hψf : ∀ p, ψ (f p) = p := fun p => by
      simp only [ψ, dif_pos (mem_range_self p)]
      exact congrArg Subtype.val (g.symm_apply_apply p)
    refine false_of_coordinate_min (hint u₀.2) hu₀ isOpen_univ (mem_univ _) ψ ?_ ?_
      (-(innerSL ℝ (p₀ : EuclideanSpace ℝ (Fin 3)))) ?_ ?_
    · rw [inter_univ, continuousOn_iff_continuous_domRestrict]
      refine (continuous_subtype_val.comp g.symm.continuous).congr fun y => ?_
      simp only [Function.comp_apply, Set.domRestrict_apply, ψ, dif_pos y.2]
    · rw [inter_univ]
      rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ h
      rw [hψf, hψf] at h
      rw [Subtype.ext h]
    · rw [← hfp₀]
      rintro _ ⟨⟨q, rfl⟩, -⟩
      simp only [hψf, _root_.neg_apply, innerSL_apply_apply, neg_le_neg_iff]
      rw [real_inner_self_eq_norm_sq, hp₀]
      calc _ ≤ ‖(p₀ : EuclideanSpace ℝ (Fin 3))‖ * ‖(q : EuclideanSpace ℝ (Fin 3))‖ :=
            real_inner_le_norm _ _
        _ ≤ 1 ^ 2 := by rw [hp₀, one_mul, one_pow]; exact mem_closedBall_zero_iff.1 q.2
    · intro h
      have := congrArg (fun l : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => l p₀) h
      simp [hp₀] at this
  · rintro _ ⟨p, rfl⟩
    exact ⟨u₀, u₀.2, ((PathConnectedSpace.somePath p p₀).map hf.continuous).cast rfl hfp₀.symm,
      fun t => mem_range_self _⟩
  · intro a b ha hb ζ hζ
    let ζ' : Path a b :=
      ((PathConnectedSpace.somePath (⟨a, ha⟩ : C) ⟨b, hb⟩).map continuous_subtype_val)
    refine ⟨ζ', fun t => Subtype.coe_prop _, ?_⟩
    choose z hz using hζ
    have hz' : Continuous z :=
      hf.continuous_iff.2 (by simpa [Function.comp_def, hz] using ζ.continuous)
    obtain ⟨pa, -, rfl⟩ := hrim a ha
    obtain ⟨pb, -, rfl⟩ := hrim b hb
    have hw : ∀ t, ∃ w, f w = ζ' t := fun t => hCK (Subtype.coe_prop _)
    choose w hw using hw
    have hw' : Continuous w :=
      hf.continuous_iff.2 (by simpa [Function.comp_def, hw] using ζ'.continuous)
    let P : Path pa pb := ⟨⟨z, hz'⟩, hf.injective (by rw [hz, ζ.source]),
      hf.injective (by rw [hz, ζ.target])⟩
    let Q : Path pa pb := ⟨⟨w, hw'⟩, hf.injective (by rw [hw, ζ'.source]),
      hf.injective (by rw [hw, ζ'.target])⟩
    have e1 : P.map hf.continuous = ζ := Path.ext (funext hz)
    have e2 : Q.map hf.continuous = ζ' := Path.ext (funext hw)
    rw [← e1, ← e2]
    exact (SimplyConnectedSpace.paths_homotopic P Q).map ⟨f, hf.continuous⟩

/-- The coordinate along the first half-line when the upper half-plane is folded onto a quadrant
by a square root. -/
def foldFirst (w : EuclideanHalfSpace 3) : ℝ :=
  √((√(w.val 1 ^ 2 + w.val 0 ^ 2) + w.val 1) / 2)

/-- The coordinate along the second half-line of that quadrant. -/
def foldSecond (w : EuclideanHalfSpace 3) : ℝ :=
  √((√(w.val 1 ^ 2 + w.val 0 ^ 2) - w.val 1) / 2)

/-- The fold is the squaring map in the first two coordinates. -/
theorem fold_spec (w : EuclideanHalfSpace 3) :
    w.val 1 = foldFirst w ^ 2 - foldSecond w ^ 2 ∧ w.val 0 = 2 * foldFirst w * foldSecond w := by
  set r := √(w.val 1 ^ 2 + w.val 0 ^ 2) with hr
  have hr2 : r ^ 2 = w.val 1 ^ 2 + w.val 0 ^ 2 := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hw : 0 ≤ w.val 0 := w.2
  have habs : |w.val 1| ≤ r := abs_le_of_sq_le_sq (by rw [hr2]; nlinarith) hr0
  have h1 := abs_le.1 habs
  have ha : foldFirst w ^ 2 = (r + w.val 1) / 2 := Real.sq_sqrt (by linarith)
  have hb : foldSecond w ^ 2 = (r - w.val 1) / 2 := Real.sq_sqrt (by linarith)
  refine ⟨by rw [ha, hb]; ring, ?_⟩
  rw [← abs_of_nonneg hw,
    ← abs_of_nonneg (show 0 ≤ 2 * foldFirst w * foldSecond w from
      mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))]
  refine (sq_eq_sq_iff_abs_eq_abs _ _).1 ?_
  rw [mul_pow, mul_pow, ha, hb]
  nlinarith

/-- A component parallel to the boundary is deleted with what lies in the product: the labels
extend. -/
theorem nonempty_labelling_of_product (hM : IsTopologicalManifoldWithBoundary 3 M)
    (hS : IsClosed S) {c : C × ℝ → M} (hc : IsOpenEmbedding c) (hc₀ : ∀ u : C, c (u, 0) = u)
    (hcS : range c ∩ S ⊆ C) (hCman : IsTopologicalManifoldWithBoundary 2 C) (hCc : IsConnected C)
    {h : C × I → M} (hh : IsClosedEmbedding h) (h0 : ∀ u, h (u, 0) = u)
    (h1 : ∀ u, h (u, 1) ∈ manifoldBoundary 3 M)
    (hbd : ∀ u ∈ manifoldBoundary 2 C, ∀ t, h (u, t) ∈ manifoldBoundary 3 M)
    (L : Labelling act Sᶜ) :
    IsClosed (range h) ∧ IsOpen (range h \ C) ∧ C ⊆ range h ∧
      Nonempty (Labelling act (S \ range h)ᶜ) := by
  classical
  have := hM.t2Space
  have hCK : C ⊆ range h := fun x hx => ⟨_, h0 ⟨x, hx⟩⟩
  have hlevel : ∀ (u : C) (t : I), h (u, t) ∈ C → (t : ℝ) = 0 := fun u t ht => by
    have := hh.injective (show h (⟨_, ht⟩, 0) = h (u, t) from h0 _)
    rw [Prod.mk.injEq] at this
    rw [← this.2]; rfl
  have hW : IsOpen (range h \ C) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨⟨⟨u, t⟩, rfl⟩, hut⟩
    have ht : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun e => hut (by
      rw [show t = 0 from Subtype.ext e.symm, h0]; exact u.2)
    obtain ⟨d, hd⟩ := hCman.exists_chart u
    let pt : EuclideanHalfSpace 3 → EuclideanHalfSpace 2 := fun w =>
      ⟨!₂[foldFirst w, w.val 2], show 0 ≤ foldFirst w from Real.sqrt_nonneg _⟩
    have hpt : Continuous pt := by unfold pt foldFirst; fun_prop
    have hbb : Continuous foldSecond := by unfold foldSecond; fun_prop
    let W : Set (EuclideanHalfSpace 3) := {w | foldSecond w < 1} ∩ pt ⁻¹' d.target
    have hWo : IsOpen W :=
      (isOpen_lt hbb continuous_const).inter (d.open_target.preimage hpt)
    let g : W → M := fun w =>
      h (d.symm (pt w), ⟨1 - foldSecond w, sub_nonneg.2 w.2.1.le,
        sub_le_self _ (Real.sqrt_nonneg _)⟩)
    have hgc : Continuous g := by
      refine hh.continuous.comp ((d.continuousOn_symm.comp_continuous
        (hpt.comp continuous_subtype_val) fun w => w.2.2).prodMk ?_)
      exact Continuous.subtype_mk (continuous_const.sub (hbb.comp continuous_subtype_val)) _
    have hgi : Function.Injective g := fun w w' e => by
      have e' := Prod.mk.injEq .. ▸ hh.injective e
      have ea : pt w = pt w' := d.symm.injOn w.2.2 w'.2.2 e'.1
      have eb : foldSecond w = foldSecond w' := by
        have := congrArg (fun s : I => (s : ℝ)) e'.2
        simpa using this
      have ea0 : foldFirst w = foldFirst w' := by
        simpa [pt] using congrArg (fun v : EuclideanHalfSpace 2 => v.val 0) ea
      have ez : w.1.val 2 = w'.1.val 2 := by
        simpa [pt] using congrArg (fun v : EuclideanHalfSpace 2 => v.val 1) ea
      obtain ⟨f1, f0⟩ := fold_spec w.1
      obtain ⟨g1, g0⟩ := fold_spec w'.1
      refine Subtype.ext (Subtype.ext (PiLp.ext fun i => ?_))
      fin_cases i
      · show w.1.val 0 = w'.1.val 0
        rw [f0, g0, ea0, eb]
      · show w.1.val 1 = w'.1.val 1
        rw [f1, g1, ea0, eb]
      · exact ez
    have : SecondCountableTopology (EuclideanHalfSpace 3) :=
      inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
    have hWman : IsTopologicalManifoldWithBoundary 3 W :=
      (isTopologicalManifoldWithBoundary_of_chartedSpace
        (M := EuclideanHalfSpace 3)).of_isOpenEmbedding hWo.isOpenEmbedding_subtypeVal
    have hgb : ∀ w ∈ manifoldBoundary 3 W, g w ∈ manifoldBoundary 3 M := fun w hw => by
      have h00 := mem_manifoldBoundary_halfSpace_iff.1
        ((mem_manifoldBoundary_iff_of_isOpenEmbedding hWo.isOpenEmbedding_subtypeVal w).2 hw)
      rw [(fold_spec w.1).2, mul_eq_zero, mul_eq_zero] at h00
      rcases h00 with (h00 | h00) | h00
      · norm_num at h00
      · refine hbd _ ?_ _
        rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff d (d.map_target w.2.2),
          d.right_inv w.2.2, mem_manifoldBoundary_halfSpace_iff]
        simpa [pt] using h00
      · show h (_, _) ∈ manifoldBoundary 3 M
        simp only [h00, sub_zero]
        exact h1 _
    have hopen := isOpenMap_of_injective_boundary hWman hM hgc hgi hgb
    set a₀ := (d u).val 0 with ha₀
    set b₀ := 1 - (t : ℝ) with hb₀
    have ha : 0 ≤ a₀ := (d u).2
    have hb : 0 ≤ b₀ := sub_nonneg.2 t.2.2
    let w₀ : EuclideanHalfSpace 3 :=
      ⟨!₂[2 * a₀ * b₀, a₀ ^ 2 - b₀ ^ 2, (d u).val 1], by simp; positivity⟩
    have hr : √((a₀ ^ 2 - b₀ ^ 2) ^ 2 + (2 * a₀ * b₀) ^ 2) = a₀ ^ 2 + b₀ ^ 2 := by
      rw [show (a₀ ^ 2 - b₀ ^ 2) ^ 2 + (2 * a₀ * b₀) ^ 2 = (a₀ ^ 2 + b₀ ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have hA : foldFirst w₀ = a₀ := by
      simp only [foldFirst, w₀]
      simp [hr, Real.sqrt_sq ha]
    have hB : foldSecond w₀ = b₀ := by
      simp only [foldSecond, w₀]
      simp [hr, Real.sqrt_sq hb]
    have hptw : pt w₀ = d u := by
      refine Subtype.ext (PiLp.ext fun i => ?_)
      fin_cases i
      · simpa [pt] using hA
      · simp [pt, w₀]
    have hw₀ : w₀ ∈ W := ⟨show foldSecond w₀ < 1 by rw [hB]; linarith,
      show pt w₀ ∈ d.target by rw [hptw]; exact d.map_source hd⟩
    have hgw : g ⟨w₀, hw₀⟩ = h (u, t) := by
      refine congrArg h (Prod.ext ?_ (Subtype.ext ?_))
      · show d.symm (pt w₀) = u
        rw [hptw, d.left_inv hd]
      · show 1 - foldSecond w₀ = (t : ℝ)
        rw [hB, hb₀, sub_sub_cancel]
    refine mem_of_superset ((hopen univ isOpen_univ).mem_nhds ⟨_, mem_univ _, hgw⟩) ?_
    rintro _ ⟨w, -, rfl⟩
    refine ⟨mem_range_self _, fun hwC => ?_⟩
    have := hlevel _ _ hwC
    have hlt := w.2.1
    simp only [mem_ofPred_eq] at hlt
    exact absurd this (by simp only; linarith)
  refine ⟨hh.isClosed_range, hW, hCK,
    ⟨(exists_labelling_of_region hc hc₀ L hh.isClosed_range hS
      hCK hW hcS ?_ ?_ hCc.isPreconnected ?_ ?_).choose⟩⟩
  · intro x hx
    have hlim : Tendsto (fun n : ℕ => h (⟨x, hx⟩, (⟨1 / (n + 1 : ℝ), by positivity,
        (div_le_one (by positivity)).2 (le_add_of_nonneg_left n.cast_nonneg)⟩ : I)))
        atTop (𝓝 (h (⟨x, hx⟩, 0))) :=
      (hh.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds
        (tendsto_subtype_rng.2 tendsto_one_div_add_atTop_nhds_zero_nat))
    rw [h0] at hlim
    refine mem_closure_of_tendsto hlim (Eventually.of_forall fun n => ⟨mem_range_self _,
      fun hn => ?_⟩)
    have := hlevel _ _ hn
    simp only [one_div, inv_eq_zero] at this
    exact absurd this (by positivity)
  · intro hint
    obtain ⟨x, hx⟩ := hCc.nonempty
    obtain ⟨d₀, hd₀⟩ := hCman.exists_chart ⟨x, hx⟩
    let z := d₀ ⟨x, hx⟩
    let shift : ℝ → EuclideanHalfSpace 2 := fun s =>
      ⟨z.val + |s| • EuclideanSpace.single 0 1, by simpa using add_nonneg z.2 (abs_nonneg s)⟩
    have hshift : Continuous shift := by unfold shift; fun_prop
    have hz : shift 0 = z := Subtype.ext (by simp [shift])
    obtain ⟨s, hs, hspos⟩ : ∃ s, shift s ∈ d₀.target ∧ 0 < |s| :=
      (((hshift.tendsto 0).eventually
        (hz ▸ d₀.open_target.mem_nhds (d₀.map_source hd₀) : d₀.target ∈ 𝓝 (shift 0))).filter_mono
          nhdsWithin_le_nhds |>.and (eventually_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ))).exists.imp
        fun s hs => ⟨hs.1, abs_pos.2 hs.2⟩
    set u := d₀.symm (shift s)
    have hu : u ∈ manifoldInterior 2 C := by
      rw [OpenPartialHomeomorph.mem_manifoldInterior_iff d₀ (d₀.map_target hs), d₀.right_inv hs]
      exact mem_manifoldInterior_of_pos (by simpa [shift] using add_pos_of_nonneg_of_pos z.2 hspos)
    have huM : (u : M) ∈ manifoldInterior 3 M := not_not.1
      (mt ((isLocallyBicollared_of_collar hc hc₀).mem_manifoldBoundary_iff hCman u).1
        (not_not_intro hu))
    let gh := hh.isEmbedding.toHomeomorph
    let ψ : M → EuclideanSpace ℝ (Fin 3) := fun y =>
      if hy : y ∈ range h then
        !₂[(d₀ (gh.symm ⟨y, hy⟩).1).val 0, (d₀ (gh.symm ⟨y, hy⟩).1).val 1,
          ((gh.symm ⟨y, hy⟩).2 : ℝ)]
      else 0
    have hψh : ∀ q, ψ (h q) = !₂[(d₀ q.1).val 0, (d₀ q.1).val 1, (q.2 : ℝ)] := fun q => by
      simp only [ψ, dif_pos (mem_range_self q)]
      rw [show gh.symm ⟨h q, mem_range_self q⟩ = q from gh.symm_apply_apply q]
    obtain ⟨O, hO, hOe⟩ := hh.isEmbedding.isInducing.isOpen_iff.1
      (d₀.open_source.preimage (continuous_fst : Continuous fun q : C × I => q.1))
    have huO : (u : M) ∈ O := by
      have : ((u, 0) : C × I) ∈ h ⁻¹' O := by rw [hOe]; exact d₀.map_target hs
      rwa [mem_preimage, h0] at this
    have hsrc : ∀ q, h q ∈ O → q.1 ∈ d₀.source := fun q hq => by
      have : q ∈ h ⁻¹' O := hq
      rwa [hOe] at this
    refine false_of_coordinate_min (hint u.2) huM hO huO ψ ?_ ?_
      (EuclideanSpace.proj (2 : Fin 3)) ?_ ?_
    · rw [continuousOn_iff_continuous_domRestrict]
      have hq : Continuous fun y : ↥(range h ∩ O) => gh.symm ⟨y, y.2.1⟩ :=
        gh.symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
      have hd1 : Continuous fun y : ↥(range h ∩ O) => (d₀ (gh.symm ⟨y, y.2.1⟩).1).val :=
        continuous_subtype_val.comp (d₀.continuousOn.comp_continuous (continuous_fst.comp hq)
          fun y => hsrc _ (by
            rw [show h (gh.symm ⟨y, y.2.1⟩) = y from congrArg Subtype.val
              (gh.apply_symm_apply ⟨(y : M), y.2.1⟩)]
            exact y.2.2))
      refine Continuous.congr (f := fun y : ↥(range h ∩ O) =>
        !₂[(d₀ (gh.symm ⟨y, y.2.1⟩).1).val 0, (d₀ (gh.symm ⟨y, y.2.1⟩).1).val 1,
          ((gh.symm ⟨y, y.2.1⟩).2 : ℝ)]) (by fun_prop) fun y => ?_
      simp only [Set.domRestrict_apply, ψ, dif_pos y.2.1]
    · rintro _ ⟨⟨q, rfl⟩, hq⟩ _ ⟨⟨q', rfl⟩, hq'⟩ e
      rw [hψh, hψh] at e
      have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
      have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e
      have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
      simp at e0 e1 e2
      refine congrArg h (Prod.ext (d₀.injOn (hsrc _ hq) (hsrc _ hq')
        (Subtype.ext (PiLp.ext fun i => ?_))) (Subtype.ext e2))
      fin_cases i
      exacts [e0, e1]
    · rintro _ ⟨⟨q, rfl⟩, -⟩
      rw [← h0 u, hψh, hψh]
      simpa using q.2.2.1
    · intro e
      simpa using congrArg
        (fun l : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => l (EuclideanSpace.single 2 1)) e
  · rintro _ ⟨⟨u, t⟩, rfl⟩
    exact ⟨u, u.2,
      (((Path.mk ⟨fun s => (u, t * σ s), by fun_prop⟩ (by simp) (by simp) :
        Path (u, t) (u, (0 : I)))).map hh.continuous).cast rfl (h0 u).symm,
      fun s => mem_range_self _⟩
  · intro a b ha hb ζ hζ
    choose q hq using hζ
    have hqc : Continuous q :=
      hh.isEmbedding.continuous_iff.2 (by simpa [Function.comp_def, hq] using ζ.continuous)
    have q0 : q 0 = (⟨a, ha⟩, 0) := hh.injective (by rw [hq, ζ.source, h0])
    have q1 : q 1 = (⟨b, hb⟩, 0) := hh.injective (by rw [hq, ζ.target, h0])
    refine ⟨⟨⟨fun s => ((q s).1 : M), continuous_subtype_val.comp hqc.fst⟩, by simp [q0],
      by simp [q1]⟩, fun s => (q s).1.2, ?_⟩
    refine homotopic_of_square (fun l s => h ((q s).1, (q s).2 * σ l))
      (hh.continuous.comp ((hqc.fst.comp continuous_snd).prodMk (by fun_prop)))
      (fun s => by simp [hq]) (fun s => ?_) (fun l => ?_) fun l => ?_
    · simp [h0]
    · simp [q0, h0]
    · simp [q1, h0]

end Canon
