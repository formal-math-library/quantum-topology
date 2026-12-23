/-
A manifold inside the complement of the cores of the solid tori glued to it.
-/
import Canon.Lemmas.LowDimensionalTopology.Homeo.Chambers.PuncturedTube
import Canon.Lemmas.Manifold3.DehnFillingManifold

/-!
# Retracting the complement of the cores

Solid tori less their cores retract by deformation onto their boundary tori, so the complement of
the cores of glued solid tori retracts by deformation onto the space they are glued to.

## Main results

* `LowDimensionalTopology.Chambers.exists_retraction`.

This file contains auxiliary lemmas only.
-/

open Set Topology Metric Manifold3 FundamentalGroup
open scoped unitInterval

noncomputable section

namespace LowDimensionalTopology.Chambers

/-- Maps on finitely many closed pieces that agree on the overlaps glue. -/
theorem exists_glue {κ T W X P : Type*} [Finite κ] [TopologicalSpace T] [TopologicalSpace W]
    [TopologicalSpace X] [TopologicalSpace P] {e₀ : X → T} {e : κ → P → T}
    (he₀ : IsClosedEmbedding e₀) (he : ∀ i, IsClosedEmbedding (e i))
    (hcov : range e₀ ∪ ⋃ i, range (e i) = univ)
    (hdisj : ∀ i k, i ≠ k → Disjoint (range (e i)) (range (e k))) (f₀ : C(X, W)) (f : κ → C(P, W))
    (hcomp : ∀ i p x, e₀ x = e i p → f₀ x = f i p) :
    ∃ F : C(T, W), (∀ x, F (e₀ x) = f₀ x) ∧ ∀ i p, F (e i p) = f i p := by
  classical
  have hcov' : ∀ y, y ∈ range e₀ ∨ ∃ i, y ∈ range (e i) := fun y => by
    rcases hcov.ge (mem_univ y) with h | h
    exacts [Or.inl h, Or.inr (mem_iUnion.1 h)]
  let F : T → W := fun y =>
    if hy : y ∈ range e₀ then f₀ hy.choose
    else f ((hcov' y).resolve_left hy).choose ((hcov' y).resolve_left hy).choose_spec.choose
  have h₀ : ∀ x, F (e₀ x) = f₀ x := fun x => by
    have hy : e₀ x ∈ range e₀ := mem_range_self x
    show (if hy : _ then _ else _) = _
    rw [dif_pos hy, he₀.injective hy.choose_spec]
  have h₁ : ∀ i p, F (e i p) = f i p := fun i p => by
    by_cases hy : e i p ∈ range e₀
    · obtain ⟨x, hx⟩ := hy
      rw [← hx, h₀]
      exact hcomp i p x hx
    · have gen : ∀ k, ∀ hk : e i p ∈ range (e k), f k hk.choose = f i p := fun k hk => by
        obtain rfl : i = k := by_contra fun hne =>
          disjoint_left.1 (hdisj i k hne) (mem_range_self p) hk
        rw [(he i).injective hk.choose_spec]
      show (if hy : _ then _ else _) = _
      rw [dif_neg hy]
      exact gen _ _
  refine ⟨⟨F, ?_⟩, h₀, h₁⟩
  let C : Option κ → Set T := fun o => o.elim (range e₀) fun i => range (e i)
  refine (locallyFinite_of_finite C).continuous (eq_univ_of_forall fun y => ?_)
    (fun o => ?_) fun o => ?_
  · rcases hcov' y with h | ⟨i, h⟩
    exacts [mem_iUnion.2 ⟨none, h⟩, mem_iUnion.2 ⟨some i, h⟩]
  · cases o
    exacts [he₀.isClosed_range, (he _).isClosed_range]
  · rcases o with _ | i
    · rw [show C none = range e₀ from rfl, ← image_univ,
        he₀.isEmbedding.isInducing.continuousOn_image_iff, continuousOn_univ]
      exact f₀.continuous.congr fun x => (h₀ x).symm
    · rw [show C (some i) = range (e i) from rfl, ← image_univ,
        (he i).isEmbedding.isInducing.continuousOn_image_iff, continuousOn_univ]
      exact (f i).continuous.congr fun p => (h₁ i p).symm

variable {ι : Type*} [Finite ι] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {j : X → Y} {g : ι → closedBall (0 : ℂ) 1 × Circle → Y} {φ : ι → Circle × Circle → X}

/-- **The complement of the cores retracts by deformation onto the space.** -/
theorem exists_retraction
    (hgl : IsDehnFillingGluing j g (fun i => range (φ i)) fun i u => φ i (u, 1))
    (hφ : ∀ i, Continuous (φ i)) (hseam : ∀ i a, g i (rimMap a).1 = j (φ i a)) {A : Set Y}
    (hA : A = (⋃ i, g i '' {p | (p.1 : ℂ) = 0})ᶜ) :
    ∃ (ι₀ : C(X, A)) (r : C(A, X)),
      (∀ x, (ι₀ x : Y) = j x) ∧ (∀ x, r (ι₀ x) = x) ∧
      (∀ i (p : PuncturedTube) (hp : g i p.1 ∈ A), r ⟨g i p.1, hp⟩ = φ i (dirMap p)) ∧
      Nonempty ((ι₀.comp r).Homotopy (ContinuousMap.id A)) := by
  obtain ⟨hj, hg, hgd, hcov, -, -, -⟩ := id hgl
  have hrim : ∀ i p, ‖(p.1 : ℂ)‖ ≠ 1 → g i p ∉ range j := fun i p hp h =>
    hp ((hgl.apply_mem_range_iff_norm_eq_one i p).1 h)
  have hjA : ∀ x, j x ∈ A := fun x => by
    rw [hA, mem_compl_iff, mem_iUnion]
    rintro ⟨i, p, hp, he⟩
    exact hrim i p (by rw [show (p.1 : ℂ) = 0 from hp]; simp) ⟨x, he.symm⟩
  have hgA : ∀ i (p : PuncturedTube), g i p.1 ∈ A := fun i p => by
    rw [hA, mem_compl_iff, mem_iUnion]
    rintro ⟨k, q, hq, he⟩
    obtain rfl : k = i := by_contra fun hki =>
      disjoint_left.1 (hgd k i hki) (mem_range_self q) (he ▸ mem_range_self p.1)
    exact p.2 ((hg k).injective he ▸ hq)
  let e₀ : X → A := fun x => ⟨j x, hjA x⟩
  let e : ι → PuncturedTube → A := fun i p => ⟨g i p.1, hgA i p⟩
  have hce₀ : Continuous e₀ := hj.continuous.subtype_mk _
  have he₀ : IsClosedEmbedding e₀ :=
    ⟨IsEmbedding.of_comp hce₀ continuous_subtype_val hj.isEmbedding, by
    rw [show range e₀ = Subtype.val ⁻¹' range j from Set.ext fun y =>
      ⟨fun ⟨x, hx⟩ => ⟨x, congrArg Subtype.val hx⟩, fun ⟨x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩]
    exact hj.isClosed_range.preimage continuous_subtype_val⟩
  have hce : ∀ i, Continuous (e i) := fun i =>
    ((hg i).continuous.comp continuous_subtype_val).subtype_mk _
  have he : ∀ i, IsClosedEmbedding (e i) := fun i =>
    ⟨IsEmbedding.of_comp (hce i) continuous_subtype_val
      ((hg i).isEmbedding.comp IsEmbedding.subtypeVal), by
    rw [show range (e i) = Subtype.val ⁻¹' range (g i) from Set.ext fun y =>
      ⟨fun ⟨p, hp⟩ => ⟨p.1, congrArg Subtype.val hp⟩, fun ⟨p, hp⟩ => ⟨⟨p, fun h0 => by
        have hy := hA.subset y.2
        exact hy (mem_iUnion.2 ⟨i, p, h0, hp⟩)⟩, Subtype.ext hp⟩⟩]
    exact (hg i).isClosed_range.preimage continuous_subtype_val⟩
  have hed : ∀ i k, i ≠ k → Disjoint (range (e i)) (range (e k)) := fun i k hik => by
    rw [disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact disjoint_left.1 (hgd i k hik) ⟨p.1, rfl⟩ ⟨q.1, congrArg Subtype.val hq⟩
  have hcov' : range e₀ ∪ ⋃ i, range (e i) = univ := eq_univ_of_forall fun y => by
    rcases hcov.ge (mem_univ (y : Y)) with ⟨x, hx⟩ | h
    · exact Or.inl ⟨x, Subtype.ext hx⟩
    · obtain ⟨i, p, hp⟩ := mem_iUnion.1 h
      refine Or.inr (mem_iUnion.2 ⟨i, ⟨p, fun h0 => ?_⟩, Subtype.ext hp⟩)
      exact (hA.subset y.2) (mem_iUnion.2 ⟨i, p, h0, hp⟩)
  have hon : ∀ i p x, e₀ x = e i p → ‖(p.1.1 : ℂ)‖ = 1 ∧ φ i (dirMap p) = x := fun i p x h => by
    have h' : j x = g i p.1 := congrArg Subtype.val h
    have hn := (hgl.apply_mem_range_iff_norm_eq_one i p.1).1 ⟨x, h'⟩
    refine ⟨hn, hj.injective ?_⟩
    rw [← hseam, h']
    refine congrArg (g i) (Prod.ext (Subtype.ext ?_) rfl)
    show (p.1.1 : ℂ) / ((‖(p.1.1 : ℂ)‖ : ℝ) : ℂ) = _
    rw [hn, Complex.ofReal_one, div_one]
  obtain ⟨r, hr₀, hr⟩ := exists_glue he₀ he hcov' hed (ContinuousMap.id X)
    (fun i => (⟨φ i, hφ i⟩ : C(Circle × Circle, X)).comp dirMap)
    fun i p x h => (hon i p x h).2.symm
  obtain ⟨H, hH⟩ := exists_homotopy_rimMap
  obtain ⟨F, hF₀, hF⟩ := exists_glue (T := I × A) (X := I × X) (P := I × PuncturedTube)
    (e₀ := Prod.map id e₀) (e := fun i => Prod.map id (e i))
    (IsClosedEmbedding.id.prodMap he₀) (fun i => IsClosedEmbedding.id.prodMap (he i))
    (eq_univ_of_forall fun ⟨t, y⟩ => by
      rcases hcov'.ge (mem_univ y) with ⟨x, hx⟩ | h
      · exact Or.inl ⟨(t, x), by simp [hx]⟩
      · obtain ⟨i, p, hp⟩ := mem_iUnion.1 h
        exact Or.inr (mem_iUnion.2 ⟨i, (t, p), by simp [hp]⟩))
    (fun i k hik => by
      rw [disjoint_left]
      rintro _ ⟨q, rfl⟩ ⟨q', hq⟩
      exact disjoint_left.1 (hed i k hik) ⟨q.2, rfl⟩ ⟨q'.2, congrArg Prod.snd hq⟩)
    ⟨fun q => e₀ q.2, hce₀.comp continuous_snd⟩
    (fun i => ⟨fun q => e i (H q), (hce i).comp H.continuous⟩)
    fun i q x h => by
      have h2 : e₀ x.2 = e i q.2 := congrArg Prod.snd h
      show e₀ x.2 = e i (H (q.1, q.2))
      rw [hH q.1 q.2 (by rw [(hon i q.2 x.2 h2).1, inv_one]), h2]
  refine ⟨⟨e₀, hce₀⟩, r, fun x => rfl, hr₀, fun i p hp => hr i p, ⟨{
    toFun := F
    continuous_toFun := F.continuous
    map_zero_left := fun y => ?_
    map_one_left := fun y => ?_ }⟩⟩
  all_goals rcases hcov'.ge (mem_univ y) with ⟨x, rfl⟩ | hy
  · exact (hF₀ (0, x)).trans (congrArg e₀ (hr₀ x)).symm
  · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hy
    refine (hF i (0, p)).trans ?_
    show e i (H (0, p)) = e₀ (r (e i p))
    rw [H.apply_zero, hr i p]
    exact Subtype.ext (hseam i (dirMap p))
  · exact hF₀ (1, x)
  · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hy
    exact (hF i (1, p)).trans (congrArg (e i) (H.apply_one p))

end LowDimensionalTopology.Chambers
