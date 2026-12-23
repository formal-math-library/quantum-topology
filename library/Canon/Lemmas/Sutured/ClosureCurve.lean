/-
Curves on the auxiliary surface of a closure that touch its boundary.
-/
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Sutured.ClosureSurface
import Canon.Lemmas.TopManifold.BoundaryCollar

/-!
# Curves of a closure that touch the edges of the auxiliary surface

A curve of the auxiliary surface `T` of a closure can be pushed into the interior of `T`.  If the
copies of the curve at the top and at the bottom do not separate the surface of the closure, then
those of the pushed curve do not either.  So it is no restriction that the curve of the second
condition on `T` lies off the boundary of `T`.

## Main results

* `TopManifold.isConnected_diff_push`: the part of the argument that holds in any space.
* `Sutured.SuturedManifold.Closure.hasNonseparatingCurve_iff`: the boundary may be touched.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace TopManifold

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {B R : Set X} {A : Set Y}
  {g : X → Y}

/-- Let `X` meet the closed set `A` of `Y` in `B`, every point of which is a limit of points of
`A` off `X`, and push `X` into itself along segments over `B`.  If `A ∪ X` without a part `R` of `X`
is connected then so is `A ∪ X` without the pushed part. -/
theorem isConnected_diff_push (hg : IsClosedEmbedding g) (hA : IsClosed A)
    (hB : ∀ x, g x ∈ A ↔ x ∈ B) (hd : ∀ y ∈ B, g y ∈ closure (A \ range g))
    (e : underGraph B (fun _ => -1) ≃ₜ X)
    (he : ∀ z : underGraph B (fun _ => -1), z.1.1 ∈ B → z.1.2 = -1 → e z = z.1.1)
    (hW : IsConnected ((A ∪ range g) \ g '' R)) :
    IsConnected ((A ∪ range g) \ g '' ((fun x => e ⟨(x, 0), .inl rfl⟩) '' R)) := by
  classical
  set P : X → X := fun x => e ⟨(x, 0), .inl rfl⟩ with hP
  have hPc : Continuous P := e.continuous.comp ((Continuous.prodMk_left 0).subtype_mk _)
  have hPi : Function.Injective P := fun x x' h =>
    (Prod.mk_inj.1 (congrArg Subtype.val (e.injective h))).1
  have hPmem : ∀ x ∉ R, g (P x) ∈ (A ∪ range g) \ g '' (P '' R) := fun x hx =>
    ⟨.inr (mem_range_self _), by
      rintro ⟨_, ⟨x', hx', rfl⟩, h⟩
      exact hx (hPi (hg.injective h) ▸ hx')⟩
  have hAmem : ∀ w ∈ A, w ∈ (A ∪ range g) \ g '' (P '' R) := fun w hw => by
    refine ⟨.inl hw, ?_⟩
    rintro ⟨_, ⟨x, -, rfl⟩, rfl⟩
    have h := he ⟨(P x, -1), .inr ⟨(hB _).1 hw, le_rfl, by norm_num⟩⟩ ((hB _).1 hw) rfl
    have h' : (P x, (-1 : ℝ)) = (x, 0) := congrArg Subtype.val (e.injective h)
    norm_num at h'
  obtain ⟨w₀, hw₀⟩ := hW.nonempty
  have hne : ((A ∪ range g) \ g '' (P '' R)).Nonempty := by
    obtain ⟨hw | ⟨x, rfl⟩, hwR⟩ := hw₀
    · exact ⟨w₀, hAmem w₀ hw⟩
    · exact ⟨_, hPmem x fun hx => hwR (mem_image_of_mem g hx)⟩
  refine ⟨hne, isPreconnected_of_forall_constant fun f hf => ?_⟩
  -- the value is constant along the segments
  have harc : ∀ y (hy : y ∈ B) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 0), (t = 0 → y ∉ R) →
      f (g (e ⟨(y, t), .inr ⟨hy, ht.1, ht.2⟩⟩)) = f (g y) := by
    intro y hy t ht h0
    let σ : Icc (-1 : ℝ) t → X := fun s => e ⟨(y, s), .inr ⟨hy, s.2.1, s.2.2.trans ht.2⟩⟩
    have hσ : Continuous σ :=
      e.continuous.comp ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)
    have hmem : MapsTo (g ∘ σ) univ ((A ∪ range g) \ g '' (P '' R)) := by
      rintro s -
      refine ⟨.inr (mem_range_self _), ?_⟩
      rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
      have h' : (x, (0 : ℝ)) = (y, (s : ℝ)) :=
        congrArg Subtype.val (e.injective (hg.injective h))
      obtain ⟨rfl, h2⟩ := Prod.mk_inj.1 h'
      exact h0 (le_antisymm ht.2 (h2.trans_le s.2.2)) hx
    have : PreconnectedSpace (Icc (-1 : ℝ) t) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
    have h := isPreconnected_univ.constant
      (hf.comp (hg.continuous.comp hσ).continuousOn hmem)
      (mem_univ (⟨t, ht.1, le_rfl⟩ : Icc (-1 : ℝ) t)) (mem_univ ⟨-1, le_rfl, ht.1⟩)
    exact h.trans (congrArg (fun x => f (g x)) (he _ hy rfl))
  -- pulled back along the push it is a continuous function off the part `R`
  have hP0 : ∀ x ∉ R, g x ∈ A → f (g (P x)) = f (g x) := fun x hx hxA =>
    harc x ((hB x).1 hxA) 0 (by norm_num) fun _ => hx
  let i : X ≃ₜ range g := hg.isEmbedding.toHomeomorph
  let F : Y → Bool := fun w => if h : w ∈ range g then f (g (P (i.symm ⟨w, h⟩))) else f w
  have hFg : ∀ x, F (g x) = f (g (P x)) := fun x => by
    have h : i.symm ⟨g x, mem_range_self x⟩ = x := i.symm_apply_apply x
    simp only [F, dif_pos (mem_range_self x), h]
  have hFA : ∀ w ∈ A, w ∉ g '' R → F w = f w := fun w hw hwR => by
    by_cases h : w ∈ range g
    · obtain ⟨x, rfl⟩ := h
      rw [hFg, hP0 x (fun hx => hwR (mem_image_of_mem g hx)) hw]
    · simp only [F, dif_neg h]
  have hF : ContinuousOn F ((A ∪ range g) \ g '' R) := by
    intro w hw
    have h₁ : ContinuousWithinAt F (A \ g '' R) w := by
      by_cases hwA : w ∈ A
      · exact ((hf w (hAmem w hwA)).mono fun v hv => hAmem v hv.1).congr
          (fun v hv => hFA v hv.1 hv.2) (hFA w hwA hw.2)
      · exact continuousWithinAt_of_notMem_closure fun h =>
          hwA (hA.closure_subset_iff.2 sdiff_subset h)
    have h₂ : ContinuousWithinAt F (g '' Rᶜ) w := by
      by_cases hwg : w ∈ range g
      · obtain ⟨x, rfl⟩ := hwg
        have hx : x ∈ Rᶜ := fun hx => hw.2 (mem_image_of_mem g hx)
        rw [ContinuousWithinAt, ← hg.isEmbedding.map_nhdsWithin_eq, Filter.tendsto_map'_iff]
        have h := (hf.comp (hg.continuous.comp hPc).continuousOn fun x hx => hPmem x hx) x hx
        rw [show F ∘ g = f ∘ g ∘ P from funext hFg, hFg]
        exact h
      · exact continuousWithinAt_of_notMem_closure fun h =>
          hwg (hg.isClosed_range.closure_subset_iff.2 (image_subset_range _ _) h)
    refine (h₁.union h₂).mono ?_
    rintro v ⟨hv | ⟨x, rfl⟩, hvR⟩
    · exact .inl ⟨hv, hvR⟩
    · exact .inr (mem_image_of_mem g fun hx => hvR (mem_image_of_mem g hx))
  have hconst : ∀ w ∈ (A ∪ range g) \ g '' R, F w = F w₀ := fun w hw =>
    hW.isPreconnected.constant hF hw hw₀
  have hA₀ : ∀ w ∈ A, f w = F w₀ := fun w hw => by
    by_cases hwR : w ∈ g '' R
    · obtain ⟨y, -, rfl⟩ := hwR
      have h := ((hf _ (hAmem _ hw)).mono fun v hv => hAmem v hv.1).mem_closure_image
        (hd y ((hB y).1 hw))
      refine closure_minimal ?_ isClosed_singleton h
      rintro _ ⟨v, hv, rfl⟩
      have hvR : v ∉ g '' R := fun h => hv.2 (image_subset_range _ _ h)
      exact (hFA v hv.1 hvR).symm.trans (hconst v ⟨.inl hv.1, hvR⟩)
    · rw [← hFA w hw hwR, hconst w ⟨.inl hw, hwR⟩]
  suffices h : ∀ w ∈ (A ∪ range g) \ g '' (P '' R), f w = F w₀ from
    fun w hw w' hw' => (h w hw).trans (h w' hw').symm
  rintro w ⟨hw | ⟨x, rfl⟩, hwP⟩
  · exact hA₀ w hw
  obtain ⟨⟨⟨y, t⟩, hz⟩, rfl⟩ := e.surjective x
  rcases hz with h0 | ⟨hy, ht, ht'⟩
  · obtain rfl : t = 0 := h0
    have hyR : y ∉ R := fun h => hwP ⟨_, ⟨y, h, rfl⟩, rfl⟩
    exact (hFg y).symm.trans (hconst _ ⟨.inr (mem_range_self y), fun ⟨y', h, h'⟩ =>
      hyR (hg.injective h' ▸ h)⟩)
  · exact (harc y hy t ⟨ht, ht'⟩ fun h0 hyR => hwP ⟨_, ⟨y, hyR, by subst h0; rfl⟩, rfl⟩).trans
      (hA₀ _ ((hB y).2 hy))

end TopManifold

namespace Sutured.SuturedManifold.Closure

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] {γ : SuturedManifold o}
  {oY : Manifold.Orientation I Y} {C : γ.Closure oY} {τ : Icc (-1 : ℝ) 1} {P : Set M}

/-- The surface of a closure without the copy of a part of `T` at one height stays connected when
the part is pushed into the interior of `T`. -/
theorem IsFace.isConnected_diff_push [T2Space Y] (hF : C.IsFace τ P)
    (e : TopManifold.underGraph (TopManifold.boundary 2 C.T) (fun _ => -1) ≃ₜ C.T)
    (he : ∀ z : TopManifold.underGraph (TopManifold.boundary 2 C.T) (fun _ => -1),
      z.1.1 ∈ TopManifold.boundary 2 C.T → z.1.2 = -1 → e z = z.1.1) {R : Set C.T}
    (hR : IsConnected (C.surface \ C.inclT '' {p | (p.1 : ℝ) = τ ∧ p.2 ∈ R})) :
    IsConnected (C.surface \ C.inclT '' {p | (p.1 : ℝ) = τ ∧
      p.2 ∈ (fun x => e ⟨(x, 0), .inl rfl⟩) '' R}) := by
  have : CompactSpace C.T := C.isOfType.compactSpace
  have hcol : ∀ i z, γ.collar i (z, (τ : ℝ)) ∈ P := fun i z =>
    (hF.isSide.mem_iff i _).2 hF.isSide.sq_eq_one.ge
  rw [C.image_inclT_height, hF.surface_eq] at hR ⊢
  refine TopManifold.isConnected_diff_push (g := fun y : C.T => C.inclT (τ, y))
    ((C.inclT.continuous.comp (by fun_prop)).isClosedEmbedding hF.injective)
    (hF.isSide.isClosed.isCompact.image C.inclM.continuous).isClosed (fun y => ⟨?_, fun hy => ?_⟩)
    (fun y hy => ?_) e he hR
  · rintro ⟨x, hx, h⟩
    obtain ⟨i, z, rfl, -⟩ := hF.meet x hx y h
    exact C.boundary_eq ▸ mem_iUnion.2 ⟨i, mem_range_self z⟩
  · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 (C.boundary_eq ▸ hy)
    exact ⟨_, hcol i z, (hF.glue_edge i z).symm⟩
  · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 (C.boundary_eq ▸ hy)
    let q : ℝ → M := fun s => γ.collar i (z, τ * (1 + s))
    have hq : Continuous q := (γ.collar i).contMDiff.continuous.comp (by fun_prop)
    have h0 : C.inclM (q 0) = C.inclT (τ, C.edge i z) := by
      rw [hF.glue_edge]
      simp [q]
    show C.inclT (τ, C.edge i z) ∈ _
    rw [← h0]
    refine mem_closure_of_tendsto (((C.inclM.continuous.comp hq).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))) (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) => ?_)
    have hqs : q s ∈ P := (hF.isSide.mem_iff i _).2 (by
      show (1 : ℝ) ≤ τ * (τ * (1 + s))
      rw [← mul_assoc, hF.isSide.sq_eq_one]
      linarith)
    refine ⟨mem_image_of_mem _ hqs, ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨j, z', -, h⟩ := hF.meet _ hqs y hy.symm
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (γ.collar_disjoint hij) ⟨(z, τ * (1 + s)), h⟩ (mem_range_self _)
    have h1 := (Prod.mk_inj.1 ((γ.collar_isEmbedding i).injective h)).2
    have h2 := congrArg ((τ : ℝ) * ·) h1
    simp only [← mul_assoc, hF.isSide.sq_eq_one] at h2
    linarith

/-- **The curve may touch the boundary of `T`**: the second condition on the auxiliary surface is
the same for simple closed curves anywhere on `T`. -/
theorem hasNonseparatingCurve_iff [T2Space Y] (C : γ.Closure oY) :
    C.HasNonseparatingCurve ↔ ∃ c : C(Circle, C.T), IsEmbedding c ∧
      IsConnected (C.surface \ C.inclT '' {p | (p.1 : ℝ) = 1 ∧ p.2 ∈ range c}) ∧
      IsConnected (C.surface \ C.inclT '' {p | (p.1 : ℝ) = -1 ∧ p.2 ∈ range c}) := by
  refine ⟨fun ⟨c, hc, _, h⟩ => ⟨c, hc, h⟩, fun ⟨c, hc, h₁, h₂⟩ => ?_⟩
  have : CompactSpace C.T := C.isOfType.compactSpace
  obtain ⟨e, he⟩ := TopManifold.exists_homeomorph_underGraph C.isOfType.isTopologicalManifold
    (f := fun _ => -1) continuous_const fun _ => by norm_num
  let P : C(C.T, C.T) := ⟨fun x => e ⟨(x, 0), .inl rfl⟩,
    e.continuous.comp ((Continuous.prodMk_left 0).subtype_mk _)⟩
  have hP : Function.Injective P := fun x x' h =>
    (Prod.mk_inj.1 (congrArg Subtype.val (e.injective h))).1
  have : T2Space C.T := C.isOfType.t2Space
  have hr : range (P.comp c) = P '' range c := range_comp P c
  refine ⟨P.comp c, ((P.comp c).continuous.isClosedEmbedding (hP.comp hc.injective)).isEmbedding,
    disjoint_left.2 ?_, hr ▸ C.isFace_plus.isConnected_diff_push e he h₁,
    hr ▸ C.isFace_minus.isConnected_diff_push e he h₂⟩
  rintro _ ⟨w, rfl⟩ hb
  have h : (P (c w), (-1 : ℝ)) = (c w, 0) := congrArg Subtype.val
    (e.injective (he ⟨(P (c w), -1), .inr ⟨hb, le_rfl, by norm_num⟩⟩ hb rfl))
  norm_num at h

end Sutured.SuturedManifold.Closure
